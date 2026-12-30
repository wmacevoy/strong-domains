"""What was read of a C++ class of the subset, as plain data: the tree between the reader
(reader.py, which alone asks Clang and alone refuses) and the writers (model.py, owed.py,
compare.py, which write Lean and C++ from it and refuse nothing). Its last section is the tree of a
proof file, between claims_reader.py and claims.py.

Each node is what the C++ says, already resolved by the reader: its types and widths (cxxtypes'
Int, BytesT, GenT, ClassT), its literal values, which field, local, parameter or view a name is.
Nothing of Clang is held. `place` is where it stands in the text read, "file:line:column", as messages
and the model's comments say it. Where spike-tree/Cxx.lean names a node, the name is the same.
"""

from dataclasses import dataclass, field, fields
from types import MappingProxyType

from cxxtypes import dom_type, given_args, given_binders, lean_name, part_states


@dataclass
class Node:
    place: str = field(default="", kw_only=True)
    # How many parentheses stand around it in the text where the tree has no Paren: around a
    # condition, which the writers do not need, and spike-tree/tree.py writes back as words.
    parens: int = field(default=0, kw_only=True)
    # Of each attribute that holds a name as a string (NAMED, below), the declaration C++ binds it to,
    # as Name.decl has it: {attribute: "FILE:OFFSET"}; an element of a list or tuple, "attribute.i",
    # and of a tuple in one, "attribute.i.j". Set by the reader, never changed in place (not a field
    # of the dataclass: a node with none holds none, and the tree file writes none).
    decls = MappingProxyType({})


def walk(node):
    """The node and every node under it, in order: what the tree holds, not what it names (a call's
    method, a field, a type are not under it)."""
    yield node
    for f in fields(node):
        value = getattr(node, f.name)
        for x in (value if isinstance(value, list) else [value]):
            if isinstance(x, Node):
                yield from walk(x)


# ---- expressions: each is a number of its type, or (Cmp, LNot, Logic, NonZero, Truth) a condition

@dataclass
class Lit(Node):
    """A number of a width: an integer literal, a name for a number (a constant), or a literal
    converted where it stands. (spike: lit)
    `written`: the literal's own word, where it is an integer literal, alone or converted by C++
    unasked; else None. `converted`: in that conversion, the type it is converted to (an Int); else
    None. (The writers need neither; spike-tree/tree.py writes the tree back as words.)"""
    value: int
    width: int
    written: object = None
    converted: object = None


@dataclass
class Truth(Node):
    """`true` or `false`. (spike: truth)"""
    value: bool


@dataclass
class Name(Node):
    """A name, and what it names: "local", "param", "field" (of this object), "generic" (a value
    parameter of a class template), "object" (a value of another class, handed to a call), "var"
    (a variable of a proof file: a loop's). (spike: name)"""
    x: str
    what: str
    decl: str = field(default="", kw_only=True, compare=False)     # the declaration C++ binds it to (clang_edge.declared_at); "" where not yet recorded


@dataclass
class Conv(Node):
    """A conversion, asked for or not: `e`, of type `src`, as type `dst` (each an Int). `cast`: asked
    for, by a cast in words; else made by C++ unasked. `same`: the two are one type in the compiler's
    tree, `const` and all (it only reads a name; a field read in a const method is `const` and is
    not). (spike: conv)"""
    src: object
    dst: object
    e: Node
    cast: bool = False
    same: bool = False


@dataclass
class Paren(Node):
    """(spike: paren)"""
    e: Node


@dataclass
class Bin(Node):
    """`a op b`, op one of + - * & | ^, on one unsigned type. (spike: bin) In a claim: + - % &, on
    one unsigned type of 32 bits or more (claims_reader.number), % by a literal that is not 0."""
    op: str
    a: Node
    b: Node


@dataclass
class SignedBin(Node):
    """`a + b` or `a - b` on one signed type of 32 bits or more: undefined where it overflows, so
    owed never to (none there, as a read outside an array is)."""
    op: str
    a: Node
    b: Node


@dataclass
class Cmp(Node):
    """`a op b`, op one of < <= > >= == !=, of two numbers of one type. (spike: cmp)"""
    op: str
    a: Node
    b: Node
    signed: bool


@dataclass
class Div(Node):
    """`a / b` or `a % b`, unsigned. `known`: b is a literal that is not zero."""
    op: str
    a: Node
    b: Node
    known: bool


@dataclass
class Shift(Node):
    """`a << b` or `a >> b`, unsigned: by `amount`, a literal below the width; or (amount None)
    by `b`, known only when it runs."""
    op: str
    a: Node
    b: Node
    amount: object


@dataclass
class Compl(Node):
    """`~e`."""
    e: Node


@dataclass
class LNot(Node):
    """`!c`, a condition."""
    c: Node


@dataclass
class Logic(Node):
    """`a && b` or `a || b`, conditions: b is not evaluated when a decides."""
    op: str
    a: Node
    b: Node


@dataclass
class NonZero(Node):
    """A number as a condition: `e != 0`, e of `width` bits."""
    e: Node
    width: int


@dataclass
class Sorted(Node):
    """The invariant's loop over neighbours, `for ( T i = 1; i < count; i++ ) if ( !( field[i - 1] op
    field[i] ) ) return false;`: each of the first `count` elements of the array `field` is in
    order `op` (< or <=) with the next. (Prooc.Sorted)"""
    field: str
    count: str
    op: str


@dataclass
class Value(Node):
    """A condition as a number: 1 or 0, of 8 bits (a bool)."""
    c: Node


@dataclass
class Elem(Node):
    """An element of one of the object's arrays, `field[index]`. `lit`: the index, where it is a
    literal of a signed type (an `int`); else None, and the index is unsigned."""
    field: str
    index: Node
    lit: object


@dataclass
class Count(Node):
    """How many of the elements of one of the object's arrays, from `lo` up to `hi`, equal `value`:
    `std::count( field + lo, field + hi, value )`, a number of `width` (std::count's, which is
    ptrdiff_t's). `lo` and `hi` are numbers (Lit or an unsigned expression); `value` is of the
    element's width. None where the range is not within the array, or begins past its end."""
    field: str
    lo: Node
    hi: Node
    value: Node
    width: int


@dataclass
class Size(Node):
    """How many bytes a view has: `size()` of a Bytes, or a pointer's length parameter."""
    view: str


@dataclass
class Byte(Node):
    """A byte of a view: `p[i]` or `d.at(i)`. By `lit`, a literal index; or (lit None) by `index`.
    `whole`: of a fixed window, at a literal index below its length, so there by its type."""
    view: str
    index: object
    lit: object
    whole: bool = False


@dataclass
class Call(Node):
    """A call of a method of this class on this object. `method` is that method (a Method, read
    before this one, or this one: it calls itself); `args` the arguments, a value of another class
    by its Name ("object"), and each lent for writing by its Name, written back after the call."""
    method: object
    args: list


@dataclass
class Getter(Node):
    """In a precondition, a call of a const method of this class that takes nothing and is
    `return value;` alone (a getter): it is that value (`value`, read as the method's body has it),
    and the laws say it by the method's name (`method`), as a user of the ABI can."""
    method: str
    value: object


@dataclass
class OtherCall(Node):
    """A call of a public const method of `obj`, a value of another class (`klass`, a ClassT):
    a parameter or a local, or (`field`) a field of this class that is such a value; or (`fn`) a
    function of the set, `obj` its domain, called on its one state."""
    obj: str
    klass: object
    method: object
    args: list
    fn: bool = field(default=False, kw_only=True)
    field: bool = False


@dataclass
class TermOp(Node):
    """A call of one of trusted/term.h's functions, `Strong::name( args )`: the function of the same
    name in Network.Ops. `gives` is what it gives: "term", "bool" (then it is a condition) or "u64"."""
    name: str
    args: list
    gives: str


@dataclass
class Made(Node):
    """`field( args )` in the initializer list, of a field that is a value of another class
    (`klass`, a ClassT): made by that class's constructor (`ctor`, the one C++ calls)."""
    klass: object
    args: list
    ctor: object = field(default=None, kw_only=True)


@dataclass
class Virtual(Node):
    """`p->m( args )`: the method `method` of the closed set `closed` (its base's name), called on `obj`,
    a Name of a value of it (a field, a local or a parameter): the subclass's own, of the one it is."""
    obj: Node
    closed: str
    method: str
    args: list


@dataclass
class MakeShared(Node):
    """`std::make_shared<const S>( args )`: a value of the closed set `closed`, of its subclass `sub`
    (its Klass), made by its constructor."""
    closed: str
    sub: object
    args: list


@dataclass
class TextSize(Node):
    """`f.size()`: how many elements the text field `f` holds, a number of 64 bits."""
    field: str


@dataclass
class TextAt(Node):
    """`f[i]`: an element of the text field `f`, owed below its size."""
    field: str
    index: Node


@dataclass
class TextElem(Node):
    """In the invariant's loop over every element of the text field `field`, `field[i]`: the element."""
    field: str


@dataclass
class Every(Node):
    """The invariant's loop over every element of a text field, `for ( T i = 0; i < f.size(); i++ ) if ( !( c ) )
    return false;`: c holds of each element (TextElem in c)."""
    field: str
    c: Node


# ---- statements

@dataclass
class Skip(Node):
    """`;`, or a pre( condition ) written at the head of a body (it is the method's `pre`, not a
    statement). (spike: skip)"""


@dataclass
class Seq(Node):
    """Statements with no block of their own: a declaration of several names. (spike: seq)"""
    stmts: list


@dataclass
class Block(Node):
    """`{ ... }`: each statement of it, one for each in the text. (spike: block)"""
    stmts: list


@dataclass
class Set(Node):
    """`target = value;`. The target is a Name (a local, a parameter, a field) or an Elem.
    (spike: set)"""
    target: Node
    value: Node


@dataclass
class Compound(Node):
    """`target op value;`, op one of += -= *= &= |= ^=, on one unsigned type of 32 bits or more."""
    op: str
    target: Node
    value: Node


@dataclass
class Step(Node):
    """`target++` or `target--` (or before), its value not used: op is "++" or "--"."""
    op: str
    target: Node
    width: int


@dataclass
class Decl(Node):
    """`type x = value;`, a local number. `word`: the declaration's first word, the type as it is
    written. (spike: decl)"""
    x: str
    type: object
    value: Node
    word: str = ""


@dataclass
class ViewDecl(Node):
    """`const unsigned char* x = ... view ...;`: another name for the view `of`."""
    x: str
    of: str


@dataclass
class ObjDecl(Node):
    """`U x( args );`: a value of another class (`klass`, a ClassT), made by its constructor (`ctor`,
    the one C++ calls)."""
    x: str
    klass: object
    args: list
    ctor: object = field(default=None, kw_only=True)
    changed: bool = field(default=False, kw_only=True)     # a LocalDo changes it after: `let mut`


@dataclass
class LocalDo(Node):
    """`x.method( args );`: a public method that is not const, of a local value of another class
    (`klass`, a ClassT) made by its constructor in this body, as a statement. The local becomes what
    the method leaves it; what it gives is kept nowhere."""
    x: str
    klass: object
    method: object
    args: list


@dataclass
class FnDo(Node):
    """`f( args );`: a function of the set (`call`, an OtherCall with `fn`) called as a statement of its own,
    lent values of other classes for writing (`U&`; REQ19/DOM-5). Each name in `lent`, a parameter of this
    method lent for writing or a local made here, becomes what the call gives back of it; what the
    function gives is kept nowhere."""
    call: Node
    lent: list


@dataclass
class FieldDo(Node):
    """`field.method( args );`: a public method of a field that is a value of another class
    (`klass`, a ClassT), one that is not const, as a statement. The field becomes what the method
    leaves it; what it gives is kept nowhere."""
    field: str
    klass: object
    method: object
    args: list


@dataclass
class Ite(Node):
    """`if (c) then else other`; other is None if there is no else. (spike: ite)"""
    c: Node
    then: Node
    other: object


@dataclass
class WhileLoop(Node):
    """(spike: whileLoop)"""
    c: Node
    body: Node


@dataclass
class ForLoop(Node):
    """`for (init c; inc) body`. (spike: forLoop)"""
    init: Node
    c: Node
    inc: Node
    body: Node


@dataclass
class Ret(Node):
    """`return value;`, value None if there is none. A value that is a Call is `return method( ... );`:
    the method's state, then its answer. (spike: ret)"""
    value: object


@dataclass
class Throw(Node):
    """`throw E( literals );`: the method ends, and its caller is told it threw. What is thrown is
    not read: it is made of literals alone, so it says nothing of the state."""
    pass


@dataclass
class End(Node):
    """The process ends: `assert( c )` where c is not so (c None: `exit( n )`, `abort()`, always).
    Nothing of the program runs after it."""
    c: object
    how: str


@dataclass
class Break(Node):
    pass


@dataclass
class Continue(Node):
    pass


@dataclass
class CallStmt(Node):
    """A call of a method of this class, as a statement."""
    call: Node


@dataclass
class Memset(Node):
    """`memset( field, byte, sizeof( field ) )`: every byte of one of the object's arrays."""
    field: str
    byte: int


@dataclass
class OutCall(Node):
    """A call of a function outside the program, by its contract: `name`; `args`, for each of its
    parameters (param, kind, value): kind "int" (value an expression), "write" or "read" (value a
    (field, view, offset) place), or "null"."""
    name: str
    args: list
    result: object      # (width, signed) of what it gives back, or None
    lengths: list = field(default_factory=list)     # (param, its window's length): a window handed it, by param
    nth: int = 0        # which of the method's calls outside it is, from 0: its world is its own (Prooc.nth)
    contract: dict = field(default_factory=dict, kw_only=True, compare=False)   # its contract, as the class was read with it (prooc.py --outside): what it reads, writes, keeps and gives


@dataclass
class OutDo(Node):
    """A call of a function outside the program as a statement: what it writes, and its answer let go."""
    call: Node


@dataclass
class Fill(Node):
    """`memset( field + k, byte, n )` of part of one of the object's arrays of bytes: n bytes from k."""
    field: str
    k: object
    byte: int
    n: Node


@dataclass
class Memcpy(Node):
    """`memcpy( dst + k, src + j, n )`: n bytes into one of the object's byte arrays at k, from
    another (src_field), from a view (src_view), or from an array of a value of another class
    (src_obj: the value's name, its field, its class, the method that lends them), at j; k and j None
    where nothing is added."""
    field: str
    k: object
    src_field: object
    src_view: object
    j: object
    n: Node
    src_obj: object = field(default=None, kw_only=True)
    # `&x`, a local number or a parameter, as the place copied into (field None) or from: (its name, its width)
    dst_num: object = field(default=None, kw_only=True)
    src_num: object = field(default=None, kw_only=True)


@dataclass
class Bswap(Node):
    """A number with its bytes in the other order: the system's `__bswap_N` (`htobe64`, `be64toh`)."""
    width: int
    e: Node


@dataclass
class Sub(Node):
    """`p + j, n` handed on as a view: n bytes of the view p (or of the class's array `field`, view
    None) from j (None where nothing is added), owed within it."""
    view: str
    j: object
    n: Node
    field: object = field(default=None, kw_only=True)


@dataclass
class WinSet(Node):
    """`w.set( i, x )`: one byte of a window lent for writing (a parameter, `view`), at i, owed below
    its size. The window's bytes are a value in and a new value out (Method.lent)."""
    view: str
    index: Node
    value: Node


@dataclass
class WinSwap(Node):
    """`w.swap( i, j )`: two bytes of a window lent for writing (`view`) exchanged, each owed below
    its size: a permutation of what it held (Prooc.Bytes.swap_perm)."""
    view: str
    i: Node
    j: Node


@dataclass
class WinPut(Node):
    """`w.put( i, from )`: the bytes of another window (`src`, a Sub: whole, or by sub()), copied into
    a window lent for writing (`view`) from i, owed within both."""
    view: str
    at: Node
    src: Node


@dataclass
class Gives(Node):
    """`const U x( ... );`, a value of a class that is not read, made to be given back: what is owed
    is that the bytes each std::string of it is made of are there. `spans`: (field, view, at, n) for
    each, as Sub has them (field or view)."""
    x: str
    spans: list


@dataclass
class TextPush(Node):
    """`f.push_back( value );`: the text field f, one longer."""
    field: str
    value: Node


@dataclass
class TextClear(Node):
    """`f.clear();`: the text field f, empty."""
    field: str


@dataclass
class TextFrom(Node):
    """`f.assign( src.begin() + at, src.end() );`: the text field f, made of the elements of the text
    field src from at on (at None: all of them); owed that at is not past src's end."""
    field: str
    src: str
    at: object


# ---- the class

@dataclass
class Init(Node):
    """`field( value )` in the constructor's initializer list; value None for `field()`, zeros."""
    field: str
    value: object


class Field:
    """A field: its name, its type (an Int, GenT, or a ClassT: a value of another class, a part
    this class has), and if it is an array, how many elements."""

    def __init__(self, name, type, count=None, chars=False):
        self.name, self.type, self.count = name, type, count
        self.chars = chars          # an array of char: bytes only copied, never read as numbers
        self.buffer = None          # a buffer of the program's type: (its data method, its length method); count from its constructor
        self.decl = ""              # its declaration (clang_edge.declared_at), set by the reader


class Method:
    """A method (or the one call of a function). `params`: (name, type) in order, a view's length
    not among them but in `lengths` (the length's name: the view's). `pre`: the conditions it
    expects of its caller, or (`tested`) tests when it runs. `fuel`: it has a loop, or calls a
    method that has (so its model is given a number of rounds). `words`: its body's, as the
    compiler's tokenizer gives them (spike-tree/tree.py checks its tree against them)."""

    protected = False   # set (and so in its tree) only where so: a class derived from it reaches it (exchange.py, QUEUE 103)

    def __init__(self, name, const, public, result, place=""):
        self.name, self.const, self.public, self.result, self.place = name, const, public, result, place
        self.decl = ""              # its declaration (clang_edge.declared_at), set by the reader
        self.params = []
        self.declared = []          # the parameters' names as declared, in order, a view's length among them
        self.lengths = {}
        self.lent = []              # the parameters lent for writing (`T&`, a written window): given back after the result
        self.borrowed = []          # the parameters lent (those, and each `const T&`): used by their own names only
        self.body = None            # a Block
        self.pre, self.tested = [], False
        self.fuel = False
        self.post = []              # the windows lent for writing it says, by `post( permutation( w ) )`, it gives back a permutation of
        self.rec = False            # it calls itself: its model is a step, handed what to call for that (`recur`), and a knot
        self.throws = False         # a `throw` is in its body
        self.world = False          # it calls a function outside the program: its model is handed a world
        self.ends = False           # an `assert`, `exit` or `abort` is: either way its model gives back a Prooc.Outcome
        self.words = []
        self.inits = []             # a constructor's: its initializer list
        self.unread = None          # a method's: the type it gives back, of a class that is not read (its value is not modelled)
        self.usr = None             # Clang's name for it: a maker's call is matched to a constructor by it; a method's own call, by it
        self.dtor = False           # the class's destructor, which wipes (docs/QUEUE.md item 60): named `destructor`, not public


class Closed:
    """A closed set: a base (`name`) whose methods are each `virtual ... const`, with or without a
    body of its own, and its subclasses in the text read (`subs`, each a Klass read as a class is,
    every method of the base its own, inherited or overriding). `methods`: the base's, each a Method
    with no body (its name, parameters and result)."""

    def __init__(self, name, place=""):
        self.name, self.place = name, place
        self.decl = ""          # its base's declaration (clang_edge.declared_at), set by the reader
        self.subs = []
        self.methods = []


class Klass:
    """A class read whole, or (is_function) a function read as a class with no state and one
    method, `call`. `generic`: of a class template, (the type parameter's name, the names of its
    value parameters). `inv`: the condition `invariant()` returns, or None."""

    generic = None
    closed = None       # a subclass of a closed set: (its base's cursor, the Closed, the base's methods' cursors)
    sets = ()           # the closed sets the class holds values of, each after those it makes (reader.CLOSED)

    def __init__(self, name, qual, place=""):
        self.name, self.qual, self.place = name, qual, place
        self.decl = ""                  # its declaration (clang_edge.declared_at), set by the reader
        self.is_function = False
        self.fields = []
        self.field = {}                 # the fields by name
        self.constants = {}             # static const members with a literal value: names for numbers
        self.constant_usrs = {}         # of each of those, its declaration's USR: its name (a use is matched by USR, not spelling)
        self.methods = []
        self.public = []
        self.gives = {}                 # const methods that give where an array of its bytes begins, by name: the array's
        self.uses = {}                  # the other classes its methods take or make, by name
        # The constructors, in the order of the text, each a Method: its params and lengths, its
        # initializer list (`inits`), body, `pre`, words, and whether it throws. Its name is the
        # model's: `new` if it is the one, or takes nothing; else `new_` and its parameters' names.
        self.ctors = []
        # `static C checked( ... )`, each a Method as a constructor is, that may throw; `makes`: the constructor it makes one by
        self.factories = []
        self.only = False               # read for some methods only (`only`): no constructor is read
        self.handles = set()            # (only) fields that hold an outside function's own state: handed to it, not modelled
        self.inv = None
        self.inv_words = []             # the words of the invariant's body (as Method.words)

    # The first constructor's parts, by the writers that know of one (each is that of the one, if there is one):

    @property
    def ctor(self):
        return self.ctors[0] if self.ctors else None

    @property
    def ctor_params(self):
        return self.ctor.params if self.ctor else []

    @property
    def ctor_pre(self):
        return self.ctor.pre if self.ctor else []

    @property
    def ctor_tested(self):
        return self.ctor.tested if self.ctor else False

    @property
    def inits(self):
        return self.ctor.inits if self.ctor else []

    @property
    def ctor_body(self):
        return self.ctor.body if self.ctor else None

    @property
    def ctor_words(self):
        return self.ctor.words if self.ctor else []

    # How the class is named in Lean, by every writer:

    @property
    def lt(self):
        """Its type, in Lean. Of a class whose parts are seen through their laws, of each part's state:
        `(Station Water_S Tray_S)` (the owner, 2026-12-14, REQ18/DOM-4: a part shows its container its ABI)."""
        if self.generic:
            return "%s %s" % (self.name, self.generic[0])
        states = part_states(self.name)
        return "(%s %s)" % (self.name, " ".join(dom_type(u) for u in states)) if states else self.name

    @property
    def me_t(self):
        """Its type where the generator's own helpers (a branch, a loop) are given it: its name, as
        always, unless its parts are seen through their laws."""
        return self.lt if part_states(self.name) else self.name

    @property
    def tb(self):
        """A class template's own binders: the type and its values, without the states given."""
        return self.gb[:len(self.gb) - len(given_binders(self.name))]

    @property
    def gb(self):
        """What a class template's model is given before anything else: the type, that two values of
        it compare, and the values of its other parameters."""
        if not self.generic:
            return given_binders(self.name)
        t = self.generic[0]
        return " {%s : Type} [LE %s] [DecidableLE %s] [Inhabited %s]" % (t, t, t, t) + "".join(" (%s : %s)" % (lean_name(v), t) for v in self.generic[1]) + given_binders(self.name)

    @property
    def ga(self):
        return ("".join(" " + lean_name(v) for v in self.generic[1]) if self.generic else "") + given_args(self.name)


# The attributes of the class's own nodes that hold a name as a string, each the name of a field of
# the class (FIELD_NAMED) or of a parameter of the method it is in (PARAM_NAMED): unique there, so the
# reader binds each after the method is read (reader.bind_names). Every other name a node holds as a
# string (a local's, a method's, a closed set's, a function's outside) is bound where it is read.
FIELD_NAMED = {Sorted: ("field", "count"), Elem: ("field",), Count: ("field",), TextSize: ("field",),
               TextAt: ("field",), TextElem: ("field",), Every: ("field",), TextPush: ("field",),
               TextClear: ("field",), TextFrom: ("field", "src"), Memset: ("field",), Fill: ("field",),
               Memcpy: ("field", "src_field"), Sub: ("field",), FieldDo: ("field",), Init: ("field",)}
PARAM_NAMED = {Size: ("view",), Byte: ("view",), Sub: ("view",), WinSet: ("view",), WinSwap: ("view",),
               WinPut: ("view",), ViewDecl: ("of",), Memcpy: ("src_view",)}


# ---- a proof file (model/forall.h): read by claims_reader.py, written by claims.py as what is owed.
# A HOLDS's condition is a Cmp, Logic or LNot (`signed` always False) of conditions and numbers; a
# number is a Lit, a Name (what: "var", a variable of the proof: a loop's), or one of these.
# A proof is of a set of domains: the one whose file it is, and those proved before it. An object
# is of any class of the set, and `obj` and `klass` say which object and which class (the name it
# is proved under); a function of the set is called by CallFn.

@dataclass
class Ask(Node):
    """`obj.method( args )`, in a condition: a const method of an object of the proof. `args`:
    numbers, or a Window."""
    method: str
    obj: str = None
    klass: str = None
    args: list = None


@dataclass
class LeavesNothing(Node):
    """`leaves_nothing( obj )`, in a condition (model/forall.h; docs/QUEUE.md item 60): the class's
    destructor, run on the object as it is, leaves what it leaves of every value its invariant keeps."""
    obj: str = None
    klass: str = None


@dataclass
class AskInv(Node):
    """`obj.invariant()`, in a condition: the class's invariant holds of the object as it is."""
    obj: str = None
    klass: str = None


@dataclass
class CallFn(Node):
    """`f( args )`, in a condition: a function of the set (`fn`, the name it is proved under), which
    gives a number. `args`: numbers."""
    fn: str
    args: list


@dataclass
class Choose(Node):
    """`c ? a : b`, of numbers."""
    c: Node
    a: Node
    b: Node


@dataclass
class SeqSize(Node):
    """`x.size()`: how many bytes the sequence `x` of a loop over every_bytes() has."""
    x: str


@dataclass
class SeqByte(Node):
    """`x[i]`: a byte of a loop's sequence `x`, read where it is (since 2026-12-13): the claim owes
    that i is below its size wherever the C++ would read it."""
    x: str
    index: Node


@dataclass
class CallDo(Node):
    """`f( args );`, a function of the set (`fn`) called as a statement of its own, void, lent a
    written window on a loop's sequence (since 2026-12-13, QUEUE item 55 part 2): it ends, commits no
    memory error, and the sequence is after it what the call gives back. `args`: numbers, or a Window;
    `written`: the sequences lent so, by name."""
    fn: str
    args: list
    written: list
    # (since 2026-12-30) the objects of the claim it is lent for writing (`U&`), by name: each is after it what
    # the call gives back of it; `void`: whether the function gives nothing (else what it gives is dropped)
    objects: list = field(default_factory=list)
    void: bool = True


@dataclass
class Window(Node):
    """`W( x.data(), x.size() )`, handed to a method: a window on all of a loop's sequence `x`."""
    x: str


@dataclass
class Make(Node):
    """`C x;` or `C x( args );`: an object of a class of the set, made. `args`: numbers; `ctor`: the
    model's name of the constructor called."""
    x: str
    args: list
    klass: str = None
    ctor: str = "new"


@dataclass
class Prove(Node):
    """`HOLDS( c );`: c must be shown to hold here."""
    c: Node


@dataclass
class Do(Node):
    """`obj.method( args );`: a call of a method of an object, which says that it ends and
    commits no memory error. `void`: it gives nothing. `args`: numbers, or a Window. `keep`: of
    `T x = obj.method( args );`, the local x what it gives is kept as (else None: not kept)."""
    method: str
    void: bool
    args: list
    obj: str = None
    klass: str = None
    keep: str = None


@dataclass
class AllValues(Node):
    """`for ( T x : all<T>() ) { body }`, every x of T, unsigned of `width` bits; or, `bounds` [lo, hi]
    (numbers), `all<T>( lo, hi )`. `carried`: what a round hands to the next, conditions (none where
    the loop is read before the object is made). `line`: the loop's, in the proof file."""
    x: str
    width: int
    bounds: list
    body: list
    carried: list
    line: int


@dataclass
class AllOf(Node):
    """`for ( D x : all<D>() ) { body }`, with D a domain of the set: every value of D that its
    invariant keeps (a law). `klass`: the name D is proved under. Read only before any object is made."""
    x: str
    klass: str
    body: list
    line: int


@dataclass
class AllBytes(Node):
    """`for ( const std::vector<unsigned char>& x : every_bytes() ) { body }`: every sequence of
    bytes, of every length; or of `length` alone, `every_bytes( n )`. `carried` and `line` as AllValues's."""
    x: str
    body: list
    carried: list
    line: int
    length: object = None


@dataclass
class Proof(Node):
    """`CLAIM( name ) { body }`. `instances`: of each object of a class template, by its name, the
    instance it is of: (its type T, in Lean; the values of its parameters, each `v#w`). `generic`: of a
    claim of every instance (CLAIM_OF_EVERY), (its type's name, its values' names); else None."""
    name: str
    body: list
    instances: dict = None
    generic: tuple = None
