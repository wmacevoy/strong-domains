/*
  Run small: what a claims file and the generated owed checks are compiled with, in place of a
  proof (the prover is mimed here: no Lean). `all<Int>()` is not every Int: it is the first and last
  8, the 17 around zero, each number the domain's text and the claims it may see say (and one
  either side), and a seeded sample. A false claim says which claim and where; it shows a claim
  false, never true.

  A claims file is a test that is not run as written:

      fun claimsOfCredit() {
          claim("…") { for (x in all<Int>()) { …; holds(…) } }
      }
*/
package small

import kotlin.random.Random
import trusted.IntEmplacer

class ClaimFailed(message: String) : RuntimeException(message)

/* One run of one domain's checks: its seeded randomness and its numbers. Global, as a test
   harness's is; reset by begin() for each domain, so a domain's result is a function of the
   seed, its name and its numbers alone. */
object Small {
    var seed = 0L
    var domain = ""
    var random = Random(0)
    var ints = IntArray(0)
    var numbers = IntArray(0)
    var checks = 0L
    var claim: String? = null
    var last = ""                       // the call owe() checked last
    val loops = ArrayList<Loop>()

    fun begin(domain: String, numbers: IntArray) {
        this.domain = domain
        this.numbers = numbers
        random = Random(seed * 31 + domain.hashCode())   // String.hashCode is fixed by the JVM's spec
        val pool = LinkedHashSet<Int>()
        for (i in 0 until 8) { pool += Int.MIN_VALUE + i; pool += Int.MAX_VALUE - i }
        for (i in -8..8) pool += i
        var most = 16L
        for (n in numbers) { pool += n - 1; pool += n; pool += n + 1; most = maxOf(most, kotlin.math.abs(n.toLong())) }
        repeat(SAMPLE) { pool += random.nextInt(); pool += random.nextLong(-2 * most, 2 * most + 1).toInt() }
        ints = pool.toIntArray()
    }

    fun fail(what: String): Nothing = throw ClaimFailed(what)

    const val SAMPLE = 12
}

/* A loop of all<Int>(): its value now, so that a failure can say where each open loop was. */
class Loop(private val values: IntArray) : Iterator<Int> {
    var at = -1
    override fun hasNext(): Boolean {
        val more = at + 1 < values.size
        if (!more) Small.loops.remove(this)
        return more
    }
    override fun next(): Int { at += 1; return values[at] }
    val now: Int get() = values[at]
}

@Suppress("UNCHECKED_CAST")
inline fun <reified T> all(): Iterable<T> = when (T::class) {
    Int::class -> Iterable { Loop(Small.ints).also { Small.loops += it } } as Iterable<T>
    Boolean::class -> listOf(false, true) as Iterable<T>
    else -> throw IllegalArgumentException("all<${T::class.simpleName}>() is not run small here: only Int and Boolean")
}

/* Where in a claims file: the first frame of the stack in a file named *.claims.kt. */
private fun where(e: Throwable): String =
    e.stackTrace.firstOrNull { it.fileName?.endsWith(".claims.kt") == true }?.let { "${it.fileName}:${it.lineNumber}" } ?: "?"

fun claim(name: String, body: () -> Unit) {
    Small.claim = name
    Small.loops.clear()
    try {
        body()
    } catch (e: ClaimFailed) {
        throw e
    } catch (e: Throwable) {
        Small.fail("claim \"$name\": threw $e at ${where(e)}${loopsNow()}")
    } finally {
        Small.claim = null
    }
}

private fun loopsNow(): String =
    if (Small.loops.isEmpty()) "" else ", with the loops at " + Small.loops.joinToString(", ") { it.now.toString() }

fun holds(ok: Boolean) {
    Small.checks++
    if (!ok) Small.fail("claim \"${Small.claim}\": holds(…) is false at ${where(Throwable())}${loopsNow()}")
}

/* ---- What the generated owed checks use. ---- */

/* Half the time one of the domain's own numbers, as it is: a walk that drew from the whole pool
   alone took a coin about once in a hundred calls, and Credit's balance stayed near zero. */
fun anyInt(): Int =
    if (Small.numbers.isNotEmpty() && Small.random.nextBoolean()) Small.numbers[Small.random.nextInt(Small.numbers.size)]
    else Small.ints[Small.random.nextInt(Small.ints.size)]
fun anyBoolean(): Boolean = Small.random.nextBoolean()
fun pick(n: Int): Int = Small.random.nextInt(n)

/* The operations one walk may call: a seeded half of the n, at least one (swarm testing). A walk
   that may call any of them goes less deep: Credit's pay and refund empty it as fast as insert
   fills it. A state no walk reaches is not checked. */
fun swarm(n: Int): IntArray {
    val on = (0 until n).filter { Small.random.nextBoolean() }
    return if (on.isEmpty()) intArrayOf(pick(n)) else on.toIntArray()
}

/* An array to lend: of 0 to 80 places, in order half the time (as a line's tickets are). */
fun anyIntArray(): IntArray {
    val a = IntArray(Small.random.nextInt(81))
    if (Small.random.nextBoolean()) {
        var v = anyInt()
        for (i in a.indices) { a[i] = v; v += 1 + Small.random.nextInt(3) }
    } else for (i in a.indices) a[i] = anyInt()
    return a
}

/* The state of a domain, read through reflection, its private fields too: to see that a query
   left it as it was. Domains are the classes of package `strong`; what they hold is read in. */
fun snapshot(o: Any?): String = when (o) {
    null -> "null"
    is IntArray -> o.contentToString()
    is Number, is Boolean, is Char, is String -> o.toString()
    else -> if (o.javaClass.packageName != "strong") o.toString()
            else o.javaClass.declaredFields.filter { !java.lang.reflect.Modifier.isStatic(it.modifiers) }
                .joinToString(", ", "${o.javaClass.simpleName}{", "}") { it.isAccessible = true; "${it.name}=${snapshot(it.get(o))}" }
}

/* An emplacer lent by the owed checks: takes `room` values, then refuses; records a put after a
   refusal, and one after the call that was lent it returned. */
class Lent(val room: Int) : IntEmplacer {
    var taken = 0
    var refused = false
    var putAfterRefusal = false
    var returned = false
    var putAfterReturn = false
    override fun put(v: Int): Boolean {
        if (returned) putAfterReturn = true
        if (refused) putAfterRefusal = true
        if (taken >= room) { refused = true; return false }
        taken += 1
        return true
    }
}

/* A recording emplacer for claims files: refuses after `room` values, and keeps what it took. */
class Recorder(private val room: Int) : IntEmplacer {
    val taken = ArrayList<Int>()
    var refusals = 0
    override fun put(v: Int): Boolean {
        if (taken.size >= room) { refusals += 1; return false }
        taken += v
        return true
    }
}

/* One call owed: it throws nothing; if a query, the state is as it was; the invariant holds after. */
fun <T> owe(what: String, state: Any?, query: Boolean, invariant: (() -> Boolean)?, call: () -> T): T {
    Small.last = what
    val before = snapshot(state)
    val result = try { call() } catch (e: Throwable) { Small.fail("owed: $what throws nothing: it threw $e, from $before") }
    Small.checks++
    if (query) {
        Small.checks++
        val after = snapshot(state)
        if (after != before) Small.fail("owed: $what is a query, so leaves the state as it was: from $before to $after")
    }
    if (invariant != null) {
        Small.checks++
        if (!invariant()) Small.fail("owed: $what leaves invariant() true: from $before to ${snapshot(state)}")
    }
    return result
}

fun oweUnchanged(what: String, lent: IntArray, copy: IntArray) {
    Small.checks++
    if (!lent.contentEquals(copy)) Small.fail("owed: $what: a window lent to read is as it was lent; it changed")
}

fun oweEmplacer(what: String, out: Lent) {
    Small.checks++
    out.returned = true
    if (out.putAfterRefusal) Small.fail("owed: $what: a refusal is final; it put after one")
}

/* After every call of a walk: no emplacer lent to an earlier call was put to. */
fun oweNoneAfter(lent: List<Lent>) {
    Small.checks++
    if (lent.any { it.putAfterReturn })
        Small.fail("owed: nothing is put to an emplacer after the call it was lent to returns; one was, in ${Small.last}")
}

/* The runner: each domain named, its checks run, PASS or FAIL said of it. "done" last: an output
   without it is a run that broke (a crash, a signal), and the generator keeps nothing of it. */
fun runDomains(args: Array<String>, check: (String) -> Unit) {
    Small.seed = args[0].toLong()
    var failed = false
    for (name in args.drop(1)) {
        Small.checks = 0
        var outcome = "did not end in ${LIMIT_S} s"
        val t = Thread {
            outcome = try { check(name); "PASS" } catch (e: ClaimFailed) { e.message ?: "" }
                      catch (e: Throwable) { "the check itself threw $e" }
        }
        t.isDaemon = true
        t.start()
        t.join(LIMIT_S * 1000L)
        if (outcome == "PASS") println("PASS $name ${Small.checks}")
        else { println("FAIL $name: $outcome"); failed = true }
        if (t.isAlive) break
    }
    println("done")
    System.out.flush()
    Runtime.getRuntime().halt(if (failed) 1 else 0)
}

const val LIMIT_S = 60
