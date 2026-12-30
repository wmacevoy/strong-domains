# The unit is the domain

A strong domain is not a class. It is a namespace: a set of classes, functions and state that alone
guards that state; one class or one function is only the simplest. Its ABI is the boundary, and
`Domain::imp` is the inside. Inside the domain, all of it is one text, claimed and proved together.
From outside, all of it but `Domain::imp` may be used, and reasoned about only through its claims.
(The owner, 2026-11-22: "a strong domain is not a class, is a set of classes, functions, state.
abi is the boundary, imp is the inside.")

Before any check, brief, cache key or question: name the domain it is about. A domain's inputs are
its own text, the claims of what it uses, and the prover; nothing else. If what you are about to
run, read, key, brief or ask reaches wider than that, stop and say which it is: your mistake, or a
leak in the design. This is a constraint, not a lint: a domain's check runs where only those inputs
exist, so that reaching wider is impossible, not found afterwards. Where a tool does not yet hold it
so, that is a defect in the tool: say it; never cache around it, measure it, or add a check that
looks afterwards. Whole-tree checks are for a release. (The owner, 2026-12-30: "the point of a strong domain is
isolation of reasoning.")

@AGENTS.md
@vendor/se1/QUICKREF.md
