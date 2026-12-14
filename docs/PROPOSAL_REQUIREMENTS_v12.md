# Proposal: REQUIREMENTS v12, DOM-4 and a part

A proposal (issue #7, step 2, 2026-12-14), not the live requirements: for the owner to accept, change
or refuse, as a new version.

The owner, 2026-12-14, answering DOM-4: "a domain should only expose the abi to it's container, even if
it's contents are another domain. i think this is what you are asking and what allows domains to scale
inward as well." REQUIREMENTS_v11's DOM-4 says a domain's "invariant and claims may relate the state
of any of its parts", which can be read as reaching inside a part. The proposed diff says how:

## The diff, against REQUIREMENTS_v11

**DOM-4** gains one sentence, after "may relate the state of any of its parts":

> *(since v12)* A part that is itself a domain is seen by its container through its ABI and laws
> alone, never its model, as any user sees a domain it uses: what relates it is what its ABI answers.

Nothing else changes.
