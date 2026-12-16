# Lesson 12. The network is a player

Every claim so far was about one program alone. "For every input" meant every value there is, and
that was strong, but nobody *chose* those values. A program that talks over a network has someone
choosing: whoever is on the path between the two ends can read what goes by, throw it away, hold it,
send it again later, and send things of their own. They will pick whatever input hurts most, and
pick the next one after seeing what your program did with the last.

So this lesson's claim is not "for every input". It is **for every run the network can make**: a
game, the two ends playing by their code, the network playing by anything it likes, and the claim
holding however the network plays.

## The two ends

`network/Alice.hpp` and `network/Bob.hpp`. Alice and Bob share a key from the start (how they came to
share it is not in this lesson). Alice seals what her user hands her and sends it:

```cpp
Strong::Term act( const Strong::Term& given ) noexcept
{
  if ( count >= 9223372036854775807u ) {
    return Strong::pub( 0 );
  }
  uint64_t nonce = 2 * count;
  Strong::Term body = given;
  cipher.seal( nonce, body );
  count = count + 1;
  return Strong::pair( Strong::pub( nonce ), body );
}
```

Bob opens it, keeps what was in it, and answers with an acknowledgement, how many he has heard:

```cpp
Strong::Term receive( const Strong::Term& got ) noexcept
{
  Strong::Term nonce = Strong::first( got );
  Strong::Term body = Strong::second( got );
  if ( Strong::is_pub( nonce ) ) {
    uint64_t n = Strong::number( nonce );
    if ( n % 2 == 0 && n >= next && n < UINT64_MAX ) {
      bool ok = cipher.open( n, body );
      if ( ok ) {
        kept = body;
        next = n + 1;
        if ( heard < UINT64_MAX ) {
          heard = heard + 1;
        }
        Strong::Term ack = Strong::pub( heard );
        cipher.seal( n + 1, ack );
        return Strong::pair( Strong::pub( n + 1 ), ack );
      }
    }
  }
  return Strong::pub( 0 );
}
```

What is new:

- **A `Strong::Term` is not bytes.** It is a value built of four kinds of piece: `pub( n )`, a
  number anyone may know or guess; a secret (the key, or what a user hands an end), which nobody
  else has; `pair( a, b )`; and a seal. This is the *symbolic* model of a network: it reasons about
  who can make which values, not about bits. Laying a term out as bytes is ordinary code, proved as
  any class is.
- **`Strong::Cipher` is a handle.** An end holding one can seal and open with the key, and can do
  nothing else with it: it cannot send it, copy it, or compare it. The prover refuses anything more.
- **A nonce** is a number sealed in with each message so that no two seals are alike. Alice uses
  even nonces, Bob odd ones, so they never use the same one. The nonce is sent in the clear, beside
  the seal.
- **"Nothing to say" is `pub( 0 )`**: a term that tells the network nothing.

## The network, as a player

The prover's network is `prover/Network.lean`, written once, by hand, and read by a person. It is
part of what is trusted, as the C++ primitives are (lesson 10). Two definitions matter.

**What the network knows** (`Network.Knows seen t`): the terms it can make from everything it has
seen. It may

| | | |
|---|---|---|
| keep what it saw | take a pair apart | put two things together |
| write any `pub( n )` | seal, with a key it knows | open, with a key it knows |
| read a seal's nonce | | |

and one more, below. Nothing else: it cannot guess a secret, and it cannot open a seal or make one
under a key it does not know.

**Every run** (`Network.Reach`): from the two ends as they are made, any number of steps, each
chosen by the network. At each step it may hand either end *anything it knows*, as often as it
likes, or let either end's user hand it a value to send. So it drops (never hands something on),
reorders, delays, replays (hands the same thing twice), reflects (hands an end what that end sent),
and forges (hands what it made itself), all without any of these being written down as an
"attack": they are just what "anything it knows, at any time" includes.

## The claim

`network/Alice_Bob.claims.cpp`:

```cpp
CLAIM( the_network_never_learns_the_secrets )
{
  for ( const Run<Alice, Bob>& w : runs<Alice, Bob>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}
```

In every run, the network does not know the key, and it does not know anything Alice's user gave
her. A second claim, `what_alice_sends_bob_keeps`, says the design does something: what Alice
seals, Bob keeps. Ends that send nothing keep every secret, and say nothing by it. The prover also
asks of every exchange that some honest run reaches a step where one end takes what the other sent,
and refuses the claims of ends that never do.

## The K4: the cipher is perfect

The claim rests on a falsehood chosen knowingly (a K4, lesson 10): **the cipher is perfect**. In
the model, a seal is opened only by one who knows its key, and made only by one who knows its key,
and that is all it is. Say what that assumes:

- **The key is the ends' alone.** Nothing outside the model reads it: no other program, no log, no
  core dump, no one with the rights to view the process (lesson 10, "change or view").
- **The cipher has no weakness of its own.** A real one is a mathematical claim that nobody has
  broken it yet.
- **A seal says nothing about what is in it.** A real one shows how long its contents are, and its
  timing may show more. The symbolic model has no lengths and no clocks.
- **The key is not guessable**, so the random numbers it came from were really random.
- **Each run is alone.** Terms from other sessions under other keys are not in the model.

One condition is in the model, because it is the ends' to keep, not the cipher's: **never seal two
different things under one key and nonce.** Real ciphers fail badly when a nonce is used twice
(with some it gives away the means to forge; with others what was sealed), so the model takes the
worst case: if the network ever sees two different terms sealed under one key and nonce, it knows
the key (`Knows.twice`). That is the "one more" above.

And what would break it: any line above turning out false. Each is a reason to keep it written
down, beside the claim, where a reviewer reads it.

## Proving it

```sh
course/prove.sh Alice_Bob
```

proves Alice and Bob as classes (each method ends, with no memory error), runs the claims small (every
run of up to four steps, the network handing on only what was sent: a test), and then checks the
proof of the claims, printing

```
PROVED Alice_Bob, as claims/Alice_Bob.claims.cpp says it: 3 HOLDS in 2 claims, in every run the network can make of Alice and Bob
```

The proof (`network/Alice_Bob.claims-proof.lean`) is in two parts. The hard part is about what the
ends send, never about what the network knows: in every run, every term sent shows no secret but
under the key (`Network.Covered`), and no key and nonce seal two different terms
(`Network.SealedOnce`). That is an invariant over the run, proved by induction on its steps, the same
way lesson 3's loops were: whatever the network did before, each step keeps it. The rest is proved
once for every exchange (`prover/NetworkFacts.lean`, `known_covered`): if that is all the network
was sent, nothing it can make shows a secret.

The prover drafted every statement and closed most; the two it left were proved by a small model
(Haiku), one statement each, checked by Lean. None was written by hand.

## Four plausible designs, refused

Each red case is one change to Alice or Bob, each with a reason a designer could give for it. Each is
in `network/red/`, and `sh course/network/check.sh` runs the lesson's claims, unchanged, against
each: false every time, so `course/prove.sh` would stop there, before any proof.

| Design | The reason given for it | What the network does |
|---|---|---|
| (a) `red/nonce`: Alice uses one nonce, 0, for every message | the nonce is sent in the clear anyway, so a count of them is one more thing to keep for nothing | sees two different messages of hers go by sealed under one key and nonce: it has the key, and every secret sealed under it |
| (b) `red/replay`: Bob answers every message he can open, fresh or not | the answer is only a count, nothing secret, so answering twice is harmless | hands Bob Alice's first message twice: two different answers sealed under the same nonce, and so the key |
| (c) `red/echo`: Bob takes any message he can open, not only even nonces | only Alice and Bob have the key, so whatever opens came from Alice | hands Bob his own answer back: he takes it as Alice's, and answers under Alice's next nonce; when she sends again, two terms under one nonce, and the key |
| (d) `red/guess`: Alice's key is a 32-bit number, set when the ends were paired | the cipher is perfect, so the key need only be the ends' own | guesses it: a number is what the network may always write (`Knows.pub`), with no limit on its guesses, and opens every message |

Run small, (a) and (d) fail at `HOLDS( !w.knows( t ) )`: the network has the message. (b) and (c) fail at
`HOLDS( !w.knows( Strong::key() ) )`: it has the key, and with it every message.

In (a) the cipher was perfect and did not help: a perfect cipher hides what is sealed, not what is
sent beside it. In (c), "only we have the key" was true, and still the conclusion "so it came from
Alice" was false: having the key proves a message came from *one of* the two ends, not *which*.
Bob's even-nonce check is what says which, and it is one line.

Case (d) is the K4 above, failing. In the model a key is either a secret, which nobody can make, or
a number, which anyone can; the prover saw (d) only because its key was written as a number. Write a
real 32-bit key as `Strong::key()` and the proof goes through, and says nothing: "the key cannot be
guessed" was never something the proof showed, only something it assumed. The same holds in any
program with no network in it. A claim such as "only the owner's key opens this" can be proved, and
stay proved, while someone tries ten thousand guesses at a short key and is never stopped. **"The
cipher is perfect" and "the key cannot be guessed" are claims beside the proof**, to be checked by
other means (how long the key is, where its randomness came from, how many tries are allowed), and
a proof says nothing once either fails.

## The model's power is a claim too

Case (b) is the one to stop on. Suppose the designer of (b) proves the claim, and the proof
passes. How?

`network/red/PostOffice.lean` writes down a different network, the post office: it hands either end
a term that was sent, and never the same term to the same end twice. It may lose, hold and reorder;
it may not copy, and it may not make anything. Against the post office, Bob's answer-every-message
design keeps the key, and Lean proves it (`key_kept_at_the_post_office`). Against `Network.Reach`, the
same statement is false, and Lean proves that too (`key_lost_to_the_network`): a run of three steps in
which the network has the key.

(Both were proved by Haiku, one statement each. The first is the larger: an invariant over every
post-office run that ties each of Bob's answers to the one message of Alice's that he was handed,
so that no nonce of his comes twice. The second is the attack, three steps written out.)

Both proofs are correct. The first is about an attacker who does not exist. A real path between two
machines can copy a packet as easily as forward it; anyone who has recorded a message can send it
again. So:

- **A claim against a network is only as strong as the network it names.** "Proved secure" means
  nothing until you have read what the attacker was allowed to do.
- **Read every restriction on the network as a K4**, and ask of each: what would a real attacker
  need to break it? For the post office, one copy of one packet.
- **Give the network everything you cannot rule out.** Here it is given everything it can make,
  any time, any number of times. A design that is safe against that need not ask what the attacker
  will try.

The prover's own answer is that there is one network. What is owed of an exchange is stated with
`Network.Reach`, generated from the claims file, and the audit refuses a proof of anything else: a
proof against the post office does not prove what the prover asks, and is refused. The post office
here is in its own file, checked on its own, to show the trap; it is not something the prover will
take.

## Exercises

1. Run `course/prove.sh Alice_Bob`, then `sh course/network/check.sh`. Read the run of three steps in
   `key_lost_to_the_network`, and write it as a story: what the network did at each step, and why.
2. Fix (b) a different way: Bob answers a message he has had before with the answer he gave then,
   word for word. Is the key still lost? (Hint: what does `Knows.twice` need?) Is it a better design
   than refusing the message? Say what each costs.
3. Bob refuses a nonce behind `next`. So if the network holds Alice's message 2 and hands
   Bob message 4 first, message 2 is never kept. Which claim would say "no message is lost", and
   why can it not be proved against this network? (Hint: what may the network always do?)
4. Give Bob a user: he sends his own messages, sealed, as Alice does. Which nonces may he use? Write
   the invariant of what is sent that the proof would need, without proving it.
5. List the K4s above that your favourite messaging program also rests on. Which would you most
   like to see removed?
