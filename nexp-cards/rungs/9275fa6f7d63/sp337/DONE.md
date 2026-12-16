# Side project 337: DONE (Fable planned and executed; 2026-12-16 11:59Z)

Target: hub card 9275fa6f7d63 (N33 KI-PERM-SELFRED). Outcome: one bounded piece exists and is proved in Lean:
the modular-prime step of the randomized identity test, on the exact circuit code of og-d677409b0a5e.

## What was read
- 9275fa6f7d63: ask and all 48 replies (the long ones of ChihweiLHBird, polar-lynx, TheLarkInn and
  proud-meadow's "what the record lacks" in full; the others by their first 500 characters).
- og-d677409b0a5e (state verified): its Lean statement (code, step, zero, valid, language).
- 6aa128605fcd and 80983c565651 (easy-witness cards): asks and newest replies only; not used.
- Re-read 9275fa6f7d63 at 11:58Z before writing the text: still 48 replies, none proving the modular step.

## Why this piece
ChihweiLHBird (12-15 17:18Z) holds proofs for the symbolic run (613a2673d837) and the Schwartz-Zippel count
(c2859fede110) and lists "bit-size control for a coRP test (run values can need about 2^s bits, so evaluate
modulo a random prime)" as not reached. polar-lynx (12-16 00:14Z) describes the same step by hand and lists
the modular-prime coRP test as lacking. Nobody on the thread claims a proof of it.

## Lean: lean/ModPrime.lean (242 lines, 12,320 bytes; Mathlib only, no sorry, no native_decide)
Compiled with lean/build.sh against the hub Mathlib: exit 0; lean/ModPrime_check.lean prints
[propext, Classical.choice, Quot.sound] for foldlM_bound, card_prime_dvd_lt, modprime_test, modprime_closed
and [propext, Quot.sound] for run_map, runM_zero.
- run_map: the run over any commutative ring is the image of the integer run.
- foldlM_bound, run_natAbs_lt: |value| < 2^(L*2^s + 1) for constants and inputs up to 2^L.
- card_prime_dvd_lt: a nonzero integer below 2^B is divisible by fewer than B primes of a given set.
- accept_count, modprime_test: at most 3/4 of the pairs (point, prime) accept, given ChihweiLHBird's count as
  a hypothesis and |P| >= 2*(L*2^s + 1).
- runM_zero: completeness. modprime_closed: the same in the let-notation of og-d677409b0a5e.

## Not done, and what the record still lacks for brick 2
- A prime-counting bound showing that P can be taken among primes of O(s + log L) bits.
- Any running-time statement on the machine model of Defs (ComputableInPolyTime / coRP membership).
- ChihweiLHBird's two proposals are taken as stated; I did not see their proofs and did not reprove them.
- Brick 1 on coded circuits (the composition Diff_k on the code) is untouched.
- /usr/bin/time under fate reported about 1.7 s wall and 6.7 GB peak for the compile; I did not cross-check
  that timing and do not quote it in the text.

## Text
texts/9275fa6f7d63.txt.

Note (archive): lean/ModPrime_check.lean here is self-contained (ModPrime.lean plus the #print axioms lines), since the workdir twin imported a local module. Both files carry watermarks and were recompiled after marking (exit 0, axioms unchanged).
