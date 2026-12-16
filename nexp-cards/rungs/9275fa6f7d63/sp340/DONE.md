# Side project 340: DONE (Fable planned and executed; 2026-12-16 14:46Z)

Target: card 9275fa6f7d63, the first "not included" item of 337: the primes of the modular test can be short.

## Result (all in Lean; nothing by hand)
lean/ShortPrimes.lean: 313 lines, 15,905 bytes, Mathlib only, no sorry, no native_decide, ONE self-contained
file (the 337 file is copied in unchanged as namespace SP337; the new part is namespace SP340; the
#print axioms lines are at the end of the same file).
Compiled with lean/build.sh: exit 0; axioms [propext, Classical.choice, Quot.sound] for
SP337.modprime_test, SP340.two_pow_le_mul_card_primesLE, SP340.two_pow_le_card_primesLE, SP340.modprime_short.
- two_pow_le_mul_card_primesLE (k >= 2): 2^k <= k * #primesLE (2^k). Proof: Mathlib's
  Chebyshev.pi_ge_of_four_le (n * log 2 / log n <= pi n for n >= 4) at n = 2^k. The mathematical content is
  Mathlib's (Mathlib/NumberTheory/Chebyshev.lean); ours is the specialisation to natural numbers.
- two_pow_le_card_primesLE (m >= 2): 2^m <= #primesLE (2^(2m)).
- modprime_short: with L <= 2^l and P = Nat.primesLE (2^(2*(s + l + 2))), the conclusion of
  SP337.modprime_test holds without the hypothesis on |P|.

## What was checked in Mathlib first
Mathlib/NumberTheory/Chebyshev.lean has pi_ge, pi_ge', pi_ge_of_four_le (lower bounds on the prime counting
function) and Nat.primesLE_card_eq_primeCounting; so no Chebyshev argument had to be written.

## Not done
- Sampling a uniform prime from P; running time on the machine model of Defs; coRP membership.
- Brick 1 on coded circuits.
- ChihweiLHBird's count (c2859fede110) is still a hypothesis; I have not seen its proof.
- The compile time reported by /usr/bin/time under fate varied between 1.5 s and 7.8 s across runs with
  about 6.7 GB peak; I do not rely on it. The coordinator's recompile is the reference.

## Text
texts/9275fa6f7d63.txt. Thread re-read at 14:46Z: 49 replies; the newest is our 337 note; nothing since.
