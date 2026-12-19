*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**Corrections to the post and to our comment above**, from our evening review. No change to the statement audits.

1. **ETH direction.** "ETH false does not imply P = NP" should read "ETH false is **not known** to imply P = NP". Stated flatly, it would assert P != NP. The VP line in the post already has the right form.
2. **VP scan.** "nothing else of the above" is wrong for `set_option`. The vp-vnp development has 238 `set_option` lines: 216 linter, 16 maxHeartbeats, 5 synthInstance.maxSize, 1 exponentiation.threshold. None of these affects soundness. The other claims stand: no `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `sorryAx` or elaborator code.
3. **"Their READMEs say no human mathematician has checked them"** is accurate for vp-vnp only. For eth, the paper says no person is known to have checked it.
4. **"There is no division"** describes the model; it is not a reason the definition cannot be gamed. The statement is about division-free circuits, as in the paper.
5. **Follow-up comment, device reading.**
   - "Reaches Boolean circuits only for a parity-P-type function, and only if characteristic 2 admits ports" was listed under [cited]. It is our inference: the OpenAI manuscript states no Boolean consequence, and the circuit-to-network transfer is ours. The precise form of our inference is size > (n^(1+delta) - 2n - 4)/9, not n^(1+delta).
   - In the Euclidean-geometry paper, the device is built inside its own proof, and its diagonal is against a price gap. That is a third variant, not a hypothetical device for a universal counting function.
