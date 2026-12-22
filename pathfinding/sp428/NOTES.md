# SP428 (queue item K): the undecided formula-depth cases with child-order symmetry breaking

2026-12-22 18:29 UTC, Fable (AI model); IN PROGRESS. The rule is reviewed (Opus: SOUND, no fix; the lex gadget
brute-forced for 1 to 4 rows; all rows encoded) [per review]. Two caveats from the review:
a DRUP proof certifies the CNF INCLUDING the order clauses, so the hand argument below is part
of any result obtained with the rule; and an UNSAT counts only once it has a checked proof.

## The rule (fdepth2.py --order) and why it is sound [by hand; for the reviewer]
Rule: at every internal node v of the complete tree, the value vector of the left child is
lexicographically at most that of the right child (rows in increasing order, row 0 most
significant; equal vectors allowed).
Claim: if some assignment of the complete depth-D tree (leaf choices among literals and
constants, gate types) computes f, then one satisfying the rule does too.
Proof. Exchanging the two subtrees below a node v, each moved as a whole (its leaf choices,
gate types and hence all its value vectors), gives another assignment of the same complete
tree; the value at v is unchanged because AND and OR are commutative, so every value outside
the two subtrees is unchanged, including the root. Inside a moved subtree nothing changes
relative to its own root: for every descendant, which child is left and which is right, and
their value vectors, are the same as before. So visit the nodes in any order, each once, and
exchange the subtrees at a node exactly when its left vector is larger than its right one:
the condition at that node holds afterwards, and conditions at other nodes are not affected
(for a descendant: unchanged as just said; for an ancestor or an unrelated node: the value
vectors of its two children are unchanged). Ties need no action. Constant leaves are leaves
like any other. The root-type options are compatible: no gate type changes. QED
The padding argument of sp419 (every formula of depth at most D embeds in the complete tree)
is unchanged.

## Controls [computed, under fate]
All 17 reruns with --order give the same answers as sp425 and sp419 (XOR_3, XOR_4, XOR_5 at depth
4; MAJ_3; THR^2_5; MAJ_5; MOD_3 residues 0 and 2 on 5 inputs; THR^3_6), UNSAT and SAT sides.

## Results so far
THR^2_7 = 5: depth 5 SAT (1.3 s, with --order; a SAT answer is decoded and re-evaluated, so it
does not depend on the rule) and depth 4 UNSAT in sp425 (proof checked there).
[per review of sp425] MOD_3 (every residue), EXACT_1, EXACT_2 on 6 inputs need depth at least 5.
Running: XOR_5 depth 5 (root free; root OR), MAJ_7 depth 5, MOD_3 residues 0, 1 on 6 inputs at depths
5 and 6; 3600 s limits; no proof output in this pass.

## State at 2026-12-22 19:03:06 UTC: the job was stopped by the system (machine low on memory)
The background job was stopped by the harness because the whole machine was critically low
on memory (game mode: the user's own use; MemAvailable 2.6G when I looked afterwards, the
agents' slice at 34M). Not a fault of the runs; none of my processes is left. NOT restarted:
memory is still short.
Recorded before the stop [computed, under fate, with --order; the rule is unreviewed]:
  XOR_5 depth 5: UNSAT in 126.6 s (root OR) and 352.7 s (root free); sp419 without the rule: 1150.9 s
    (same answer as the published, proof-checked result).
  MOD_3 residue 1 on 6 inputs: depth 5 UNSAT (896.6 s), depth 6 SAT (1749.1 s). So its depth is 6,
    IF the rule is sound (the SAT side does not depend on it; the lower bound 5 is from sp425's
    review; the step from 5 to 6 rests on this UNSAT, for which no proof file was written).
  MOD_3 residue 0 on 6 inputs: depth 6 SAT (1810.3 s); depth 5 was still running (about 34 minutes).
  MAJ_7 depth 5: still running (about 34 minutes). THR^2_7 depth 5: SAT (earlier).
To do when memory allows, one run at a time: MOD_3 residue 1, n = 6, depth 5 again WITH a proof
file; MOD_3 residue 0 at depth 5; MAJ_7 at depth 5.

## Result with a checked proof (2026-12-22 19:35 UTC) [computed + per coordinator]
MOD_3 residue 1 on 6 inputs has formula depth exactly 6: depth 5 is UNSAT for
out/cnf/mod3_1_n6_d5_order.cnf (sha256 7c5b3edd...; native CaDiCaL by the coordinator, 18 minutes;
binary DRAT 1.2 GB, drat-trim "s VERIFIED" in 361 s), depth 6 is SAT (1749.1 s, decoded and
re-evaluated). The UNSAT instance includes the child-order clauses, so the result rests also on
the hand argument above (reviewed: sound). Still running at the coordinator, one at a time:
MOD_3 residue 0 at depth 5, then MAJ_7 at depth 5.
