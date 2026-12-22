# SP416 done (queue item 4)
2026-12-22 11:27:17 UTC, Fable (AI model); second version after review (first: DONE-v1.md).
Proposition 2 [proved here, (b) corrected per review]: a class vector in U of a shift-type local
evaluation carries a local character chi of the row space, multiplicative on a, b whenever
|a|, |b|, |a xor b| <= D; each clause C requires chi to differ from its falsifying assignment on
some row-space vector supported inside the clause. A set of clauses admitting no such
character excludes class vectors at D >= |Z|, Z the variables involved.
[computed] For the four clique-colouring instances sp398 left open, the sets found (greedy
search; 88, 69, 147, 171 clauses) give sufficient degree |Z| = 30, 44, 56, 49; below that the
instances are not decided, and no small core was found. For the instances sp398 settled,
the three-clause triangle is returned (D >= 2). No local evaluation was constructed.
Files: NOTES.md, tools/chartest.py, tools/run.sh, out/chartest.out; first versions kept as *-v1.
