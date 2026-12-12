#!/usr/bin/env python3
"""Project 185 (post 20346270): a toy simulation of the splicing argument and exact checks of the hashing lemma.

S1  Toy machines with random access to M + 1 = 4 blocks of N = 8 bits, a write-only output stream and a
    write-only query buffer of fixed length (cleared at each answer; all answers 0).  Records at the
    cuts (after each switch of block) hold state, block, offset, time, output length, completed
    queries and pending length, not the streams.  For pairs X != Y of diagonal inputs with identical
    record sequences and for every switch vector z: the real run on the mixed input (X in block 0,
    X or Y elsewhere) has the same records, and every output bit and query bit is the mux, by the
    z-bit of the segment that wrote it, of the two original bits.  Counts of tapes written inside one
    segment and of mixed tapes with their fragments (<= 2 * cuts).
S2  Hashing with a seed-dependent list: w = (u, v, u', v') over GF(2^b), alpha = u v + u' v'.  For random
    affine D: Pr[D(w) != 0 and D(w)(alpha) = 0] <= R/Q, exactly over all w (b = 4), and by the exact
    character bound |mean| <= Q^-2 for all characters with a nonzero field part (b = 3, exhaustive)."""
import itertools, random, sys
from fractions import Fraction as Fr
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(185)
par = lambda x: bin(x).count("1") & 1

print("S1")
MB, N, QL, STEPS = 3, 8, 5, 300
def make_machine(S):
    tab = {}
    for q in range(S):
        for beta in (0, 1):
            op = random.choices(("MOVE", "SWITCH", "OUT", "QW"), weights=(5, 1.2, 2, 3))[0]
            tab[(q, beta)] = (random.randrange(S), op, random.randrange(N), random.randrange(MB + 1), random.randrange(2))
    return tab
def run(tab, words):
    q, c, o = 0, 0, 0; out = []; qbits = []; done = 0; pend = 0; records = [(q, c, o, 0, 0, 0, 0)]; seg = 0
    outseg = []; qseg = []; segblock = [0]
    for time in range(1, STEPS + 1):
        beta = (words[c] >> o) & 1; q2, op, a1, a2, a3 = tab[(q, beta)]
        if op == "MOVE": o = (o + a1) % N
        elif op == "OUT": out.append(beta ^ a3); outseg.append(seg)
        elif op == "QW":
            qbits.append(beta ^ a3); qseg.append(seg); pend += 1
            if pend == QL: pend = 0; done += 1                  # the query is asked; the answer is 0 and the buffer is cleared
        elif op == "SWITCH" and a2 != c:
            c, o = a2, a1; q = q2; seg += 1; segblock.append(c); records.append((q, c, o, time, len(out), done, pend)); continue
        q = q2
    records.append((q, c, o, STEPS, len(out), done, pend))
    return records, out, qbits, outseg, qseg, segblock
pairs = 0; zruns = 0; whole = 0; mixed = 0; frags = 0; maxcuts = 0; machines = 0
while pairs < 40 and machines < 4000:
    machines += 1; tab = make_machine(random.randint(6, 14)); byrec = {}
    for X in range(1 << N):
        r = run(tab, [X] * (MB + 1)); byrec.setdefault(tuple(r[0]), []).append((X, r))
    cands = [(a, b) for grp in byrec.values() for i, a in enumerate(grp) for b in grp[i + 1:] if (a[1][1] != b[1][1] or a[1][2] != b[1][2]) and len(a[1][0]) >= 5]
    if not cands: continue
    (X, rX), (Y, rY) = random.choice(cands); pairs += 1
    recs, outX, qX, outseg, qseg, segblock = rX; _, outY, qY, outsegY, qsegY, segblockY = rY
    assert outseg == outsegY and qseg == qsegY and segblock == segblockY          # same ranges of stream positions per segment
    maxcuts = max(maxcuts, len(recs) - 2)
    for z in range(1 << MB):
        words = [X] + [Y if (z >> j) & 1 else X for j in range(MB)]
        r = run(tab, words); assert r[0] == recs                                    # the spliced run is the real run: same records
        pick = lambda sg: 1 if segblock[sg] >= 1 and (z >> (segblock[sg] - 1)) & 1 else 0
        assert r[1] == [outY[i] if pick(outseg[i]) else outX[i] for i in range(len(outX))]
        assert r[2] == [qY[i] if pick(qseg[i]) else qX[i] for i in range(len(qX))]
        zruns += 1
    nq = len(qX) // QL
    for k in range(nq):
        segs = qseg[k * QL:(k + 1) * QL]; f = 1 + sum(1 for i in range(1, QL) if segs[i] != segs[i - 1])
        if f == 1: whole += 1
        else: mixed += 1; frags += f
    tot_f = sum(1 + sum(1 for i in range(1, QL) if qseg[k * QL + i] != qseg[k * QL + i - 1]) for k in range(nq) if len(set(qseg[k * QL:(k + 1) * QL])) > 1)
    assert tot_f <= 2 * (len(recs) - 2)
print(f"  {pairs} colliding pairs X != Y with different streams (from {machines} random machines; up to {maxcuts} cuts): in all {zruns} mixed inputs the real run has the same records, and every output and query bit is the predicted mux")
print(f"  queries written inside one segment: {whole}; mixed queries: {mixed} with {frags} fragments in all; fragments of mixed queries <= 2 * cuts in every pair")

print("S2")
def tr_table(F, b):
    out = []
    for x in range(1 << b):
        acc = 0; y = x
        for _ in range(b): acc ^= y; y = F.mul(y, y)
        out.append(acc & 1)
    return out
F = GF(4); b = 4; Q = 16; mul = [[F.mul(x, y) for y in range(Q)] for x in range(Q)]
worst = Fr(0); cnt = 0
for trial in range(12):
    R = random.randint(3, 8)
    # D(w)_k = d0_k + <dk, w> for the 16 bits of w; several structured choices
    mode = trial % 4
    d0 = [random.randrange(2) for _ in range(R)]; dk = [random.getrandbits(16) for _ in range(R)]
    if mode == 1: d0 = [0] * R                                   # linear
    if mode == 2: dk = [random.getrandbits(4) << random.choice((0, 4, 8, 12)) for _ in range(R)]     # depends on one word only
    if mode == 3: dk = [dk[0]] * R; d0 = [random.randrange(2) for _ in range(R)]                       # rank one
    bad = 0
    pw = [[1] * R for _ in range(Q)]
    for al in range(Q):
        for k in range(1, R): pw[al][k] = mul[pw[al][k - 1]][al]
    for w in range(1 << 16):
        u, v, u2, v2 = w & 15, (w >> 4) & 15, (w >> 8) & 15, (w >> 12) & 15
        al = mul[u][v] ^ mul[u2][v2]; any_nz = False; val = 0
        for k in range(R):
            if d0[k] ^ par(dk[k] & w): any_nz = True; val ^= pw[al][k]
        if any_nz and val == 0: bad += 1
    pr = Fr(bad, 1 << 16); assert pr <= Fr(R, Q); worst = max(worst, pr / Fr(R, Q)); cnt += 1
print(f"  GF(16), all 65536 seeds, {cnt} affine differences (general, linear, one-word, rank one), R = 3..8: Pr[D(w) != 0 and D(w)(alpha) = 0] <= R/Q (largest ratio to the bound {float(worst):.3f})")
F3 = GF(3); Q3 = 8; mul3 = [[F3.mul(x, y) for y in range(Q3)] for x in range(Q3)]; tr3 = tr_table(F3, 3)
sign = [[0] * Q3 for _ in range(Q3)]
mx = 0
for c in range(1, Q3):
    # S(lu, lv) = sum over u, v of (-1)^(lu.u + lv.v + Tr(c u v)); the mean on the graph for the character (lu, lv, lu', lv'; c) is S S' / Q^4
    for lu in range(Q3):
        for lv in range(Q3):
            s = sum(1 - 2 * (par(lu & u) ^ par(lv & v) ^ tr3[mul3[c][mul3[u][v]]]) for u in range(Q3) for v in range(Q3)); mx = max(mx, abs(s))
assert mx <= Q3                                                  # each pair contributes at most Q out of Q^2, so the product is at most Q^-2
print(f"  GF(8), every character with a nonzero field part: the pair sum is at most {mx} = Q in absolute value out of Q^2, so the mean on the graph is at most Q^-2; with a zero field part the mean is 0")
