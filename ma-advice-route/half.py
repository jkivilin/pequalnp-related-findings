#!/usr/bin/env python3
"""Project 172: checks for post 20342813.

H1  The DFS re-encoding, on random fan-in-2 circuits: number of reference fields <= g + 1
    (g = reachable gates), decoding reproduces the function (truth tables for W <= 10), and
    the bit length against half of the gate-list length.
H2  The Lupanov count per block: (B/a)(a/q + 1) + (a/q) 2^q + (B/a) c n gates against B/q + O(B/n^2),
    with a in [n^3, 2n^3], q = floor(log2 B - 7 log2 n).
H3  The encoding constant: mask bits m that fit in L bits with two wire fields of width
    about log2 L per gate; m/L against 1/2 - C log2(n)/n.
H4  The union bound over seeds: largest b with n + b + 2 + H2(1/n) m < m; b/L against 1/2.
H5  The test margins at tau = 1/n, the rounds s = 2 n ceil(log2 4r) against the need
    ln(4r)/-ln(1 - tau/2), log2 H against n^3, and T."""
import itertools, math, random
random.seed(172)
OPS = [lambda x, y: x & y, lambda x, y: x | y, lambda x, y: x ^ y, lambda x, y: 1 - (x & y)]
def rand_circuit(W, G):
    gates = []
    for i in range(G):
        gates.append((random.randrange(4), random.randrange(W + i), random.randrange(W + i)))
    return gates, W + G - 1
def evaluate(W, gates, out, x):
    val = list(x)
    for (t, a, b) in gates: val.append(OPS[t](val[a], val[b]))
    return val[out]
def encode(W, gates, out):
    tokens = []; seen = {}; refs = 0
    def visit(wire):
        nonlocal refs
        if wire < W: tokens.append(("I", wire)); refs += 1; return
        if wire in seen: tokens.append(("B", seen[wire])); refs += 1; return
        seen[wire] = len(seen); t, a, b = gates[wire - W]; tokens.append(("G", t)); visit(a); visit(b)
    visit(out); return tokens, refs, len(seen)
def decode_eval(W, tokens, x):
    pos = 0; vals = {}
    def rd():
        nonlocal pos
        kind, v = tokens[pos]; pos += 1
        if kind == "I": return x[v]
        if kind == "B": return vals[v]
        idx = len(vals); vals[idx] = None            # reserve the discovery index
        a = rd(); b = rd(); vals[idx] = OPS[v](a, b); return vals[idx]
    return rd()
print("H1")
worst_ratio = 0.0; cnt = 0
for trial in range(300):
    W = random.randint(2, 10); G = random.randint(1, 60); gates, out = rand_circuit(W, G)
    tokens, refs, g = encode(W, gates, out); assert refs <= g + 1
    for x in itertools.product((0, 1), repeat=W):
        assert decode_eval(W, tokens, x) == evaluate(W, gates, out, x)
    cnt += 1
for (W, G) in ((1000, 20000), (5000, 200000)):
    gates = [(random.randrange(4), W + i - 1 if i else 0, random.randrange(W + i)) for i in range(G)]; out = W + G - 1     # every gate reachable
    import sys, threading; sys.setrecursionlimit(10 ** 7)
    res = {}
    def work(): res["v"] = encode(W, gates, out)
    threading.stack_size(512 * 1024 * 1024); th = threading.Thread(target=work); th.start(); th.join()
    tokens, refs, g = res["v"]; assert refs <= g + 1 and g == G
    omega = math.ceil(math.log2(W + G + 2)); orig = G * (2 * omega + 2) + omega + 2 * omega
    enc = refs * (omega + 2) + g * 4 + 3 * omega                          # reference fields with 2-bit markers, type and marker per gate, framing
    print(f"  W = {W}, G = {G}: reachable gates {g}, reference fields {refs} <= g + 1; original {orig} bits, re-encoded {enc} bits = {enc / orig:.4f} of it "
          f"(1/2 + O(1/omega), omega = {omega})")
print(f"  {cnt} small random circuits: references <= g + 1 and the decoded circuit computes the same function on all inputs")
print("H2 / H3 / H4")
for (n, dd) in ((256, 2), (1024, 3), (4096, 3), (2 ** 16, 3)):
    r = n ** dd; delta = 1 / (8 * r); T = 2 ** math.ceil(math.log2(64 * n ** 3 / delta ** 2))
    a = 2 ** math.ceil(math.log2(n ** 3))
    # solve for m: gates = T (B/q + c B/n^2), bits = gates (2 omega + 2) <= L, omega about log2(gates) + 1
    logm = n - 1.0
    for _ in range(50):
        logB = logm - math.log2(T); q = math.floor(logB - 7 * math.log2(n))
        lup = 1 / q + 1 / a * (1 + 4 * n) + (a / q) * 2.0 ** (q - logB)            # gates per mask bit
        loggates = logm + math.log2(lup); omega = math.ceil(loggates + 1)
        logm = n - math.log2(lup * (2 * omega + 2))
    frac = 2.0 ** (logm - n); H2 = -(1 / n * math.log2(1 / n) + (1 - 1 / n) * math.log2(1 - 1 / n))
    bfrac = frac * (1 - H2)
    print(f"  n = {n}: q = {q} = n - {n - q}; gates per mask bit = {lup:.3e} = (1/q) x {lup * q:.4f}; omega = {omega}; m/L = {frac:.4f} = 1/2 - {(0.5 - frac) * n / math.log2(n):.2f} log2(n)/n; "
          f"H2(1/n) = {H2:.4f}; outputs up to b/L = {bfrac:.4f} = 1/2 - {(0.5 - bfrac) * n / math.log2(n):.2f} log2(n)/n")
print("H5")
for (n, dd) in ((256, 2), (4096, 3)):
    r = n ** dd; tau = 1 / n; need = math.log(4 * r) / -math.log(1 - tau / 2); s = 2 * n * math.ceil(math.log2(4 * r))
    print(f"  n = {n}: high estimates >= (1 - 3 tau/4) delta, partner estimates <= (1 - 5 tau/4) delta, threshold (1 - tau) delta; rounds needed {need:.0f} <= s = {s}; "
          f"log2 H = s n = {s * n:.2e} <= n^3 = {n ** 3:.2e}: {s * n <= n ** 3}")
