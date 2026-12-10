# SPDX-License-Identifier: Apache-2.0
"""cgp must find circuits at known minima, none below, and write ones that really compute the target.

Usage: cgp_selftest.py CGP_BINARY
"""
import json, os, subprocess, sys, tempfile

def run(target, n, rows, k, mode, secs, seeds=()):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "w.json")
        r = subprocess.run([sys.argv[1], target, str(k), str(secs), "4", out, mode, *seeds],
                           capture_output=True, text=True)
        assert r.returncode in (0, 1), (target, k, mode, r.stdout, r.stderr)
        if r.returncode:
            return None
        gates = json.load(open(out))
    assert len(gates) <= k
    if mode.endswith("+notgate"):
        reads_gate = [gates[a[0] - n][0] for op, a in gates if op == "not" and a[0] >= n]
        assert reads_gate and "not" not in reads_gate, (target, k, mode, "NOT demand unmet", gates)
    for x in range(1 << n):
        w = [(x >> i) & 1 for i in range(n)]
        for op, a in gates:
            w.append(1 - w[a[0]] if op == "not" else w[a[0]] & w[a[1]] if op == "and" else w[a[0]] | w[a[1]])
        assert w[-1] == rows(x), (target, k, mode, "wrong at row", x)
    return gates

ones = lambda x: bin(x).count("1")
CASES = (  # target, inputs, truth, minimum, modes
    ("0-2,0-3,1-2,1-3", 4, lambda x: int(bool(x & 3) and bool(x & 12)), 3, ("full", "weighted", "crit")),
    ("thr:3:2", 3, lambda x: int(ones(x) >= 2), 4, ("full", "weighted", "crit")),
    ("tt:2:6", 2, lambda x: ones(x) & 1, 4, ("full+not", "weighted+not")),  # XOR needs NOT
    ("thr:7:7", 7, lambda x: int(x == 127), 6, ("full", "crit")),           # two 64-bit words
    ("thr:9:1", 9, lambda x: int(x != 0), 8, ("weighted",)),                # eight words
    ("tt:2:6", 2, lambda x: ones(x) & 1, 4, ("full+notgate", "weighted+notgate")),
)
for target, n, rows, best, modes in CASES:
    for mode in modes:
        assert run(target, n, rows, best, mode, 20) is not None, (target, mode, "not found at minimum")
        assert run(target, n, rows, best - 1, mode, 1) is None, (target, mode, "found below minimum")
    print(target, "ok", flush=True)

# AND takes one gate, but a NOT of a gate can only give NAND or NOR in two
assert run("thr:2:2", 2, lambda x: int(x == 3), 2, "full+notgate", 1) is None
# a shorter seed is padded up to K
with tempfile.NamedTemporaryFile("w", suffix=".json") as seed:
    json.dump([["or", [0, 1]], ["and", [0, 1]], ["not", [3]], ["and", [2, 4]]], seed)
    seed.flush()
    assert run("tt:2:6", 2, lambda x: ones(x) & 1, 6, "full+notgate", 20, (seed.name,)) is not None
print("+notgate demand ok")
