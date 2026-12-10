# SPDX-License-Identifier: Apache-2.0
"""The GPU searcher must find circuits at known minima, none below, and write correct ones.

Usage: selftest.py   (needs the GPU; GPU_DEVICE=NAME picks one by name)
"""
import json
import os
import subprocess
import tempfile

here = os.path.dirname(os.path.abspath(__file__))
ones = lambda x: bin(x).count("1")


def checked_rows(target, n, rows):
    """The (inputs, wanted output) pairs a circuit for the target must get right."""
    if not target.startswith("rep:"):
        return [(x, rows(x)) for x in range(1 << n)]
    left, right, mask = (int(v) for v in target.split(":")[1:])
    return [(1 << u | 1 << (left + v), mask >> (right * u + v) & 1)
            for u in range(left) for v in range(right)]


def run(target, n, rows, k, nots, secs, extra=()):
    env = dict(os.environ, NOTS=nots, **dict(extra))
    out = subprocess.run([os.path.join(here, "build.sh"), str(n), str(k)], env=env, check=True,
                         capture_output=True, text=True).stdout.strip()
    with tempfile.TemporaryDirectory() as d:
        w = os.path.join(d, "w.json")
        r = subprocess.run([f"{out}/host", "-t", target, "-w", "32", "-g", "64", "-r", "1", "-s", str(secs),
                            "-o", w, "-l", "2", *(["-d", os.environ["GPU_DEVICE"]] if os.environ.get("GPU_DEVICE") else []),
                            f"{out}/layout2.spv"], capture_output=True, text=True)
        assert "check=ok" in r.stdout and r.returncode in (0, 1), (target, k, nots, r.stdout, r.stderr)
        if r.returncode:
            return None
        gates = json.load(open(w))
    assert len(gates) <= k
    if nots == "notgate":
        read = [gates[a[0] - n][0] for op, a in gates if op == "not" and a[0] >= n]
        assert read and "not" not in read, (target, k, "NOT demand unmet", gates)
    for x, wanted in checked_rows(target, n, rows):
        v = [(x >> i) & 1 for i in range(n)]
        for op, a in gates:
            assert nots or op != "not"
            v.append(1 - v[a[0]] if op == "not" else v[a[0]] & v[a[1]] if op == "and" else v[a[0]] | v[a[1]])
        assert v[-1] == wanted, (target, k, nots, "wrong at row", x)
    return gates


CASES = (  # target, inputs, truth, minimum, NOTS
    ("0-2,0-3,1-2,1-3", 4, lambda x: int(bool(x & 3) and bool(x & 12)), 3, ""),
    ("thr:3:2", 3, lambda x: int(ones(x) >= 2), 4, ""),
    ("tt:2:6", 2, lambda x: ones(x) & 1, 4, "not"),  # XOR needs NOT
    ("tt:2:6", 2, lambda x: ones(x) & 1, 4, "notgate"),
    ("thr:7:7", 7, lambda x: int(x == 127), 6, ""),
    # row 64 and up: the high words of the table
    ("tt:7:ffffffffffffffff0000000000000000", 7, lambda x: x >> 6, 1, ""),
    # one-hot pairs of 6 + 6 inputs: u in {0, 5} and v in {1, 4}, two ORs and an AND
    (f"rep:6:6:{sum(1 << (6 * u + v) for u in (0, 5) for v in (1, 4))}", 12,
     None, 3, ""),
)
for target, n, rows, best, nots in CASES:
    assert run(target, n, rows, best, nots, 20) is not None, (target, nots, "not found at minimum")
    if best > 1:
        assert run(target, n, rows, best - 1, nots, 2) is None, (target, nots, "found below minimum")
    print(target, nots or "and/or", "ok", flush=True)

# narrow words and the search switches
NARROW = {"ROWS": "32", "DISTINCT": "1", "UPHILL": "1"}
for target, n, rows, best, nots, extra in (
        ("thr:5:5", 5, lambda x: int(x == 31), 4, "", NARROW),
        ("thr:3:2", 3, lambda x: int(ones(x) >= 2), 4, "", NARROW),
        ("tt:2:6", 2, lambda x: ones(x) & 1, 4, "notgate", NARROW),
        ("thr:6:6", 6, lambda x: int(x == 63), 5, "", {"ROWS": "64"}),
        ("rep:5:4:543345", 9, None, 11, "", NARROW),
):
    assert run(target, n, rows, best, nots, 20, extra) is not None, (target, "narrow", "not found")
    if not target.startswith("rep:"):  # that minimum is not known
        assert run(target, n, rows, best - 1, nots, 2, extra) is None, (target, "narrow", "below minimum")
    print(target, "narrow ok", flush=True)

# AND takes one gate, but a NOT of a gate can only give NAND or NOR in two
assert run("thr:2:2", 2, lambda x: int(x == 3), 2, "notgate", 2) is None
print("NOT demand ok")
