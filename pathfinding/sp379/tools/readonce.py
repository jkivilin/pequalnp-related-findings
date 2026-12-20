"""Zero-slack lower bounds by a read-once test.

A circuit that depends on all N inputs and has exactly N - 1 gates of fan-in 2 is a tree in which every
input and every gate is read once: 2(N-1) gate inputs = N inputs + (N-2) inner gates. The same count holds
for N - 2 gates of which one has fan-in 3, and for N - 3 gates of which one has fan-in 4. So if the
function is not computed by any such tree, those sizes are excluded.
Test (exact): f on the variable set V is a tree with top gate of arity a iff V splits into a blocks such
that, for each block, the restrictions of f to the assignments of that block take exactly two values (as
functions of the rest), and each block's two-class indicator is again such a tree. `wide` is the arity of
the single wide gate still available (None, 3 or 4).

Usage: readonce.py B1.jsonl  -> for each function of the batch: read-once over B2 / with one gate of
fan-in 3 / with one gate of fan-in 4. Controls printed first. Self-contained.
"""
import itertools
import json
import sys


def partitions(items, k):
    """All partitions of the list into exactly k nonempty blocks (first item in the first block)."""
    if k == 1:
        yield [items]
        return
    first, rest = items[0], items[1:]
    for r in range(0, len(rest) - (k - 1) + 1):
        for comp in itertools.combinations(rest, r):
            rem = [x for x in rest if x not in comp]
            for tail in partitions(rem, k - 1):
                yield [[first] + list(comp)] + tail


def block_classes(f, V, B):
    """f: dict assignment-tuple (over V, in order) -> bit. Returns the indicator on block B if the
    restrictions take exactly two values, else None."""
    idx = [V.index(v) for v in B]
    rest = [i for i in range(len(V)) if i not in idx]
    rows = {}
    for a, val in f.items():
        key = tuple(a[i] for i in idx)
        rows.setdefault(key, {})[tuple(a[i] for i in rest)] = val
    sig = {key: tuple(sorted(r.items())) for key, r in rows.items()}
    classes = sorted(set(sig.values()))
    if len(classes) != 2:
        return None
    return {key: classes.index(s) for key, s in sig.items()}


def tree(f, V, wide):
    """Is f (depending on all of V) computed by a tree of fan-in-2 gates plus at most one gate of fan-in `wide`?"""
    if len(V) == 1:
        return True
    arities = [2] + ([wide] if wide and len(V) >= wide else [])
    for a in arities:
        for blocks in partitions(V, a):
            hs = [block_classes(f, V, B) for B in blocks]
            if any(h is None for h in hs):
                continue
            rest_wide = None if a != 2 else wide
            if a != 2:
                if all(tree(h, B, None) for h, B in zip(hs, blocks)):
                    return True
            else:                                    # the wide gate may sit in either block
                for give in ([None] if rest_wide is None else [0, 1, None]):
                    ws = [rest_wide if give == i else None for i in range(2)]
                    if all(tree(h, B, w) for h, B, w in zip(hs, blocks, ws)):
                        return True
    return False


def as_dict(table, N):
    return {tuple(r >> i & 1 for i in range(N)): table >> r & 1 for r in range(1 << N)}


def main():
    N = 8
    par = sum(1 << r for r in range(256) if bin(r).count("1") & 1)
    # control with one ternary gate: maj(x0,x1,x2) xor x3 xor ... xor x7
    maj = sum(1 << r for r in range(256) if ((bin(r & 7).count("1") >= 2) + bin(r >> 3).count("1")) & 1)
    ok = tree(as_dict(par, N), list(range(N)), None) and not tree(as_dict(maj, N), list(range(N)), None) \
        and tree(as_dict(maj, N), list(range(N)), 3) and tree(as_dict(maj, N), list(range(N)), 4)
    print("controls (parity8 read-once; maj3-xor-chain only with a fan-in-3 gate):", "ok" if ok else "FAIL")
    seen = {}
    for l in open(sys.argv[1]):
        r = json.loads(l)
        seen.setdefault(r["function"], int(r["table"], 16))
    out = {}
    for name, t in seen.items():
        f = as_dict(t, N)
        res = {"B2": tree(f, list(range(N)), None), "one3": tree(f, list(range(N)), 3),
               "one4": tree(f, list(range(N)), 4)}
        out[name] = res
        print(name, res, flush=True)
    json.dump(out, open(sys.argv[1].replace(".jsonl", "_readonce.json"), "w"), indent=1)
    print("ALL OK" if ok else "FAILED")


if __name__ == "__main__":
    main()
