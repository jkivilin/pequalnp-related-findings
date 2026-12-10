# SPDX-License-Identifier: Apache-2.0
"""Both encoders must find circuits at the known minimum size and none below it."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graph as graphs, monosat, monosat3

# K(2,2): (a|b)&(c|d) needs 3 gates; triangle: majority of 3 needs 4
for name, spec, best in (("k22", "0-2,0-3,1-2,1-3", 3), ("triangle", "0-1,1-2,0-2", 4)):
    G = graphs.load(spec)
    for cost in (best - 1, best):
        sat, gates = monosat.solve(G, cost, 20, 4)
        assert sat == (cost == best), (name, "binary", cost)
        assert not sat or G.check(gates)
        for nodes in range((cost + 1) // 2, cost + 1):
            sat, found = monosat3.solve(G, cost, nodes, 20, 4)
            if sat:
                gates = monosat3.expand(G.n, found)
                assert cost == best and len(gates) <= cost and G.check(gates), (name, cost, nodes)
            assert sat or not (nodes == cost == best), (name, "binary-only mix")
    print(name, "ok", flush=True)

# one-hot pairs with all-false rows and columns: u in {0, 5} and v in {1, 4} takes 3 gates
G = graphs.load(f"rep:6:6:{sum(1 << (6 * u + v) for u in (0, 5) for v in (1, 4))}")
assert G.unused_inputs() == [1, 2, 3, 4, 6, 8, 9, 11]
for cost in (2, 3):
    sat, gates = monosat.solve(G, cost, 20, 4)
    assert sat == (cost == 3) and (not sat or G.check(gates)), ("one-hot", "binary", cost)
    sat, found = monosat3.solve(G, cost, cost, 20, 4)
    assert sat == (cost == 3), ("one-hot", "factored", cost)
    assert not sat or G.check(monosat3.expand(G.n, found))
print("one-hot ok", flush=True)
