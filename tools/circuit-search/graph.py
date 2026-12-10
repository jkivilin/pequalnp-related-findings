# SPDX-License-Identifier: Apache-2.0
"""Monotone targets: graph edge functions (f(x) = OR over edges {a,b} of x_a AND x_b), thresholds,
and bipartite graphs on one-hot input pairs."""
import re, itertools


class Target:
    """A monotone function f of n inputs; subclasses set n and define f(x) on the bit mask x."""

    def critical_rows(self):
        """Minimal true and maximal false rows: enough to pin down a monotone circuit."""
        ones = [x for x in range(1 << self.n) if self.f(x)
                and not any(self.f(x & ~(1 << i)) for i in range(self.n) if x >> i & 1)]
        zeros = [x for x in range(1 << self.n) if not self.f(x)
                 and all(self.f(x | (1 << i)) for i in range(self.n) if not x >> i & 1)]
        return ones + zeros

    def domain(self):
        """The inputs a circuit must get right."""
        return range(1 << self.n)

    def unused_inputs(self):
        """Inputs that some smallest monotone circuit leaves unread."""
        return []

    def check(self, gates):
        """True if [(op, (a, b)), ...], output last, computes f on every input of the domain."""
        for x in self.domain():
            w = [(x >> i) & 1 for i in range(self.n)]
            for op, (a, b) in gates:
                w.append(w[a] & w[b] if op == "and" else w[a] | w[b] if op == "or" else 1 - w[a])
            if w[-1] != int(self.f(x)):
                return False
        return True


class Graph(Target):
    def __init__(self, edges, n=None):
        self.edges = [tuple(e) for e in edges]
        self.n = n or 1 + max(v for e in self.edges for v in e)

    def f(self, x):
        return any((x >> a) & (x >> b) & 1 for a, b in self.edges)

    def canonical_key(self):
        """Smallest relabelling as 'a-b_c-d_...'."""
        k = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in self.edges))
                for p in itertools.permutations(range(self.n)))
        return "_".join(f"{a}-{b}" for a, b in k)


class Table(Target):
    """Row x is bit x of the table (input i is bit i of x), as tableIndex in the Lean definitions."""

    def __init__(self, n, table):
        self.n, self.table = n, table

    def f(self, x):
        return bool(self.table >> x & 1)


class Threshold(Target):
    def __init__(self, n, t):
        self.n, self.t = n, t

    def f(self, x):
        return bin(x).count("1") >= self.t


class OneEach(Target):
    """Only the inputs with exactly input u < N and input N + v on; true when bit M*u+v of mask is set."""

    def __init__(self, left, right, mask):
        self.left, self.right, self.mask, self.n = left, right, mask, left + right

    def domain(self):
        return [1 << u | 1 << (self.left + v) for u in range(self.left) for v in range(self.right)]

    def critical_rows(self):
        return self.domain()

    def unused_inputs(self):
        # An input whose rows are all false can be held at false: by monotonicity no wanted-true
        # row changes and no row rises, and the gates reading it fold away.
        ones = [x for x in self.domain() if self.f(x)]
        return [i for i in range(self.n) if not any(x >> i & 1 for x in ones)]

    def f(self, x):
        u = (x & ((1 << self.left) - 1)).bit_length() - 1
        v = (x >> self.left).bit_length() - 1
        return bool(self.mask >> (self.right * u + v) & 1)


def load(spec):
    """Target from 'rep:N:M:MASK', 'tt:N:TABLE', 'thr:N:T', or a graph '0-3,0-4,...'."""
    m = re.fullmatch(r"rep:(\d+):(\d+):(\d+)", spec)
    if m:
        return OneEach(*map(int, m.groups()))
    m = re.fullmatch(r"tt:(\d+):(0x[0-9a-fA-F]+|\d+)", spec)
    if m:
        return Table(int(m.group(1)), int(m.group(2), 0))
    m = re.fullmatch(r"thr:(\d+):(\d+)", spec)
    if m:
        return Threshold(int(m.group(1)), int(m.group(2)))
    if re.fullmatch(r"\d+-\d+([,_]\d+-\d+)*", spec):
        return Graph([tuple(map(int, e.split("-"))) for e in re.split("[,_]", spec)])
    raise ValueError(f"unknown target: {spec}")
