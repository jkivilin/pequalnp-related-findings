"""Chain circuits with fan-in-l gates (arbitrary functions, one gate = one unit) for
[count of ones = r mod m], m = 2 (parity), 3 and 4, checked on all inputs for n <= 12.

The state (count mod m) is carried in ceil(log2 m) wires; each block reads the state and fresh
inputs. Gate count: parity  ceil((n-1)/(l-1));  MOD3, MOD4  2*ceil((n-l)/(l-2)) + 1 for n > l."""
import itertools
import math


def build(n, l, m, r):
    """Return a gate list [(inputs, fn)] over wires 0..n-1 (inputs) and n.. (gates)."""
    sb = max(1, math.ceil(math.log2(m)))
    gates = []
    nxt = n

    def add(ins, fn):
        nonlocal nxt
        assert len(ins) <= l
        gates.append((tuple(ins), fn))
        nxt += 1
        return nxt - 1

    if n <= l:
        add(range(n), lambda v: int(sum(v) % m == r))
        return gates
    pos = 0
    state = None
    while True:
        k_state = 0 if state is None else sb
        room = l - k_state
        left = n - pos
        fresh = list(range(pos, pos + min(room, left)))
        pos += len(fresh)

        def val(v, ks=k_state):
            c = sum(v[ks:])
            if ks:
                c += sum(v[i] << i for i in range(ks))
            return c % m

        if pos == n:
            add((state or []) + fresh, lambda v, f=val: int(f(v) == r))
            return gates
        state = [add((state or []) + fresh, lambda v, f=val, i=i: (f(v) >> i) & 1) for i in range(sb)]


def run(gates, n, x):
    w = list(x)
    for ins, fn in gates:
        w.append(fn([w[i] for i in ins]))
    return w[-1]


def formula(n, l, m):
    if n <= l:
        return 1
    if m == 2:
        return math.ceil((n - 1) / (l - 1))
    return 2 * math.ceil((n - l) / (l - 2)) + 1


bad = 0
for m in (2, 3, 4):
    for l in (3, 4, 5, 6):
        for n in range(2, 13):
            for r in range(m):
                g = build(n, l, m, r)
                ok = all(run(g, n, x) == int(sum(x) % m == r)
                         for x in itertools.product((0, 1), repeat=n))
                if not ok or len(g) != formula(n, l, m):
                    bad += 1
                    print("FAIL", m, l, n, r, len(g), formula(n, l, m), ok)
    for l in (3, 4, 5, 6):
        print("m=%d l=%d sizes n=2..12:" % (m, l), [len(build(n, l, m, 0)) for n in range(2, 13)])
print("failures:", bad)
