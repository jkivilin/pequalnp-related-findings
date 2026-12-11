from fam import *
jobs = [
 ('Tseitin mod 3, circulant C10(1,2), charge 1 at one vertex', lambda: tseitin_mod3(10, (1, 2), [1] + [0] * 9), 6),
 ('Tseitin mod 3, circulant C12(1,3), charge 1 at one vertex', lambda: tseitin_mod3(12, (1, 3), [1] + [0] * 11), 6),
 ('Tseitin mod 3, circulant C14(1,4), charge 1 at one vertex', lambda: tseitin_mod3(14, (1, 4), [1] + [0] * 13), 5),
 ('Tseitin mod 2 (control), circulant C14(1,4), CNF', lambda: tseitin([(u, (u + s) % 14) for s in (1, 4) for u in range(14)], 14, [1] + [0] * 13, False), 5),
 ('random 3-CNF, 24 variables, 110 clauses, seed 2', lambda: random_kcnf(24, 110, 3, 2), 5),
 ('random 3-CNF, 28 variables, 130 clauses, seed 3', lambda: random_kcnf(28, 130, 3, 3), 5),
 ('random 3-CNF, 30 variables, 135 clauses, seed 4', lambda: random_kcnf(30, 135, 3, 4), 5),
 ('random 4-CNF, 20 variables, 220 clauses, seed 5', lambda: random_kcnf(20, 220, 4, 5), 6),
 ('unary PHP 6 into 5', lambda: php(6, 5), 6),
]
for name, f, Bmax in jobs:
    v, F = f(); profile(name, v, F, Bmax, kmax=5)
