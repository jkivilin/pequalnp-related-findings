from fam import *
import sys
jobs = [
 ('bit-PHP 9 into 8, compact base Q', lambda: bitphp(9, 3, True), 5),
 ('bit-PHP 9 into 8, CNF clause polynomials', lambda: bitphp(9, 3, False), 5),
 ('bit-PHP 6 into 4 (more pigeons), compact', lambda: bitphp(6, 2, True), 5),
 ('unary PHP 5 into 4', lambda: php(5, 4), 6),
 ('unary PHP 6 into 5', lambda: php(6, 5), 5),
 ('unary PHP 7 into 6', lambda: php(7, 6), 4),
 ('functional PHP 5 into 4', lambda: php(5, 4, functional=True), 6),
 ('functional PHP 6 into 5', lambda: php(6, 5, functional=True), 5),
 ('onto functional PHP 6 into 5', lambda: php(6, 5, functional=True, onto=True), 5),
 ('ordering principle, 5 elements', lambda: ordering(5), 6),
 ('ordering principle, 6 elements', lambda: ordering(6), 6),
 ('ordering principle, 7 elements', lambda: ordering(7), 5),
 ('ordering principle, 8 elements', lambda: ordering(8), 4),
 ('Tseitin 4x4 torus, odd charge, CNF', lambda: tseitin(grid(4, 4)[0], 16, [1] + [0] * 15, False), 5),
 ('Tseitin K6, odd charge, CNF', lambda: tseitin(list(itertools.combinations(range(6), 2)), 6, [1] + [0] * 5, False), 6),
 ('random 3-CNF, 16 variables, 100 clauses, seed 1', lambda: random_kcnf(16, 100, 3, 1), 7),
 ('random 3-CNF, 20 variables, 120 clauses, seed 1', lambda: random_kcnf(20, 120, 3, 1), 6),
 ('random 3-CNF, 24 variables, 130 clauses, seed 1', lambda: random_kcnf(24, 130, 3, 1), 5),
 ('random 3-XOR as CNF, 20 variables, 30 equations, seed 1', lambda: random_kxor(20, 30, 3, 1, False), 6),
 ('random 3-XOR as parity equations, 20 variables, 30 equations, seed 1', lambda: random_kxor(20, 30, 3, 1, True), 3),
]
for name, f, Bmax in jobs:
    v, F = f(); profile(name, v, F, Bmax, kmax=4)
