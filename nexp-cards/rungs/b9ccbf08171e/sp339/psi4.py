#!/usr/bin/env python3
# General prime sets (estimate).  For the numerically largest label X, survival needs
#   2 <= Psi = sum over pairwise coprime P, Q, R > 1 supported on the prime set, Q > P, R > P, of P/(QR)
# (P: primes where X is strictly lowest; Q, R: primes where E, E' are strictly lowest).
# The sum is truncated at P, Q, R <= B, so the printed value is a LOWER estimate of the supremum:
# "Psi >= 2" is rigorous (the set is NOT excluded by this count); "Psi < 2" is only an estimate.
# For three primes Psi = 2 * Phi and phi3.py gives rigorous upper bounds.   python3 -I psi4.py
import itertools
from math import gcd
def smooth(ps,B):
    out=[1]
    for p in ps:
        new=[]
        for x in out:
            y=x
            while y<=B: new.append(y); y*=p
        out=new
    return sorted(x for x in out if x>1)
def psi(ps,B=3000):
    S=smooth(ps,B); tot=0.0
    for P in S:
        big=[Q for Q in S if Q>P and gcd(Q,P)==1]
        for Q in big:
            for R in big:
                if gcd(Q,R)==1: tot+=P/(Q*R)
    return tot
for ps in [(2,3,5),(2,3,7),(3,5,7)]:
    print(ps,"Psi (truncated) = %.3f, 2*Phi from phi3.py for comparison"%psi(ps))
PR=[2,3,5,7,11,13,17,19,23]
res=[(psi(ps),ps) for ps in itertools.combinations(PR,4)]
res.sort(reverse=True)
print("four primes among",PR,": %d sets; with truncated Psi >= 2 (not excluded, rigorous): %d"%(len(res),sum(1 for v,_ in res if v>=2)))
for v,ps in res[:14]: print("  ",ps,"%.3f"%v)
print("  ... smallest:",res[-1])
for ps in [(2,3,5,7,11),(3,5,7,11,13),(5,7,11,13,17)]:
    print(ps,"Psi (truncated at 3000) = %.3f"%psi(ps))
