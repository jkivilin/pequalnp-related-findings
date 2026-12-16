#!/usr/bin/env python3
# Three distinct primes {p,q,r}.  For the numerically largest label X occurring in a nonzero quadruple, the
# row count gives   2X <= sum over types (E,E') of gcd(E,E')   and, for three primes,
#   sum of gcd(E,E') / X  <=  2 * Phi(p,q,r),
#   Phi = sum over the selecting prime s (others t,u) of  sum_{P = s^j, j>=1}  P * A_t(P) * A_u(P),
#   A_t(P) = sum over powers t^k > P of t^-k = t^-k0 * t/(t-1),  t^k0 the least power of t above P.
# So Phi < 1 excludes every n with prime set {p,q,r}, whatever the exponents.
# Exact rational arithmetic; the tail j > J is bounded by  sum_{P = s^j, j > J} tu/((t-1)(u-1)P).
# Usage: python3 -I phi3.py
from fractions import Fraction as F
def A(t,P):
    k=1
    while t**k<=P: k+=1
    return F(1,t**k)*F(t,t-1)
def phi_upper(p,q,r,J=40):
    tot=F(0)
    for s,t,u in ((p,q,r),(q,p,r),(r,p,q)):
        for j in range(1,J+1):
            P=s**j; tot+=P*A(t,P)*A(u,P)
        tot+=F(t*u,(t-1)*(u-1))*F(1,s**J*(s-1))      # tail: A_t(P) < t/((t-1)P), same for u
    return tot
def primes(n):
    return [x for x in range(2,n+1) if all(x%y for y in range(2,int(x**0.5)+1))]
PR=primes(200); surv=[]
for i,p in enumerate(PR):
    for j in range(i+1,len(PR)):
        for k in range(j+1,len(PR)):
            q,r=PR[j],PR[k]
            if phi_upper(p,q,r)>=1: surv.append((p,q,r,float(phi_upper(p,q,r))))
print("prime triples below 200 with Phi >= 1 (NOT excluded):",len(surv))
for s in surv: print("  ",s[:3],"Phi <= %.4f"%s[3])
for t in ((2,3,5),(2,3,7),(3,5,7),(5,7,11),(2,197,199)):
    print(t,"Phi <= %.4f"%float(phi_upper(*t)))
# closed-form bound for all triples with p >= 5:  Phi < (pq+pr+qr)/((p-1)(q-1)(r-1)), decreasing in each prime
print("closed form at (5,7,11): %.4f"%((5*7+5*11+7*11)/(4*6*10)))
