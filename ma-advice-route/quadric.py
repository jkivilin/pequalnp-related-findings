# count {(x0,x1,x2): x0*x2 = x1^2} and the curve set {(z, a z, a^2 z)} in GF(2^k)
def mul(a,b,k,poly):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>k: a^=poly
    return r
for k,poly in [(2,0b111),(3,0b1011),(4,0b10011),(5,0b100101),(6,0b1000011)]:
    K=1<<k
    Q=sum(1 for x0 in range(K) for x1 in range(K) for x2 in range(K) if mul(x0,x2,k,poly)==mul(x1,x1,k,poly))
    C={(z,mul(a,z,k,poly),mul(mul(a,a,k,poly),z,k,poly)) for a in range(K) for z in range(K)}
    inQ=all(mul(c[0],c[2],k,poly)==mul(c[1],c[1],k,poly) for c in C)
    print(k, 'quadric',Q,'=K^2',Q==K*K,' curve set',len(C),'=K^2-K+1',len(C)==K*K-K+1,' curve in quadric',inQ)
