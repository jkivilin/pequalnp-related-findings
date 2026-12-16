import itertools
exec(open("patterns.py").read().split("for P in (1,2,3):")[0])
sols=[fs for fs in itertools.product(U,repeat=3) if antichain(fs)]
# classify up to vertex permutations and prime permutations
def canon(fs):
    best=None
    for perm in itertools.permutations(range(4)):
        g=[]
        for f in fs:
            h=[0]*6
            for (a,b),i in idx.items():
                x,y=sorted((perm[a],perm[b])); h[idx[(x,y)]]=f[i]
            g.append(tuple(h))
        for pp in itertools.permutations(g):
            if best is None or pp<best: best=pp
    return best
classes={}
for fs in sols: classes.setdefault(canon(fs),[]).append(fs)
print(len(sols),"patterns,",len(classes),"classes")
for c in classes:
    print("edges",E)
    for p,f in enumerate(c): print(" prime %d exponents:"%p,f)
    print(" labels:",[tuple(f[i] for f in c) for i in range(6)])
