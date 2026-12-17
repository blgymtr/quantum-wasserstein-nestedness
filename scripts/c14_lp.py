import numpy as np, itertools, sys
from scipy.optimize import linprog

def pairs(d): return list(itertools.combinations(range(d),2))

def gens(d, pp, n=41):
    g = np.linspace(-1,1,n)
    out=[]
    for rest in itertools.product(g, repeat=d-1):
        b = np.array((0.0,)+rest)
        v = np.array([abs(b[i]-b[j])**pp for i,j in pairs(d)])
        s=v.sum()
        if s>1e-12: out.append(v/s)
    # cut metrics explicitly
    for r in range(1,d):
        for S in itertools.combinations(range(d),r):
            b=np.array([1.0 if i in S else 0.0 for i in range(d)])
            v=np.array([abs(b[i]-b[j]) for i,j in pairs(d)]); out.append(v/v.sum())
    return np.unique(np.round(np.array(out),12),axis=0)

def resid(t, G):
    # min ||G lam - t||_1, lam>=0 ; variables lam (m), e+ (k), e- (k)
    k,m = G.shape[1], G.shape[0]
    c = np.r_[np.zeros(m), np.ones(2*k)]
    A = np.c_[G.T, np.eye(k), -np.eye(k)]
    r = linprog(c, A_eq=A, b_eq=t, bounds=(0,None), method='highs')
    return r.fun, r

if __name__=="__main__":
    d=int(sys.argv[1]); p=float(sys.argv[2]); pp=float(sys.argv[3]); n=int(sys.argv[4]) if len(sys.argv)>4 else 41
    G=gens(d,pp,n); print("generators",len(G))
    rng=np.random.default_rng(0)
    tests=[np.arange(d,dtype=float)]+[np.sort(rng.random(d)) for _ in range(5)]
    for a in tests:
        t=np.array([abs(a[i]-a[j])**p for i,j in pairs(d)]); t=t/t.sum()
        f,_=resid(t,G); print(np.round(a,3), "L1 residual %.3e"%f)
