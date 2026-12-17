"""Explicit finite decomposition |A(x)I^T - I(x)A^T|^p = sum_k |B_k(x)I^T - I(x)B_k^T|^p'
checked at the operator level (d^2 x d^2 matrices), A in a random basis."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
from scipy.stats import unitary_group

def absPow(M, q):
    w, V = np.linalg.eigh(M); return (V * np.abs(w)**q) @ V.conj().T

def D(A):
    d = A.shape[0]; I = np.eye(d); return np.kron(A, I) - np.kron(I, A.T)

def pairs(d): return list(itertools.combinations(range(d), 2))

def decompose(lam, p, pp, n=41):
    d = len(lam); P = pairs(d)
    t = np.array([abs(lam[i]-lam[j])**p for i, j in P])
    g = np.linspace(-1, 1, n); B = []; G = []
    for rest in itertools.product(g, repeat=d-1):
        b = np.array((0.0,)+rest); v = np.array([abs(b[i]-b[j])**pp for i, j in P])
        if v.sum() > 1e-12: B.append(b); G.append(v)
    G = np.array(G).T
    r = linprog(np.ones(G.shape[1]), A_eq=G, b_eq=t, bounds=(0, None), method='highs')
    assert r.status == 0, r.message
    idx = np.where(r.x > 1e-13)[0]
    return [(r.x[k]**(1/pp))*B[k] for k in idx]

rng = np.random.default_rng(1)
for d, p, pp in [(3, 2, 3), (3, 1.5, 7), (4, 2, 3), (4, 1.3, 4)]:
    lam = np.sort(rng.random(d)*3)
    U = unitary_group.rvs(d, random_state=rng)
    A = U @ np.diag(lam) @ U.conj().T
    bs = decompose(lam, p, pp)
    lhs = absPow(D(A), p)
    rhs = sum(absPow(D(U @ np.diag(b) @ U.conj().T), pp) for b in bs)
    print(f"d={d} p={p} p'={pp}: K={len(bs)} terms, ||LHS-RHS||_op = {np.linalg.norm(lhs-rhs, 2):.2e}, ||LHS|| = {np.linalg.norm(lhs,2):.2f}")
