"""(i) Interval-cut identity for 0<p<1:
   int_0^inf int_R delta_[c,c+w)(x,y) w^(p-2) dc dw = 2/(p(1-p)) |x-y|^p
   (ii) exact rational decomposition for spec(A)={0,1,2,3}, p=2, q=3 (first case beyond the paper)."""
import itertools, numpy as np, sympy as sp
from scipy.integrate import quad
from scipy.optimize import linprog

# (i) inner integral over c of 1[exactly one of x,y in [c,c+w)] = 2*min(delta,w)
for p in [0.2,0.5,0.9]:
    for dl in [0.3,1.0,5.0]:
        f=lambda w:2*min(dl,w)*w**(p-2)
        val=quad(f,0,dl)[0]+quad(f,dl,np.inf)[0]
        print(f"cut identity p={p} delta={dl}: ratio {val/(2/(p*(1-p))*dl**p):.12f}")
# brute check of the inner c-integral
x,y,w=0.3,1.1,0.5
cs=np.linspace(-3,3,600001); ind=lambda z:((z>=cs)&(z<cs+w))
print("inner c-integral", np.trapezoid((ind(x)^ind(y)).astype(float),cs), "expected", 2*min(y-x,w))

# (ii)
lam=[0,1,2,3]; P=list(itertools.combinations(range(4),2)); p,q=2,3
t=[sp.Integer(abs(lam[i]-lam[j])**p) for i,j in P]
B=[b for b in itertools.product(range(0,4),repeat=3)]
B=[(0,)+b for b in B]
G=[[abs(b[i]-b[j])**q for i,j in P] for b in B]
keep=[k for k,g in enumerate(G) if sum(g)>0]
Gm=np.array([G[k] for k in keep],float).T
r=linprog(np.ones(Gm.shape[1]),A_eq=Gm,b_eq=np.array(t,float),bounds=(0,None),method='highs-ds')
sup=[keep[k] for k in np.where(r.x>1e-9)[0]]
M=sp.Matrix([[G[k][e] for k in sup] for e in range(len(P))])
sol=M.solve_least_squares(sp.Matrix(t)) if M.shape[0]!=M.shape[1] else M.LUsolve(sp.Matrix(t))
assert all(s>=0 for s in sol) and M*sol==sp.Matrix(t)
print("exact decomposition |ad_A|^2 = sum c_k |ad_{mu_k}|^3, A=diag(0,1,2,3):")
for k,c in zip(sup,sol): print("  c =",c," mu =",B[k])
