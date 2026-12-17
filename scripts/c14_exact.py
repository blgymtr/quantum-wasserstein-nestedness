import sympy as sp, numpy as np
x,y=sp.symbols('x y',positive=True)
g=sp.Rational(2,3)/(x+y); al=x**2*(x+3*y)/(3*(x+y)); be=y**2*(3*x+y)/(3*(x+y))
# generators: B1=diag(0,1,1) -> gaps (1,0,1); B2=diag(0,0,1)->(0,1,1); B3=A=diag(0,x,x+y)->(x^3,y^3,(x+y)^3)
v=[al*1+be*0+g*x**3 - x**2, al*0+be*1+g*y**3 - y**2, al+be+g*(x+y)**3-(x+y)**2]
print([sp.simplify(e) for e in v])
# general p<p' three-term formula: check where alpha,beta>=0
bad=0
for p in np.linspace(1,6,26):
  for q in np.linspace(p,12,25):
    if q<=p: continue
    for s in np.linspace(0.01,0.99,99):
      G=(1-s**p-(1-s)**p)/(1-s**q-(1-s)**q)
      if s**p-G*s**q< -1e-12 or (1-s)**p-G*(1-s)**q< -1e-12: bad+=1
print("3-term formula failures:",bad)
