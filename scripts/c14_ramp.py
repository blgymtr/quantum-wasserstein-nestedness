import numpy as np
from scipy.integrate import quad

def ramp(x): return np.clip(x,0,1)

def F1_closed(t,q):
    return t**q - t**(q+1)*(q-1)/(q+1) if t<=1 else t-(q-1)/(q+1)

def F1_num(t,q):
    f=lambda u:(ramp(u+t)-ramp(u))**q
    return quad(f,-t-1,2,points=[-t,-t+1,0,1],limit=200)[0]

for q in [1.5,3,7.2]:
    for t in [0.1,0.5,1,2.5,7]:
        assert abs(F1_closed(t,q)-F1_num(t,q))<1e-8,(q,t)
print("F1 closed form OK")

def I(p,q):
    return quad(lambda t:t**(-p-1)*F1_closed(t,q),0,1)[0]+quad(lambda t:t**(-p-1)*F1_closed(t,q),1,np.inf)[0]

# check Phi(delta) = int_0^inf w^{p-1} F1(delta/w) dw = I * delta^p
for p,q in [(1.3,2),(2,3),(2.5,10),(1.05,1.1)]:
    Ipq=I(p,q)
    for dl in [0.3,1,4]:
        g=lambda w:w**(p-1)*F1_closed(dl/w,q)
        Phi=quad(g,0,dl,limit=400)[0]+quad(g,dl,np.inf,limit=400)[0]
        print(p,q,dl, Phi/(Ipq*dl**p))
# closed form of I: substitute
import sympy as sp
t,p,q=sp.symbols('t p q',positive=True)
Iexpr=sp.integrate(t**(-p-1)*(t**q-t**(q+1)*(q-1)/(q+1)),(t,0,1),conds='none')+sp.integrate(t**(-p-1)*(t-(q-1)/(q+1)),(t,1,sp.oo),conds='none')
print(sp.simplify(Iexpr))
