from fractions import Fraction as F
import random
class E:
    def __init__(s,t,f): s.t,s.f=t,f
    def __add__(s,o): o=lift(o); return E(f"(.add {s.t} {o.t})", lambda k,v: s.f(k,v)+o.f(k,v))
    def __radd__(s,o): return lift(o)+s
    def __mul__(s,o): o=lift(o); return E(f"(.mul {s.t} {o.t})", lambda k,v: s.f(k,v)*o.f(k,v))
    def __rmul__(s,o): return lift(o)*s
    def __neg__(s): return E(f"(.neg {s.t})", lambda k,v: -s.f(k,v))
def K(q,fn): return E(f"(.const ({q}))", (lambda k,v: F(fn(k))) if callable(fn) else (lambda k,v,c=F(fn): c))
def V(i): return E(f"(.var {i})", lambda k,v: v[i])
def lift(o): return o if isinstance(o,E) else K(str(o),o)
def strip(x): return x[1:-1] if x.startswith('(') and x.endswith(')') else x
def check(l,r,n,ks=range(0,9)):
    for k in ks:
        for _ in range(4):
            v=[F(random.randint(-40,40),random.randint(1,9)) for _ in range(n)]
            assert l.f(k,v)==r.f(k,v),(k,l.f(k,v),r.f(k,v))
    return True
