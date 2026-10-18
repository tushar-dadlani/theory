import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
A, B, G = VV(3)
RD = eqv_proof(["A", "B", "G"], mul(add(A, B), G), add(mul(A, G), mul(B, G)), "  ")
T, O = VV(2)
ADDSUB = eqv_proof(["T", "O"], add(add(T, O), neg(T)), O, "  ")
A, B, X, Y = VV(4)
PRODL = eqv_proof(["A", "B", "X", "Y"], add(mul(A, B), neg(mul(X, Y))),
                  add(mul(add(A, neg(X)), B), mul(X, add(B, neg(Y)))), "  ")
A, B, C, X, Y, CN = VV(6)
LIM3 = eqv_proof(["A", "B", "C", "X", "Y", "CN"], add(mul(A, B), neg(C)),
                 add(add(add(mul(add(A, neg(X)), B), mul(X, add(B, neg(Y)))), add(mul(X, Y), neg(CN))),
                     add(CN, neg(C))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(RD=RD, ADDSUB=ADDSUB, PRODL=PRODL, LIM3=LIM3).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
