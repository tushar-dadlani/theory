import sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..'))
from cxgen import *
a,b,c,d,g1,g2,h = [V(i) for i in range(7)]
lhs = sub(sub(mul(a,b), mul(c,d)), mul(add(mul(g1,d), mul(c,g2)), h))
rhs = add(add(mul(a, sub(sub(b,d), mul(g2,h))), mul(d, sub(sub(a,c), mul(g1,h)))), mul(g2, mul(sub(a,c), h)))
prod = eqv_proof(["a","b","c","d","g1","g2","h"], lhs, rhs, "  ")
a2,c2,g,h2 = [V(i) for i in range(4)]
dif = eqv_proof(["a","c","g","h"], sub(a2,c2), add(sub(sub(a2,c2), mul(g,h2)), mul(g,h2)), "  ")
fe,fk,gy,kzh,kz,gkz,hh = [V(i) for i in range(7)]
eta = sub(kzh,kz)
lhsC = sub(sub(fe,fk), mul(mul(gy,gkz),hh))
rhsC = add(sub(sub(fe,fk), mul(gy,eta)), mul(gy, sub(eta, mul(gkz,hh))))
chain = eqv_proof(["fe","fk","gy","kzh","kz","gkz","h"], lhsC, rhsC, "  ")
k1,k0 = V(0),V(1)
eK = eqv_proof(["kzh","kz"], k1, add(k0, sub(k1,k0)), "  ")
x,y = V(0),V(1)
comm = eqv_proof(["x","y"], mul(x,y), mul(y,x), "  ")
src = open(sys.argv[1]).read()
for k,vv in dict(PROD=prod, DIF=dif, CHAIN=chain, EK=eK, COMM=comm).items():
    src = src.replace("@@"+k+"@@", vv)
open(sys.argv[2],'w').write(src)
