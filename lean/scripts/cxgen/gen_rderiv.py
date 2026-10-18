import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
c, c1, u, u1 = VV(4)
X = add(mul(add(one, neg(c)), u), neg(one))
Y = add(mul(add(one, neg(c1)), u1), neg(one))
M = add(c, mul(c1, add(one, neg(c))))
N = add(c, mul(c, add(one, neg(c))))
d = add(c1, neg(c))
ALPHA = eqv_proof(["c", "c1", "u", "u1"],
                  add(mul(mul(c1, c1), u1), neg(mul(mul(c, c), u))),
                  add(mul(mul(d, M), mul(u, u1)),
                      add(mul(neg(mul(mul(c1, c1), u1)), X), mul(mul(mul(c, c), u), Y))), "  ", TAC)
BETA = eqv_proof(["c", "c1", "u", "u1"], mul(N, u),
                 add(add(mul(M, u1), neg(mul(d, mul(u, u1)))),
                     add(mul(mul(M, u1), X), mul(neg(mul(N, u)), Y))), "  ", TAC)
a, c, c1, u, u1, g, h, Nn = VV(8)
COMB1 = eqv_proof(["a", "c", "c1", "u", "u1", "g", "h", "N"],
                  add(add(mul(mul(mul(a, c1), c1), u1), neg(mul(mul(mul(a, c), c), u))),
                      neg(mul(mul(mul(mul(a, g), Nn), mul(u, u)), h))),
                  add(mul(a, add(mul(mul(c1, c1), u1), neg(mul(mul(c, c), u)))),
                      neg(mul(a, mul(mul(g, h), mul(mul(Nn, u), u))))), "  ")
a, d, M, u, u1, G = VV(6)
COMB2 = eqv_proof(["a", "d", "M", "u", "u1", "G"],
                  add(mul(a, mul(mul(d, M), mul(u, u1))),
                      neg(mul(a, mul(G, mul(add(mul(M, u1), neg(mul(d, mul(u, u1)))), u))))),
                  add(mul(a, mul(mul(add(d, neg(G)), M), mul(u, u1))),
                      mul(a, mul(mul(G, d), mul(mul(u, u), u1)))), "  ")
r, G = VV(2)
DSPLIT = eqv_proof(["d", "G"], V(0), add(add(V(0), neg(V(1))), V(1)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(ALPHA=ALPHA, BETA=BETA, COMB1=COMB1, COMB2=COMB2, DSPLIT=DSPLIT).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
