import sys
sys.path.insert(0, '/shared/repos/theory/lean/scripts')
from cxre import E, Atoms, q, show, eqv_term
def R(t): return E(t, ('const', '0'))
# quart conversion
A = Atoms()
X, B, A1, A2, A3 = [A.c(s) for s in ['X','B','A1','A2','A3']]
y = ('var', A.idx('y'))
yy = ('mul', y, y); yyy = ('mul', yy, y)
lhs = X + -(B + A1*R(y) + (A2*q('(invSucc 1)'))*R(yy) + (A3*q('(invSucc 5)'))*R(yyy))
rhs = X + -B + -(A1*R(y)) + -(A2*R(('mul', yy, ('const','(invSucc 1)')))) + -(A3*R(('mul', yyy, ('const','(invSucc 5)'))))
open('id3.txt','w').write(eqv_term(lhs, rhs, A, tac='qrc'))
# T3 additivity: (g0 + g1) + -T3(e+f) = (g0 + -T3 e) + (g1 + -T3 f)
A = Atoms()
g0, g1 = A.c('g0'), A.c('g1')
e = [A.c(f'a{i}') for i in range(4)]; f = [A.c(f'b{i}') for i in range(4)]
y = ('var', A.idx('y'))
yy = ('mul', y, y); yyy = ('mul', yy, y)
def T3(e): return e[0] + e[1]*R(y) + e[2]*R(yy) + e[3]*R(yyy)
lhs = (g0 + g1) + -T3([e[i]+f[i] for i in range(4)])
rhs = (g0 + -T3(e)) + (g1 + -T3(f))
open('id4.txt','w').write(eqv_term(lhs, rhs, A, tac='qrc'))
