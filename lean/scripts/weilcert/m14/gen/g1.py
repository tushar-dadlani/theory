import sys
sys.path.insert(0, '/shared/repos/theory/lean/scripts')
from cxre import E, Atoms, q, show, eqv_term
A = Atoms()
e = [A.c(f'e{i}') for i in range(4)]
P = A.idx('R.pw x k'); X = A.idx('x')
Pv, Xv = ('var', P), ('var', X)
def R(t): return E(t, ('const', '0'))
y = ('add', Xv, ('neg', ('const', 'm')))
y2 = ('mul', y, y); y3 = ('mul', y2, y)
T3 = e[0] + e[1]*R(y) + e[2]*R(y2) + e[3]*R(y3)
lhs = R(Pv) * T3
E0 = e[0] + -(q('m')*e[1]) + q('(m * m)')*e[2] + -(q('(m * m * m)')*e[3])
E1 = e[1] + -(q('(mq 2 * m)')*e[2]) + q('(mq 3 * m * m)')*e[3]
E2 = e[2] + -(q('(mq 3 * m)')*e[3])
E3 = e[3]
Px = ('mul', Pv, Xv); Pxx = ('mul', Px, Xv); Pxxx = ('mul', Pxx, Xv)
rhs = E0*R(Pv) + (E1*R(Px) + (E2*R(Pxx) + (E3*R(Pxxx) + q('0'))))
print(eqv_term(lhs, rhs, A, tac='qrc'))
