import sys
sys.path.insert(0, '/shared/repos/theory/lean/scripts')
from cxre import E, Atoms, q, show, eqv_term
A = Atoms()
e = [A.c(f'e{i}') for i in range(4)]
E0 = e[0] + -(q('m')*e[1]) + q('(m * m)')*e[2] + -(q('(m * m * m)')*e[3])
E1 = e[1] + -(q('(mq 2 * m)')*e[2]) + q('(mq 3 * m * m)')*e[3]
E2 = e[2] + -(q('(mq 3 * m)')*e[3])
E3 = e[3]
Es = [E0,E1,E2,E3]
def L(X): return Es[0]*q(X+'0') + (Es[1]*q(X+'1') + (Es[2]*q(X+'2') + (Es[3]*q(X+'3') + q('0'))))
lhs = L('A') + -L('B')
D = [f'(A{t} + -B{t})' for t in range(4)]
J0 = D[0]
J1 = f'(-(m * {D[0]}) + {D[1]})'
J2 = f'(m * m * {D[0]} + -(mq 2 * m * {D[1]}) + {D[2]})'
J3 = f'(-(m * m * m * {D[0]}) + mq 3 * m * m * {D[1]} + -(mq 3 * m * {D[2]}) + {D[3]})'
rhs = e[0]*q(J0) + e[1]*q(J1) + e[2]*q(J2) + e[3]*q(J3)
open('id5.txt','w').write(eqv_term(lhs, rhs, A, tac='qrc'))
print(J1, J2, J3)
