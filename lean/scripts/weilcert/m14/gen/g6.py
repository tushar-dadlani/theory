import sys
sys.path.insert(0, '/shared/repos/theory/lean/scripts')
from cxre import E, Atoms, q, show, eqv_term
A = Atoms()
z, w = A.c('z'), A.c('w')
cab = E(('const','a'), ('const','b'))
lhs = z + -cab
rhs = (w + -cab) + (z + -w)
print(eqv_term(lhs, rhs, A, tac='qrc'))
