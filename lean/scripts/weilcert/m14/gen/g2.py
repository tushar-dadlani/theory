import sys
sys.path.insert(0, '/shared/repos/theory/lean/scripts')
from cxre import E, Atoms, q, show, eqv_term
A = Atoms()
a, b, c, d = [A.idx(s) for s in 'abcd']
def R(t): return E(t, ('const', '0'))
lhs = R(('var',a)) + -R(('var',b)) + -(R(('var',c))*R(('var',d)))
rhs = R(('add', ('add', ('var',a), ('neg', ('var',b))), ('neg', ('mul', ('var',c), ('var',d)))))
print(eqv_term(lhs, rhs, A, tac='qrc'))
