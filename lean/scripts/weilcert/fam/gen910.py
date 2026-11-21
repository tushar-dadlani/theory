from ce import *
def show(name, a, l, r): print(name); print(eqv(a, l, r))
a = Atoms(); z=a('z'); K=a('K'); H=a('H'); E=a('E')
show("ZK", a, (z*z*z*z*H)*(K*K*K*K)*E, (z*K)*(z*K)*(z*K)*(z*K)*(H*E))
a = Atoms(); X=a('X'); one = K_ = None
from ce import K as Kc
one = Kc('1', 1)
show("ONE", a, one*one*one*one*X, X)
a = Atoms(); c0=a('c0'); K4=a('K4'); E=a('E')
show("NIL", a, (Kc('0',0) + c0)*K4*E, c0*(E*K4))
a = Atoms(); X=a('X'); Xs=a('Xs'); c0=a('c0'); K4=a('K4'); E=a('E')
show("CONS", a, ((X + Xs) + c0)*K4*E, X*K4*E + (Xs + c0)*K4*E)
a = Atoms(); C=a('C'); A=a('A'); B=a('B'); K4=a('K4'); E=a('E')
show("PIECE", a, C*(A + B)*K4*E, C*(A*E*K4 + B*E*K4))
