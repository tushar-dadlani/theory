from ce import *
from fractions import Fraction as Fr
one, two, half, sixth = K('mq 1', 1), K('mq 2', 2), K('invSucc 1', Fr(1,2)), K('invSucc 5', Fr(1,6))
# cosh
a = Atoms(); w = a('w'); A = a('A'); B = a('B')
mw = -w
lhs = (one + w*(one + w*(half + w*(sixth + w*A)))) + (one + mw*(one + mw*(half + mw*(sixth + mw*B))))
rhs = two + w*w + w*w*w*w*(A + B)
print("COSH\n" + eqv(a, lhs, rhs))
# piece
a = Atoms(); z = a('z'); A = a('A'); B = a('B'); C = a('C'); L = a('L')
W = I*L*z
lhs = z*z*z*z*(C*(L*L*L*L)*(A + B))
rhs = C*(two + W*W + W*W*W*W*(A + B)) + -(C*two) + z*z*(C*L*L)
print("PIECE\n" + eqv(a, lhs, rhs))
# list cons
a = Atoms(); z = a('z'); P = a('P'); H = a('H'); Xp = a('Xp'); Xs = a('Xs'); C = a('C'); L = a('L'); M0 = a('M0'); M2 = a('M2')
lhs = z*z*z*z*(P + H)
rhs = (Xp + Xs) + -((C + M0)*two) + z*z*(C*L*L + M2)
hyp = (z*z*z*z*P, Xp + -(C*two) + z*z*(C*L*L))
print("CONS2\n" + eqv(a, (Xp + -(C*two) + z*z*(C*L*L)) + (Xs + -(M0*two) + z*z*M2), rhs))
a = Atoms(); z = a('z'); P = a('P'); H = a('H')
print("DIST\n" + eqv(a, z*z*z*z*(P + H), z*z*z*z*P + z*z*z*z*H))
a = Atoms(); z = a('z')
zero = K('0', 0)
print("NIL\n" + eqv(a, z*z*z*z*zero, zero + -(zero*two) + z*z*zero))
# even: args
a = Atoms(); z = a('z'); L = a('L')
print("ARG1\n" + eqv(a, (I*L)*(-z) + zero, (-(I*L))*z + zero))
print("ARG2\n" + eqv(a, (-(I*L))*(-z) + zero, (I*L)*z + zero))
print("ARGW\n" + eqv(a, (I*L)*z + zero, (I*L)*z))
print("ARGMW\n" + eqv(a, (-(I*L))*z + zero, -((I*L)*z)))
print("EXPMW\n" + eqv(a, (-(I*L))*z, -((I*L)*z)))
a = Atoms(); z = a('z'); L = a('L')
print("SQ\n" + eqv(a, I*L*z*(I*L*z), -(L*L*(z*z))))
a = Atoms(); X_ = a('X')
print("Q4\n" + eqv(a, X_*X_*X_*X_, X_*X_*(X_*X_)))
a = Atoms(); Zz = a('Zz'); Ll = a('Ll'); C = a('C'); S = a('S')
Y = Ll*Zz
print("MAIN\n" + eqv(a, Zz*Zz*(C*(Ll*Ll)*S), C*(two + -Y + (-Y)*(-Y)*S) + -(C*two) + Zz*(C*Ll)))
a = Atoms(); C = a('C'); L = a('L')
print("CLL\n" + eqv(a, C*L*L, C*(L*L)))
