import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/fam/w917')
from rgen import *
from fractions import Fraction as F
pi=V(0); E1=V(1); E2=V(2); E3=V(3)
two=K('2',2); one=K('1',1)
p=K('pyk k',lambda k: -(2*k+F(1,2)))
q=K('mq 2 * invSucc (4 * k)',lambda k: F(2,4*k+1))
def VAr(m,E):
    return -((-(q*q)*q)*q) * ((((two*pi*E + K('-mq 1',-1)*(two*pi)) + (-p)*(-(two*pi*(m*one)))) + (-(-(p*p)))*(two*pi*((-(m*m))*K('invSucc 1',F(1,2))))) + (-((-(p*p))*p))*(-(two*pi*((-(m*m))*m*K('invSucc 5',F(1,6))))))
def m(l,ls): return K('0',0)+K(ls,-l)
J1=VAr(m(1,'-mq 1'),E1); J2=VAr(m(2,'-mq 2'),E2); J3=VAr(m(3,'-mq 3'),E3)
JrS = K('qr 7 1',F(7,2))*J1 + (K('-mq 2',-2)*J2 + (K('invSucc 1',F(1,2))*J3 + K('0',0)))
lhs = K('invSucc k',lambda k:F(1,k+1))*(pi*K('invSucc 5',F(1,6))) + (-JrS)
sqT=K('sqT k',lambda k:F(3,(k+1)*(4*k+1))); h2=K('hqT 2 k',lambda k:F(4**4,(4*k+1)**4)); h1=K('hqT 1 k',lambda k:F(4**3,(4*k+1)**3))
rhs = (K('-invSucc 5',F(-1,6))*pi)*sqT + ((K('invSucc 3',F(1,4))*pi)*h2 + ((K('-invSucc 3',F(-1,4))*pi)*h1 + (K('invSucc 7',F(1,8))*pi)*(h2*(K('-(qr 7 1)',F(-7,2))*E1 + K('mq 2',2)*E2 + K('-invSucc 1',F(-1,2))*E3))))
check(lhs,rhs,4)
print("e1 := "+strip(lhs.t)); print("e2 := "+strip(rhs.t))
