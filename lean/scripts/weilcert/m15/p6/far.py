from fractions import Fraction as Fr
def add(a,b):
    n=max(len(a),len(b)); return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def sc(c,a): return [c*x for x in a]
def D(p):
    r=[Fr(0)]*(len(p)+1)
    for d,c in enumerate(p):
        r[d]+=(Fr(1,4)+d)*c; r[d+1]-=c
    return r
def ev(p,x): return sum(float(c)*x**i for i,c in enumerate(p))
def shift(p,s):  # p(s+y) coefficients in y
    r=[Fr(0)]
    for c in reversed(p): r=add(mul(r,[Fr(s),Fr(1)]),[c])
    return r
p0=[Fr(0),Fr(-3,2),Fr(1)]; p1=D(p0); p2=D(p1)
A=add(mul(p1,p1),sc(-1,mul(p0,p2))); B=add(mul(p0,p1),A)
print("p1",p1); print("p2",p2); print("A",A); print("B",B)
print("A(8+y)",[float(c) for c in shift(A,8)])
print("B(8+y)",[float(c) for c in shift(B,8)])
print("B - 2 p0^2 (8+y)",[float(c) for c in shift(add(B,sc(-2,mul(p0,p0))),8)])
