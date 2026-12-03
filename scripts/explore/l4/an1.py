import pickle, cmath, math, sys
from fractions import Fraction
from zhao import S
W = 2.6220575542921198
res = pickle.load(open(sys.argv[1], 'rb'))
def ratl(z, maxden=10**6):
    fr = Fraction(z.real).limit_denominator(maxden); fi = Fraction(z.imag).limit_denominator(maxden)
    return fr, fi, abs(float(fr) - z.real) + abs(float(fi) - z.imag)
def v2(fr):
    if fr == 0: return 99
    n, d = fr.numerator, fr.denominator; v = 0
    while n % 2 == 0: n //= 2; v += 1
    while d % 2 == 0: d //= 2; v -= 1
    return v
def vg(re, im):  # 2-adic valuation (ord_2(2)=1) of re + i im in Q(i), via norm
    return v2(re*re + im*im)/2
for p, (a, b), Ps in res:
    sp = math.sqrt(p)
    X = [sp*Ps[(1, 1)], -sp*Ps[(1, -1)], -sp*Ps[(-1, 1)], sp*Ps[(-1, -1)]]
    Y = [16*x/W for x in X]
    # elementary symmetric
    e1 = sum(Y); e2 = sum(Y[i]*Y[j] for i in range(4) for j in range(i+1, 4))
    e3 = sum(Y[i]*Y[j]*Y[k] for i in range(4) for j in range(i+1, 4) for k in range(j+1, 4))
    e4 = Y[0]*Y[1]*Y[2]*Y[3]
    es = [ratl(e) for e in (e1, e2, e3, e4)]
    Sp = S(p)
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0   # delta(p): (2/p)_4 = 1 iff 8 | b
    print(p, (a, b), 'S_p', Sp, 'delta', d, ' sum Y/4 =', round((sum(Y)/4).real, 6))
    print('   e_k :', [(str(f[0]), str(f[1])) for f in es], ' err', max(f[2] for f in es))
    print('   v2(e_k):', [vg(f[0], f[1]) for f in es], '  Y =', [complex(round(y.real, 4), round(y.imag, 4)) for y in Y])
