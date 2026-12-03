import pickle, cmath, math, sys
from fractions import Fraction
from zhao import S
W = 2.6220575542921198
def v2i(n):
    if n == 0: return 99
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
def vg(re, im):  # ord_2 on Q(i), Fractions
    N = re*re + im*im
    if N == 0: return 99
    return (v2i(N.numerator) - v2i(N.denominator))/2
def recog(z, p):
    best = None
    for j in range(4):
        d = p**j; R = round(z.real*d); I = round(z.imag*d)
        err = abs(z.real*d - R) + abs(z.imag*d - I)
        if best is None or err < best[0]: best = (err, Fraction(R, d), Fraction(I, d))
        if err < 1e-3: return best
    return best
def analyse(fn, verbose=True):
    res = pickle.load(open(fn, 'rb')); out = []
    for p, (a, b), Ps in res:
        sp = math.sqrt(p)
        Y = [16*sp*Ps[(1, 1)]/W, -16*sp*Ps[(1, -1)]/W, -16*sp*Ps[(-1, 1)]/W, 16*sp*Ps[(-1, -1)]/W]
        e = [sum(Y), sum(Y[i]*Y[j] for i in range(4) for j in range(i+1, 4)),
             sum(Y[i]*Y[j]*Y[k] for i in range(4) for j in range(i+1, 4) for k in range(j+1, 4)),
             Y[0]*Y[1]*Y[2]*Y[3]]
        r = [recog(x, p) for x in e]
        vs = [vg(x[1], x[2]) for x in r]
        d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
        Sp = S(p)[0]
        # Newton polygon slopes -> valuations of roots: min over k of v(e_k)/k is the max root valuation lower bound...
        # minimal root valuation >= min_k v(e_k)/k
        mv = min(vs[k]/(k+1) for k in range(4))
        out.append((p, d, Sp, vs, mv, max(x[0] for x in r)))
        if verbose: print(p, (a, b), 'delta', d, 'S_p', Sp, 'v2(e_k)', vs, 'min root val >=', mv, 'err %.1e' % max(x[0] for x in r))
    return out
if __name__ == '__main__':
    analyse(sys.argv[1])
