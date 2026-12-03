"""Zhao's averaging for E: y^2 = x^3 - x over K = Q(i), n = p = pi*pibar, p = 1 (8).
L_S(psibar chi, 1) = (1/g) sum_{beta mod g, beta = 1 mod (2+2i)} chi(beta) E1(beta/g),  g = (2+2i) p.
"""
import sys, math, cmath
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import S, jacobi, isprime
from eis import E1

def primary(p):
    # p = a^2 + b^2, pi = a + b i with pi = 1 mod (2+2i) and (p=1 mod 8) => pi = 1 mod 4
    for b in range(0, math.isqrt(p)+1, 2):
        a2 = p - b*b; a = math.isqrt(a2)
        if a*a == a2 and a % 2:
            # choose sign so that a + b i = 1 mod (2+2i): need (a-1)+b i divisible by 2+2i
            for sa in (a, -a):
                for sb in (b, -b):
                    x, y = sa-1, sb
                    # (x+iy)/(2+2i) = (x+iy)(2-2i)/8 = ((2x+2y) + i(2y-2x))/8
                    if (2*x+2*y) % 8 == 0 and (2*y-2*x) % 8 == 0:
                        return sa, sb
    return None

def sums(p):
    a, b = primary(p)
    binv = pow(b, -1, p)
    r_pi = (-a*binv) % p      # i = r_pi mod pi
    r_pb = (a*binv) % p       # i = r_pb mod pibar
    g = complex(2, 2)*p
    tot = {k: 0j for k in ('1', 'pi', 'pib', 'p', 'H')}
    M = 4*p
    for x in range(M):
        for y in range(M):
            # beta = x + i y = 1 mod (2+2i)?
            u, v = x-1, y
            if (2*u+2*v) % 8 or (2*v-2*u) % 8: continue
            c1 = jacobi((x + y*r_pi) % p, p); c2 = jacobi((x + y*r_pb) % p, p)
            if c1 == 0 or c2 == 0: continue
            e = E1(complex(x, y)/g)
            tot['1'] += e; tot['pi'] += c1*e; tot['pib'] += c2*e; tot['p'] += c1*c2*e
            if c1 == 1 and c2 == 1: tot['H'] += e
    # each class mod g counted twice (Z[i]/4p -> Z[i]/g has fibres of size 2)
    return (a, b), {k: v/(2*g) for k, v in tot.items()}

if __name__ == '__main__':
    g = complex(2, 2)
    L1 = E1(1/g)/g
    print('L(32a,1) =', L1)
