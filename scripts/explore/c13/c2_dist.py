r"""The C2 export shape that C5 needs (docs/c13_scoping.md sec. 3.3; docs/c5_scoping.md sec. 1.6).

Class limits at the Gaussian modulus g = (2+2i) n (n odd), for beta = 1 mod (2+2i):
    L_g(beta) := lim_{t->0} sum_{alpha = beta mod g} e^{-t N alpha}/conj(alpha) = conj(H(beta/g))/conj(g)
(alpha = beta + g gamma gives conj(alpha) = conj(g) conj(beta/g + gamma); H = Hsplit = E1*, c12_split.py).
Checks:
  (Kg)   kappa(4a/n) Phihat = sum_{beta mod g, beta = 1 (2+2i)} e(a N(beta)/n) L_g(beta)     (n^2 labels; C1+C2+cuspP)
  (Dist) for p = pi pibar = 1 mod 4, g = (2+2i)p, every beta = 1 (2+2i):
             sum_{gam < p} L_g(beta + (2+2i) pi gam) = pi L_g(pibar beta)
         (c5_scoping 1.6; at fixed t it is the lattice bijection alpha -> pibar alpha with t -> t/p)
  (Dist-t) the same identity for the fixed-t class sums, with t on the left and t/p on the right (exact at every t)
  (fixed t) e^{-t N alpha} at alpha = beta + g gamma is e^{-pi s |beta/g + gamma|^2} with s = t |g|^2/pi.

usage: python3 c2_dist.py [NMAX] [P ...]    (Kg for odd n <= NMAX (default 11); Dist for primes P (default 5 13 17))
"""
import sys, os, cmath, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c13lib import PI, e, Hsplit, Hclass, kap, primary

def Lg(beta, g):
    return Hsplit(beta/g).conjugate()/g.conjugate()

def Lg_t(beta, g, t):
    s = t*abs(g)**2/PI
    return Hclass(beta/g, s).conjugate()/g.conjugate()

def reps_primary(g, n):
    """beta mod g with beta = 1 mod (2+2i): n^2 representatives (search a box mod 4n, dedupe mod g)"""
    out = []
    for x in range(4*n):
        for y in range(4*n):
            if not primary(x, y): continue
            b = complex(x, y)
            if all(not isint((b - c)/g) for c in out): out.append(b)
    return out

def isint(z): return abs(z.real - round(z.real)) < 1e-9 and abs(z.imag - round(z.imag)) < 1e-9

def Kg(nmax):
    Ph = Lg(1, complex(2, 2))
    worst = 0; cnt = 0
    for n in range(1, nmax + 1, 2):
        g = complex(2, 2)*n; R = reps_primary(g, n); assert len(R) == n*n
        for a in range(n):
            s = sum(e(a*round(abs(b)**2)/n)*Lg(b, g) for b in R)
            worst = max(worst, abs(s - kap(4*a, n)*Ph)); cnt += 1
    print('Kg: Phihat = L_{2+2i}(1) = %.12f ; kappa(4a/n) Phihat = sum_beta e(aN beta/n) L_g(beta): %d cases (n <= %d), max err %.1e'
          % (Ph.real, cnt, nmax, worst))

def pi_of(p):
    for a in range(1, p):
        b2 = p - a*a
        if b2 < 0: break
        b = int(round(math.sqrt(b2)))
        if b*b == b2:
            for (x, y) in ((a, b), (a, -b), (-a, b), (-a, -b), (b, a), (b, -a), (-b, a), (-b, -a)):
                if primary(x, y): return complex(x, y)
    return None

def dist(p):
    pi = pi_of(p); pib = pi.conjugate(); g = complex(2, 2)*p; g1 = complex(2, 2)*pi
    R = reps_primary(g, p); w = 0; wt = 0
    for b in R[:12]:
        lhs = sum(Lg(b + g1*k, g) for k in range(p))
        w = max(w, abs(lhs - pi*Lg(pib*b, g)))
        t = 0.3/abs(g)**2
        lhs = sum(Lg_t(b + g1*k, g, t) for k in range(p))
        wt = max(wt, abs(lhs - pi*Lg_t(pib*b, g, t/p)))
    print('Dist p = %d (pi = %s): limit form max err %.1e ; fixed-t form (t -> t/p) max err %.1e' % (p, pi, w, wt))

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    ps = [int(a) for a in sys.argv[2:]] or [5, 13, 17]
    Kg(nmax)
    for p in ps: dist(p)
