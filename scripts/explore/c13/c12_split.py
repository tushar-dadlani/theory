r"""C1/C2 numerics (docs/c13_scoping.md sec. 2-3).  Pure Python floats.

Part A (C2, the class limit in split form).  For z not in Z[i]:
    H_t(z) := sum_{g in Z[i]} e^{-pi t|z+g|^2}/(z+g)
    H_t(z) = Hsplit(z) - (-i) sum_{l != 0} e^{-pi|l|^2/t} e(Re(conj(l) z))/l          (exact, every t > 0)
    Hsplit(z) = sum_g e^{-pi|z+g|^2}/(z+g) - i sum_{l != 0} e^{-pi|l|^2} e(Re(conj(l) z))/l
              = E1*(z) = zeta(z) - pi conj(z)                                          (theta_1 formula)
  so lim_{t->0} H_t = Hsplit with error <= 4 e^{-pi/t}(1 + o(1)): no conditionally convergent sum appears.
  Checked: |Hsplit - E1|, |Hsplit_c - Hsplit_1| (split point c), |H_t - Hsplit - predicted tail|.

Part B (C1 + C2, the cusp value as a finite sum of class limits).  With M = 4n (n odd) and
    R(t - 4ai/n) = sum_{N>=1} (a_N/N) e^{-pi N t/2} e(aN/n) = sum_{alpha primary} e^{-pi t N(alpha)/2} e(a N(alpha)/n)/conj(alpha)
the class split alpha = beta + M g gives, for every t > 0 (C1, exact):
    R(t - 4ai/n) = (1/M) sum_{beta mod M, beta primary} e(a N(beta)/n) conj(H_{t M^2/2}(beta/M))
and hence (C2) lim_{t->0} R(t - 4ai/n) = L(a, n) := (1/M) sum_beta e(a N(beta)/n) conj(Hsplit(beta/M)).
cuspP says the limit is kappa(4a/n) Phihat; Phihat = L(0, 1).  Checked: L(a,n) = kappa(4a/n) L(0,1), and the
N-series R(t - 4ai/n) at small t against L(a, n).

usage: python3 c12_split.py [NMAX]     (Part B for all odd n <= NMAX, every a mod n; default 15)
"""
import sys, os, cmath, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c13lib import PI, e, E1, Hsplit, Hclass, kap, primary

def partA():
    random.seed(1); w1 = w2 = w3 = 0
    for _ in range(40):
        z = complex(random.uniform(-.5, .5), random.uniform(-.5, .5))
        if abs(z) < 0.05: continue
        hs = Hsplit(z)
        w1 = max(w1, abs(hs - E1(z)))
        w2 = max(w2, abs(Hsplit(z, c=0.4, R=9) - hs), abs(Hsplit(z, c=2.5, R=9) - hs))
        for t in (0.6, 0.3):
            tail = sum(-1j*cmath.exp(-PI*(m*m + k*k)/t)*e((complex(m, k).conjugate()*z).real)/complex(m, k)
                       for m in range(-4, 5) for k in range(-4, 5) if (m, k) != (0, 0))
            w3 = max(w3, abs(Hclass(z, t) - (hs - tail)))
    print('A: max |Hsplit - E1*(theta)| = %.1e ; split-point independence %.1e ; H_t = Hsplit - tail(t) exact: %.1e'
          % (w1, w2, w3))
    for t in (1.0, 0.5, 0.25, 0.1):
        z = 0.31 + 0.17j
        print('   t = %.2f   |H_t(z) - Hsplit(z)| = %.2e   (4 e^{-pi/t} = %.2e)' % (t, abs(Hclass(z, t) - Hsplit(z)),
                                                                            4*math.exp(-PI/t)))

def L(a, n):
    M = 4*n; s = 0j
    for x in range(M):
        for y in range(M):
            if not primary(x, y): continue
            s += e(a*(x*x + y*y)/n) * Hsplit(complex(x, y)/M).conjugate()
    return s/M

def Rser(a, n, t):
    """R(t - 4ai/n) as the lattice sum over primary alpha"""
    B = int(math.sqrt(2*45/(PI*t))) + 2; s = 0j
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            if not primary(x, y): continue
            N = x*x + y*y
            s += math.exp(-PI*t*N/2)*e(a*N/n)/complex(x, -y)
    return s

def partB(nmax):
    Ph = L(0, 1)
    print('B: Phihat = L(0,1) = %.15f %+.1e i' % (Ph.real, Ph.imag))
    worst = 0; cnt = 0
    for n in range(1, nmax + 1, 2):
        for a in range(n):
            err = abs(L(a, n) - kap(4*a, n)*Ph); worst = max(worst, err); cnt += 1
    print('   L(a,n) = kappa(4a/n) Phihat for all odd n <= %d, all a: %d cases, max error %.1e' % (nmax, cnt, worst))
    for (a, n) in ((1, 5), (2, 7), (3, 9)):
        M = 4*n; t = 0.02
        exact = sum(e(a*(x*x + y*y)/n)*Hclass(complex(x, y)/M, t*M*M/2).conjugate()
                    for x in range(M) for y in range(M) if primary(x, y))/M
        r = Rser(a, n, t)
        t2 = 0.2/(M*M); r2 = Rser(a, n, t2)
        print('   a=%d n=%d: C1 at t=0.02 |R - (1/M) sum e(.) conj H_{tM^2/2}| = %.1e ;'
              ' t=0.2/M^2: |R - kappa Phihat| = %.1e' % (a, n, abs(r - exact), abs(r2 - kap(4*a, n)*Ph)))

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    partA(); partB(nmax)
