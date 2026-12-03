"""Guo-Ye-Yin (arXiv:2505.13133) Thm 1.1 check: L(E_n,1) = pi |theta_chi_n(tau_n)|^2 / (4 sqrt2 n), tau_n = (b+i)/(2n^2),
b even, b^2 = -1 mod n^2; with L(E_n,1) = W S_n / (4 sqrt n)  (repo normalisation)."""
import sys, math, cmath
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import S, jacobi, isprime, factor
W = 2.6220575542921198
def sqrtm1(m2):
    for b in range(0, m2, 2):
        if (b*b + 1) % m2 == 0: return b
def check(n):
    m2 = n*n; b = sqrtm1(m2)
    if b is None: return None
    tau = complex(b, 1)/(2*m2)
    th = 0j; K = int(12*n) + 10
    for k in range(-K, K+1):
        c = jacobi(k % n, n) if n > 1 else 1
        if c: th += c*cmath.exp(2j*math.pi*k*k*tau)
    L_gyy = math.pi*abs(th)**2/(4*math.sqrt(2)*n)
    s = S(n); L_rep = W*math.hypot(*s)/(4*math.sqrt(n))
    return n, s, L_gyy, L_rep
if __name__ == '__main__':
    ns = [n for n in range(5, int(sys.argv[1]), 4) if all(q % 4 == 1 for q in factor(n)) and len(set(factor(n))) == len(factor(n))]
    bad = 0
    for n in ns:
        r = check(n)
        if r is None: continue
        if abs(r[2] - r[3]) > 1e-8*max(1, r[3]): bad += 1; print('MISMATCH', r)
    print('GYY check: %d squarefree n < %s with all p = 1 (4), mismatches %d' % (len(ns), sys.argv[1], bad))
