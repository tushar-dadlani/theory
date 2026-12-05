"""Guo-Ye-Yin square root of S_p: is the theta value a simple multiple of Tunnell's c?
(docs/sp_nonzero_scoping.md, section 4.3.)  With L(E_p,1) = pi |theta_chi(tau_p)|^2 / (4 sqrt2 p) (GYY Thm 1.1) and
S_p = 4 L(E_p,1) sqrt p / varpi, the normalised value t_p = theta * sqrt(pi / (sqrt2 varpi sqrt p)) has |t_p|^2 = S_p.
Prints t_p / c (c = Tunnell's coefficient) and arg(t_p)/pi for both choices of b.  Finding: |t_p| = |c| exactly,
but the phase is not a fixed root of unity, so the GYY square root is not c up to a simple unit.
usage: python3 -I gyy_phase.py N      (N = 400: a few seconds)
"""
import sys, math, cmath
import os
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, R)
sys.path.insert(0, R + '/c3prime')
from arith import S, jacobi
from c3lib import primes_upto, theta_diag, is_x2_plus_ky2
W = 2.6220575542921198
N = int(sys.argv[1])
A = theta_diag([1, 2, 8], N); B = theta_diag([1, 2, 32], N)
for p in primes_upto(N):
    if p % 8 != 1: continue
    m2 = p * p
    bs = [b for b in range(0, 2 * m2, 2) if (b * b + 1) % m2 == 0]
    s = S(p)[0]; c = (2 * B[p] - A[p]) // 2
    out = []
    for b in bs[:2]:
        tau = complex(b, 1) / (2 * m2); th = 0j
        for k in range(-12 * p, 12 * p + 1):
            j = jacobi(k % p, p)
            if j: th += j * cmath.exp(2j * math.pi * k * k * tau)
        t = th * math.sqrt(math.pi / (math.sqrt(2) * W * math.sqrt(p)))
        out.append((b, abs(t) ** 2, t / c if c else t, cmath.phase(t) / math.pi))
    e = is_x2_plus_ky2(p, 32) > 0
    print(p, 'e=%d' % e, 'S=', s, 'c=', c, ['b=%d |t|^2=%.4f t/c=%.5f%+.5fi ph/pi=%.5f' % (b, a, r.real, r.imag, ph) for b, a, r, ph in out])
