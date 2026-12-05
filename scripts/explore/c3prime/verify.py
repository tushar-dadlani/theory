"""C3' and the sign-orbit identities, on all primes p = 1 (mod 8) below N (default 200000).

Checks, per prime (h = h(-4p) by reduced forms, independent of r3):
  (G)   A = 4h                                   [Gauss r3(p) = 12 h(-4p), A = r3/3]
  (C3') B = h (mod 8)
  (BC)  h = 0 (mod 8) iff p = x^2 + 32 y^2, and 4 | h        [Barrucand-Cohn]
  (O_B) B = 4 (1 + e) (mod 8),  e = [p = x^2 + 32 y^2]      [sign orbits]
  (O_A) A = 0 (mod 16)                                      [sign + swap orbits]
  (O_c) c = (2B - A)/2 = 4 (1 + e) (mod 8)                  [=> v2(c^2) = 4 iff e = 0]
  (M16) B = 3h + 8 [p != x^2 + 64 y^2] (mod 16)            [found by mod16.py; numerical]
  (C3p_mod16) B = h (mod 16): expected to FAIL about half the time
Also the general-n orbit identities (all n = 1 mod 8, not only primes):
  B(n) = 4 (P2(n) + P32(n)) + 2 [n square]         (mod 8)
  A(n) = 8 (P8(n) + P16(n)) + 2 [n square]         (mod 16)
  where Pk(n) = #{(x, y) : x, y > 0, x^2 + k y^2 = n}.
Prints failures (expected none), split into p < 20000 (the range of docs/conjectures.md) and held out.
Usage: python3 verify.py [N]        (N = 200000: about 1-2 minutes)
"""
import sys
from math import isqrt
from c3lib import primes_upto, theta_diag, classno_4N_mod8_1, is_x2_plus_ky2

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
A = theta_diag([1, 2, 8], N)
B = theta_diag([1, 2, 32], N)
H = classno_4N_mod8_1(N)
ps = [p for p in primes_upto(N) if p % 8 == 1]
split = 20000
fails = {k: [] for k in ["G", "C3p", "BC", "OB", "OA", "Oc", "C3p_mod16", "M16"]}
for p in ps:
    h, a, b = H[p], A[p], B[p]
    e = 1 if is_x2_plus_ky2(p, 32) else 0
    c = (2 * b - a) // 2
    if a != 4 * h: fails["G"].append(p)
    if (b - h) % 8: fails["C3p"].append(p)
    if h % 4 or (h % 8 == 0) != (e == 1): fails["BC"].append(p)
    if (b - 4 * (1 + e)) % 8: fails["OB"].append(p)
    if a % 16: fails["OA"].append(p)
    if (c - 4 * (1 + e)) % 8: fails["Oc"].append(p)
    if (b - h) % 16: fails["C3p_mod16"].append(p)
    q4 = 1 if is_x2_plus_ky2(p, 64) else 0
    if (b - 3 * h - 8 * (1 - q4)) % 16: fails["M16"].append(p)
lo = sum(1 for p in ps if p < split)
print(f"primes p = 1 (8) below {N}: {len(ps)}  (below {split}: {lo}, held out [{split},{N}): {len(ps)-lo})")
for k, v in fails.items():
    print(f"  {k:10s} failures: {len(v):5d}   held-out failures: {sum(1 for p in v if p >= split):5d}   first: {v[:5]}")

Ng = min(N, 60000)
bad = []
for n in range(1, Ng, 8):
    sq = 1 if isqrt(n) ** 2 == n else 0
    P2, P8, P16, P32 = (is_x2_plus_ky2(n, k) for k in (2, 8, 16, 32))
    if (B[n] - (4 * (P2 + P32) + 2 * sq)) % 8: bad.append(("B", n))
    if (A[n] - (8 * (P8 + P16) + 2 * sq)) % 16: bad.append(("A", n))
print(f"general n = 1 (8), n < {Ng}: orbit-identity failures: {len(bad)} {bad[:5]}")
