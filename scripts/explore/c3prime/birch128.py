"""Birch-sum side, independent of Tunnell's formula: for primes p = 1 (mod 8) below N (default 6000) check
  (T)    S_p = c(p)^2, c = (2B - A)/2                         [Tunnell; repo identity, re-checked]
  (C1)   S_p = 4h (mod 32)
  (C1')  S_p = (h + 8 [p != x^2 + 64y^2])^2 (mod 128)         [the mod-16 refinement M16 squared]
  and the e = 1 branch statement: v2(S_p) >= 8  iff  h = 8 [p != x^2 + 64 y^2] (mod 16).
S_p is Birch's sum (scripts/explore/arith.py, same recursion as Lean K41.S).
Usage: python3 birch128.py [N]      (N = 6000: about a minute)
"""
import os
import sys
from math import isqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from arith import S  # noqa: E402
from c3lib import primes_upto, theta_diag, classno_4N_mod8_1, is_x2_plus_ky2  # noqa: E402

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
A = theta_diag([1, 2, 8], N)
B = theta_diag([1, 2, 32], N)
H = classno_4N_mod8_1(N)
bad = {"T": [], "C1": [], "C1'": [], "e1": []}
n = n1 = 0
for p in primes_upto(N):
    if p % 8 != 1:
        continue
    n += 1
    s = S(p)
    s = s[0] if isinstance(s, tuple) else s
    h = H[p]
    c = (2 * B[p] - A[p]) // 2
    q4 = 1 if is_x2_plus_ky2(p, 64) else 0
    e = 1 if is_x2_plus_ky2(p, 32) else 0
    if s != c * c: bad["T"].append(p)
    if (s - 4 * h) % 32: bad["C1"].append(p)
    if (s - (h + 8 * (1 - q4)) ** 2) % 128: bad["C1'"].append(p)
    if e:
        n1 += 1
        if (s % 256 == 0) != ((h - 8 * (1 - q4)) % 16 == 0): bad["e1"].append(p)
print(f"primes p = 1 (8) below {N}: {n} (of which p = x^2 + 32y^2: {n1})")
for k, v in bad.items():
    print(f"  {k:4s} failures: {len(v)}  {v[:5]}")
