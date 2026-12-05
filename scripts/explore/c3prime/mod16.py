"""B mod 16 (equivalently c = (2B - A)/2 = B - 2h mod 16) against candidate invariants.

Since B = 2h + c and 2h mod 16 is fixed by Barrucand-Cohn, "B mod 16" is "c mod 16", and c^2 = S_p (Tunnell).
For each feature tuple F we test whether the target is a function of F on the training range
(p < SPLIT) and then on the held-out range; we print the conflict counts.

Features: e = [p = x^2 + 32y^2], delta(p), p mod 16, p mod 32, q4 = (2/p)_4 ([p = x^2 + 64y^2]),
          h/4 mod 4, h(-8p) mod 16, sign data of p = a^2 + b^2 and p = u^2 + 2v^2 (u, a mod 16, b mod 32).
Targets:  B mod 16, c mod 16, |c| mod 16, c/4 mod 4, and (for e = 1) whether 16 | c.
Usage: python3 mod16.py [N] [SPLIT]   (defaults 200000, 50000)
"""
import sys
from itertools import combinations
from math import isqrt, gcd
from c3lib import primes_upto, theta_diag, classno_4N_mod8_1, is_x2_plus_ky2, two_squares, delta

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
SPLIT = int(sys.argv[2]) if len(sys.argv) > 2 else 50000


def classno_disc(D):
    """h(D) for D < 0 by reduced forms (all forms; fine for D = -8p)."""
    n = -D
    h = 0
    a = 1
    while 3 * a * a <= n:
        for b in range(-a + 1, a + 1):
            if (b * b + n) % (4 * a):
                continue
            c = (b * b + n) // (4 * a)
            if c < a:
                continue
            if b < 0 and c == a:
                continue
            if gcd(gcd(a, abs(b)), c) != 1:
                continue
            h += 1
        a += 1
    return h


A = theta_diag([1, 2, 8], N)
B = theta_diag([1, 2, 32], N)
H = classno_4N_mod8_1(N)
rows = []
for p in primes_upto(N):
    if p % 8 != 1:
        continue
    h, b, a = H[p], B[p], A[p]
    c = (2 * b - a) // 2
    e = 1 if is_x2_plus_ky2(p, 32) else 0
    q4 = 1 if is_x2_plus_ky2(p, 64) else 0
    sa, sb = two_squares(p)
    # p = u^2 + 2 v^2, u, v > 0  (v even, since p = 1 mod 8)
    v = 1
    while True:
        u2 = p - 2 * v * v
        u = isqrt(u2)
        if u * u == u2:
            break
        v += 1
    f = dict(e=e, delta=delta(p), p16=p % 16, p32=p % 32, q4=q4, h16=h % 16,
             a16=sa % 16, b32=sb % 32, u16=u % 16, v16=v % 16)
    if p < 40000:
        f["h8p"] = classno_disc(-8 * p) % 16
    t = dict(B16=b % 16, c16=c % 16, absc16=abs(c) % 16, c64=c % 64)
    rows.append((p, f, t))

feats = ["e", "delta", "p16", "p32", "q4", "h16", "a16", "b32", "u16", "v16"]


def conflicts(rs, F, T):
    seen, bad = {}, 0
    for p, f, t in rs:
        k = tuple(f[x] for x in F)
        if k in seen and seen[k] != t[T]:
            bad += 1
        seen.setdefault(k, t[T])
    return bad, len(seen)


train = [r for r in rows if r[0] < SPLIT]
test = rows
print(f"{len(rows)} primes p = 1 (8) < {N}; training on p < {SPLIT} ({len(train)})")
for T in ["B16", "c16", "absc16"]:
    print(f"\ntarget {T}: feature sets with 0 training conflicts (size <= 3), then all-range conflicts")
    hits = 0
    for k in (1, 2, 3):
        for F in combinations(feats, k):
            bt, nk = conflicts(train, F, T)
            if bt == 0:
                ba, nka = conflicts(test, F, T)
                print(f"  {F}: classes {nka}, all-range conflicts {ba}")
                hits += 1
    if not hits:
        print("  none")

# the e = 1 branch: c = 0 or 8 mod 16, i.e. v2(S_p) = 6 or >= 8; compare with 16 | h
print("\ne = 1 branch (p = x^2 + 32y^2): joint distribution of (c mod 16, h mod 16, q4, p mod 16)")
from collections import Counter
cnt = Counter((t["c16"], f["h16"], f["q4"], f["p16"]) for p, f, t in rows if f["e"] == 1)
for k in sorted(cnt):
    print("  c16=%2d h16=%2d q4=%d p16=%2d : %d" % (k + (cnt[k],)))
print("\ne = 0 branch: joint distribution of (c mod 16, h mod 16, p mod 16, q4)")
cnt = Counter((t["c16"], f["h16"], f["p16"], f["q4"]) for p, f, t in rows if f["e"] == 0)
for k in sorted(cnt):
    print("  c16=%2d h16=%2d p16=%2d q4=%d : %d" % (k + (cnt[k],)))
small = [r for r in rows if "h8p" in r[1]]
print(f"\nwith h(-8p) mod 16 (p < 40000, {len(small)} primes):")
for T in ["B16", "c16", "absc16"]:
    for F in [("h8p",), ("h8p", "h16"), ("h8p", "e"), ("h8p", "h16", "p16")]:
        print(f"  {T} ~ {F}: conflicts {conflicts(small, F, T)}")
