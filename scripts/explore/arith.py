"""Arithmetic for the congruent-number curves E_n : y^2 = x^3 - n^2 x.

S(n)       Birch sum  S_n = sum_{a<n} (a/n) kappa(4a/n)  in Z[i], the same recursion as the Lean
           `K41.S` / `KN.SN` (kappa = the 32a2 cusp value, Euclid-type recursion).
tunnell(n) Tunnell's counts for odd n: A = #{x^2+2y^2+8z^2 = n}, B = #{x^2+2y^2+32z^2 = n}.
selmer(ps) 2-Selmer rank from the Monsky matrix over F_2 (odd n = prod ps).
"""
import math, itertools, sys
sys.setrecursionlimit(10000)

def isprime(n): return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))

def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0

def factor(n):
    f = []; d = 2
    while d * d <= n:
        while n % d == 0: f.append(d); n //= d
        d += 1
    if n > 1: f.append(n)
    return f

def _ipow(k): return [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
def _gmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])

def kap(p, q):
    k = (2*p + q) // (2*q); r = p - k*q
    if r == 0: return _ipow(k)
    z = kap(-q, 2*r) if r > 0 else kap(q, -2*r)
    return _gmul(_ipow(k), (1 - z[0], -z[1]))

def S(n):
    s = [0, 0]
    for a in range(1, n):
        j = jacobi(a, n)
        if j:
            c = kap(4*a, n); s[0] += j*c[0]; s[1] += j*c[1]
    return tuple(s)

def tunnell(n):
    A = B = 0; r = math.isqrt(n); r2 = math.isqrt(n // 2)
    for x in range(-r, r + 1):
        for y in range(-r2, r2 + 1):
            m = n - x*x - 2*y*y
            if m < 0: continue
            if m % 8 == 0:
                z = math.isqrt(m // 8)
                if 8*z*z == m: A += 1 if z == 0 else 2
            if m % 32 == 0:
                z = math.isqrt(m // 32)
                if 32*z*z == m: B += 1 if z == 0 else 2
    return A, B

def rankF2(rows):
    rows = [r[:] for r in rows]; r = 0
    for c in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]: rows[i] = [x ^ y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

def leg(a, p): return jacobi(a % p, p)

def selmer(ps):
    k = len(ps)
    A = [[int(i != j and leg(ps[j], ps[i]) == -1) for j in range(k)] for i in range(k)]
    for i in range(k): A[i][i] = sum(A[i]) % 2
    d2 = [int(leg(2, p) == -1) for p in ps]; dm = [int(leg(-2, p) == -1) for p in ps]
    M = [[(A[i][j] + (i == j)*d2[i]) % 2 for j in range(k)] + [(i == j)*d2[i] for j in range(k)]
         for i in range(k)]
    M += [[(i == j)*d2[i] for j in range(k)] + [(A[i][j] + (i == j)*dm[i]) % 2 for j in range(k)]
          for i in range(k)]
    return 2*k - rankF2(M)

def selmer_even(ps):
    """2-Selmer rank of E_{2m}, m = prod ps odd: Monsky's even matrix [[D2, A+D2], [A^T+D2, D-1]]
    (the unique candidate among those tested that satisfies 2-Selmer parity on all odd squarefree m < 1500)."""
    k = len(ps)
    A = [[int(i != j and leg(ps[j], ps[i]) == -1) for j in range(k)] for i in range(k)]
    for i in range(k): A[i][i] = sum(A[i]) % 2
    d2 = [int(leg(2, p) == -1) for p in ps]; d1 = [int(leg(-1, p) == -1) for p in ps]
    M = [[(i == j)*d2[i] for j in range(k)] + [(A[i][j] + (i == j)*d2[i]) % 2 for j in range(k)]
         for i in range(k)]
    M += [[(A[j][i] + (i == j)*d2[i]) % 2 for j in range(k)] + [(i == j)*d1[i] for j in range(k)]
          for i in range(k)]
    return 2*k - rankF2(M)

def S_even(m):
    """Birch sum of E_{2m} in the even-n normalisation (BSDeBirch2): sum_{a<8m} chi_8(a) (a/m) kappa(4a/8m)."""
    s = [0, 0]
    for a in range(1, 8*m, 2):
        j = jacobi(a, m) if m > 1 else 1
        if j == 0: continue
        c8 = 1 if a % 8 in (1, 7) else -1
        c = kap(4*a, 8*m); s[0] += c8*j*c[0]; s[1] += c8*j*c[1]
    return tuple(s)

def tunnell_even(m):
    """Tunnell's counts for n = 2m: A = #{x^2+4y^2+8z^2 = m}, B = #{x^2+4y^2+32z^2 = m}."""
    A = B = 0
    for x in range(-math.isqrt(m), math.isqrt(m) + 1):
        for y in range(-math.isqrt(m // 4), math.isqrt(m // 4) + 1):
            r = m - x*x - 4*y*y
            if r < 0: continue
            if r % 8 == 0 and 8*math.isqrt(r // 8)**2 == r: A += 1 if r == 0 else 2
            if r % 32 == 0 and 32*math.isqrt(r // 32)**2 == r: B += 1 if r == 0 else 2
    return A, B

def iskra(ps):
    return all(p % 8 == 3 for p in ps) and any(
        all(leg(o[j], o[i]) == -1 for i in range(len(o)) for j in range(i))
        for o in itertools.permutations(ps))

def v2(x):
    v = 0
    while x % 2 == 0: x //= 2; v += 1
    return v

def red(z, m): return (z[0] % m, z[1] % m)
