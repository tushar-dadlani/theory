"""PlaceAt2 scoping (docs/placeat2_scoping.md, option 1): is the explicit lemniscatic division algebra
etale at (1+i) after the right change of variable?  Exact, no transcendental numerics.

E : y^2 = x^3 - x,  O = Z[i].  psi_p(x) (p odd) is the classical p-division polynomial; it is even in x
(x([i]P) = -x(P)), psi_p(x) = G(x^2), G = p * prod_O (T - t_O), t_O = x_O^2 over the n = (p^2-1)/4
mu4-orbits O of E[p] - 0 (axis orbits E[pi], E[pibar] and the |G| = (p-1)^2/4 off-axis ones).

Change of variable (route C's orbit unit and its residue form):
    w = (1+i)(t-1)/(t+1),     y := (w-1)/(1+i) = (1+i)/2 - 2/(t+1)        (Moebius in t, det = 4i).

Checks, per prime p = 1 (mod 8):
  K1  F_t = G/p:  F_t(1) and F_t(-1) have the (1+i)-valuations Lemma A predicts (2n and 3n), so
      F_t = (T-1)^n mod (1+i) and Kummer-Dedekind FAILS for t (Z[i][t] is far from 2-maximal).
  K2  F_y := prod_O (T - y_O) has (1+i)-integral coefficients (Lemma A residue form: y_O integral at
      every place above 2), computed exactly from G by shift / reversal / scaling.
  K3  F_y mod (1+i) in F_2[T] is SEPARABLE (gcd(F, F') = 1).  Equivalent to: y_O - y_O' is a unit at
      every place above 2 for O != O' ("Lemma B": v(x_O^2 - x_O'^2) = v(4)).  Then Z_2[i][T]/F_y is
      etale over Z_2[i]: K(x^2(E[p]))/K is unramified at 2 and the order Z_(2)[i][y_O : all O] is
      2-maximal (Kummer-Dedekind / discriminant criterion).
  K4  distinct-degree factorisation of F_y mod (1+i): factor degrees vs the prediction
      (f = order of the class of 1+i in (O/p)^x/mu4 on off-axis orbits, in (O/pi)^x/mu4 on axis ones).

usage: python3 -I pa2_etale.py 17 41 73 [89 97 ...]
"""
import sys
import time


# ---------------------------------------------------------------- integer polys mod 2^K (lists, low first)
def pmul(a, b, M, K):
    """product mod M = 2^K by Kronecker substitution."""
    if not a or not b:
        return []
    n = len(a) + len(b) - 1
    w = 2 * K + max(len(a), len(b)).bit_length() + 2
    A = 0
    for c in reversed(a):
        A = (A << w) | (c % M)
    B = 0
    for c in reversed(b):
        B = (B << w) | (c % M)
    C = A * B
    mask = (1 << w) - 1
    out = []
    for _ in range(n):
        out.append((C & mask) % M)
        C >>= w
    return out


def padd(a, b, M):
    n = max(len(a), len(b))
    return [((a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0)) % M for k in range(n)]


def psub(a, b, M):
    return padd(a, [(-c) % M for c in b], M)


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def divpoly_odd(p, K):
    """psi_p mod 2^K for E: y^2 = x^3 - x, via f_n (psi_n = f_n, n odd; psi_n = y f_n, n even)."""
    K0 = K + 8 * p.bit_length() + 16      # each even step divides by 2 once
    M = 1 << K0
    Y = [0, M - 1, 0, 1]                  # x^3 - x
    Y2 = pmul(Y, Y, M, K0)
    memo = {0: [], 1: [1], 2: [2], 3: [M - 1, 0, M - 6, 0, 3], 4: [4, 0, M - 20, 0, M - 20, 0, 4]}

    def f(n):
        if n in memo:
            return memo[n]
        m = n // 2
        if n % 2:
            if m % 2 == 0:
                t1 = pmul(Y2, pmul(f(m + 2), pmul(f(m), pmul(f(m), f(m), M, K0), M, K0), M, K0), M, K0)
                t2 = pmul(f(m - 1), pmul(f(m + 1), pmul(f(m + 1), f(m + 1), M, K0), M, K0), M, K0)
            else:
                t1 = pmul(f(m + 2), pmul(f(m), pmul(f(m), f(m), M, K0), M, K0), M, K0)
                t2 = pmul(Y2, pmul(f(m - 1), pmul(f(m + 1), pmul(f(m + 1), f(m + 1), M, K0), M, K0), M, K0),
                          M, K0)
            r = trim(psub(t1, t2, M))
        else:
            inner = psub(pmul(f(m + 2), pmul(f(m - 1), f(m - 1), M, K0), M, K0),
                         pmul(f(m - 2), pmul(f(m + 1), f(m + 1), M, K0), M, K0), M)
            r = pmul(f(m), inner, M, K0)
            assert all(c % 2 == 0 for c in r)
            r = trim([c // 2 for c in r])   # exact halving is valid mod 2^(K0-1); K0 has slack
        memo[n] = r
        return r

    out = f(p)
    Mk = 1 << K
    return [c % Mk for c in out]


# ---------------------------------------------------------------- Gaussian polys mod 2^K
def gshift(a, c, M):
    """coefficients of a(T + c), a = list of (re, im), c = (re, im)."""
    a = [list(z) for z in a]
    n = len(a) - 1
    cr, ci = c
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            xr, xi = a[j + 1]
            a[j][0] = (a[j][0] + cr * xr - ci * xi) % M
            a[j][1] = (a[j][1] + cr * xi + ci * xr) % M
    return [tuple(z) for z in a]


def v2(n):
    return (n & -n).bit_length() - 1 if n else 10 ** 9


def vg(z):
    """(1+i)-adic valuation of a Gaussian integer (a, b) (valid while < K)."""
    a, b = z
    return v2(a * a + b * b)


def div1i(z, v, M):
    """z / (1+i)^v, exact, mod M (meaningful bits shrink by v/2)."""
    a, b = z
    m = v // 2
    a >>= m
    b >>= m
    # divide by i^m
    for _ in range(m % 4):
        a, b = b, -a
    if v % 2:
        assert (a + b) % 2 == 0
        a, b = (a + b) // 2, (b - a) // 2
    return (a % M, b % M)


# ---------------------------------------------------------------- F_2[T] as Python ints
def f2_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def f2_mod(a, m):
    dm = m.bit_length()
    while a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a


def f2_gcd(a, b):
    while b:
        a, b = b, f2_mod(a, b)
    return a


def f2_deriv(a):
    r, k = 0, 1
    a >>= 1
    while a:
        if a & 1 and k % 2 == 1:
            r |= 1 << (k - 1)
        a >>= 1
        k += 1
    return r


def f2_ddf(f):
    """distinct-degree factorisation of a squarefree f: {d: number of irreducible factors of degree d}."""
    out = {}
    d = 0
    h = 2                      # T
    while f.bit_length() - 1 >= 2 * (d + 1):
        d += 1
        h = f2_mod(f2_mul(h, h), f)
        g = f2_gcd(f, h ^ 2)
        if g.bit_length() > 1:
            out[d] = (g.bit_length() - 1) // d
            f = f2_div(f, g)
            h = f2_mod(h, f)
    if f.bit_length() > 1:
        dd = f.bit_length() - 1
        out[dd] = out.get(dd, 0) + 1
    return out


def f2_div(a, b):
    q = 0
    db = b.bit_length()
    while a.bit_length() >= db:
        s = a.bit_length() - db
        q ^= 1 << s
        a ^= b << s
    assert a == 0
    return q


# ---------------------------------------------------------------- prediction of residue degrees
def primary(p):
    import math
    for b in range(0, math.isqrt(p) + 1, 2):
        a = math.isqrt(p - b * b)
        if a * a == p - b * b and a % 2:
            for sa in (a, -a):
                for sb in (b, -b):
                    x, y = sa - 1, sb
                    if (x + y) % 4 == 0 and (y - x) % 4 == 0:
                        return sa, sb


def predicted(p):
    a0, b0 = primary(p)
    r = (-a0 * pow(b0, -1, p)) % p          # i mod pi
    mu = {(pow(r, k, p), pow(-r, k, p)) for k in range(4)}
    g = ((1 + r) % p, (1 - r) % p)          # 1+i in CRT coordinates

    def order(el, mod_set, mul):
        k, cur = 1, el
        while cur not in mod_set:
            cur = mul(cur, el)
            k += 1
        return k
    f_off = order(g, mu, lambda u, v: (u[0] * v[0] % p, u[1] * v[1] % p))
    mu1 = {pow(r, k, p) for k in range(4)}
    f_ax = order((1 + r) % p, mu1, lambda u, v: u * v % p)
    f_axb = order((1 - r) % p, mu1, lambda u, v: u * v % p)
    G = (p - 1) ** 2 // 4
    pred = {}
    pred[f_off] = pred.get(f_off, 0) + G // f_off
    pred[f_ax] = pred.get(f_ax, 0) + (p - 1) // 4 // f_ax
    pred[f_axb] = pred.get(f_axb, 0) + (p - 1) // 4 // f_axb
    return pred


# ---------------------------------------------------------------- main check
def run(p):
    t0 = time.time()
    n = (p * p - 1) // 4
    K = 6 * n + 64
    M = 1 << K
    psi = divpoly_odd(p, K)
    assert len(psi) == 2 * n + 1 and psi[-1] == p % M, (len(psi), psi[-1])
    assert all(psi[k] == 0 for k in range(1, len(psi), 2)), "psi_p not even"
    pinv = pow(p, -1, M)
    Ft = [psi[2 * k] * pinv % M for k in range(n + 1)]          # monic, roots t_O = x_O^2
    sgn = lambda z: z if z < M // 2 else z - M                   # noqa: E731
    Ft1 = sum(Ft) % M
    Ftm1 = sum(c * (-1) ** k for k, c in enumerate(Ft)) % M
    k1 = (2 * v2(Ft1), 2 * v2(Ftm1))       # (1+i)-adic valuations of rational integers
    # F_u(U) = F_t(U - 1)
    Fu = gshift([(c, 0) for c in Ft], (M - 1, 0), M)
    # roots rho = 4/u : P_rho(Z) = sum_k r_k 4^(n-k) Z^k, r_k = coeff of U^(n-k) in F_u
    Prho = [((Fu[n - k][0] << (2 * (n - k))) % M, (Fu[n - k][1] << (2 * (n - k))) % M) for k in range(n + 1)]
    # eta = (1+i) - rho :  P_eta(T) = P_rho((1+i) - T) = Q(T - (1+i)),  Q(T) = P_rho(-T)
    Q = [((-a) % M, (-b) % M) if k % 2 else (a, b) for k, (a, b) in enumerate(Prho)]
    Peta = gshift(Q, ((-1) % M, (-1) % M), M)
    # y = eta / 2 : P_y(T) = P_eta(2T)
    Py = [((a << k) % M, (b << k) % M) for k, (a, b) in enumerate(Peta)]
    vl = vg(Py[n])
    vmin = min(vg(z) for z in Py)
    integral = vmin >= vl
    # reduction mod (1+i) of the monic F_y = P_y / lead
    Fbar = 0
    for k, z in enumerate(Py):
        zz = div1i(z, vl, M) if vg(z) >= vl else None
        if zz is None:
            continue
        if (zz[0] + zz[1]) % 2:
            Fbar |= 1 << k
    assert Fbar >> n == 1
    g = f2_gcd(Fbar, f2_deriv(Fbar))
    sep = g == 1
    ddf = f2_ddf(Fbar) if sep else None
    pred = predicted(p)
    print('p=%d  n=%d  K1: v(F_t(1))=%d (Lemma A: 2n=%d), v(F_t(-1))=%d (3n=%d)  |  K2 y integral: %s'
          '  |  K3 F_y mod (1+i) separable: %s  |  K4 factor degrees %s, predicted %s  [%.1fs]'
          % (p, n, k1[0], 2 * n, k1[1], 3 * n, integral, sep,
             dict(sorted(ddf.items())) if ddf else '-', dict(sorted(pred.items())), time.time() - t0),
          flush=True)
    return k1 == (2 * n, 3 * n) and integral and sep and ddf == pred


def main():
    ps = [int(a) for a in sys.argv[1:]] or [17, 41]
    ok = True
    for p in ps:
        assert p % 8 == 1
        ok &= run(p)
    print('ALL OK' if ok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
