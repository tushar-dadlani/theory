"""Step 3 of docs/cube_l1_mod3_probe.md (exact side): the 3-adic lemma behind the termwise collapse.

Model: A : y^2 = 4x^3 - 1 (lattice Omega*O), scaled to  Y^2 = X^3 - 16,  X = 4x = 4 wp, Y = 4y.
Claim (Kezuka-Li Lemma 2.6 in the form used here; MEASURED below for every n <= NMAX prime to 3):
    every root X of the n-division polynomial f_n (n prime to 3) satisfies  v_3(X^3 - 16) >= 4/3,
equivalently  w := (wp^3 - 1)/3 = (X^3 - 64)/192  is a 3-adic unit with  w = -1/4 = 2 (mod 3^{1/3}),
the value at the 2-torsion points (X^3 = 16).  Hence every term h(wp(b)) = 3 wp^k/(wp^3 - 1) = wp^k / w of the
collapsed sum (hecke.py) is = -4 = 2 (mod 3^{1/3}), and S_D = #B0 * 2 (mod 3^{1/3}).

Since g2 = 0, f_n(X) = X^r Phi_n(X^3); we test the 3-adic Newton polygon of Psi_n(t) = Phi_n(16 + t): all its root
valuations (= -slopes) must be >= 4/3.  Division polynomials f_n = psi_n (n odd), psi_n/(2Y) (n even) by the
division-free recursion, coefficients mod 3^K with K large enough to see the whole polygon (Kronecker products).

Uniform proof of the claim (valuation dynamics; the identity is checked exactly in `dynamics_check`):
  [sqrt(-3)] acts on X by  phi(X) = -(X^3 - 64)/(3 X^2)  (numerically checked: wp(sqrt(-3) z) = -(wp^3 - 1)/(3 wp^2)),
  and permutes the nonzero n-torsion for 3 not dividing n.  With X^3 = 16 + e:
      phi(X)^3 - 16 = -(20736 e + 288 e^2 + e^3) / (27 X^6)          (20736 = 2^8 3^4, 288 = 2^5 3^2).
  If v(X) = 0 and s = v(e): s < 2 => s' = 3s - 3;  s > 2 => s' = s + 1;  s = 2 => s' >= 3.  v(X) != 0 => v drops
  without bound.  On a finite periodic orbit the valuation can neither strictly decrease nor strictly increase
  forever, so s = 3/2 at every point of the orbit (e = 0 only on the 2-torsion).  `dynamics_check` also verifies
  that phi maps the root set of f_n into itself (f_n | numerator of f_n o phi) for small n.

Run: python3 -I exact3.py [NMAX=50]
"""
import sys
from fractions import Fraction as Fr

B = -16


def pmul(a, b, mod):
    """product of coefficient lists mod `mod` via Kronecker substitution."""
    if not a or not b:
        return []
    bits = 2 * mod.bit_length() + max(len(a), len(b)).bit_length() + 1
    A = sum(c << (bits * i) for i, c in enumerate(a))
    Bn = sum(c << (bits * i) for i, c in enumerate(b))
    C = A * Bn
    out, mask = [], (1 << bits) - 1
    n = len(a) + len(b) - 1
    for _ in range(n):
        out.append((C & mask) % mod)
        C >>= bits
    return out


def padd(a, b, mod, s=1):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0)) % mod for i in range(n)]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def divpolys(n, mod):
    F = [(-4 * 16) % mod, 0, 0, 4]          # 4(X^3 + B), B = -16 -> 4X^3 - 64
    F2 = pmul(F, F, mod)
    memo = {0: [], 1: [1], 2: [1], 3: [0, (12 * B) % mod, 0, 0, 3],
            4: [(-16 * B * B) % mod, 0, 0, (40 * B) % mod, 0, 0, 2]}

    def f(k):
        if k in memo:
            return memo[k]
        m = k // 2
        if k % 2 == 0:
            t = padd(pmul(f(m + 2), pmul(f(m - 1), f(m - 1), mod), mod),
                     pmul(f(m - 2), pmul(f(m + 1), f(m + 1), mod), mod), mod, -1)
            r = pmul(f(m), t, mod)
        else:
            a = pmul(f(m + 2), pmul(f(m), pmul(f(m), f(m), mod), mod), mod)
            b = pmul(f(m - 1), pmul(f(m + 1), pmul(f(m + 1), f(m + 1), mod), mod), mod)
            if m % 2 == 0:
                a = pmul(F2, a, mod)
            else:
                b = pmul(F2, b, mod)
            r = padd(a, b, mod, -1)
        memo[k] = trim(r)
        return memo[k]
    return f(n)


def v3(c, K):
    if c == 0:
        return K
    k = 0
    while c % 3 == 0:
        c //= 3
        k += 1
    return k


def taylor_shift(c, s, mod):
    """coefficients of P(s + t) from those of P(t)."""
    c = list(c)
    n = len(c)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            c[j] = (c[j] + s * c[j + 1]) % mod
    return c


def newton_root_vals(vals):
    """lower convex hull of (j, v_j); returns list of (root valuation, multiplicity)."""
    pts = [(j, v) for j, v in enumerate(vals)]
    hull = []
    for P in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (P[0] - x1) >= (P[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(P)
    return [(Fr(y1 - y2, x2 - x1), x2 - x1) for (x1, y1), (x2, y2) in zip(hull, hull[1:])]


def selftest():
    # exact integers (mod huge) for n = 5: f_5(4 wp(Omega/5)) = 0 numerically
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "rvz"))
    from rvzlib import wp_O, _pt, OMEGA1
    mod = 10 ** 400
    for n in (4, 5, 7):
        c = [x if x <= mod // 2 else x - mod for x in divpolys(n, mod)]
        assert len(c) - 1 == ((n * n - 1) // 2 if n % 2 else (n * n - 4) // 2) and c[-1] == (n if n % 2 else n // 2), (n, len(c), c[-1])
        X = 4 * wp_O(_pt(1 / n, 0.0)) / (3 * OMEGA1 ** 2)
        val = sum(ci * X ** i for i, ci in enumerate(c))
        scale = sum(abs(ci) * abs(X) ** i for i, ci in enumerate(c))
        assert abs(val) < 1e-12 * scale, (n, val, scale)
    print("selftest ok (degrees, leading coefficients, f_n(4 wp(Omega/n)) = 0 for n = 4, 5, 7)")


def dynamics_check(nmax=14, q=1000003):
    import random
    rnd = random.Random(1)
    for _ in range(200):
        X = Fr(rnd.randint(-10 ** 6, 10 ** 6), rnd.randint(1, 10 ** 6)) or Fr(1)
        e = X ** 3 - 16
        Xp = -(X ** 3 - 64) / (3 * X * X)
        assert Xp ** 3 - 16 == -(20736 * e + 288 * e * e + e ** 3) / (27 * X ** 6)
    # phi permutes the roots of f_n: f_n(X) divides (3X^2)^deg f_n(phi(X)) (mod a large prime q)
    for n in range(4, nmax + 1):
        if n % 3 == 0:
            continue
        f = divpolys(n, q)
        deg = len(f) - 1
        num = [(-x) % q for x in [-64 % q, 0, 0, 1]]          # -(X^3 - 64)
        den = [0, 0, 3]                                        # 3 X^2
        # sum_i f_i num^i den^(deg - i)
        tot, npow = [], [1]
        dpows = [[1]]
        for _ in range(deg):
            dpows.append(pmul(dpows[-1], den, q))
        for i, c in enumerate(f):
            if c:
                tot = padd(tot, [c * t % q for t in pmul(npow, dpows[deg - i], q)], q)
            npow = pmul(npow, num, q)
        r = trim(list(tot))
        inv = pow(f[-1], q - 2, q)
        while len(r) >= len(f):
            k = r[-1] * inv % q
            sh = len(r) - len(f)
            for j, c in enumerate(f):
                r[sh + j] = (r[sh + j] - k * c) % q
            trim(r)
        assert not r, n
    print(f"dynamics_check ok: e' identity on 200 random rationals; f_n | f_n o phi (mod {q}) for n <= {nmax}, 3 not dividing n")


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    selftest()
    dynamics_check()
    worst = None
    for n in range(2, NMAX + 1):
        if n % 3 == 0:
            continue
        deg = (n * n - 1) // 2 if n % 2 else (n * n - 4) // 2
        d = deg // 3
        K = 2 * d + 40
        mod = 3 ** K
        c = divpolys(n, mod)
        r = deg - 3 * d
        assert all(c[i] == 0 for i in range(len(c)) if (i - r) % 3 != 0), n
        phi = [c[r + 3 * i] for i in range(d + 1)]
        if d == 0:
            print(f"n={n:3d}: no roots off the 2-torsion"); continue
        psi = taylor_shift(phi, 16, mod)                 # Phi(16 + t)
        vals = [v3(x, K) for x in psi]
        assert vals[-1] == 0, "leading coefficient must be a 3-unit"
        assert min(vals[:-1]) < K - 5, "precision"
        rv = newton_root_vals(vals)
        lo = min(v for v, _ in rv)
        # also v_3(X^3 - 64): Phi(64 + t)
        rv64 = newton_root_vals([v3(x, K) for x in taylor_shift(phi, 64, mod)])
        ok = lo >= Fr(4, 3) and all(v == 1 for v, _ in rv64)
        worst = lo if worst is None else min(worst, lo)
        print(f"n={n:3d}: deg Phi={d:4d}  v3(X^3-16) root valuations {sorted(set(str(v) for v, _ in rv))}  "
              f"v3(X^3-64): {sorted(set(str(v) for v, _ in rv64))}  {'OK' if ok else 'FAIL'}")
    print("min v3(X^3 - 16) over all roots tested:", worst)


if __name__ == "__main__":
    main()
