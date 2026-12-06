"""EdsRoot probe (docs/paircong_edsroot_probe.md): numeric + exact checks, plain Python.

1. The x-only EDS `edsW B f3 f4 n` of E : y^2 = x^3 - x (B = 4x^3 - 4x, f3 = 3x^4 - 6x^2 - 1,
   f4 = 2(x^6 - 5x^4 - 5x^2 + 1)), with the doubling recursion of HeckeC3EdsRoot.edsW:
   degree (n^2-1)/2 (odd n), leading coefficient n.
2. Route C's X(z) = (th3/th1)^2(pi z) at tau = i (q = e^{-pi}):
   - addition law  th3(0)^4 X(z+w)X(z-w) XD..: checked in value form;
   - T1:  th3(0)^2 th1(a+b) th1(a-b) = th1(a)^2 th3(b)^2 - th3(a)^2 th1(b)^2;
   - the normalised sequence H_n = th3(0)^{-1} (th3(0)/th1(a))^{n^2} th1(n a), a = pi z, equals
     f_n(x0) (n odd) and H_2 f_n(x0) (n even), with H_2^2 = B(x0);
   - hence f_p(X((A+Bi)/p)) = 0.
3. The H_4 initial value from T1 at (3a, a) and xadd_N at (2z, z).
"""
import cmath, math

# ---------------- integer polynomials (low degree first)
def padd(a, b):
    n = max(len(a), len(b)); r = [0] * n
    for i, c in enumerate(a): r[i] += c
    for i, c in enumerate(b): r[i] += c
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def pneg(a): return [-c for c in a]
def psub(a, b): return padd(a, pneg(b))
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        if c:
            for j, d in enumerate(b): r[i + j] += c * d
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def ppow(a, k):
    r = [1]
    for _ in range(k): r = pmul(r, a)
    return r
def pev(a, x):
    s = 0
    for c in reversed(a): s = s * x + c
    return s

B = [0, -4, 0, 4]
F3 = [-1, 0, -6, 0, 3]
F4 = [2, 0, -10, 0, -10, 0, 2]

def eds(N, Bv=B, f3=F3, f4=F4, mul=pmul, sub=psub, one=[1], zero=[0]):
    f = [zero, one, one, f3, f4]
    B2 = mul(Bv, Bv)
    for n in range(5, N + 1):
        if n % 2 == 1:
            m = (n - 1) // 2
            t1 = mul(f[m + 2], mul(f[m], mul(f[m], f[m])))
            t2 = mul(f[m - 1], mul(f[m + 1], mul(f[m + 1], f[m + 1])))
            if m % 2 == 0: t1 = mul(B2, t1)
            else: t2 = mul(B2, t2)
            f.append(sub(t1, t2))
        else:
            m = n // 2
            f.append(mul(f[m], sub(mul(f[m + 2], mul(f[m - 1], f[m - 1])),
                                   mul(f[m - 2], mul(f[m + 1], f[m + 1])))))
    return f

# ---------------- theta at q = e^{-pi}
Q = math.exp(-math.pi)
def th1(z):
    return 2 * sum((-1) ** n * Q ** ((n + 0.5) ** 2) * cmath.sin((2 * n + 1) * z) for n in range(0, 12))
def th3(z):
    return 1 + 2 * sum(Q ** (n * n) * cmath.cos(2 * n * z) for n in range(1, 12))
T0 = th3(0)
def X(z): return (th3(math.pi * z) / th1(math.pi * z)) ** 2

def main():
    f = eds(13)
    for n in range(1, 14):
        d = len(f[n]) - 1
        exp_d = (n * n - 1) // 2 if n % 2 else (n * n - 4) // 2
        print(f"n={n:2d} deg={d:3d} expected={exp_d:3d} lc={f[n][-1]}")
        assert d == exp_d
        if n % 2: assert f[n][-1] == n
    # T1
    a, b = 0.31 + 0.17j, 0.11 - 0.23j
    lhs = T0 ** 2 * th1(a + b) * th1(a - b)
    rhs = th1(a) ** 2 * th3(b) ** 2 - th3(a) ** 2 * th1(b) ** 2
    print("T1 residual", abs(lhs - rhs))
    # addition law (value form)
    z, w = 0.13 + 0.29j, 0.21 + 0.05j
    print("xadd residual", abs(X(z + w) * X(z - w) * (X(z) - X(w)) ** 2 - (X(z) * X(w) + 1) ** 2))
    # H_n vs f_n
    for p in (5, 7, 11, 13):
        for (A, Bq) in ((1, 0), (1, 2), (2, 3)):
            zz = (A + 1j * Bq) / p
            al = math.pi * zz
            x0 = X(zz)
            H = lambda n: (T0 / th1(al)) ** (n * n) * th1(n * al) / T0
            H2 = H(2)
            err = 0
            for n in range(1, p + 1):
                pred = pev(f[n], x0) * (H2 if n % 2 == 0 else 1)
                err = max(err, abs(H(n) - pred) / max(1, abs(pred)))
            print(f"p={p} z=({A}+{Bq}i)/p  |H2^2-B|={abs(H2**2 - pev(B, x0)):.2e}  max rel |H_n - f_n|={err:.2e}"
                  f"  |f_p(x0)|/|f_p|_scale={abs(pev(f[p], x0)) / max(abs(pev(f[p - 2], x0)), 1):.2e}")
    # H_4 initial value: t0^2 g4 g2 = g3^2 k1^2 - k3^2 g1^2, t0^4 k3^2 k1^2 = (k2^2 k1^2 + g2^2 g1^2)^2
    al = math.pi * (0.17 + 0.09j)
    g = lambda n: th1(n * al); k = lambda n: th3(n * al)
    print("H4 eq1", abs(T0 ** 2 * g(4) * g(2) - (g(3) ** 2 * k(1) ** 2 - k(3) ** 2 * g(1) ** 2)))
    print("H4 eq2", abs(T0 ** 4 * k(3) ** 2 * k(1) ** 2 - (k(2) ** 2 * k(1) ** 2 + g(2) ** 2 * g(1) ** 2) ** 2))
    print("dup N", abs(T0 ** 6 * k(2) ** 2 - (k(1) ** 4 + g(1) ** 4) ** 2))
    print("dup D", abs(T0 ** 6 * g(2) ** 2 - 4 * k(1) ** 2 * g(1) ** 2 * (k(1) ** 4 - g(1) ** 4)))

if __name__ == "__main__":
    main()
