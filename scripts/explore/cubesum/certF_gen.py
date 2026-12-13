"""Fast, split certificates for x³ + y³ = p (docs/bsd_cube_frontier_model.md, 2026-12-10 section).

    python3 -I certF_gen.py KIND p OUTDIR [--d6=E] [--frac=F] [--k=K] [--budget=S] [--parts=N] [--profile]
                                          [--naive] [--stage=S] [--tel2] [--tel3=J] [--sd=S] [--cost=fit]
      --tel3=J (r1 only): the tables `TabsE3` of order J of BSDCubeApFast4 (`design3_int`, `cube_der_apartCF3/KF3`,
               steps αⱼ = ½ + 2^{−J−1}, βⱼ = ½ − 2^{−J−1}; J = 1 has the tables of --tel2);
      --sd=S (r1, with --tel2 or --tel3): scale rationals eL, eH, fL, fH at 10^−S instead of 10^−6 (the 10^−6
               rounding of fL, fH alone costs e₀^m, r^m a factor (1 ± 10^−6)^m: 0.06·I′(1) at 1129, 0.5·I′(1) at 4153);
      --rbump=K (r1, with --tel2 or --tel3): r = (a + K)/10⁸ instead of a/10⁸ (still ≥ e^{−λ₀}); at 1867 the kernel
               evaluates `pwQ r n` for a = 99935274 about 5× slower than for a ± 1, 2 (§9.9), K = 1 avoids it;
      --cost=fit: split by the re-fitted block costs of frontier/cost_fit.py (`block_cost_fit`, §9.9 of the doc:
               U/L entries cost ≈ (m/1000)^1.5, head checkpoints grow with their index) instead of `COST`;
               default off (the committed splits).
      --stage=S (r1 only): stage the kernel's evaluation of `pwQ r n` at multiples of S (BSDCubeDerStage), needed
               for heads N0 ≳ 6400 (stack overflow at 6578); default off (the committed outputs).
      --tel2 (r1 only): the second-order tables `TabsE2` of BSDCubeApFast3 (`design2_int`, `cube_der_apartCF2/KF2`):
               the loss floor of the first-order telescoping (1129, 1489, docs/bsd_cube_frontier_model.md §2.3)
               drops from ≈ 0.74·X to ≈ 0.4·X; default off (the committed outputs).
      KIND = r0  (certM_gen  --fast, p ≡ 5 mod 9, module BSDCubeCertF<p>)
             r0b (certM2_gen --fast, p ≡ 2 mod 9, module BSDCube2CertF<p>)
             r1  (der_genM   --fast, p ≡ 4, 7, 8 mod 9, module BSDCubeDerF<p>; default --frac=0.05 --k=1000000)
             r2  (der2_gen   --fast, p ≡ 1 mod 9, Λ'', module BSDCubeDer2ndF<p>)
             u   (rvz_u_gen  --fast, p ≡ 1 mod 9, route T, module BSDRVZUF<p>)

Every generator runs in its `--fast` mode (the table check `TbOKF` of `BSDCubeApFast`, compact literals of
`BSDCubeTreeLit`, noncomputable data, rank 0: the head pass in checkpoints). The monolithic text is then split by
`modsplit.split` into `<M>a` (data), `<M>b`, `<M>c`, … (heavy kernel checks, at most `--budget` estimated seconds
each, default 240) and `<M>` (assembly and axiom guards). The number of parts follows from the cost estimates
below (per-block seconds, fitted on the calibration builds of the doc), or is forced with `--parts`.

Coefficients come from frontier/fastan (identical to the generators' own, `fastan.selftest`); `--naive` uses the
generators' point counts instead. Without `--profile` the files carry no profiler options.
"""
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "frontier"))
sys.path.insert(0, os.path.join(HERE, "..", "rvz"))
import modsplit  # noqa: E402

# seconds per unit of each heavy block kind (measured: BSDCubeCertF1409 and the rank-1/2/T calibrations)
COST = {
    "htb": 0.0065,   # table entries (TbOKF)
    "hg": 0.0016,    # rank-0 head-pass terms (goT)
    "tUD": 0.006, "tLD": 0.006,   # rank-1 U/L entries (grow ~ linearly with m; mean)
    "lwFD": 0.012,   # rank-1 head checkpoint terms
    "rowD2": 0.02,   # rank-2 Tabs2 rows
    "gpU": 0.002,    # route-T pass terms
}


def block_cost(b):
    nm = b["name"] or ""
    base = re.sub(r"F?\d+(_\d+)?$", "", nm)
    for key, c in COST.items():
        if base.startswith(key) or base.startswith("hg"):
            m = re.search(r"[mi] < (\d+)", b["text"]) or re.search(r"\.tr (\d+) \d+ ", b["text"]) or \
                re.search(r"\) (\d+) \(", b["text"])
            n = int(m.group(1)) if m else 1000
            return (COST["hg"] if base.startswith("hg") else c) * n
    return 5.0


# re-fit on the measured rank-1 parts (frontier/cost_fit.py, gamma = 1.5; docs/bsd_cube_frontier_model.md §9.9):
# part ≈ 10.9 s + Σ_blocks; U/L entry m: 0.00089·(m/1000)^1.5 (first order), 0.00128·(m/1000)^1.5 (tel2, tel3);
# table entry 0.0077; head checkpoint i: 0.182·i
COST_FIT = dict(part=10.9, ul1=0.00089, ul2=0.00128, htb=0.0077, lwi=0.182, gamma=1.5)


def block_cost_fit(b):
    """Estimated seconds of one heavy block, from `COST_FIT` (rank 1 only: U/L chunks, table, head checkpoints)."""
    import cost_fit
    f = cost_fit.features(b["text"], COST_FIT["gamma"])
    c = COST_FIT
    t = c["ul1"] * f[2] + c["ul2"] * f[3] + c["htb"] * f[4] + c["lwi"] * f[6]
    return t if t > 0 else block_cost(b)


def design1_int(p, N0, k=10000, Dr=10 ** 8, a_all=None):
    """`der_gen.design` with the same output, the tables U, L by integer floor/ceil instead of `Fraction`s
    (the exact powers rᵐ make the `Fraction` version cubic in N0: minutes at N0 ≈ 6000)."""
    import der_gen as g
    from fractions import Fraction as F
    N, eL, eH, fL, fH, Ki = g.scale(p)
    q0 = g.BLO * fL
    assert 2 * g.bound(q0) <= g.K
    lo = g.tay(q0, g.K) - g.tm(F(g.bound(q0)), g.K)
    a = math.ceil(Dr / lo) + 1
    b = Dr - a - 1
    assert a + b + 1 == Dr and 1 <= F(a, Dr) * lo
    x = g.QBU * fH
    assert 2 * g.bound(x) <= g.K
    hi = g.tay(x, g.K) + g.tm(F(g.bound(x)), g.K)
    e0 = F(math.floor(Dr / hi) - 1, Dr)
    assert e0 * hi <= 1 and e0 >= 0
    e0n = e0.numerator * (Dr // e0.denominator)   # e0 = e0n / Dr
    c = g.IQ * eH                                 # Um(m) = c / (m + 1)
    cn, cd = c.numerator, c.denominator
    D, M, k1 = g.D, N0, k + 1
    pa, pe, pd = [1], [1], [1]
    for _ in range(M + 3):
        pa.append(pa[-1] * a)
        pe.append(pe[-1] * e0n)
        pd.append(pd[-1] * Dr)
    cdiv = lambda n, d: -((-n) // d)  # noqa: E731
    U = [0] * (M + 1)
    L = [0] * (M + 1)
    U[M] = cdiv(cn * pa[M + 1] * D, cd * (M + 1) * pd[M + 1])
    for m in range(M - 1, -1, -1):
        U[m] = U[m + 1] + cdiv(D * pa[m + 1] * (k1 * cd * (m + 1) + cn), (m + 1) ** 2 * k1 * cd * pd[m + 1])
        L[m] = L[m + 1] + (D * (pe[m + 2] * k1 * cd * (m + 2) - cn * pa[m + 2])) // ((m + 2) ** 2 * k1 * cd * pd[m + 2])
    A = (a_all or g.an_table(p, N0 + 2))[1:N0 + 2]
    Um = lambda m: c * F(1, m + 1)  # noqa: E731
    iLo = lambda m: g.ILO * (eL * F(1, m + 1))  # noqa: E731

    def hd(m):
        t = A[m]
        return t * (Um(m) * F(U[m], D)) if t < 0 else t * (iLo(m) * F(L[m], D))
    Lw = hd(0)
    for m in range(1, N0 + 1):
        if A[m] != 0:
            Lw += hd(m)
    Kt = F(a + b + 1, b + 1)
    At = g.BT * (g.IQ * eH) * Um(N0 + 1)
    Cc = Lw - Kt * At * F(pa[N0 + 2], pd[N0 + 2])
    return dict(p=p, N=N, eL=eL, eH=eH, fL=fL, fH=fH, Ki=Ki, a=a, b=b, e0=e0, k=k, M=M, N0=N0, U=U, L=L, A=A,
                Lw=Lw, Cc=Cc)


def design2_int(p, N0, k=10000, Dr=10 ** 8, a_all=None):
    """`design1_int` with the second-order steps of BSDCubeApFast3 (`PU2`, `PL2`): with `h = 1/(m+1)`,
    `h' = 1/(m+2)`, `ε = 1/(k+1)`, `c = 0.90033·eH` (`UmE g m = c/(m+1)`), `q0 = 1.1106·fL`:
        U[m] = U[m+1] + ¾h(r^{m+1} + εc h r^{m+1}) + ¼h'(r^{m+2} + εc h' r^{m+2})        (rounded up),
        L[m] = L[m+1] + h'Y + ¼h'(q0 e0^{m+2} + (1 − ε)h'Y),  Y = e0^{m+2} − εc h' r^{m+2}  (rounded down),
    at denominator D = 10¹², in exact integers."""
    import der_gen as g
    from fractions import Fraction as F
    N, eL, eH, fL, fH, Ki = g.scale(p)
    q0 = g.BLO * fL
    assert 2 * g.bound(q0) <= g.K
    lo = g.tay(q0, g.K) - g.tm(F(g.bound(q0)), g.K)
    a = math.ceil(Dr / lo) + 1
    b = Dr - a - 1
    assert a + b + 1 == Dr and 1 <= F(a, Dr) * lo
    x = g.QBU * fH
    assert 2 * g.bound(x) <= g.K
    hi = g.tay(x, g.K) + g.tm(F(g.bound(x)), g.K)
    e0 = F(math.floor(Dr / hi) - 1, Dr)
    assert e0 * hi <= 1 and e0 >= 0
    e0n = e0.numerator * (Dr // e0.denominator)   # e0 = e0n / Dr
    c = g.IQ * eH                                 # Um(m) = c / (m + 1)
    cn, cd = c.numerator, c.denominator
    qn, qd = q0.numerator, q0.denominator
    D, M, k1 = g.D, N0, k + 1
    pa, pe, pd = [1], [1], [1]
    for _ in range(M + 3):
        pa.append(pa[-1] * a)
        pe.append(pe[-1] * e0n)
        pd.append(pd[-1] * Dr)
    cdiv = lambda n, d: -((-n) // d)  # noqa: E731
    U = [0] * (M + 1)
    L = [0] * (M + 1)
    U[M] = cdiv(cn * pa[M + 1] * D, cd * (M + 1) * pd[M + 1])
    for m in range(M - 1, -1, -1):
        m1, m2 = m + 1, m + 2
        nU = (3 * pa[m1] * Dr * (k1 * cd * m1 + cn) * m2 * m2 + pa[m2] * (k1 * cd * m2 + cn) * m1 * m1)
        U[m] = U[m + 1] + cdiv(D * nU, 4 * m1 * m1 * m2 * m2 * k1 * cd * pd[m2])
        Yn = pe[m2] * m2 * k1 * cd - cn * pa[m2]
        nL = Yn * 4 * m2 * k1 * qd + qn * pe[m2] * m2 * m2 * k1 * k1 * cd + (k1 - 1) * Yn * qd
        L[m] = L[m + 1] + (D * nL) // (4 * pd[m2] * m2 ** 3 * k1 * k1 * cd * qd)
    A = (a_all or g.an_table(p, N0 + 2))[1:N0 + 2]
    Um = lambda m: c * F(1, m + 1)  # noqa: E731
    iLo = lambda m: g.ILO * (eL * F(1, m + 1))  # noqa: E731

    def hd(m):
        t = A[m]
        return t * (Um(m) * F(U[m], D)) if t < 0 else t * (iLo(m) * F(L[m], D))
    Lw = hd(0)
    for m in range(1, N0 + 1):
        if A[m] != 0:
            Lw += hd(m)
    Kt = F(a + b + 1, b + 1)
    At = g.BT * (g.IQ * eH) * Um(N0 + 1)
    Cc = Lw - Kt * At * F(pa[N0 + 2], pd[N0 + 2])
    return dict(p=p, N=N, eL=eL, eH=eH, fL=fL, fH=fH, Ki=Ki, a=a, b=b, e0=e0, k=k, M=M, N0=N0, U=U, L=L, A=A,
                Lw=Lw, Cc=Cc, tel2=True)


def design3_int(p, N0, k=10000, Dr=10 ** 8, a_all=None, j=1, D6=10 ** 6, abump=0):
    """`design2_int` with the steps of order `j` of BSDCubeApFast4 (`PU3`, `PL3`): αⱼ = (2ʲ + 1)/2ʲ⁺¹,
    βⱼ = (2ʲ − 1)/2ʲ⁺¹ in place of ¾, ¼ (`j = 1` gives the tables of `design2_int`), scale rationals at 1/D6:
        U[m] = U[m+1] + αⱼh(r^{m+1} + εc h r^{m+1}) + βⱼh'(r^{m+2} + εc h' r^{m+2})        (rounded up),
        L[m] = L[m+1] + h'Y + βⱼh'(q0 e0^{m+2} + (1 − ε)h'Y),  Y = e0^{m+2} − εc h' r^{m+2}  (rounded down)."""
    import der_gen as g
    from fractions import Fraction as F
    N, eL, eH, fL, fH, Ki = g.scale(p, D6)
    q0 = g.BLO * fL
    assert 2 * g.bound(q0) <= g.K
    lo = g.tay(q0, g.K) - g.tm(F(g.bound(q0)), g.K)
    a = math.ceil(Dr / lo) + 1 + abump   # abump > 0: a larger r, still ≥ e^{−λ₀} (§9.9: the kernel is slow on some a)
    b = Dr - a - 1
    assert a + b + 1 == Dr and 1 <= F(a, Dr) * lo
    x = g.QBU * fH
    assert 2 * g.bound(x) <= g.K
    hi = g.tay(x, g.K) + g.tm(F(g.bound(x)), g.K)
    e0 = F(math.floor(Dr / hi) - 1, Dr)
    assert e0 * hi <= 1 and e0 >= 0
    e0n = e0.numerator * (Dr // e0.denominator)   # e0 = e0n / Dr
    c = g.IQ * eH                                 # Um(m) = c / (m + 1)
    cn, cd = c.numerator, c.denominator
    qn, qd = q0.numerator, q0.denominator
    An, Bn, P2 = 2 ** j + 1, 2 ** j - 1, 2 ** (j + 1)
    D, M, k1 = g.D, N0, k + 1
    pa, pe, pd = [1], [1], [1]
    for _ in range(M + 3):
        pa.append(pa[-1] * a)
        pe.append(pe[-1] * e0n)
        pd.append(pd[-1] * Dr)
    cdiv = lambda n, d: -((-n) // d)  # noqa: E731
    U = [0] * (M + 1)
    L = [0] * (M + 1)
    U[M] = cdiv(cn * pa[M + 1] * D, cd * (M + 1) * pd[M + 1])
    for m in range(M - 1, -1, -1):
        m1, m2 = m + 1, m + 2
        nU = (An * pa[m1] * Dr * (k1 * cd * m1 + cn) * m2 * m2 + Bn * pa[m2] * (k1 * cd * m2 + cn) * m1 * m1)
        U[m] = U[m + 1] + cdiv(D * nU, P2 * m1 * m1 * m2 * m2 * k1 * cd * pd[m2])
        Yn = pe[m2] * m2 * k1 * cd - cn * pa[m2]
        nL = Yn * P2 * m2 * k1 * qd + Bn * (qn * pe[m2] * m2 * m2 * k1 * k1 * cd + (k1 - 1) * Yn * qd)
        L[m] = L[m + 1] + (D * nL) // (P2 * pd[m2] * m2 ** 3 * k1 * k1 * cd * qd)
    A = (a_all or g.an_table(p, N0 + 2))[1:N0 + 2]
    Um = lambda m: c * F(1, m + 1)  # noqa: E731
    iLo = lambda m: g.ILO * (eL * F(1, m + 1))  # noqa: E731

    def hd(m):
        t = A[m]
        return t * (Um(m) * F(U[m], D)) if t < 0 else t * (iLo(m) * F(L[m], D))
    Lw = hd(0)
    for m in range(1, N0 + 1):
        if A[m] != 0:
            Lw += hd(m)
    Kt = F(a + b + 1, b + 1)
    At = g.BT * (g.IQ * eH) * Um(N0 + 1)
    Cc = Lw - Kt * At * F(pa[N0 + 2], pd[N0 + 2])
    return dict(p=p, N=N, eL=eL, eH=eH, fL=fL, fH=fH, Ki=Ki, a=a, b=b, e0=e0, k=k, M=M, N0=N0, U=U, L=L, A=A,
                Lw=Lw, Cc=Cc, tel3=j)


def check_tel3(d, upto=40):
    """Exact `Fraction` check of `PU3`, `PL3` (as the Lean statements) for the first `upto` entries."""
    import der_gen as g
    from fractions import Fraction as F
    D, k1, r, e0, j = g.D, d["k"] + 1, F(d["a"], d["a"] + d["b"] + 1), d["e0"], d["tel3"]
    al, be = F(2 ** j + 1, 2 ** (j + 1)), F(2 ** j - 1, 2 ** (j + 1))
    eps, q0 = F(1, k1), g.BLO * d["fL"]
    Um = lambda m: g.IQ * (d["eH"] * F(1, m + 1))  # noqa: E731
    U = [F(u, D) for u in d["U"]]
    L = [F(x, D) for x in d["L"]]
    for m in list(range(min(upto, d["M"]))) + list(range(max(0, d["M"] - upto), d["M"])):
        h, h2 = F(1, m + 1), F(1, m + 2)
        assert U[m + 1] + al * (h * (r ** (m + 1) + eps * (Um(m) * r ** (m + 1)))) + \
            be * (h2 * (r ** (m + 2) + eps * (Um(m + 1) * r ** (m + 2)))) <= U[m], m
        Y = e0 ** (m + 2) + -(eps * (Um(m + 1) * r ** (m + 2)))
        assert L[m] <= L[m + 1] + h2 * Y + be * (h2 * (q0 * e0 ** (m + 2) + (1 - eps) * (h2 * Y))), m
    return True


def check_tel2(d, upto=40):
    """Exact `Fraction` check of `PU2`, `PL2` (as the Lean statements) for the first `upto` entries."""
    import der_gen as g
    from fractions import Fraction as F
    D, k1, r, e0 = g.D, d["k"] + 1, F(d["a"], d["a"] + d["b"] + 1), d["e0"]
    eps, q0 = F(1, k1), g.BLO * d["fL"]
    Um = lambda m: g.IQ * (d["eH"] * F(1, m + 1))  # noqa: E731
    U = [F(u, D) for u in d["U"]]
    L = [F(x, D) for x in d["L"]]
    for m in range(min(upto, d["M"])):
        h, h2 = F(1, m + 1), F(1, m + 2)
        assert U[m + 1] + F(3, 4) * (h * (r ** (m + 1) + eps * (Um(m) * r ** (m + 1)))) + \
            F(1, 4) * (h2 * (r ** (m + 2) + eps * (Um(m + 1) * r ** (m + 2)))) <= U[m], m
        Y = e0 ** (m + 2) + -(eps * (Um(m + 1) * r ** (m + 2)))
        assert L[m] <= L[m + 1] + h2 * Y + F(1, 4) * (h2 * (q0 * e0 ** (m + 2) + (1 - eps) * (h2 * Y))), m
    return True


def generate(kind, p, flags):
    import fastan
    X = fastan.scaleX(p)
    naive = "--naive" in flags
    T = None if naive else fastan.Tables(int(45 * X) + 4 * p + 2000)
    fl = [a for a in flags if a.startswith("--d6=") or a.startswith("--frac=") or a.startswith("--k=")]
    if kind in ("r0", "r0b"):
        import cert_gen
        g = __import__("certM_gen" if kind == "r0" else "certM2_gen")
        if T is not None:
            g.cg.an_table = lambda q, m: T.an(q, m)
        d6 = [int(a.split("=")[1]) for a in fl if a.startswith("--d6=")]
        d = g.design(p, D6=10 ** (d6[0] if d6 else 9))
        d["flags"] = " --fast --d6=" + str(d6[0] if d6 else 9)
        txt = g.lean_file(d, fast=True)
        name = f"BSDCubeCertF{p}" if kind == "r0" else f"BSDCube2CertF{p}"
        info = f"N0={d['N0']} T={d['T']}"
        del cert_gen
    elif kind == "r1":
        import der_gen
        import der_genM
        frac = [float(a.split("=")[1]) for a in fl if a.startswith("--frac=")]
        kk = [int(a.split("=")[1]) for a in fl if a.startswith("--k=")]
        frac, kk = (frac[0] if frac else 0.05), (kk[0] if kk else 10 ** 6)
        if T is not None:
            der_gen.an_table = lambda q, m: T.an(q, m)
            a = T.an(p, int(30 * X) + 10)
            _, L1, _, _ = fastan.lam_values(p, a)
            der_gen.deriv_values = lambda q: (None, L1 / 2)
        tel2 = "--tel2" in flags
        tel3 = [int(a.split("=")[1]) for a in flags if a.startswith("--tel3=")]
        sd = [int(a.split("=")[1]) for a in flags if a.startswith("--sd=")]
        der_gen.design = design2_int if tel2 else design1_int  # design1_int: same output as der_gen (103, 499)
        rb = [int(a.split("=")[1]) for a in flags if a.startswith("--rbump=")]
        if tel3 or sd or rb:
            import functools
            der_gen.design = functools.partial(design3_int, j=tel3[0] if tel3 else 1, D6=10 ** (sd[0] if sd else 6),
                                               abump=rb[0] if rb else 0)
            assert tel2 or tel3, "--sd, --rbump need --tel2 or --tel3"
        d = der_gen.plan(p, frac=frac, k=kk)
        d["flags"] = f" --fast --frac={frac} --k={kk}"
        if tel3:
            assert check_tel3(d)
            d["flags"] += f" --tel3={tel3[0]}"
        elif tel2:
            if sd or rb:
                d["tel2"] = True
                del d["tel3"]
            assert check_tel2(d)
            d["flags"] += " --tel2"
        if sd:
            d["flags"] += f" --sd={sd[0]}"
        if rb:
            d["flags"] += f" --rbump={rb[0]}"
        st = [int(a.split("=")[1]) for a in flags if a.startswith("--stage=")]
        if st:
            d["stage"] = st[0]
            d["flags"] += f" --stage={st[0]}"
        txt = der_genM.lean_file(d, fast=True)
        name = f"BSDCubeDerF{p}"
        info = f"N0={d['N0']} Cc={float(d['Cc']):.4f} I1={d['I1']:.4f} T={d['T']}"
    elif kind == "r2":
        import der2_gen
        if T is not None:
            a = T.an(p, int(16 * X * 2 * math.pi / math.sqrt(27) / p * p) + 10)
            L0, L1, L2, _ = fastan.lam_values(p, a)
            der2_gen.an_table = lambda q, m: T.an(q, m)
            der2_gen.values = lambda q, an=None: dict(I2=L2 / 2, L2=L2 / X, L1=L0 / X)
        d = der2_gen.plan(p)
        txt = der2_gen.lean_file(d, fast=True)
        name = f"BSDCubeDer2ndF{p}"
        info = f"N0={d['N0']} Cc={float(d['Cc']):.4f} T={d['T']}"
    elif kind == "u":
        import rvz_u_gen
        if T is not None:
            rvz_u_gen.an_list = lambda q, m: T.an(q, m)
        sc, an, M = rvz_u_gen.plan(p)
        txt, inf = rvz_u_gen.lean_file(p, sc, an, M, fast=True)
        name = f"BSDRVZUF{p}"
        info = f"M={M} {inf}"
    else:
        raise SystemExit("unknown kind")
    return name, txt, info


EXTRA = {"r0": (), "r0b": (), "r1": (), "r2": (), "u": ()}


def main():
    kind, p, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    flags = sys.argv[4:]
    name, txt, info = generate(kind, p, flags)
    budget = [float(a.split("=")[1]) for a in flags if a.startswith("--budget=")]
    parts = [int(a.split("=")[1]) for a in flags if a.startswith("--parts=")]
    extra = ()
    if kind == "r2":
        extra = (f"CcD2F{p}_ge",)
    cost = block_cost_fit if "--cost=fit" in flags else block_cost
    mods, sinfo = modsplit.split(txt, name, cost=cost, budget=budget[0] if budget else 240,
                                 parts=parts[0] if parts else None, extra=extra)
    if "--profile" in flags:
        import gen
        mods = {k: gen.add_profile(v) for k, v in mods.items()}
    modsplit.write(mods, outdir)
    est = ", ".join(f"{x:.0f}" for x in sinfo["est"])
    print(f"{kind} p={p} {info} -> {name}: {sinfo['parts']} parts (est. s: {est}), "
          f"{sinfo['heavy']} heavy blocks; modules {' '.join(mods)}")


if __name__ == "__main__":
    main()
