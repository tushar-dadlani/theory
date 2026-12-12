"""Rank-1 loss floor Cc/I′(1) for the telescoping steps of BSDCubeApFast3/4 (docs/bsd_cube_frontier_model.md §9.8, §9.9).

The tables `U ≥ Tₘ(ε)`, `L ≤ Tₘ(−ε)` are telescoped along λₘ = (m+1)/X with the step pair (α, β):
    upper  e^{−a} − e^{−b} ≤ (b − a)(α e^{−a} + (1 − α) e^{−b}),       α ∈ [½, 1]
    lower  e^{−a} − e^{−b} ≥ e^{−b}((b − a) + β (b − a)²),               β ∈ [0, ½]
    U[m] = U[m+1] + α h (r^{m+1} + ε c h r^{m+1}) + (1−α) h′ (r^{m+2} + ε c h′ r^{m+2}),
    L[m] = L[m+1] + h′Y + β h′(q₀ e₀^{m+2} + (1 − ε) h′ Y),  Y = e₀^{m+2} − ε c h′ r^{m+2}
(h = 1/(m+1), h′ = 1/(m+2), c = 0.90033·X). (α, β) = (1, 0) is BSDCubeApFast (`telUE`/`telLE`), (¾, ¼) is
BSDCubeApFast3 (`TabsE2`), and the dyadic AM-GM family of BSDCubeApFast4 is
    αⱼ = ½ + 2^{−j−1},  βⱼ = ½ − 2^{−j−1}       (j = 0: first order, j = 1: ApFast3, j → ∞: trapezoid + L½).

Float mirror of `certF_gen.design1_int`/`design2_int` (same as margins.design1f for (1, 0)), head N0 = f·√N.

    python3 -I r1floor3.py [p …] [--f=4] [--k=1000000] [--j=0,1,2,3,4,5,6,8,inf] [--d6=6] [--dr=8]
      (--d6=0: ideal constants, no rounding)
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, ".."))
import fastan  # noqa: E402


def alpha_beta(j):
    if j == "inf":
        return 0.5, 0.5
    return 0.5 + 0.5 ** (j + 1), 0.5 - 0.5 ** (j + 1)


def consts(p, D6=10 ** 6, Dr=10 ** 8):
    """The design's rationals as `certF_gen.design1_int` computes them (scale rationals at 1/D6, r and e₀ at 1/Dr):
    (r, e₀, q₀, c = IQ·eH, cL = ILO·eL), as floats. The D6 = 10⁶ rounding of fL, fH (≈ 10⁻³ relative at p ≈ 1000)
    costs e₀^m, r^m a factor (1 ± 10⁻⁶)^m: ≈ 0.06·I′(1) at 1129, more at larger p (§9.9)."""
    import der_gen as g
    from fractions import Fraction as F
    N, eL, eH, fL, fH, Ki = g.scale(p, D6)
    q0 = g.BLO * fL
    lo = g.tay(q0, g.K) - g.tm(F(g.bound(q0)), g.K)
    a = math.ceil(Dr / lo) + 1
    x = g.QBU * fH
    hi = g.tay(x, g.K) + g.tm(F(g.bound(x)), g.K)
    e0 = F(math.floor(Dr / hi) - 1, Dr)
    return a / Dr, float(e0), float(q0), float(g.IQ * eH), float(g.ILO * eL)


def design_f(p, N0, a, k=10 ** 6, al=1.0, be=0.0, D6=None, Dr=10 ** 8):
    """D6 = None: the ideal constants (no rounding); else those of the integer design at (D6, Dr)."""
    E = math.sqrt(fastan.conductor(p) / 32)
    BLO, QBU, IQ, ILO = 1.1106, 1.1108, 0.90033, 0.90025
    if D6 is None:
        r, e0, q0, c, cL = math.exp(-BLO / E), math.exp(-QBU / E), BLO / E, IQ * E, ILO * E
    else:
        r, e0, q0, c, cL = consts(p, D6, Dr)
    eps = 1 / (k + 1)
    M = N0
    Um = lambda m: c / (m + 1)  # noqa: E731
    iLo = lambda m: cL / (m + 1)  # noqa: E731
    U = [0.0] * (M + 1)
    L = [0.0] * (M + 1)
    U[M] = Um(M) * r ** (M + 1)
    for m in range(M - 1, -1, -1):
        h, h2 = 1 / (m + 1), 1 / (m + 2)
        pr = r ** (m + 1)
        pr2 = pr * r
        pe = e0 ** (m + 2)
        U[m] = U[m + 1] + al * h * (pr + eps * Um(m) * pr) + (1 - al) * h2 * (pr2 + eps * Um(m + 1) * pr2)
        Y = pe - eps * Um(m + 1) * pr2
        L[m] = L[m + 1] + h2 * Y + be * h2 * (q0 * pe + (1 - eps) * h2 * Y)
    Lw = 0.0
    for m in range(N0 + 1):
        t = a[m + 1]
        if t < 0:
            Lw += t * Um(m) * U[m]
        elif t > 0:
            Lw += t * iLo(m) * L[m]
    Kt = 1 / (1 - r)
    At = 12 * c * Um(N0 + 1)
    return Lw - Kt * At * r ** (N0 + 2)


def floors(p, js, f=4.0, k=10 ** 6, T=None, D6=10 ** 6, Dr=10 ** 8):
    X = fastan.scaleX(p)
    s = math.sqrt(fastan.conductor(p))
    N0 = int(f * s)
    T = T or fastan.Tables(max(int(26 * X), N0) + 20)
    a = T.an(p, max(int(26 * X) + 10, N0 + 3))
    L0, L1, _, _ = fastan.lam_values(p, a)
    I1 = L1 / 2
    out = {}
    for j in js:
        al, be = alpha_beta(j)
        out[j] = design_f(p, N0, a, k=k, al=al, be=be, D6=D6, Dr=Dr) / I1
    return dict(p=p, N0=N0, I1=I1, Lp=L1 / X, fl=out)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    f = float(([a.split("=")[1] for a in sys.argv if a.startswith("--f=")] or ["4"])[0])
    k = int(([a.split("=")[1] for a in sys.argv if a.startswith("--k=")] or ["1000000"])[0])
    js = ([a.split("=")[1] for a in sys.argv if a.startswith("--j=")] or ["0,1,2,3,4,5,6,8,inf"])[0].split(",")
    js = [j if j == "inf" else int(j) for j in js]
    d6 = int(([a.split("=")[1] for a in sys.argv if a.startswith("--d6=")] or ["6"])[0])
    dr = int(([a.split("=")[1] for a in sys.argv if a.startswith("--dr=")] or ["8"])[0])
    ps = [int(a) for a in args] or [607, 1129, 1489, 4153, 4219, 4751]
    T = fastan.Tables(int(26 * fastan.scaleX(max(ps))) + int(f * math.sqrt(fastan.conductor(max(ps)))) + 50)
    print("p      N0     I1       " + "  ".join(f"j={j:>3}" for j in js))
    for p in ps:
        d = floors(p, js, f=f, k=k, T=T, D6=10 ** d6 if d6 else None, Dr=10 ** dr)
        print(f"{p:5d} {d['N0']:7d} {d['I1']:8.2f}  " + "  ".join(f"{d['fl'][j]:+.3f}" for j in js), flush=True)
