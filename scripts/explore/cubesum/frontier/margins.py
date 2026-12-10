"""Margins and head lengths of the analytic BSD certificates for x³ + y³ = p, every prime 5 ≤ p < PMAX
(docs/bsd_cube_frontier_model.md §2–3).

Per prime (MEASURED = computed here from the coefficients; the head lengths are the generators' own rules):
  * family: p ≡ 2, 5 (mod 9) rank 0; p ≡ 4, 7, 8 rank 1 (ε = −1); p ≡ 1: rank 0 or 2 (ε = +1), split by
    |Λ(1)| < θ/2, θ = 0.5065 the route-T gap (Λ(1) = κT_p with 5184T_p³ ∈ ℤ, rvz_u_theta.md);
  * the margin Λ(1), Λ′(1) or Λ″(1) (fastan normalisation; ≈ 1e-13 relative accuracy), and Σ|terms|;
  * N0, the head length of the generator:
      rank 0  certM_gen.design / certM2_gen.design (exact, coefficients from fastan),
      rank 1  der_gen.plan in floating point (`plan1`: same grid of 0.1√N steps, same 0.3·I′(1) target,
              tail 12X²/((N0+2)(1−r))·r^{N0+2}, ε-loss ε·Σ|aₙ|(X/n)G₂(n/X)), checked against the 45 committed files,
      rank 2  der2_gen.design (exact) on the der2_gen.plan grid with target 0.05·I″(1), and the route-T head M of
              rvz_u_gen.plan (exact integer pass);
  * table cost units for the cost model: #prime powers n ≡ 1 (mod 3) in the head and their theta rows
    Σ (2·mbs(n) + 1) (certM_gen chunking).

Run: python3 -I margins.py [PMAX=5000] [NPROC=8]   (writes margins.json and margins.out next to this file)
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, os.path.join(HERE, "..", "..", "rvz"))
import fastan  # noqa: E402

THETA = 0.506499886      # rvz_u_theta.md: |Λ_p(1)| ≥ θ unless T_p = 0
EPS1 = 1 / 10001         # der_gen.design k = 10000

T = None


def init(M):
    global T
    T = fastan.Tables(M)
    import cert_gen
    cert_gen.an_table = lambda p, m: T.an(p, m)
    import certM_gen
    import certM2_gen
    certM_gen.cg.an_table = cert_gen.an_table
    certM2_gen.cg.an_table = cert_gen.an_table
    import rvz_u_gen
    rvz_u_gen.an_list = lambda p, m: T.an(p, m)


def isprime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def mbs(n):
    M = math.isqrt(4 * n // 3)
    while 4 * n >= 3 * (M + 1) * (M + 1):
        M += 1
    while M > 0 and not 4 * n >= 3 * M * M:
        M -= 1
    return M


def table_units(N0):
    """(#theta entries, #theta rows) of a head a_1..a_{N0+1} (prime powers n ≡ 1 mod 3)."""
    from certM_gen import split
    k = rows = 0
    for n in range(2, N0 + 2):
        if n % 3 == 1 and split(n) == 0:
            k += 1
            rows += 2 * mbs(n) + 1
    return k, rows


def design1f(p, N0, a, k=10000):
    """der_gen.design in floating point (same tables U, L, same head and tail terms; Fraction rounding at 10⁻¹²
    and the 10⁻⁶ scale rationals are below 1e-6 relative and ignored)."""
    E = math.sqrt(fastan.conductor(p) / 32)
    BLO, QBU, IQ, ILO = 1.1106, 1.1108, 0.90033, 0.90025
    r = math.exp(-BLO / E)
    e0 = math.exp(-QBU / E)
    eps = 1 / (k + 1)
    M = N0
    Um = lambda m: IQ * E / (m + 1)  # noqa: E731
    iLo = lambda m: ILO * E / (m + 1)  # noqa: E731
    U = [0.0] * (M + 1)
    L = [0.0] * (M + 1)
    U[M] = Um(M) * r ** (M + 1)
    for m in range(M - 1, -1, -1):
        pr = r ** (m + 1)
        U[m] = U[m + 1] + (pr + eps * Um(m) * pr) / (m + 1)
        L[m] = L[m + 1] + (e0 ** (m + 2) - eps * Um(m + 1) * pr * r) / (m + 2)
    Lw = 0.0
    for m in range(N0 + 1):
        t = a[m + 1]
        if t < 0:
            Lw += t * Um(m) * U[m]
        elif t > 0:
            Lw += t * iLo(m) * L[m]
    Kt = 1 / (1 - r)
    At = 12 * (IQ * E) * Um(N0 + 1)
    return Lw - Kt * At * r ** (N0 + 2)


def plan1(p, a, I1, frac=0.3, k=10000):
    """Float mirror of der_gen.plan (rank 1): N0 = int(f√N), f = 0.5, 0.6, …, first with Cc ≥ 0.3·I′(1)."""
    s = math.sqrt(fastan.conductor(p))
    f = 0.5
    while f < 30:
        N0 = int(f * s)
        if N0 + 2 >= len(a):
            break
        Cc = design1f(p, N0, a, k=k)
        if Cc >= frac * I1:
            return N0, Cc
        f += 0.1
    return None, None


def plan0(p):
    import certM_gen
    import certM2_gen
    g = certM2_gen if p % 9 == 2 else certM_gen
    d = g.design(p)
    return d["N0"], float(d["S"]), float(d["T"])


def plan2(p, I2, frac=0.05, step=0.05, f0=1.3):
    import der2_gen
    s = math.sqrt(27 * p * p)
    a_all = T.an(p, int(2.6 * s) + 10)
    f = f0
    while f < 2.5:
        d = der2_gen.design(p, int(f * s), a_all)
        if d["Cc"] >= frac * I2:
            return d["N0"], float(d["Cc"])
        f += step
    return None, None


def planU(p):
    import rvz_u_gen
    _, _, M = rvz_u_gen.plan(p)
    return M


def one(p):
    t0 = time.time()
    X = fastan.scaleX(p)
    a = T.an(p, min(T.M, int(45 * X) + 10))
    L0, L1, L2, sab = fastan.lam_values(p, a)
    r = dict(p=p, r9=p % 9, N=fastan.conductor(p), X=X, eps=fastan.root_number(p), sab=sab)
    if p % 9 in (2, 5):
        r.update(rank=0, margin=L0)
    elif p % 9 in (4, 7, 8):
        r.update(rank=1, margin=L1, L0=L0)
    else:
        if abs(L0) < THETA / 2:
            r.update(rank=2, margin=L2, L0=L0)
        else:
            r.update(rank=0, margin=L0, L2=L2)
    try:
        if r["rank"] == 0:
            N0, S, Tc = plan0(p)
            r.update(N0=N0, S=S, T=Tc)
        elif r["rank"] == 1:
            N0, Cc = plan1(p, a, L1 / 2)
            I1 = L1 / 2
            Nf = min(len(a) - 3, int(25 * X))
            r.update(N0=N0, Cc=Cc, I1=I1, floor=design1f(p, Nf, a) / I1)
        else:
            N0, Cc = plan2(p, L2 / 2)
            import der2_gen
            s27 = math.sqrt(27 * p * p)
            dfl = der2_gen.design(p, int(2.45 * s27), T.an(p, int(2.6 * s27) + 10))
            r.update(N0=N0, Cc=Cc, MU=planU(p), floor=float(dfl["Cc"]) / (L2 / 2))
    except Exception as e:  # noqa: BLE001
        r["err"] = repr(e)
    if r.get("N0"):
        r["nth"], r["rows"] = table_units(r["N0"])
    r["sec"] = time.time() - t0
    return r


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    NP = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    ps = [p for p in range(5, PMAX) if isprime(p)]
    M = int(45 * fastan.scaleX(PMAX)) + 20
    M = max(M, int(14 * PMAX * math.sqrt(27 / 32)) + 2100, int(2.6 * math.sqrt(27) * PMAX) + 20)
    t0 = time.time()
    with Pool(NP, initializer=init, initargs=(M,)) as pool:
        out = pool.map(one, sorted(ps, key=lambda q: -q), chunksize=1)
    out.sort(key=lambda r: r["p"])
    json.dump(out, open(os.path.join(HERE, "margins.json"), "w"), indent=0)
    print(f"{len(out)} primes in {time.time() - t0:.0f} s")
