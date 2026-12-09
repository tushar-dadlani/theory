"""Cost model for the kernel-checked certificates `Λ_p(1) # 0`, x³ + y³ = p, p ≡ 5 (mod 9) prime.

Measured on p = 383 with the old machinery (`BSDCubeCert`, N0 = 2531, 36.5 min in all):
  * `hlw` (head lower bounds against `lowG`, which recomputes rL^(m+1) exactly, ~6m digits; plus the
    O(m) list lookups):                    ~0.36 s/term at m = 2500, ~0.13 s/term at m = 1000 (~ m^1.1), ≈ 7 min
  * `htb` zero box points (x² − xy + y² ≠ n):  ~0.5 ms/point, Σ_{n ≤ N0+1} (2·mb3c(n)+1)² ≈ 2.5M points
  * `htb` nonzero points (cubic symbol `chiI p` via the *unreduced* z^((p+1)/3) N(z)^((p−2)/3)):
                                              ~2 s/point at n ≈ 2500 (≈ 0.4·N0 points)
  so: kernel time ~ N0² (boxes) + N0·p² (symbols) + N0^2.1 (hlw).

Improvements (the ones implemented are marked *):
  (A*) fast cubic symbol: the same `chiKI`, power computed mod p by square-and-multiply (`BSDCubeCertM1.chiIM_eq`);
  (B*) multiplicativity of aₙ = CF.aN = mulN (`aN_copM`): aₙ = 0 for n ≢ 1 (mod 3) (`thetaG_mod3M`), aₙ = a_u a_v
       at coprime splits, a theta box only at prime powers n ≡ 1 (mod 3)  (~ N0/(2 log N0) boxes);
  (C*) linear analytic head: running powers rounded at a fixed denominator, one kernel pass (`sumGoM`), no lw table;
  (D)  tail with aₙ = 0 unless n ≡ 1 (mod 3) (tail constant / ~3): N0 shrinks by ~λ⁻¹ log 3 (~10%);
  (E*) row boxes (O(√n) per theta coefficient instead of O(n)), `BSDCubeCertM3`.
After (A)-(C) the kernel time is ~ c_box · Σ_{prime powers n ≡ 1 (3), n ≤ N0} (2·mb3c(n)+1)² + O(N0) and
N0 ≈ 1.07·p·(log stuff); (D)/(E) are only needed well beyond p ≈ 1000.

Measured with the implementation (lake build wall clock incl. ~1 min of lake/olean loading; peak RSS):
  p = 383: old 36.5 min; (A)-(C) with theta boxes 155 s (module), 2:48 wall; + (E) rows 65 s (module), 2:19 wall
           -> 34x on the module.  The rows (E) were implemented after all (`BSDCubeCertM3`): a row costs one
           Newton isqrt (kernel-checked s² ≤ D < (s+1)²) instead of ~0.6 √n box points.
  rows, all p ≡ 5 (mod 9) in (400, 1400): 1:20 (401) ... 10:28 (1283, N0 = 12360), peak ≤ 5.9 GB;
  heads > ~6500 terms need the strict pass `BSDCubeCertM4.sumGoF` (stack overflow otherwise).
  Remaining cost: ~ N0 table entries (tree lookups, splits, rows at prime powers with the fast symbol), linear-ish
  in N0 ~ 1.07 p log(...); N0 itself is fixed by the crude tail |aₙ| ≤ 4n -- the next lever is (D) and a sharper
  tail (|aₙ| ≤ r₃(n) √n with a lattice-point count).

Run: python3 -I certM_plan.py [pmax]
"""
import sys
import os
from math import sqrt, log, exp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certM_gen as gm  # noqa: E402

CZ = 0.5e-3                 # s per zero box point (measured)
CHI_383 = 2.0               # s per nonzero point, unreduced symbol, n ~ 2500, p = 383 (measured)
CH = 0.36 / 2500 ** 1.1     # old hlw: s per term ~ CH m^1.1 (measured)


def isp(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def head_D(p, N0):
    """N0 with the mod-3 tail (D): tail constant 4 XH / (1 − rH³) instead of 4 XH rH / (1 − rH)."""
    E = p * sqrt(27 / 32)
    lam = 1.1108 / E
    return int(N0 - log(3) / lam)


def row(p):
    d = gm.design(p)
    N0 = d["N0"]
    ns = range(1, N0 + 2)
    box_all = sum((2 * gm.mb3(n) + 1) ** 2 for n in ns)
    nz_all = int(0.403 * N0)
    old = box_all * CZ + nz_all * CHI_383 * ((p + 1) / 384) ** 1.6 * 0.6 + sum(CH * m ** 1.1 for m in range(N0 + 1))
    pp = [m + 1 for m in range(N0 + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0]
    box_pp = sum((2 * gm.mb3(n) + 1) ** 2 for n in pp)
    rows_pp = sum(2 * gm.mb3(n) + 1 for n in pp)
    return dict(p=p, N0=N0, N0D=head_D(p, N0), old=old, box_all=box_all, npp=len(pp), box_pp=box_pp,
                newAC=box_pp * CZ, rows=rows_pp)


if __name__ == "__main__":
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    ps = [p for p in range(23, pmax + 1) if isp(p) and p % 9 == 5]
    print(f"{'p':>5} {'N0':>6} {'N0(D)':>6} {'old est[s]':>10} {'box pts':>9} | {'#pp':>4} {'pp pts':>8} "
          f"{'(A-C) est[s]':>12} {'rows(E)':>8}")
    for p in ps:
        r = row(p)
        print(f"{r['p']:>5} {r['N0']:>6} {r['N0D']:>6} {r['old']:>10.0f} {r['box_all']:>9} | {r['npp']:>4} "
              f"{r['box_pp']:>8} {r['newAC']:>12.0f} {r['rows']:>8}", flush=True)
