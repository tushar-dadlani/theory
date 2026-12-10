"""Generate the cheap choice-free certificate `Λ_p(1) # 0` for x³ + y³ = p, p ≡ 5 (mod 9) prime, as a Lean file
`lean/TDLean/Millennium/BSDCubeCertM<p>.lean` instantiating `BSDCubeCertM2` (`CCertM`, `CCertM.Valid`,
`cube_certM_apart`) with the table check `TbOKT` of `BSDCubeCertM1`.

Same analytic design as cert_gen.py (e^ℓ, λ, rL, rH, tail D), but
  * the head lower bounds are computed by the kernel in one pass (`sumGoM`): running powers
    PL ≈ DEN rL^m (floor), PH ≈ DEN rH^m (ceil), term ⌊t XL PL / ((m+1))⌋ or ⌊t XH PH / (m+1)⌋;
    this script reproduces that pass exactly (Python // is floor, = Int.ediv for positive divisors);
  * the coefficient table is checked multiplicatively: 0 for n ≢ 1 (mod 3), a coprime split
    n = q^k · v (sp = q^k, q the least prime factor) otherwise, and a theta box with the fast cubic
    symbol only at prime powers (sp = 0).

Run: python3 -I certM_gen.py p [outdir] [--d6=E] [--fast]
  --d6=E  scale/rate rationals at denominator 10^E (default 6, as the committed files; 9 fixes the head
          divergence for X ≳ 2000, docs/bsd_cube_frontier_model.md §2.1);
  --fast  the table check `TbOKF` of `BSDCubeApFast` (prime coefficients by the character formula, Hecke
          recursion at prime powers) and `primeF_ok` for the primality of p, in place of theta rows
          (`cube_certF_apart`). Without the flags the output is the committed one.
"""
import sys
import os
from fractions import Fraction as F
from math import ceil, floor, sqrt, gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_gen as cg  # noqa: E402
import apfast  # noqa: E402

BLO, QBU, IQ, ILO, K = cg.BLO, cg.QBU, cg.IQ, cg.ILO, cg.K
BOXBUDGET = 30000      # box points per table chunk (prime powers only)
ENTRIES = 300          # max entries per table chunk
ROWS = os.environ.get("CERTM_ROWS", "1") == "1"   # theta coefficients by rows (BSDCubeCertM3), else boxes
ROWBUDGET = 4000       # box rows per table chunk (rows mode)
STRICT_N0 = 6000       # heads longer than this use the strict pass of BSDCubeCertM4 (stack depth)


def floordiv(a, b):
    return a // b


def design(p, D6=10 ** 6, DEN=10 ** 12, margin=0.10, M=None):
    E = p * sqrt(27 / 32)
    N27 = 27 * p * p
    qEh = F(ceil(E * D6) + 1, D6)
    qFh = F(ceil(D6 / E) + 1, D6)
    qFl = F(floor(D6 / qEh), D6)
    qEl = F(floor(D6 / qFh), D6)
    assert F(1, 32) * N27 <= qEh * qEh and F(1, N27) * 32 <= qFh * qFh
    assert qFl * qEh <= 1 and qEl * qFh <= 1
    lamL = F(floor(BLO * qFl * D6), D6)
    lamH = F(ceil(QBU * qFh * D6), D6)
    assert lamL <= BLO * qFl and QBU * qFh <= lamH
    assert 2 * cg.bound(lamL) <= K and 2 * cg.bound(lamH) <= K
    lo = cg.tay(lamL, K) - cg.tm(F(cg.bound(lamL)), K)
    rH = F(ceil(D6 / lo) + 1, D6)
    assert 1 <= rH * lo
    hi = cg.tay(lamH, K) + cg.tm(F(cg.bound(lamH)), K)
    rL = F(floor(D6 / hi) - 1, D6)
    assert rL * hi <= 1 and rL >= 0
    XH, XL = qEh * IQ, qEl * ILO
    D = 4 * XH * rH / (1 - rH)
    assert D * rH == D + (-4 * XH) * rH
    if M is None:
        M = int(14 * E) + 2000
    a = cg.an_table(p, M)
    pl, ph, S = DEN, DEN, 0
    for m in range(M - 1):
        t = a[m + 1]
        pl = pl * rL.numerator // rL.denominator
        ph = (ph * rH.numerator + rH.denominator - 1) // rH.denominator
        if t >= 0:
            low = t * XL.numerator * pl // ((m + 1) * XL.denominator)
        else:
            low = t * XH.numerator * ph // ((m + 1) * XH.denominator)
        S += low
        Sq = F(S, DEN)
        tail = D * F(ph, DEN)
        if Sq - tail > margin * Sq > 0:
            N0 = m
            break
    else:
        raise RuntimeError("head too long")
    T = F(floor((Sq - tail) * 1000), 1000)
    assert T > 0 and T + D * F(ph, DEN) <= Sq
    dd = ceil(1 / (2 * T))
    assert F(1, dd + 1) <= T + T
    Ki = ceil(1 / qFl)
    assert F(1, Ki + 1) <= qFl
    tbl = a[1:N0 + 2]
    sp = [split(m + 1) for m in range(N0 + 1)]
    return dict(p=p, k=-(N27 + 1) // 4, qEl=qEl, qEh=qEh, qFl=qFl, qFh=qFh, lamL=lamL, lamH=lamH, rL=rL, rH=rH,
                D=D, T=T, N0=N0, Ki=Ki, dd=dd, ld=DEN - 1, tbl=tbl, sp=sp, S=Sq)


def split(n):
    """0 if n ≢ 1 (mod 3) or n is a prime power (box), else q^k with q the least prime factor of n."""
    if n % 3 != 1 or n == 1:
        return 0
    q = 2
    while q * q <= n and n % q:
        q += 1
    if q * q > n:
        return 0
    u = 1
    while n % q == 0:
        n //= q
        u *= q
    return 0 if n == 1 else u


def mb3(n):
    M = 0
    while not 4 * n < 3 * (M + 1) * (M + 1):
        M += 1
    return (M + 3) // 3


COMPACT = False   # braun() emits a marker resolved by apfast.compact (the `btmZ%` literals of BSDCubeTreeLit)


def braun(vals):
    """Lean literal of the Braun tree (`BTM`) with get i = vals[i]: root vals[0], left subtree the tree of
    vals[1], vals[3], …, right subtree the tree of vals[2], vals[4], … (`BTM.get`)."""
    if COMPACT:
        return "BRAUN⟦" + " ".join(str(v).strip("()").replace(" ", "") for v in vals) + "⟧"
    if not vals:
        return ".lf"
    return f"(.nd {braun(vals[1::2])} ({vals[0]}) {braun(vals[2::2])})"


def qlit(q):
    return f"⟨{q.numerator}, {q.denominator}, by decide⟩"


def mbs(n):
    M = 0
    while not 4 * n < 3 * (M + 1) * (M + 1):
        M += 1
    return M


FAST_ENTRIES = 2000   # entries per table chunk with --fast


def lean_file(d, fast=False):
    if fast:
        with apfast.compact():
            return _lean_file(d, fast=fast)
    return _lean_file(d, fast=fast)


def _lean_file(d, fast=False):
    p, k, N0 = d["p"], d["k"], d["N0"]
    strict = N0 > STRICT_N0
    cert, certmod, tbok, unit = (("cube_certR_apart", "BSDCubeCertM3", "TbOKR", "rows") if ROWS else
                                 ("cube_certM_apart", "BSDCubeCertM2", "TbOKT", "boxes"))
    if fast:
        cert, certmod, tbok, unit = "AD.cube_certF_apart", "BSDCubeApFast", "AD.TbOKF", "character values"
        stF, pdF = apfast.fast_data(4 * k + 1, d["tbl"])
    fields = ["hEh0", "hEhnn", "hEh", "hFl", "hFl0", "hFh0", "hFhnn", "hFh", "hEl", "hEl0", "hlamL", "hlamH", "hKL",
              "hrH", "hrH0", "hKH", "hrL", "hrL0", "hD0", "hDr", "hheadM", "hinv", "hT"]
    nbox = sum(1 for m in range(N0 + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0)
    if fast:
        nbox = sum(1 for x in pdF if x != (0, 0, 0))
    out = []
    w = out.append
    w(f"""/-
  TDLean.Millennium.BSDCubeCertM{p} -- **`x³ + y³ = {p}`: `Λ_{p}(1) # 0` by the cheap certificate** (choice-free).

  Generated by `scripts/explore/cubesum/certM_gen.py {p}{d.get('flags', '')}`. An instance of `{cert}` (`{certmod}`)
  for `y² + y = x³ − {-k}` (`4k + 1 = −27·{p}²`, the minimal model of `x³ + y³ = {p}`, conductor `27·{p}²`):

  * `CM{p}`: `e^ℓ ∈ [{float(d['qEl']):.6f}, {float(d['qEh']):.6f}]`, `λ₁ ∈ [{float(d['lamL']):.6f}, {float(d['lamH']):.6f}]`,
    `e^{{−λ₁}} ∈ [{float(d['rL']):.6f}, {float(d['rH']):.6f}]`, head `a₁, …, a_{N0 + 1}`, `Re Λ_{p}(1) ≥ 2·{float(d['T'])}`
    (numerically `Λ_{p}(1)/2 ≈ {float(d['S']):.4f}`);
  * `VM{p}`: the decidable conditions (`decide +kernel`; the head bounds in one pass `sumGoM`);
  * `htbM{p}`: the table (`{tbok}`): zero off `n ≡ 1 (mod 3)`, coprime splits, and {nbox} {"" if fast else "theta "}{unit}{" at the primes, the Hecke recursion at prime powers" if fast else " with the\n    fast cubic symbol (prime powers)"};
  * **`LamAM{p}_one_apart`**: `Λ_{p}(1)` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.{"BSDCubeCertM4" if strict and not fast else certmod}

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

{f"theorem isPrimeM{p} : IsPrime {p} := AD.primeF_ok (by decide +kernel)" if fast else f"""theorem isPrimeM{p} : IsPrime {p} := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩"""}

theorem p9M_{p} : {p} % 9 = 5 := rfl

theorem hkM{p} : 4 * ({k} : ℤ) + 1 = Ec {p} := by decide

/-- Joining two consecutive chunks of a kernel check. -/
theorem joinM{p} {{P : ℕ → Prop}} {{B L : ℕ}} (h1 : ∀ m, m < B → P m) (h2 : ∀ i, i < L → P (B + i)) :
    ∀ m, m < B + L → P m := fun m hm =>
  (Nat.lt_or_ge m B).elim (h1 m) fun h => by
    have h3 := h2 (m - B) (by omega)
    rwa [Nat.add_sub_of_le h] at h3

set_option maxHeartbeats 4000000 in
/-- `a₁, …, a_{N0 + 1}` of `y² + y = x³ − {-k}`. -/
def trM{p} : BTM ℤ := {braun(d['tbl'])}

set_option maxHeartbeats 4000000 in
/-- The multiplicative splits (`0`: theta box or `n ≢ 1 (mod 3)`). -/
def stM{p} : BTM ℕ := {braun(stF if fast else d['sp'])}
{f"""
set_option maxHeartbeats 4000000 in
/-- The prime data `(a, b, w)`: `π = a + bω` primary of norm `n`, `n ∣ w² + w + 1`, `n ∣ a + bw`. -/
def pdM{p} : BTM (ℤ × ℤ × ℤ) := {braun([apfast.pd_lit(x) for x in pdF])}
""" if fast else ""}
/-- The certificate data for `x³ + y³ = {p}`. -/
def CM{p} : CCertM {p} where
  qEl := {qlit(d['qEl'])}
  qEh := {qlit(d['qEh'])}
  qFl := {qlit(d['qFl'])}
  qFh := {qlit(d['qFh'])}
  lamL := {qlit(d['lamL'])}
  lamH := {qlit(d['lamH'])}
  rL := {qlit(d['rL'])}
  rH := {qlit(d['rH'])}
  KL := {K}
  KH := {K}
  D := {qlit(d['D'])}
  T := {qlit(d['T'])}
  N0 := {N0}
  Ki := {d['Ki']}
  dd := {d['dd']}
  ld := {d['ld']}
  tr := trM{p}
  st := stM{p}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem VM{p} : CM{p}.Valid (p_ge5C isPrimeM{p} p9M_{p}) where""")
    for f in fields:
        if f == "hheadM" and strict:
            w(f"  {f} := CCertM.hhead_of_F CM{p} (by decide +kernel)")
        else:
            w(f"  {f} := by decide +kernel")
    w("")

    # table chunks
    bounds, acc, cnt = [0], 0, 0
    for m in range(N0 + 1):
        n = m + 1
        isbox = n % 3 == 1 and d["sp"][m] == 0
        cost = (2 * mbs(n) + 1 if ROWS else (2 * mb3(n) + 1) ** 2) if isbox else 0
        if fast:
            cost = 0
        if (acc + cost > (ROWBUDGET if ROWS else BOXBUDGET) or cnt >= (FAST_ENTRIES if fast else ENTRIES)) \
                and m > bounds[-1]:
            bounds.append(m)
            acc, cnt = 0, 0
        acc += cost
        cnt += 1
    bounds.append(N0 + 1)
    name = f"htbM{p}"
    pred = lambda m: f"{tbok} {p} CM{p}.tr CM{p}.st {m}"  # noqa: E731
    if fast:
        pred = lambda m: f"{tbok} (4 * ({k} : ℤ) + 1) CM{p}.tr CM{p}.st pdM{p} {m}"  # noqa: E731
    nch = len(bounds) - 1
    for c in range(nch):
        A, L = bounds[c], bounds[c + 1] - bounds[c]
        w("set_option maxRecDepth 100000 in")
        if c == 0:
            w(f"theorem {name}_{c} : ∀ m, m < {L} → {pred('m')} := by decide +kernel\n")
        else:
            w(f"theorem {name}_{c} : ∀ i, i < {L} → {pred(f'({A} + i)')} := by decide +kernel\n")
    w("set_option maxHeartbeats 4000000 in")
    w(f"/-- The table: zeros, coprime splits and theta {unit} (chunked). -/")
    w(f"theorem {name} : ∀ m, m < CM{p}.N0 + 1 → {pred('m')} := by")
    P = f"(P := fun m => {pred('m')})"
    w(f"  have H0 := {name}_0")
    for c in range(1, nch):
        w(f"  have H{c} := joinM{p} {P} H{c - 1} {name}_{c}")
    w(f"  exact H{nch - 1}")
    w("")
    w(f"""/-- **`Λ_{p}(1)` is apart from `0`**: `Λ_{p} = LamPE (scC {p}) 1 aₙ`, `aₙ = aₙ(y² + y = x³ − {-k})`. -/
def LamAM{p}_one_apart : Apart0 (LamPE (scC {p} (p_ge5C isPrimeM{p} p9M_{p})) 1 (CF.aN (SX.WXc ({k}))) (a_kC_bd isPrimeM{p} p9M_{p} hkM{p}) oneB) :=
  {f"{cert} isPrimeM{p} hkM{p} p9M_{p} CM{p} VM{p} pdM{p} htbM{p}" if fast else f"{cert} isPrimeM{p} p9M_{p} hkM{p} CM{p} VM{p} htbM{p}"}

end TDLean.Millennium.BSD.SX.CS
""")
    for nm, ax in [(f"isPrimeM{p}", "[propext, Quot.sound]" if fast else "[propext]"), (f"VM{p}", "[propext, Quot.sound]"),
                   (f"htbM{p}", "[propext, Quot.sound]"), (f"LamAM{p}_one_apart", "[propext, Quot.sound]")]:
        w(f"/-- info: 'TDLean.Millennium.BSD.SX.CS.{nm}' depends on axioms: {ax} -/")
        w("#guard_msgs (whitespace := lax) in")
        w(f"#print axioms TDLean.Millennium.BSD.SX.CS.{nm}\n")
    txt = "\n".join(out)
    if fast:
        txt = apfast.splice_head(txt, d, f"CM{p}", f"VM{p}", cg.ILO, cg.IQ)
    return rename_fast(txt, p) if fast else txt


def rename_fast(txt, p):
    """`…M<p>` → `…F<p>` (module `BSDCubeCertF<p>`, declarations `CF<p>`, `VF<p>`, …), so a fast certificate can
    be imported next to a committed `BSDCubeCertM<p>`."""
    import re
    txt = re.sub(rf"M{p}(?![0-9])", f"F{p}", txt)
    return apfast.noncomp(re.sub(rf"p9M_{p}(?![0-9])", f"p9F_{p}", txt))


if __name__ == "__main__":
    flags = [a for a in sys.argv[1:] if a.startswith("--")]
    sys.argv = [a for a in sys.argv if not a.startswith("--")]
    d6 = [int(a.split("=")[1]) for a in flags if a.startswith("--d6=")]
    fast = "--fast" in flags
    p = int(sys.argv[1])
    d = design(p, D6=10 ** d6[0]) if d6 else design(p)
    d["flags"] = "".join(" " + a for a in flags)
    nbox = sum(1 for m in range(d["N0"] + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0)
    pts = sum((2 * mb3(m + 1) + 1) ** 2 for m in range(d["N0"] + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0)
    print(f"p={p} k={d['k']} N0={d['N0']} S={float(d['S']):.5f} T={d['T']} boxes={nbox} box_points={pts}")
    if len(sys.argv) > 2:
        path = f"{sys.argv[2]}/BSDCubeCert{'F' if fast else 'M'}{p}.lean"
        open(path, "w").write(lean_file(d, fast=fast))
        print("wrote", path)
