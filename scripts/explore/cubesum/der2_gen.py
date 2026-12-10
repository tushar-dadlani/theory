"""Generate the choice-free certificate `Λ_p''(1)` apart from 0 for x³ + y³ = p, p ≡ 1 (mod 9) prime, as a Lean
file `lean/TDLean/Millennium/BSDCubeDer2nd<p>.lean` instantiating `BSDCubeDer2nd3.cube_der2_apart`.
See r2_plan.py for the formula and the bounds.

Exact rational arithmetic reproduces the Lean side bit for bit:
  * the tables of `Tabs2` (BSDCubeDer2nd2) on m ≤ M = N0 + 1, numerators over D = 10¹² (rounded up for the upper
    tables PU, U1, U2, DU, down for PL, L1, L2, DL), as Braun trees (`BTM`);
  * the head pass `d2lwGo`: Σ ⌊d2hd(aₙ, m)·DEN⌋ (Python // = Int.ediv for positive denominators);
  * `d2Cc = lw/DEN − Kt·At2·PU[N0+1]`, At2 = 12·(0.90033 eH)·0.5414·(1 + U_{N0+1});
  * the coefficient trees checked by `TbOKRX` (rows of `χ̃_E` at prime powers, coprime splits elsewhere).

Run: python3 -I der2_gen.py p [outdir] [--fast]
  --fast  the table check `TbOKF` of `BSDCubeApFast` (character formula at the primes, Hecke recursion at prime
          powers) and `cube_der2_apartF` (`BSDCubeApFast2`); declarations `…D2F<p>`, module
          `BSDCubeDer2ndF<p>`. Without the flag the output is the committed one.
"""
import math
import os
import sys
from fractions import Fraction as F
from math import ceil, floor, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert_gen import an_table, tm, tay, bound, BLO, QBU, IQ, ILO  # noqa: E402
from certM_gen import split, braun, mbs, FAST_ENTRIES  # noqa: E402
import apfast  # noqa: E402
from r2_plan import values  # noqa: E402

D = 10 ** 12          # table denominators
DN = 10 ** 14         # head denominator (Dn + 1)
K = 22
BT = 12
CQ = F(5414, 10000)
K2 = 4999             # 2ε = 1/(K2 + 1), ε = 1/(2 K2 + 2)
ROWCH = 300           # table rows per kernel chunk
ROWBUDGET = 4000      # theta rows per coefficient chunk
ENTRIES = 400         # coefficient entries per chunk


def qlit(q):
    return f"⟨{q.numerator}, {q.denominator}, by decide⟩"


def cdiv(a, b):
    return -((-a) // b)


def scale(p, D6=10 ** 6):
    N = 27 * p * p
    E = sqrt(N / 32)
    eH = F(ceil(E * D6) + 1, D6)
    fH = F(ceil(D6 / E) + 1, D6)
    fL = F(floor(D6 / eH), D6)
    eL = F(floor(D6 / fH), D6)
    assert F(N, 32) <= eH * eH and F(32, N) <= fH * fH and fL * eH <= 1 and eL * fH <= 1
    Ki = ceil(1 / (BLO * fL))
    assert F(1, Ki + 1) <= BLO * fL
    return N, eL, eH, fL, fH, Ki


def up(q):
    return cdiv(q.numerator * D, q.denominator)


def dn(q):
    return (q.numerator * D) // q.denominator


def design(p, N0, a_all, Dr=10 ** 8):
    N, eL, eH, fL, fH, Ki = scale(p)
    q0 = BLO * fL
    assert 2 * bound(q0) <= K
    lo = tay(q0, K) - tm(F(bound(q0)), K)
    a = ceil(Dr / lo) + 1
    b = Dr - a - 1
    r = F(a, a + b + 1)
    assert 1 <= r * lo
    x = QBU * fH
    assert 2 * bound(x) <= K
    hi = tay(x, K) + tm(F(bound(x)), K)
    e0 = F(floor(Dr / hi) - 1, Dr)
    assert e0 * hi <= 1 and e0 >= 0
    M = N0 + 1
    Um = lambda m: IQ * (eH * F(1, m + 1))  # noqa: E731
    iLo = lambda m: ILO * (eL * F(1, m + 1))  # noqa: E731
    e1, e2 = F(1, 2 * K2 + 2), F(1, K2 + 1)
    PU = [up(r)]
    PL = [dn(e0)]
    for m in range(M):
        PU.append(up(F(PU[m], D) * r))
        PL.append(dn(F(PL[m], D) * e0))
    fq = lambda v: F(v, D)  # noqa: E731
    U1, L1, U2, L2, DU, DL = ([0] * (M + 1) for _ in range(6))
    U1[M] = U2[M] = DU[M] = up(Um(M) * fq(PU[M]))
    for m in range(M - 1, -1, -1):
        pu, pu1, pl1 = fq(PU[m]), fq(PU[m + 1]), fq(PL[m + 1])
        U1[m] = up(fq(U1[m + 1]) + F(1, m + 1) * (pu + e1 * (Um(m) * pu)))
        L1[m] = dn(fq(L1[m + 1]) + F(1, m + 2) * (pl1 - e1 * (Um(m + 1) * pu1)))
        U2[m] = up(fq(U2[m + 1]) + F(1, m + 1) * (pu + e2 * (Um(m) * pu)))
        L2[m] = dn(fq(L2[m + 1]) + F(1, m + 2) * (pl1 - e2 * (Um(m + 1) * pu1)))
    for m in range(M - 1, -1, -1):
        DU[m] = up(fq(DU[m + 1]) + F(1, m + 1) * (e2 * fq(U2[m]) - e1 * fq(L1[m])))
        DL[m] = dn(fq(DL[m + 1]) + F(1, m + 2) * (e2 * fq(L2[m + 1]) - e1 * fq(U1[m + 1])))
    A = a_all[1:N0 + 2]
    c2 = 2 * (2 * K2 + 2)

    def hd(t, m):
        if t < 0:
            return -((-t) * (c2 * (Um(m) * fq(DU[m]))))
        return t * (c2 * (iLo(m) * fq(DL[m])))
    lw = 0
    for m, t in enumerate(A):
        if t != 0:
            q = hd(t, m)
            lw += (q.numerator * DN) // q.denominator
    Kt = F(a + b + 1, b + 1)
    At = BT * (IQ * eH) * CQ * (1 + Um(N0 + 1))
    Cc = F(lw, DN) - Kt * (At * fq(PU[N0 + 1]))
    return dict(p=p, N=N, eL=eL, eH=eH, fL=fL, fH=fH, Ki=Ki, a=a, b=b, r=r, e0=e0, M=M, N0=N0, PU=PU, PL=PL,
                U1=U1, L1=L1, U2=U2, L2=L2, DU=DU, DL=DL, A=A, lw=lw, Cc=Cc)


def plan(p, frac=0.05, step=0.05, f0=1.3):
    s = sqrt(27 * p * p)
    a_all = an_table(p, int(2.6 * s) + 10)
    v = values(p, a_all if len(a_all) > int(16 * s) + 10 else None)
    f = f0
    while True:
        d = design(p, int(f * s), a_all)
        if d["Cc"] >= frac * v["I2"]:
            d["I2"], d["Lpp"], d["L1v"] = v["I2"], v["L2"], v["L1"]
            T = F(floor(d["Cc"] * 1000), 1000)
            d["T"] = T
            d["dd"] = ceil(1 / (2 * T))
            assert F(1, d["dd"] + 1) <= T + T
            d["sp"] = [split(m + 1) for m in range(d["N0"] + 1)]
            return d
        f += step
        assert f < 2.5, "no head length found"


def lean_file(d, fast=False):
    if fast:
        with apfast.compact():
            return _lean_file(d, fast=fast)
    return _lean_file(d, fast=fast)


def _lean_file(d, fast=False):
    p, N0, M = d["p"], d["N0"], d["M"]
    kC = -(27 * p * p + 1) // 4
    if fast:
        stF, pdF = apfast.fast_data(4 * kC + 1, d["A"])
    E = f"(4 * ({kC}) + 1)"
    sc = f"scC {p} h5D2{p}"
    rr = f"(rr {d['a']} {d['b']})"
    g = f"gD2{p}"
    tb = f"tbD2{p}"
    nbox = sum(1 for m in range(N0 + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0)
    out = []
    w = out.append
    w(f"""/-
  TDLean.Millennium.BSDCubeDer2nd{p} -- **`x³ + y³ = {p}`: the certificate `Λ_{p}''(1) ≠ 0`** (choice-free).

  Generated by `scripts/explore/cubesum/der2_gen.py {p}{" --fast" if fast else ""}`. An instance of the generic certificate of
  `BSDCubeDer2nd3` (`cube_der2_apart`) for `y² + y = x³ − {-kC}` (`4k + 1 = −27·{p}²`, the minimal model of
  `x³ + y³ = {p}`, conductor `{d['N']}`, scale `scC`, root number `+1`, `p ≡ 1 (mod 9)`):

  * `{g}`: `e^ℓ ∈ [{float(d['eL']):.6f}, {float(d['eH']):.6f}]`, `r = {d['a']}/{d['a'] + d['b'] + 1} ≥ e^{{−λ₀}}`,
    `e₀ = {float(d['e0']):.8f} ≤ e^{{−λ₀}}`, `ε = 1/{2 * K2 + 2}`, `2ε = 1/{K2 + 1}`;
  * the tables `{tb}` (`Tabs2`, `m ≤ {M}`, numerators over `10¹²`, Braun trees) with their local checks;
  * the head `a₁, …, a_{N0 + 1}` (`trD2{p}`), checked by {"`TbOKF`: zero off `n ≡ 1 (mod 3)`, coprime splits, the Hecke\n    recursion at prime powers, and the character formula at the primes (`pdD2" + str(p) + "`)" if fast else f"`TbOKRX`: zero off `n ≡ 1 (mod 3)`, coprime splits, and\n    {nbox} theta coefficients of `χ̃_{{Ec {p}}}` by rows (prime powers)"};
  * `CcD2{p}_ge`: `d2Cc ≥ {d['T']}` (numerically `d2Cc ≈ {float(d['Cc']):.4f}`, `I''(1) ≈ {d['I2']:.4f}`,
    `L''(E, 1) ≈ {d['Lpp']:.4f}` if `L(E, 1) = 0`), so
    **`LamD2{p}_der2_apart`**: `Λ_{p}''(1) = LamPEDD ({sc}) 1 aₙ (1)` is apart from `0`
    (`Re Λ_{p}''(1) ≥ 2·{d['T']}`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.{"BSDCubeApFast2" if fast else "BSDCubeDer2nd3"}

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

theorem h5D2{p} : 5 ≤ {p} := by decide

theorem hkD2{p} : 4 * ({kC} : ℤ) + 1 = Ec {p} := by decide

/-- Joining two consecutive chunks of a kernel check. -/
theorem joinD2{p} {{P : ℕ → Prop}} {{B L : ℕ}} (h1 : ∀ m, m < B → P m) (h2 : ∀ i, i < L → P (B + i)) :
    ∀ m, m < B + L → P m := fun m hm =>
  (Nat.lt_or_ge m B).elim (h1 m) fun h => by
    have h3 := h2 (m - B) (by omega)
    rwa [Nat.add_sub_of_le h] at h3

/-- The rational data of the scale. -/
def {g} : GQ := ⟨{qlit(d['eL'])}, {qlit(d['eH'])}, {qlit(d['fL'])}, {qlit(d['fH'])}, {d['Ki']}⟩

set_option maxRecDepth 100000 in
theorem VD2{p} : GQValidC {p} h5D2{p} {g} where
  hEh0 := by decide +kernel
  hEh := by decide +kernel
  hFl := by decide +kernel
  hFh0 := by decide +kernel
  hFh := by decide +kernel
  hEl := by decide +kernel
  eL0 := by decide +kernel
  eH0 := by decide +kernel
  fL0 := by decide +kernel
  fH0 := by decide +kernel
  hinv := by decide +kernel

/-- `n/10¹²`. -/
def qD2{p} (n : Int) : Q := ⟨n, 1000000000000, by decide⟩

def e0D2{p} : Q := {qlit(d['e0'])}

set_option maxRecDepth 100000 in
/-- `e^{{−q₀}} ≤ r`. -/
theorem hGD2{p} : R.Le (GkE {g} 1) (R.ofQ {rr}) :=
  Gk1_leE {g} _ (K := {K}) (by decide +kernel) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `e₀ ≤ e^{{−λ₀}}`. -/
theorem he0D2{p} : R.Le (R.ofQ e0D2{p}) (R.exp (-R.exp (LbPE ({sc}) 0))) :=
  e0E ({sc}) {g} VD2{p}.ok (qbU * {g}.fH) e0D2{p} (K := {K}) (by decide +kernel) (Q.le_refl _)
    (by unfold e0D2{p}; decide +kernel) (by unfold e0D2{p}; decide)
""")
    for nm in ("PU", "PL", "U1", "L1", "U2", "L2", "DU", "DL"):
        w("set_option maxRecDepth 100000 in")
        w(f"/-- The table `{nm}` (numerators over `10¹²`). -/")
        w(f"def {nm}D2{p} : BTM ℤ := {braun(d[nm])}\n")
    w(f"""/-- The tables. -/
def {tb} : Tabs2 where
  PU := fun m => qD2{p} (PUD2{p}.get 0 m)
  PL := fun m => qD2{p} (PLD2{p}.get 0 m)
  U1 := fun m => qD2{p} (U1D2{p}.get 0 m)
  L1 := fun m => qD2{p} (L1D2{p}.get 0 m)
  U2 := fun m => qD2{p} (U2D2{p}.get 0 m)
  L2 := fun m => qD2{p} (L2D2{p}.get 0 m)
  DU := fun m => qD2{p} (DUD2{p}.get 0 m)
  DL := fun m => qD2{p} (DLD2{p}.get 0 m)

set_option maxRecDepth 100000 in
/-- `a₁, …, a_{N0 + 1}` of `y² + y = x³ − {-kC}`. -/
def trD2{p} : BTM ℤ := {braun(d['A'])}

set_option maxRecDepth 100000 in
/-- The multiplicative splits (`0`: rows or `n ≢ 1 (mod 3)`). -/
def stD2{p} : BTM ℕ := {braun(stF if fast else d['sp'])}
""")
    if fast:
        w(f"""set_option maxRecDepth 100000 in
/-- The prime data `(a, b, w)`: `π = a + bω` primary of norm `n`, `n ∣ w² + w + 1`, `n ∣ a + bw`. -/
def pdD2{p} : BTM (ℤ × ℤ × ℤ) := {braun([apfast.pd_lit(x) for x in pdF])}
""")

    def chunked(name, pred, bounds, total):
        nch = len(bounds) - 1
        for c in range(nch):
            A0, Ln = bounds[c], bounds[c + 1] - bounds[c]
            w("set_option maxRecDepth 100000 in")
            if c == 0:
                w(f"theorem {name}_{c} : ∀ m, m < {Ln} → {pred('m')} := by decide +kernel\n")
            else:
                w(f"theorem {name}_{c} : ∀ i, i < {Ln} → {pred(f'({A0} + i)')} := by decide +kernel\n")
        w("set_option maxHeartbeats 4000000 in")
        w(f"theorem {name} : ∀ m, m < {total} → {pred('m')} := by")
        P = f"(P := fun m => {pred('m')})"
        w(f"  have H0 := {name}_0")
        for c in range(1, nch):
            w(f"  have H{c} := joinD2{p} {P} H{c - 1} {name}_{c}")
        w(f"  exact H{nch - 1}")
        w("")

    rows = list(range(0, M, ROWCH)) + [M]
    chunked(f"rowD2{p}", lambda m: f"Row2P {g} {rr} e0D2{p} {K2} {tb} {m}", rows, M)
    w(f"""set_option maxRecDepth 100000 in
theorem endsD2{p} : Ends2P {g} {rr} e0D2{p} {M} {tb} := by decide +kernel

theorem tabsD2{p} : {tb}.Ok {g} {rr} e0D2{p} {K2} {M} := Tabs2.Ok.ofP rowD2{p} endsD2{p}
""")
    bounds, acc, cnt = [0], 0, 0
    for m in range(N0 + 1):
        n = m + 1
        isbox = n % 3 == 1 and d["sp"][m] == 0
        cost = 2 * mbs(n) + 1 if isbox and not fast else 0
        if (acc + cost > ROWBUDGET or cnt >= (FAST_ENTRIES if fast else ENTRIES)) and m > bounds[-1]:
            bounds.append(m)
            acc, cnt = 0, 0
        acc += cost
        cnt += 1
    bounds.append(N0 + 1)
    if fast:
        chunked(f"htbD2{p}", lambda m: f"TbOKF (4 * ({kC} : ℤ) + 1) trD2{p} stD2{p} pdD2{p} {m}", bounds, N0 + 1)
    else:
        chunked(f"htbD2{p}", lambda m: f"TbOKRX {E} trD2{p} stD2{p} {m}", bounds, N0 + 1)
    w(f"""set_option maxRecDepth 100000 in
/-- **The rational check** `d2Cc ≥ {d['T']}`. -/
theorem CcD2{p}_ge : Q.Le {qlit(d['T'])} (d2Cc {g} {tb} {K2} {DN - 1} {d['a']} {d['b']} 12 CQ2 (trD2{p}.toL ({N0} + 1)) {N0}) := by
  decide +kernel

/-- **`Λ_{p}''(1)` is apart from `0`**: `Λ_{p} = LamPE ({sc}) 1 aₙ`, `aₙ = aₙ(y² + y = x³ − {-kC})`. -/
def LamD2{p}_der2_apart : Apart0 (LamPEDD ({sc}) 1 (CF.aN (SX.WXc ({kC}))) (a_kX_bd _) oneB) :=
  {"cube_der2_apartF" if fast else "cube_der2_apart"} h5D2{p} (a_kX_bd _) VD2{p} hGD2{p} he0D2{p} (by unfold e0D2{p}; decide) tabsD2{p} {DN - 1}
    trD2{p} stD2{p} {f"pdD2{p} " if fast else ""}htbD2{p} CcD2{p}_ge (d := {d['dd']}) (by decide)

end TDLean.Millennium.BSD.SX.CS.AD
""")
    for nm, ax in [(f"htbD2{p}", "[propext, Quot.sound]"), (f"LamD2{p}_der2_apart", "[propext, Quot.sound]")]:
        w(f"/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.{nm}' depends on axioms: {ax} -/")
        w("#guard_msgs (whitespace := lax) in")
        w(f"#print axioms TDLean.Millennium.BSD.SX.CS.AD.{nm}\n")
    txt = "\n".join(out)
    if fast:  # `…D2<p>` → `…D2F<p>`, module `BSDCubeDer2ndF<p>`
        import re
        txt = re.sub(rf"D2{p}(?![0-9])", f"D2F{p}", txt)
        txt = apfast.noncomp(re.sub(rf"BSDCubeDer2nd{p}(?![0-9])", f"BSDCubeDer2ndF{p}", txt))
    return txt


if __name__ == "__main__":
    fast = "--fast" in sys.argv
    sys.argv = [a for a in sys.argv if not a.startswith("--")]
    p = int(sys.argv[1])
    assert p % 9 == 1
    d = plan(p)
    nbox = sum(1 for m in range(d["N0"] + 1) if (m + 1) % 3 == 1 and d["sp"][m] == 0)
    print(f"p={p} N={d['N']} N0={d['N0']} ({d['N0'] / sqrt(d['N']):.2f}√N) Cc={float(d['Cc']):.4f} "
          f"I2={d['I2']:.4f} Cc/I2={float(d['Cc']) / d['I2']:.3f} T={d['T']} rows-entries={nbox}")
    if len(sys.argv) > 2:
        path = f"{sys.argv[2]}/BSDCubeDer2nd{'F' if fast else ''}{p}.lean"
        open(path, "w").write(lean_file(d, fast=fast))
        print("wrote", path)
