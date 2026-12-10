"""Route T, M4 (T5(i)): generate the choice-free upper bound |Re Lam_p(1)| <= delta for x^3 + y^3 = p,
p = 1 (mod 9) prime, as `lean/TDLean/Millennium/BSDRVZU<p>.lean`, an instance of the generic lemma
`BSDRVZU1.cube_lamU_le` (head/tail certificate with two-sided head enclosure).

  Lam_p = LamPE (scC p) 1 a_n (a_kX_bd k),  4k + 1 = -27 p^2  (the Lam of hecke_trick_cube_aN / cube_der2_apart)
  Re Lam_p(1) = 2 X0 sum_m a_{m+1}/(m+1) Y_m,  X0 = 1/lam,  lam = 2 pi/(3 sqrt3 p),  Y_m = e^{-(m+1) lam}.

Data (all checked by `decide +kernel` in Lean):
  * scale `ScUOk`: eH >= e^l, fH >= e^{-l}, bL <= beta = pi/sqrt8 <= bH (pi to 1e-18), iH >= 1/beta, xH >= eH iH,
    lamL <= lam <= lamH, rl/(D+1) <= e^{-lamH}, e^{-lamL} <= rh/(D+1) (Taylor, KL = KH = 32), D + 1 = 10^18;
  * head a_1 .. a_M (Braun tree, `TbOKXR` of BSDCubeDerM: zeros, coprime splits, theta rows of chiXM p w);
  * the pass `goU` (this script reproduces it exactly: Python // = Int.ediv for positive divisors) in chunks of CH
    terms from literal checkpoints;
  * tail constant Du = 12 (D+1)/(D+1-rh) (so 12 + Du r = Du exactly), and the four final rational checks.

Run: python3 -I rvz_u_gen.py p [outdir] [--fast]
  --fast  the head checked by `TbOKF` of `BSDCubeApFast` (character formula at the primes, Hecke recursion at
          prime powers; `tb_aNF`) in place of theta rows; declarations `…UF<p>`, module `BSDRVZUF<p>`.
          Without the flag the output is the committed one.
"""
import os
import sys
from fractions import Fraction as F
from decimal import Decimal, getcontext

HERE = os.path.dirname(os.path.abspath(__file__))
CUBE = os.path.join(HERE, "..", "cubesum")
if not os.path.isdir(CUBE):
    CUBE = "/shared/repos/theory/scripts/explore/cubesum"
sys.path.insert(0, CUBE)
from cslib import an_list  # noqa: E402
from certM_gen import split, braun, mbs  # noqa: E402
from der_genM import wS  # noqa: E402
from certM_gen import FAST_ENTRIES  # noqa: E402
import apfast  # noqa: E402

getcontext().prec = 80
DELTA = F(1, 20)          # the bound: |Re Lam_p(1)| <= 1/20  (theta_p = 0.5065, see rvz_u_theta.md)
DEN = 10 ** 18            # D + 1
QD = 10 ** 22             # denominators of the scale rationals
LD = 10 ** 16             # denominators of lamL, lamH
KT = 32                   # Taylor terms
CH = 1000                 # pass terms per kernel check
ROWBUDGET = 4000          # theta rows per table chunk
ENTRIES = 300             # entries per table chunk
QPIL2 = F(1570796326794896619, 10 ** 18)
QPIU2 = F(1570796326794896620, 10 ** 18)


def ceilF(x):
    return -((-x.numerator) // x.denominator)


def floorF(x):
    return x.numerator // x.denominator


def tm(q, k):
    t = F(1)
    for i in range(k):
        t = t * q / (i + 1)
    return t


def tay(q, k):
    return sum(tm(q, i) for i in range(k + 1))


def bound(q):
    return (abs(q.numerator) + q.denominator - 1) // q.denominator + 2


def D_(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def scale(p):
    N27 = 27 * p * p
    e = (Decimal(N27) / 32).sqrt()                        # e^l
    eH = F(int(e * QD) + 1, QD)
    assert F(N27, 32) <= eH * eH
    fH = F(int(QD / e) + 1, QD)
    assert F(32, N27) <= fH * fH
    bL = F(int(2 * D_(QPIL2) / Decimal(8).sqrt() * QD) - 1, QD)
    assert 8 * bL * bL <= (2 * QPIL2) ** 2
    bH = F(int(2 * D_(QPIU2) / Decimal(8).sqrt() * QD) + 2, QD)
    assert F(1, 8) * (2 * QPIU2) ** 2 <= bH * bH
    iH = F(ceilF(F(QD) / bL), QD)
    assert iH * bL >= 1
    xH = F(ceilF(eH * iH * QD), QD)
    lamL = F(floorF(F(LD) / xH), LD)
    assert lamL * xH <= 1
    lamH = F(ceilF(bH * fH * LD), LD)
    Ki = ceilF(eH)
    assert F(1, Ki + 1) * eH <= 1
    assert 2 * bound(lamL) <= KT and 2 * bound(lamH) <= KT
    tL = tay(lamL, KT) - tm(F(bound(lamL)), KT)
    tH = tay(lamH, KT) + tm(F(bound(lamH)), KT)
    rh = ceilF(F(DEN) / tL) + 1
    assert F(rh, DEN) * tL >= 1
    rl = floorF(F(DEN) / tH) - 1
    assert F(rl, DEN) * tH <= 1 and rl >= 0
    return dict(eH=eH, fH=fH, bL=bL, bH=bH, iH=iH, xH=xH, lamL=lamL, lamH=lamH, Ki=Ki, rl=rl, rh=rh)


def P4(t):
    return " ".join(f"({x})" if x < 0 else str(x) for x in t)


def fd(x, m):
    return x // (m + 1)


def cd(x, m):
    return -((-x) // (m + 1))


def lo(a, pl, ph, m):
    return fd(a * pl, m) if a >= 0 else fd(a * ph, m)


def hi(a, pl, ph, m):
    return cd(a * ph, m) if a >= 0 else cd(a * pl, m)


def step(st, a, m, rl, rh):
    pl, ph, sl, sh = st
    return (fd(pl * rl, DEN - 1), cd(ph * rh, DEN - 1), sl + lo(a, pl, ph, m), sh + hi(a, pl, ph, m))


def finals(sc, st):
    pl, ph, sl, sh = st
    Du = F(12 * DEN, DEN - sc["rh"])
    assert 12 + Du * F(sc["rh"], DEN) <= Du
    H = F(sh, DEN) + Du * F(ph, DEN)
    L = F(sl, DEN) - Du * F(ph, DEN)
    xH = sc["xH"]
    ok = H >= 0 and L <= 0 and 2 * xH * H <= DELTA and -DELTA <= 2 * xH * L
    return ok, Du, H, L


def plan(p):
    sc = scale(p)
    rl, rh = sc["rl"], sc["rh"]
    lam = 2 * 3.141592653589793 / (3 * 3 ** 0.5 * p)
    Mmax = int(25 / lam) + 10
    an = an_list(p, Mmax + 2)
    st = (rl, rh, 0, 0)
    M = None
    for m in range(Mmax):
        st = step(st, an[m + 1], m, rl, rh)
        n = m + 1
        if n % 50 == 0:
            ok, Du, H, L = finals(sc, st)
            if ok and float(2 * sc["xH"] * Du * F(st[1], DEN)) <= 0.6 * float(DELTA):
                M = n
                break
    assert M is not None
    return sc, an, M


def lean_file(p, sc, an, M, fast=False):
    if fast:
        with apfast.compact():
            return _lean_file(p, sc, an, M, fast=fast)
    return _lean_file(p, sc, an, M, fast=fast)


def _lean_file(p, sc, an, M, fast=False):
    k = -(27 * p * p + 1) // 4
    w0 = wS(p)
    rl, rh = sc["rl"], sc["rh"]
    tbl = [an[m + 1] for m in range(M)]
    sp = [split(m + 1) for m in range(M)]
    for m in range(M):
        if sp[m]:
            u, v = sp[m], (m + 1) // sp[m]
            assert tbl[m] == tbl[u - 1] * tbl[v - 1]
    if fast:
        sp, pdF = apfast.fast_data(4 * k + 1, tbl)
    # the pass, in chunks
    bnd = list(range(0, M, CH)) + [M]
    states = [(rl, rh, 0, 0)]
    st = states[0]
    for c in range(len(bnd) - 1):
        for m in range(bnd[c], bnd[c + 1]):
            st = step(st, tbl[m], m, rl, rh)
        states.append(st)
    ok, Du, H, L = finals(sc, st)
    assert ok
    lamv = 2 * 3.141592653589793 / (3 * 3 ** 0.5 * p)
    S = sum(an[n] / n * 2.718281828459045 ** (-lamv * n) for n in range(1, len(an)))
    Lam = 2 * S / lamv
    tail = float(2 * sc["xH"] * Du * F(st[1], DEN))

    def q(x):
        return f"⟨{x.numerator}, {x.denominator}, by decide⟩"

    D = DEN - 1
    args = (f"{q(sc['eH'])} {q(sc['fH'])} {q(sc['bL'])} {q(sc['bH'])} {q(sc['iH'])} {q(sc['xH'])} "
            f"{q(sc['lamL'])} {q(sc['lamH'])} {sc['Ki']} {KT} {KT} {D} {rl} {rh}")
    out = []
    w = out.append
    w(f"""/-
  TDLean.Millennium.BSDRVZU{p} -- **`x³ + y³ = {p}`: `|Re Λ_{p}(1)| ≤ 1/20`** (route T, M4, T5(i); choice-free).

  Generated by `scripts/explore/rvz/rvz_u_gen.py {p}{" --fast" if fast else ""}`. An instance of `BSDRVZU1.cube_lamU_le` for
  `y² + y = x³ − {-k}` (`4k + 1 = −27·{p}²`, the minimal model of `x³ + y³ = {p}`, scale `scC`, root number `+1`):

  * `SU{p}`: the scale data (`e^ℓ ≤ {float(sc['eH']):.6f}`, `λ = 2π/(3√3·{p}) ∈ [{float(sc['lamL']):.12f}, {float(sc['lamH']):.12f}]`,
    `e^{{−λ}}` to `10⁻¹⁸`, `X₀ = 1/λ ≤ {float(sc['xH']):.6f}`);
  * the head `a₁, …, a_{M}` as the tree `trU{p}` ({"`TbOKF`: zeros, coprime splits and prime powers `stU" + str(p) + "`, the\n    character formula at the primes `pdU" + str(p) + "`" if fast else f"`TbOKXR`: zeros, coprime splits `stU{p}`, theta rows of\n    `chiXM {p} {w0}`, `wS {p} = {w0}`"});
  * the pass `goU` over the head in {len(bnd) - 1} pieces of `{CH}` terms (`gpU{p}_i`, literal checkpoints), so
    `invU{p}`: the head invariant at `{M}`;
  * the tail constant `Du = 12·10¹⁸/(10¹⁸ − rh)` and the final checks: numerically `Re Λ_{p}(1) ≈ {Lam:.2e}`, tail
    contribution `≤ {tail:.4f}`, enclosure `2X₀[L, H] ⊆ [{float(2 * sc['xH'] * L):.4f}, {float(2 * sc['xH'] * H):.4f}]`;
  * **`lamU{p}_le`**: `|Re Λ_{p}(1)| ≤ 1/20` for `Λ_{p} = LamPE (scC {p}) 1 aₙ (a_kX_bd _)` (the `Λ` of
    `hecke_trick_cube_aN` and `LamD2{p}_der2_apart`). Since `5184·T_p³ ∈ ℤ` and `Λ_p(1) = 8.76599…·T_p`
    (`scripts/explore/rvz/rvz_u_theta.md`), `T_p ≠ 0` would give `|Λ_p(1)| ≥ 0.5065`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDRVZU1{chr(10) + "import TDLean.Millennium.BSDCubeApFast" if fast else ""}

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

{f"theorem isPrimeU{p} : IsPrime {p} := primeF_ok (by decide +kernel)" if fast else f"""theorem isPrimeU{p} : IsPrime {p} := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩"""}

theorem h5U{p} : 5 ≤ {p} := by decide

theorem hkU{p} : 4 * ({k} : ℤ) + 1 = Ec {p} := by decide

{"" if fast else f"theorem hwU{p} : wS {p} = {w0} := by decide +kernel"}

/-- Joining two consecutive chunks of a kernel check. -/
theorem joinU{p} {{P : ℕ → Prop}} {{B L : ℕ}} (h1 : ∀ m, m < B → P m) (h2 : ∀ i, i < L → P (B + i)) :
    ∀ m, m < B + L → P m := fun m hm =>
  (Nat.lt_or_ge m B).elim (h1 m) fun h => by
    have h3 := h2 (m - B) (by omega)
    rwa [Nat.add_sub_of_le h] at h3

set_option maxRecDepth 100000 in
/-- **The scale data** of `scC {p}`. -/
theorem SU{p} : ScUOk {p} h5U{p} {args} where
  hEh0 := by decide +kernel
  hEh := by decide +kernel
  hFh0 := by decide +kernel
  hFh := by decide +kernel
  hbL0 := by decide +kernel
  hbL := by decide +kernel
  hbH0 := by decide +kernel
  hbH := by decide +kernel
  hiH := by decide +kernel
  hiH0 := by decide +kernel
  hxH := by decide +kernel
  hlamL := by decide +kernel
  hlamL0 := by decide +kernel
  hlamH := by decide +kernel
  hKi := by decide +kernel
  hKL := by decide +kernel
  hrh := by decide +kernel
  hrh0 := by decide +kernel
  hKH := by decide +kernel
  hrl := by decide +kernel
  hrl0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- large literal tables and long kernel checks
/-- `a₁, …, a_{M}` of `y² + y = x³ − {-k}` (Braun tree). -/
def trU{p} : BTM ℤ := {braun(tbl)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- large literal tables and long kernel checks
/-- The coprime splits (`0`: rows or zero). -/
def stU{p} : BTM ℕ := {braun(sp)}
""")
    if fast:
        w(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The prime data `(a, b, w)`: `π = a + bω` primary of norm `n`, `n ∣ w² + w + 1`, `n ∣ a + bw`. -/
def pdU{p} : BTM (ℤ × ℤ × ℤ) := {braun([apfast.pd_lit(x) for x in pdF])}
""")

    def row_bounds():
        b, acc, cnt = [0], 0, 0
        for m in range(M):
            n = m + 1
            cost = (2 * mbs(n) + 1) if (n % 3 == 1 and sp[m] == 0 and not fast) else 0
            if (acc + cost > ROWBUDGET or cnt >= (FAST_ENTRIES if fast else ENTRIES)) and m > b[-1]:
                b.append(m)
                acc, cnt = 0, 0
            acc += cost
            cnt += 1
        return b + [M]

    def pred(m):
        if fast:
            return f"TbOKF (4 * ({k} : ℤ) + 1) trU{p} stU{p} pdU{p} {m}"
        return f"TbOKXR {p} {w0} trU{p} stU{p} {m}"
    rb = row_bounds()
    nch = len(rb) - 1
    for c in range(nch):
        A0, Ln = rb[c], rb[c + 1] - rb[c]
        w("set_option maxRecDepth 100000 in")
        if c == 0:
            w(f"theorem htbU{p}_{c} : ∀ m, m < {Ln} → {pred('m')} := by decide +kernel\n")
        else:
            w(f"theorem htbU{p}_{c} : ∀ i, i < {Ln} → {pred(f'({A0} + i)')} := by decide +kernel\n")
    w("set_option maxHeartbeats 4000000 in")
    w("-- joining the chunks of a long kernel check")
    w(f"theorem htbU{p} : ∀ m, m < {M - 1} + 1 → {pred('m')} := by")
    P = f"(P := fun m => {pred('m')})"
    w(f"  have H0 := htbU{p}_0")
    for c in range(1, nch):
        w(f"  have H{c} := joinU{p} {P} H{c - 1} htbU{p}_{c}")
    w(f"  exact H{nch - 1}")
    w("")
    w(f"/-- `aₙ = trU{p}[n − 1]` on the head. -/")
    w(f"theorem haU{p} : ∀ i, i < {M - 1} + 1 → CF.aN (SX.WXc ({k})) (i + 1) = trU{p}.get 0 i :=")
    w(f"  tb_aNF htbU{p}\n" if fast else f"  tb_aNX isPrimeU{p} h5U{p} hwU{p} hkU{p} htbU{p}\n")
    for c in range(len(bnd) - 1):
        a, b = states[c], states[c + 1]
        n0, n = bnd[c], bnd[c + 1] - bnd[c]
        w("set_option maxRecDepth 100000 in")
        w(f"theorem gpU{p}_{c} : goU {rl} {rh} {D} trU{p} {n} {n0} {P4(a)} =")
        w(f"    ({b[0]}, {b[1]}, {b[2]}, {b[3]}) := by decide +kernel\n")
    last = states[-1]
    w(f"/-- **The head invariant** at `{M}`. -/")
    w(f"theorem invU{p} : InvU (scC {p} h5U{p}) (CF.aN (SX.WXc ({k}))) {D} {M} {P4(last)} := by")
    w(f"  have H0 : InvU (scC {p} h5U{p}) (CF.aN (SX.WXc ({k}))) {D} 0 {rl} {rh} 0 0 := cube_invU0 SU{p}")
    for c in range(len(bnd) - 1):
        b = states[c + 1]
        w(f"  have H{c + 1} : InvU (scC {p} h5U{p}) (CF.aN (SX.WXc ({k}))) {D} {bnd[c + 1]} {P4(b)} :=")
        w(f"    cube_invU SU{p} haU{p} (by decide) H{c} gpU{p}_{c}")
    w(f"  exact H{len(bnd) - 1}\n")
    Dq = q(Du)
    w(f"""set_option maxRecDepth 100000 in
/-- **`|Re Λ_{p}(1)| ≤ 1/20`** for `Λ_{p} = LamPE (scC {p}) 1 aₙ(y² + y = x³ − {-k})` (choice-free). -/
theorem lamU{p}_le :
    R.Le (R.abs (LamPE (scC {p} h5U{p}) 1 (CF.aN (SX.WXc ({k}))) (a_kX_bd _) oneB).re) (R.ofQ ⟨1, 20, by decide⟩) :=
  cube_lamU_le SU{p} invU{p} (Du := {Dq}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end TDLean.Millennium.BSD.SX.CS.AD
""")
    for nm, ax in [(f"isPrimeU{p}", "[propext, Quot.sound]" if fast else "[propext]"), (f"SU{p}", "[propext, Quot.sound]"),
                   (f"htbU{p}", "[propext, Quot.sound]"), (f"invU{p}", "[propext, Quot.sound]"),
                   (f"lamU{p}_le", "[propext, Quot.sound]")]:
        w(f"/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.{nm}' depends on axioms: {ax} -/")
        w("#guard_msgs (whitespace := lax) in")
        w(f"#print axioms TDLean.Millennium.BSD.SX.CS.AD.{nm}\n")
    txt = "\n".join(out)
    if fast:  # `…U<p>` → `…UF<p>`, module `BSDRVZUF<p>`
        import re
        txt = apfast.noncomp(re.sub(rf"U{p}(?![0-9])", f"UF{p}", txt))
    return txt, dict(M=M, Lam=Lam, tail=tail, lo=float(2 * sc["xH"] * L), hi=float(2 * sc["xH"] * H),
                                chunks=len(bnd) - 1, tbchunks=nch)


if __name__ == "__main__":
    fast = "--fast" in sys.argv
    sys.argv = [a for a in sys.argv if not a.startswith("--")]
    p = int(sys.argv[1])
    assert p % 9 == 1
    sc, an, M = plan(p)
    txt, info = lean_file(p, sc, an, M, fast=fast)
    print(f"p={p} M={M} {info}")
    if len(sys.argv) > 2:
        path = f"{sys.argv[2]}/BSDRVZU{'F' if fast else ''}{p}.lean"
        open(path, "w").write(txt)
        print("wrote", path)
