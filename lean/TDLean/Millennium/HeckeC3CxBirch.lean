import TDLean.Millennium.HeckeC3CxSig
import TDLean.Millennium.HeckeC3Norm

/-!
# Route C, step C3-8 (part 4): `16 ∣ S_p` from `Cx`-level C3 data

`HeckeC3Norm.sixteen_dvd_birch_analytic` restated with every `CxQ` hypothesis replaced by its `Cx` (setoid,
`Eqv`) counterpart, via the transfer layer `HeckeC3Cx`:

* **`eTc p r x y : Cx`**, the `Cx` form of the table `eT p r x y = c·L_g(β(x, y))` (`mk_eTc`, `rfl`);
* **`sixteen_dvd_birch_cx_gen`**: inputs `Ev Y : ℕ → ℕ → Cx`, `Ob : ℕ → ℕ → InvOrbitCx` and, for `x, y < p`
  not both `0`, the four `Eqv` laws
  - cocycle `(x₀ − i)(e(x,y) − e(0,0) − E(x,y)) ≈ Y(x,y) − (1 − i)`,
  - `E(σv) ≈ −i·E(v)`, `x₀(σv) ≈ −x₀(v)`, `Y(σv) ≈ i·Y(v)`;
* **`sixteen_dvd_birch_cx`**: the same with **`hXσ` discharged** (`HeckeC3CxSig.hXsig_of_ell`): instead of
  `x₀(σv) ≈ −x₀(v)` it takes the CM law `hCM : Cx.EllCM` (the theorem `Cx.ellCM` of `CxEllCM`, which cannot be
  imported next to `HeckeC3Norm` because of a `Cx.cmW` name clash), the value form
  `XN(wpt v) ≈ x₀(v)·XD(wpt v)` of `x₀(v) = X(wpt v)` at the torsion point `wpt v = β/p`, and inverses of
  `XD(wpt v) = θ₁(π·wpt v)²` (apartness).

Remaining `Cx`-level inputs: the cocycle at `u₂`, the `σ`-laws for `E` and `Y`, the orbit data (doubling
orbits with their inverses, e.g. via `orbitOfEll`), and the inverses of `XD` at the torsion points.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.BSD
open TDLean.Millennium.HeckeC3Norm (eT phAp sixteen_dvd_birch_analytic)

/-- **The C3 table in `Cx`**: `c·L_g(β(x, y))` with `c = p·Φ̂⁻¹·(1 + i)·(1/2)`. -/
def eTc (p r x y : ℕ) : Cx :=
  (((Cx.ofZ (p : ℤ) * Cx.inv MCx.PhZ41 phAp) * (Cx.ofR (R.ofQ 1) + Cx.I)) * CxQ.cq (CxQ.qinv 2))
    * Cx.eLab p r x y

theorem mk_eTc (p r x y : ℕ) : CxQ.mk (eTc p r x y) = eT p r x y := rfl

/-- **`16 ∣ S_p` from `Cx`-level data** (all four C3 hypotheses as `Eqv` laws). -/
theorem sixteen_dvd_birch_cx_gen {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (Ev Y : ℕ → ℕ → Cx) (Ob : ℕ → ℕ → InvOrbitCx)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (((Ob x y).xs 0 + -Cx.I) * (eTc p r x y + -eTc p r 0 0 + -Ev x y))
        (Y x y + -(Cx.ofR (R.ofQ 1) + -Cx.I)))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Ev (r * x % p) ((p - r) * y % p)) (-Cx.I * Ev x y))
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv ((Ob (r * x % p) ((p - r) * y % p)).xs 0) (-(Ob x y).xs 0))
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Y (r * x % p) ((p - r) * y % p)) (Cx.I * Y x y)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  refine sixteen_dvd_birch_analytic hp h8 hsum hb2 hprim hrp hr hc
    (fun x y => CxQ.mk (Ev x y)) (fun x y => CxQ.mk (Y x y)) (fun x y => (Ob x y).toQ)
    ?_ (fun x y hx hy hne => CxQ.mk_eq_mk (hEσ x y hx hy hne))
    (fun x y hx hy hne => CxQ.mk_eq_mk (hXσ x y hx hy hne))
    (fun x y hx hy hne => CxQ.mk_eq_mk (hYσ x y hx hy hne))
  intro x y hx hy hne
  have h := CxQ.mk_eq_mk (hcoc x y hx hy hne)
  change (CxQ.mk ((Ob x y).xs 0) + -CxQ.i) * (eT p r x y + -eT p r 0 0 + -CxQ.mk (Ev x y))
    = CxQ.mk (Y x y) + -(1 + -CxQ.i) at h
  rw [InvOrbitCx.toQ_xs]
  linear_combination h

/-- **`16 ∣ S_p` from `Cx`-level data, with `hXσ` discharged.** For a prime `p ≡ 1 (mod 8)`,
`p = a₀² + b₀²` (`b₀` even, `a₀ + b₀ ≡ 1 mod 4`), `r² ≡ −1`, `c ≡ 2a₀ (mod p)`: given the CM law, the
cocycle at `u₂` and the `σ`-laws for `E`, `Y` (as `Eqv`), and orbits `Ob v : InvOrbitCx` starting at
`X(wpt v)` (value form, with inverses of `XD(wpt v)`), **`16 ∣ Re S_p`** and `Im S_p = 0`. -/
theorem sixteen_dvd_birch_cx (hCM : Cx.EllCM) {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (Ev Y : ℕ → ℕ → Cx) (Ob : ℕ → ℕ → InvOrbitCx) (dX : ℕ → ℕ → Cx)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (((Ob x y).xs 0 + -Cx.I) * (eTc p r x y + -eTc p r 0 0 + -Ev x y))
        (Y x y + -(Cx.ofR (R.ofQ 1) + -Cx.I)))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Ev (r * x % p) ((p - r) * y % p)) (-Cx.I * Ev x y))
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Y (r * x % p) ((p - r) * y % p)) (Cx.I * Y x y))
    (hX0 : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXN (wpt p r x y)) ((Ob x y).xs 0 * Cx.ellXD (wpt p r x y)))
    (hdX : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXD (wpt p r x y) * dX x y) (Cx.ofR (R.ofQ 1))) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 :=
  sixteen_dvd_birch_cx_gen hp h8 hsum hb2 hprim hrp hr hc Ev Y Ob hcoc hEσ
    (fun x y hx hy hne => CxQ.eqv_of_mk_eq (hXsig_of_ell hCM hp hrp hr Ob dX hX0 hdX x y hx hy hne)) hYσ

end TDLean.Millennium.HeckeC3Cx
