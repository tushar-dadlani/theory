import TDLean.Millennium.HeckeC5Assembly
import TDLean.Constructive.ArcSin
import TDLean.Constructive.ComplexLog
import TDLean.Constructive.CxFourier
import TDLean.Constructive.CxDeriv
import TDLean.Constructive.DirichletTerm
import TDLean.Constructive.Taylor

/-!
# Non-vacuity of `sixteen_dvd_Sp`: what a model must look like (audit 2026-12, M2)

`HeckeC5Assembly.sixteen_dvd_Sp` takes free data `κ, S, e, Ev, Y, Ob`. The audit
(`docs/audit/millennium_2026-12.md`, M2) asks whether its hypotheses are jointly satisfiable.
This file does three things.

1. **A term of `InvOrbit CxQ`** (`orb3`, and `InvOrbit.neg`): the `3`-torsion fixed point of the
   doubling map, `x₀ = √(3 + 2√3)·√3/3`, `x₀² = 1 + 2/√3`, `3x₀⁴ − 6x₀² − 1 = 0`, with
   `1/x₀ = x₀(2√3 − 3)` and `1/(x₀² − 1) = √3/2`. The square roots are `R.sqrtP` (constructive).
   So the type of `Ob` is inhabited.
2. **Necessity** (`coc_even`): in any model, at every nonzero label `v`, the cocycle at `v` and at
   `σ²v = −v` together with the `[i]`-action give `(X_v − i)(e(v) + e(−v) − 2e(0,0)) = −2(1 − i)`.
   So the even part of `e` is forced by `X`, and `X_v ≠ i`.
3. **Sufficiency / reduction** (`hyps_of_rho`, `sixteen_dvd_Sp_reduced`): take `ζ = 1`. Then
   `κ` constant, `S = 0`, `Ev = Y = 0` satisfy (S), (K′), the cocycle and the `[i]`-action for
   `Y` and `Ev`, provided `(X_v − i)(e(v) − e(0,0)) = −(1 − i)` at nonzero labels, i.e.
   `e(v) = e(0,0)·(X_v + i)/(X_v − i)`. **The hypotheses of `sixteen_dvd_Sp` are therefore
   satisfiable as soon as there are doubling orbits `Ob` with `X(σv) = −X(v)` such that
   `e := e(0,0)·ρ`, `ρ = (X + i)/(X − i)`, satisfies (Dist) and `2e(0,0) = 1 + i`**
   (the `ρ`-system `Σ_y ρ(x,y) = π̄·ρ(cx, 0)`, `Σ_x ρ(x,y) = π·ρ(0, cy)`, `ρ(0,0) = 1`).

Conversely the `ρ`-system is necessary: `coc_even` forces the even part `v ↦ (e(v) + e(−v))/2` to
be `e(0,0)·ρ(v)`, and (Dist) splits into its even and odd parts (rows `x`, `−x`), the even part
being exactly the `ρ`-system (the odd part can be taken `0`). So **the hypotheses of
`sixteen_dvd_Sp` are jointly satisfiable iff the `ρ`-system has a solution with every `X_v` a
point of a periodic doubling orbit** (an `x`-coordinate of odd-order torsion of `y² = x³ − x`).

The `ρ`-system is solved by the analytic labels `X(x, y) = x([β]P)` (`P` a primitive `p`-torsion
point, `β ∈ ℤ[i]/p ↔ (x, y)` by CRT, `σ ↔ [i]`), numerically to `10⁻¹³` at `p = 17`,
`π = 1 + 4i`, `r = 4`, `c = 2`, for every primitive `P` (`scripts/explore/audit/rho_true.py`):
the rows are the distribution relation `Σ_{T ∈ E[π̄]} ρ(Q + T) = π̄·ρ([π̄]Q)`. That is a model in
`ℂ` (classically `CxQ ≅ ℂ`); **it is not built here**: it needs the `17`-torsion `x`-coordinates
(degree `64` over `ℚ(i)` for `x²`) as explicit elements of `CxQ`, and the distribution relations
for them. Small torsion does not obviously help: with `X` drawn from the `3`-torsion
(`β = (−1 ± √3)/2`, `β := (ρ + ρ⁻¹)/2 = (X² − 1)/(X² + 1)`) and the `(2 ± i)`-torsion
(`β = (−1 ± i)/2`) the row `x = 0`, `Σ_{j=1}^{4} β(X_j) = −i` over the four `σ`-orbits of the
axis, already fails (real part `−2 + (√3/2)·n`, `n ∈ ℤ`); the full `5`-torsion passes that row
(`r0_search.py`), but the whole system (`18` equations, `72` orbit choices) was not searched.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5NonVacuity

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_congr rsum_mul_left rsum_cast)
open TDLean.Millennium.HeckeC5Split (chi)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)

/-! ## 1. A term of `InvOrbit CxQ` -/

/-- The negated orbit: the doubling map is odd in `x`. -/
def InvOrbit.neg {A : Type*} [CommRing A] (O : InvOrbit A) : InvOrbit A where
  xs j := -O.xs j
  k := O.k
  hk := O.hk
  step j := by linear_combination O.step j
  per := by rw [O.per]
  xinv j := -O.xinv j
  minv := O.minv
  hx j := by linear_combination O.hx j
  hm j := by linear_combination O.hm j

theorem InvOrbit.neg_xs {A : Type*} [CommRing A] (O : InvOrbit A) (j : ℕ) :
    (InvOrbit.neg O).xs j = -O.xs j := rfl

/-- `3 > 0`. -/
def pb3 : R.PosBound (R.ofQ 3) := R.posBound_of_ge 0 (R.ofQ_le (by decide))

/-- `√3` as a constructive real. -/
def rs3 : R := R.sqrtP (R.ofQ 3) pb3

theorem rs3_nonneg : R.Le (R.ofQ 0) rs3 := R.exp_nonneg _

/-- `3 + 2√3`. -/
def ry : R := R.ofQ 3 + R.ofQ 2 * rs3

/-- `3 + 2√3 ≥ 1`. -/
def pby : R.PosBound ry := by
  refine R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (by decide : Q.Le (Q.invSucc 0) 3)) ?_)
  have h0 : R.Le (R.ofQ 0) (R.ofQ 2 * rs3) := R.ofQ_mul_nonneg (by decide) rs3_nonneg
  have h1 : R.Le (R.ofQ 3 + R.ofQ 0) ry := R.add_le_add (R.le_of_eqv (R.eqv_refl _)) h0
  refine R.le_trans (R.le_of_eqv ?_) h1
  exact R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))

/-- `√(3 + 2√3)`. -/
def ru : R := R.sqrtP ry pby

/-- `√3 ∈ CxQ`. -/
def S3 : CxQ := CxQ.mk (Cx.ofR rs3)

/-- `√(3 + 2√3) ∈ CxQ`. -/
def U3 : CxQ := CxQ.mk (Cx.ofR ru)

theorem ofR_congr {a b : R} (h : R.Eqv a b) : Cx.Eqv (Cx.ofR a) (Cx.ofR b) :=
  ⟨h, R.eqv_refl _⟩

theorem mk_ofR_mul (a b : R) : CxQ.mk (Cx.ofR (a * b)) = CxQ.mk (Cx.ofR a) * CxQ.mk (Cx.ofR b) :=
  CxQ.mk_eq_mk (Cx.ofR_mul' a b)

theorem mk_ofR_add (a b : R) : CxQ.mk (Cx.ofR (a + b)) = CxQ.mk (Cx.ofR a) + CxQ.mk (Cx.ofR b) :=
  CxQ.mk_eq_mk (Cx.ofR_add a b)

theorem mk_three : CxQ.mk (Cx.ofR (R.ofQ 3)) = 3 := rfl

theorem mk_two : CxQ.mk (Cx.ofR (R.ofQ 2)) = 2 := rfl

theorem S3_sq : S3 * S3 = 3 := by
  unfold S3
  rw [← mk_ofR_mul, ← mk_three]
  exact CxQ.mk_eq_mk (ofR_congr (R.sqrtP_sq _ _))

theorem U3_sq : U3 * U3 = 3 + 2 * S3 := by
  unfold U3 S3
  rw [← mk_ofR_mul, ← mk_three, ← mk_two, ← mk_ofR_mul, ← mk_ofR_add]
  exact CxQ.mk_eq_mk (ofR_congr (R.sqrtP_sq _ _))

theorem three_mul_inv3 : (3 : CxQ) * CxQ.invInt 3 = 1 := by
  have h := CxQ.intCast_mul_invInt (d := 3) (by decide)
  rw [Int.cast_ofNat] at h
  exact h

/-- **The `3`-torsion fixed point** `x₀ = √(3 + 2√3)·√3/3`. -/
def x0 : CxQ := U3 * S3 * CxQ.invInt 3

theorem x0_sq : x0 ^ 2 = (3 + 2 * S3) * CxQ.invInt 3 := by
  unfold x0
  linear_combination (S3 ^ 2 * CxQ.invInt 3 ^ 2) * U3_sq
    + ((3 + 2 * S3) * CxQ.invInt 3 ^ 2) * S3_sq + ((3 + 2 * S3) * CxQ.invInt 3) * three_mul_inv3

/-- `3x₀⁴ − 6x₀² − 1 = 0`, in doubling form: `x₀ = x(2P)`. -/
theorem x0_step : x0 * (4 * x0 * (x0 ^ 2 - 1)) = (x0 ^ 2 + 1) ^ 2 := by
  have h := x0_sq
  linear_combination (3 * (x0 ^ 2 + (3 + 2 * S3) * CxQ.invInt 3) - 6) * h
    + (1 + CxQ.invInt 3 * (21 + 12 * S3)) * three_mul_inv3 + 12 * CxQ.invInt 3 ^ 2 * S3_sq

theorem x0_inv : x0 * (x0 * (2 * S3 - 3)) = 1 := by
  linear_combination (2 * S3 - 3) * x0_sq + 4 * CxQ.invInt 3 * S3_sq + three_mul_inv3

theorem x0_minv : (x0 ^ 2 - 1) * (S3 * CxQ.invInt 2) = 1 := by
  linear_combination (S3 * CxQ.invInt 2) * x0_sq + (2 * CxQ.invInt 3 * CxQ.invInt 2) * S3_sq
    + (S3 * CxQ.invInt 2 + 1) * three_mul_inv3 + 3 * CxQ.invInt 3 * V5Assembly.cxq_two_mul_half

/-- **A term of `InvOrbit CxQ`**: the constant orbit at the `3`-torsion fixed point `x₀`
(`k = 1`). -/
def orb3 : InvOrbit CxQ where
  xs _ := x0
  k := 1
  hk := le_refl 1
  step _ := x0_step
  per := rfl
  xinv _ := x0 * (2 * S3 - 3)
  minv _ := S3 * CxQ.invInt 2
  hx _ := x0_inv
  hm _ := x0_minv

theorem invOrbit_nonempty : Nonempty (InvOrbit CxQ) := ⟨orb3⟩

/-! ## 2. Necessity: the even part of `e` is forced by `X` -/

/-- **Cocycle at `v` and at `σ²v = −v`.** With `X(σ²v) = X(v)`, `Ev(σ²v) = −Ev(v)`,
`Y(σ²v) = −Y(v)` (two steps of the `[i]`-action): `(X − i)(e(v) + e(−v) − 2e₀₀) = −2(1 − i)`. -/
theorem coc_even {A : Type*} [CommRing A] {i X X' e e' e00 E E' Y Y' : A}
    (h1 : (X - i) * (e - e00 - E) = Y - (1 - i)) (h2 : (X' - i) * (e' - e00 - E') = Y' - (1 - i))
    (hX : X' = X) (hE : E' = -E) (hY : Y' = -Y) :
    (X - i) * (e + e' - 2 * e00) = -2 * (1 - i) := by
  subst hX hE hY
  linear_combination h1 + h2

/-! ## 3. Sufficiency: the reduction to the `ρ`-system -/

/-- `Σ_{a<p} χ(a) = 0` in `CxQ`. -/
theorem rsum_chi {p : ℕ} (hp : IsPrime p) : rsum (fun a => (chi p a : CxQ)) p = 0 := by
  unfold chi
  rw [rsum_cast (fun a => TDLean.Millennium.BSD.CF.leg p (a : ℤ)) p,
    TDLean.Millennium.BSD.CF.sum_leg hp, Int.cast_zero]

/-- **Reduction.** For `ζ = 1`, any `e` with `(X_v − i)(e(v) − e(0,0)) = −(1 − i)` at nonzero
labels gives (S) with `S = 0`, (K′), the cocycle and the `[i]`-action for `Ev = Y = 0`. -/
theorem hyps_of_rho {p : ℕ} (hp : IsPrime p) (r : ℕ) (e : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (he : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (e x y - e 0 0) = -(1 - CxQ.i)) :
    ∃ (κ : ℕ → CxQ) (Ev Y : ℕ → ℕ → CxQ),
      ((0 : ℤ) : CxQ) = rsum (fun a => chi p a * κ a) p ∧
      (∀ a, a < p → (p : CxQ) * κ a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
        (1 : CxQ) ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p) ∧
      (∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
        ((Ob x y).xs 0 - CxQ.i) * (e x y - e 0 0 - Ev x y) = Y x y - (1 - CxQ.i)) ∧
      (∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
        Ev (r * x % p) ((p - r) * y % p) = -CxQ.i * Ev x y) ∧
      (∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
        Y (r * x % p) ((p - r) * y % p) = CxQ.i * Y x y) := by
  have hp0 : ((p : ℤ)) ≠ 0 := by have := hp.1; omega
  let Z : CxQ := (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
    e (φ1 p r u v) (φ2 p r u v)) p) p
  refine ⟨fun _ => CxQ.invInt p * Z, fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rsum_congr p (h := fun a => (CxQ.invInt p * Z) * chi p a) fun a _ => mul_comm _ _,
      rsum_mul_left, rsum_chi hp, mul_zero, Int.cast_zero]
  · intro a _
    have h1 : rsum (fun u => rsum (fun v =>
        (1 : CxQ) ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p
        = rsum (fun u => rsum (fun v => e (φ1 p r u v) (φ2 p r u v)) p) p :=
      rsum_congr p fun u _ => rsum_congr p fun v _ => by rw [one_pow, one_mul]
    rw [h1, ← mul_assoc]
    have h2 : (p : CxQ) * CxQ.invInt p = 1 := by
      have := CxQ.intCast_mul_invInt hp0
      rwa [Int.cast_natCast] at this
    rw [h2, one_mul]
  · intro x y hx hy hxy
    rw [sub_zero, zero_sub]
    exact he x y hx hy hxy
  · intro _ _ _ _ _
    rw [mul_zero]
  · intro _ _ _ _ _
    rw [mul_zero]

/-- **`sixteen_dvd_Sp` reduced to the `ρ`-system.** With `ζ = 1`, `S = 0`, `Ev = Y = 0`: the
remaining hypotheses of `sixteen_dvd_Sp` are (Dist), `2e(0,0) = 1 + i`, `X(σv) = −X(v)` and the
relation `(X_v − i)(e(v) − e(0,0)) = −(1 − i)` (`e = e(0,0)·(X + i)/(X − i)`). Any such data
instantiates `sixteen_dvd_Sp` (the conclusion `16 ∣ 0` is then trivial; the content is that the
instantiation type-checks against the actual theorem). -/
theorem sixteen_dvd_Sp_reduced {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (e : ℕ → ℕ → CxQ) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (he : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (e x y - e 0 0) = -(1 - CxQ.i))
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      (Ob (r * x % p) ((p - r) * y % p)).xs 0 = -(Ob x y).xs 0) :
    16 ∣ (0 : ℤ) := by
  obtain ⟨κ, Ev, Y, hS, hK, hcoc, hEσ, hYσ⟩ := hyps_of_rho hp r e Ob he
  exact HeckeC5Assembly.sixteen_dvd_Sp hp h8 hsum hb2 hprim hrp hr hc (one_pow p) κ 0 e Ev Y Ob
    hS hK hDpb hDp h2e hcoc hEσ hXσ hYσ

end TDLean.Millennium.HeckeC5NonVacuity

/-- info: 'TDLean.Millennium.HeckeC5NonVacuity.orb3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NonVacuity.orb3
/-- info: 'TDLean.Millennium.HeckeC5NonVacuity.invOrbit_nonempty' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NonVacuity.invOrbit_nonempty
/-- info: 'TDLean.Millennium.HeckeC5NonVacuity.coc_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NonVacuity.coc_even
/-- info: 'TDLean.Millennium.HeckeC5NonVacuity.hyps_of_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NonVacuity.hyps_of_rho
/-- info: 'TDLean.Millennium.HeckeC5NonVacuity.sixteen_dvd_Sp_reduced' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NonVacuity.sixteen_dvd_Sp_reduced
