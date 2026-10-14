/-
  TDLean.Spectral.MidpointQuad

  ORACLE: spectral-theory/MidpointQuad.v

  What is proved. The one-panel midpoint rule with the classical error constant: if `f` has
  derivative `f'` on `[c - r, c + r]` and `f'` is `M2`-Lipschitz there, then
  * `taylor1_bound`: `|f x - f c - f' c (x - c)| ≤ M2 (x - c)² / 2` on the interval;
  * `midpoint_single`: `|∫_{c-r}^{c+r} f - 2 r f c| ≤ M2 r³ / 3`;
  with the supporting derivatives (`dlim_lin`, `dlim_sq`, `dlim_sq2`, `dlim_cube`),
  antiderivatives (`antideriv_lin`, `antideriv_sq`), continuity lemmas and the two moment
  integrals `∫ (y - c) = 0`, `∫ (y - c)² = 2 r³ / 3` over `[c - r, c + r]`
  (`int_lin_zero`, `int_sq_val`). All 13 results are ported, none pending.

  mathlib identifications.
  * `derivable_pt_lim f x l` ↦ `HasDerivAt f l x` (`CoqReals.derivable_pt_lim_iff`),
    `continuity_pt` ↦ `ContinuousAt`, `antiderivative` is Coq's own (`CoqReals`), proved
    through `CoqReals.antiderivative_iff`.
  * `RiemannInt pr` ↦ `∫ y in c - r..c + r` (`RiemannInt.RiemannInt_eq`); the `_coq`
    versions of `int_lin_zero`, `int_sq_val`, `midpoint_single` hold for every Coq
    witness `pr`. The mathlib-side `midpoint_single` needs no integrability hypothesis
    (differentiability on the closed interval gives it).
  * Coq's `MVT_cor2` arguments are replaced by `monotoneOn_of_hasDerivWithinAt_nonneg`
    applied to `q ∓ h` (`q y = M2 (y-c)²/2`, `h` the Taylor remainder), the same proof idea.
  * mathlib has the trapezoidal rule (`trapezoidal_error_le`, in
    `MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule`) but no midpoint rule; this
    module supplies the one-panel midpoint bound under a Lipschitz (not `C²`) hypothesis.

  Findings.
  * The constant `r³/3` (`= h³/24` with `h = 2r`) is sharp: `f y = y²/2`, `c = 0`, `M2 = 1`
    attains equality (`midpoint_single_sharp`). Likewise `taylor1_bound` is attained.
  * The hypothesis `c - r ≤ c ≤ c + r` of `taylor1_bound` is just `0 ≤ r`; the Lipschitz
    hypothesis is only used at pairs `(y, c)`; `0 ≤ M2` is not used by `taylor1_bound`
    (kept in the signature to match Rocq).
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannInt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TDLean.Spectral.MidpointQuad

open Set MeasureTheory TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/MidpointQuad.v : lin. -/
def lin (c : ℝ) : ℝ → ℝ := fun y => y - c

/-- ORACLE: spectral-theory/MidpointQuad.v : sq. -/
def sq (c : ℝ) : ℝ → ℝ := fun y => (y - c) ^ 2

/-- ORACLE: spectral-theory/MidpointQuad.v : dlim_lin. -/
theorem dlim_lin (c x : ℝ) : HasDerivAt (lin c) 1 x := (hasDerivAt_id x).sub_const c

/-- ORACLE: spectral-theory/MidpointQuad.v : dlim_sq. -/
theorem dlim_sq (c x : ℝ) : HasDerivAt (fun y => (y - c) ^ 2 / 2) (x - c) x := by
  have := (((hasDerivAt_id x).sub_const c).pow 2).div_const 2
  convert this using 1; simp

/-- ORACLE: spectral-theory/MidpointQuad.v : dlim_sq2. -/
theorem dlim_sq2 (c x : ℝ) : HasDerivAt (sq c) (2 * (x - c)) x := by
  have := ((hasDerivAt_id x).sub_const c).pow 2
  convert this using 1; simp [mul_comm]

/-- ORACLE: spectral-theory/MidpointQuad.v : dlim_cube. -/
theorem dlim_cube (c x : ℝ) : HasDerivAt (fun y => (y - c) ^ 3 / 3) ((x - c) ^ 2) x := by
  have := (((hasDerivAt_id x).sub_const c).pow 3).div_const 3
  convert this using 1; simp

/-- A function with nonnegative derivative on `[a, b]` increases from `a` to `b`. -/
theorem le_of_hasDerivAt_nonneg {Φ Φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ y ∈ Icc a b, HasDerivAt Φ (Φ' y) y) (hnn : ∀ y ∈ Icc a b, 0 ≤ Φ' y) :
    Φ a ≤ Φ b := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hnn y (interior_subset hy))
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- ORACLE: spectral-theory/MidpointQuad.v : taylor1_bound. -/
theorem taylor1_bound (f f' : ℝ → ℝ) (c M2 r x : ℝ) (_hM : 0 ≤ M2)
    (hder : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt f (f' y) y)
    (hLip : ∀ y z, c - r ≤ y ∧ y ≤ c + r → c - r ≤ z ∧ z ≤ c + r →
      |f' y - f' z| ≤ M2 * |y - z|)
    (hc : c - r ≤ c ∧ c ≤ c + r) (hx : c - r ≤ x ∧ x ≤ c + r) :
    |f x - f c - f' c * (x - c)| ≤ M2 * (x - c) ^ 2 / 2 := by
  set h : ℝ → ℝ := fun y => f y - f c - f' c * (y - c) with hh
  set q : ℝ → ℝ := fun y => M2 * ((y - c) ^ 2 / 2) with hq
  have hhd : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt h (f' y - f' c) y := fun y hy => by
    have := ((hder y hy).sub_const (f c)).sub (((hasDerivAt_id y).sub_const c).const_mul (f' c))
    simpa using this
  have hqd : ∀ y, HasDerivAt q (M2 * (y - c)) y := fun y => (dlim_sq c y).const_mul M2
  have hsign : ∀ y, c - r ≤ y ∧ y ≤ c + r →
      -(M2 * |y - c|) ≤ f' y - f' c ∧ f' y - f' c ≤ M2 * |y - c| := fun y hy =>
    abs_le.1 (hLip y c hy hc)
  have hq0 : q c = 0 := by simp [hq]
  have hh0 : h c = 0 := by simp [hh]
  have key : -q x ≤ h x ∧ h x ≤ q x := by
    rcases le_total c x with hcx | hxc
    · have hin : ∀ y ∈ Icc c x, c - r ≤ y ∧ y ≤ c + r := fun y hy =>
        ⟨by linarith [hy.1, hc.1], by linarith [hy.2, hx.2]⟩
      have habs : ∀ y ∈ Icc c x, |y - c| = y - c := fun y hy =>
        abs_of_nonneg (by linarith [hy.1])
      have h1 := le_of_hasDerivAt_nonneg (Φ := fun y => q y - h y)
        (Φ' := fun y => M2 * (y - c) - (f' y - f' c)) hcx
        (fun y hy => (hqd y).sub (hhd y (hin y hy)))
        (fun y hy => by have := hsign y (hin y hy); rw [habs y hy] at this; linarith)
      have h2 := le_of_hasDerivAt_nonneg (Φ := fun y => q y + h y)
        (Φ' := fun y => M2 * (y - c) + (f' y - f' c)) hcx
        (fun y hy => (hqd y).add (hhd y (hin y hy)))
        (fun y hy => by have := hsign y (hin y hy); rw [habs y hy] at this; linarith)
      simp only [hq0, hh0] at h1 h2
      constructor <;> linarith
    · have hin : ∀ y ∈ Icc x c, c - r ≤ y ∧ y ≤ c + r := fun y hy =>
        ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hc.2]⟩
      have habs : ∀ y ∈ Icc x c, |y - c| = c - y := fun y hy => by
        rw [abs_of_nonpos (by linarith [hy.2])]; ring
      have h1 := le_of_hasDerivAt_nonneg (Φ := fun y => -(q y - h y))
        (Φ' := fun y => -(M2 * (y - c) - (f' y - f' c))) hxc
        (fun y hy => ((hqd y).sub (hhd y (hin y hy))).neg)
        (fun y hy => by have := hsign y (hin y hy); rw [habs y hy] at this; linarith)
      have h2 := le_of_hasDerivAt_nonneg (Φ := fun y => -(q y + h y))
        (Φ' := fun y => -(M2 * (y - c) + (f' y - f' c))) hxc
        (fun y hy => ((hqd y).add (hhd y (hin y hy))).neg)
        (fun y hy => by have := hsign y (hin y hy); rw [habs y hy] at this; linarith)
      simp only [hq0, hh0] at h1 h2
      constructor <;> linarith
  rw [abs_le]
  simp only [hh, hq] at key
  constructor <;> linarith [key.1, key.2]

/-- ORACLE: spectral-theory/MidpointQuad.v : antideriv_lin. -/
theorem antideriv_lin (c r : ℝ) (hr : 0 ≤ r) :
    antiderivative (lin c) (fun y => (y - c) ^ 2 / 2) (c - r) (c + r) :=
  (antiderivative_iff _ _ _ _).2 ⟨fun x _ => dlim_sq c x, by linarith⟩

/-- ORACLE: spectral-theory/MidpointQuad.v : antideriv_sq. -/
theorem antideriv_sq (c r : ℝ) (hr : 0 ≤ r) :
    antiderivative (sq c) (fun y => (y - c) ^ 3 / 3) (c - r) (c + r) :=
  (antiderivative_iff _ _ _ _).2 ⟨fun x _ => dlim_cube c x, by linarith⟩

/-- ORACLE: spectral-theory/MidpointQuad.v : cont_lin. -/
theorem cont_lin (c x : ℝ) : ContinuousAt (lin c) x := (dlim_lin c x).continuousAt

/-- ORACLE: spectral-theory/MidpointQuad.v : cont_sq. -/
theorem cont_sq (c x : ℝ) : ContinuousAt (sq c) x := (dlim_sq2 c x).continuousAt

/-- ORACLE: spectral-theory/MidpointQuad.v : cont_cte. -/
theorem cont_cte (k x : ℝ) : ContinuousAt (fun _ : ℝ => k) x := continuousAt_const

/-- ORACLE: spectral-theory/MidpointQuad.v : int_lin_zero. -/
theorem int_lin_zero (c r : ℝ) (hr : 0 ≤ r) : ∫ y in c - r..c + r, lin c y = 0 := by
  rw [ContinuousCoV.FTC_antideriv (lin c) (fun y => (y - c) ^ 2 / 2) (c - r) (c + r)
    (by linarith) (fun x _ _ => cont_lin c x) (fun x _ => dlim_sq c x)]
  ring

/-- ORACLE: spectral-theory/MidpointQuad.v : int_sq_val. -/
theorem int_sq_val (c r : ℝ) (hr : 0 ≤ r) : ∫ y in c - r..c + r, sq c y = 2 * r ^ 3 / 3 := by
  rw [ContinuousCoV.FTC_antideriv (sq c) (fun y => (y - c) ^ 3 / 3) (c - r) (c + r)
    (by linarith) (fun x _ _ => cont_sq c x) (fun x _ => dlim_cube c x)]
  ring

/-- `int_lin_zero` for every Coq Riemann-integrability witness. -/
theorem int_lin_zero_coq (c r : ℝ) (pr : RiemannInt.Riemann_integrable (lin c) (c - r) (c + r))
    (hr : 0 ≤ r) : RiemannInt.RiemannInt pr = 0 := by
  rw [RiemannInt.RiemannInt_eq]; exact int_lin_zero c r hr

/-- `int_sq_val` for every Coq Riemann-integrability witness. -/
theorem int_sq_val_coq (c r : ℝ) (pr : RiemannInt.Riemann_integrable (sq c) (c - r) (c + r))
    (hr : 0 ≤ r) : RiemannInt.RiemannInt pr = 2 * r ^ 3 / 3 := by
  rw [RiemannInt.RiemannInt_eq]; exact int_sq_val c r hr

/-- ORACLE: spectral-theory/MidpointQuad.v : midpoint_single.
    (No integrability hypothesis: differentiability on `[c - r, c + r]` supplies it.) -/
theorem midpoint_single (f f' : ℝ → ℝ) (c M2 r : ℝ) (hr : 0 ≤ r) (hM : 0 ≤ M2)
    (hder : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt f (f' y) y)
    (hLip : ∀ y z, c - r ≤ y ∧ y ≤ c + r → c - r ≤ z ∧ z ≤ c + r →
      |f' y - f' z| ≤ M2 * |y - z|) :
    |(∫ y in c - r..c + r, f y) - 2 * r * f c| ≤ M2 * r ^ 3 / 3 := by
  have hab : c - r ≤ c + r := by linarith
  have hc : c - r ≤ c ∧ c ≤ c + r := ⟨by linarith, by linarith⟩
  have hfi : IntervalIntegrable f volume (c - r) (c + r) := by
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    exact (hder y hy).continuousAt.continuousWithinAt
  have hlc : Continuous (lin c) := continuous_iff_continuousAt.2 (cont_lin c)
  have hgi : IntervalIntegrable (fun y => f c + f' c * lin c y) volume (c - r) (c + r) :=
    (continuous_const.add (continuous_const.mul hlc)).intervalIntegrable _ _
  have hg : ∫ y in c - r..c + r, (f c + f' c * lin c y) = 2 * r * f c := by
    rw [intervalIntegral.integral_add (f := fun _ => f c) (g := fun y => f' c * lin c y)
      intervalIntegrable_const ((continuous_const.mul hlc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, int_lin_zero c r hr, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hR : (∫ y in c - r..c + r, f y) - 2 * r * f c
      = ∫ y in c - r..c + r, (f y - f c - f' c * (y - c)) := by
    rw [← hg, ← intervalIntegral.integral_sub hfi hgi]
    congr 1; ext y; simp [lin]; ring
  have hQ : ∫ y in c - r..c + r, M2 / 2 * sq c y = M2 * r ^ 3 / 3 := by
    rw [intervalIntegral.integral_const_mul, int_sq_val c r hr]; ring
  rw [hR, ← hQ]
  have := intervalIntegral.norm_integral_le_of_norm_le hab
    (f := fun y => f y - f c - f' c * (y - c)) (g := fun y => M2 / 2 * sq c y)
    (Filter.Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]
      have := taylor1_bound f f' c M2 r y hM hder hLip hc ⟨hy.1.le, hy.2⟩
      simp only [sq]; linarith)
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
      (μ := volume) _ _)
  rw [Real.norm_eq_abs] at this
  exact this

/-- `midpoint_single` for every Coq Riemann-integrability witness `prf`, as in Coq. -/
theorem midpoint_single_coq (f f' : ℝ → ℝ) (c M2 r : ℝ)
    (prf : RiemannInt.Riemann_integrable f (c - r) (c + r)) (hr : 0 ≤ r) (hM : 0 ≤ M2)
    (hder : ∀ y, c - r ≤ y ∧ y ≤ c + r → derivable_pt_lim f y (f' y))
    (hLip : ∀ y z, c - r ≤ y ∧ y ≤ c + r → c - r ≤ z ∧ z ≤ c + r →
      |f' y - f' z| ≤ M2 * |y - z|) :
    |RiemannInt.RiemannInt prf - 2 * r * f c| ≤ M2 * r ^ 3 / 3 := by
  rw [RiemannInt.RiemannInt_eq]
  exact midpoint_single f f' c M2 r hr hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hder y hy)) hLip

/-- The constant `M2 r³ / 3` of `midpoint_single` is attained: `f y = y² / 2`, `c = 0`,
    `M2 = 1` (`f' = id` is `1`-Lipschitz). -/
theorem midpoint_single_sharp (r : ℝ) (hr : 0 ≤ r) :
    |(∫ y in 0 - r..0 + r, y ^ 2 / 2) - 2 * r * ((0 : ℝ) ^ 2 / 2)| = 1 * r ^ 3 / 3 := by
  have h := int_sq_val 0 r hr
  simp only [sq, sub_zero] at h
  rw [show (fun y : ℝ => y ^ 2 / 2) = fun y => (1 / 2 : ℝ) * y ^ 2 by ext; ring,
    intervalIntegral.integral_const_mul, h]
  rw [show (1 / 2 : ℝ) * (2 * r ^ 3 / 3) - 2 * r * ((0 : ℝ) ^ 2 / 2) = 1 * r ^ 3 / 3 by ring]
  exact abs_of_nonneg (div_nonneg (mul_nonneg zero_le_one (pow_nonneg hr 3)) (by norm_num))

/-- … and its hypotheses hold for that example. -/
theorem midpoint_single_sharp_hyps :
    (∀ y, HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y) ∧
      ∀ y z : ℝ, |y - z| ≤ 1 * |y - z| := by
  refine ⟨fun y => by simpa using dlim_sq 0 y, fun y z => by simp⟩

end TDLean.Spectral.MidpointQuad
