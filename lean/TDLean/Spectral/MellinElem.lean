/-
  TDLean.Spectral.MellinElem

  ORACLE: spectral-theory/MellinElem.v

  WHAT IS PROVED. The elementary power integral `∫₁^∞ u^a du = -1/(a+1)` for `a < -1`, for
  the clamped integrand `eker a u = (max 1 u)^a` (continuous on all of `ℝ`, equal to `u^a` on
  `[1,∞)`): the clamp lemmas (`clamp_ge1`, `clamp_pos`, `clamp_id`, `Rmax1_eq`,
  `cont_clamp`), continuity and positivity of `eker`, the finite integral `eker_pint`
  (`∫₁^A eker a = (A^(a+1) - 1^(a+1))/(a+1)`, `A ≥ 1`, `a ≠ -1`), `cv_infty_Sn`, the improper
  value `eker_improper`, and `pint1_le_improper` (for `f ≥ 0` on `[1,∞)` a partial integral
  never exceeds the improper value). All 13 Rocq results.

  MATHLIB IDENTIFICATIONS.
  * Rocq's `Rpower (clamp u) a` is `(max 1 u) ^ a` (rpow) exactly, since the base is `≥ 1`
    (`CoqReals.Rpower_eq_rpow`; `eker_eq_Rpower`).
  * `pint1`, `ImproperCv1` are `ImproperCv1.pint1` (`∫ x in 1..A`) and the limit of the
    partial integrals (`ImproperCv1.ImproperCv1_iff`); the Rocq witness `Hf` is replaced by
    the interval-integrability it implies (`RiemannInt.Riemann_integrable.intervalIntegrable`);
    `pint1_le_improper_coq` keeps the witness.
  * `eker_pint` is mathlib's `integral_rpow`; `eker_improper_Ioi`: the value is the Lebesgue
    integral `∫ x in Ioi 1, x ^ a`, which is mathlib's `integral_Ioi_rpow_of_lt` at `c = 1`.
  * `pint1_le_improper` is `CImproperIntegral.pint1_le_improper` (the wave-1 re-proof of this
    very lemma), restated through `ImproperCv1_iff`.

  FINDINGS. All true as stated; none vacuous. `cont_Rpower_pos` holds for every exponent
  (no condition beyond `0 < w`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.JacobiTheta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.MellinElem

open Filter Topology MeasureTheory Set Interval TDLean.Spectral.ImproperCv1

/-! ## The clamp `max 1 u` -/

/-- Rocq `clamp u := Rmax 1 u`. -/
def clamp (u : ℝ) : ℝ := max 1 u

/-- ORACLE: spectral-theory/MellinElem.v : clamp_ge1. -/
theorem clamp_ge1 (u : ℝ) : 1 ≤ clamp u := le_max_left 1 u

/-- ORACLE: spectral-theory/MellinElem.v : clamp_pos. -/
theorem clamp_pos (u : ℝ) : 0 < clamp u := lt_of_lt_of_le one_pos (clamp_ge1 u)

/-- ORACLE: spectral-theory/MellinElem.v : clamp_id. -/
theorem clamp_id (u : ℝ) (h : 1 ≤ u) : clamp u = u := max_eq_right h

/-- ORACLE: spectral-theory/MellinElem.v : Rmax1_eq. -/
theorem Rmax1_eq (u : ℝ) : max 1 u = (1 + u + |1 - u|) / 2 := by
  rcases le_total 1 u with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- ORACLE: spectral-theory/MellinElem.v : cont_clamp. (`continuity clamp`, i.e.
    `Continuous clamp` by `CoqReals.continuity_iff`.) -/
theorem cont_clamp : Continuous clamp := continuous_const.max continuous_id

/-! ## The clamped power integrand -/

/-- Rocq `eker a u := Rpower (clamp u) a`, as an rpow (exact: the base is `≥ 1`). -/
noncomputable def eker (a u : ℝ) : ℝ := clamp u ^ a

/-- Bridge: `eker` is the Rocq `Rpower (clamp u) a`. Exact. -/
theorem eker_eq_Rpower (a u : ℝ) : CoqReals.Rpower (clamp u) a = eker a u :=
  CoqReals.Rpower_eq_rpow (clamp_pos u) a

/-- ORACLE: spectral-theory/MellinElem.v : eker_pos. -/
theorem eker_pos (a u : ℝ) : 0 < eker a u := Real.rpow_pos_of_pos (clamp_pos u) a

/-- ORACLE: spectral-theory/MellinElem.v : cont_Rpower_pos. -/
theorem cont_Rpower_pos (a w : ℝ) (hw : 0 < w) : ContinuousAt (fun w : ℝ => w ^ a) w :=
  Real.continuousAt_rpow_const _ _ (Or.inl hw.ne')

/-- ORACLE: spectral-theory/MellinElem.v : cont_eker. -/
theorem cont_eker (a : ℝ) : Continuous (eker a) :=
  cont_clamp.rpow_const fun u => Or.inl (clamp_pos u).ne'

/-- ORACLE: spectral-theory/MellinElem.v : eker_int. (Rocq: `Riemann_integrable` on every
    interval; here mathlib's interval integrability, which it implies.) -/
theorem eker_int (a x y : ℝ) : IntervalIntegrable (eker a) volume x y :=
  (cont_eker a).intervalIntegrable x y

/-! ## The finite integral -/

/-- ORACLE: spectral-theory/MellinElem.v : eker_pint. (Via mathlib's `integral_rpow`.) -/
theorem eker_pint (a A : ℝ) (hA : 1 ≤ A) (ha : a + 1 ≠ 0) :
    pint1 (eker a) A = (a + 1)⁻¹ * A ^ (a + 1) - (a + 1)⁻¹ * (1 : ℝ) ^ (a + 1) := by
  unfold pint1
  have hcongr : ∫ x in (1 : ℝ)..A, eker a x = ∫ x in (1 : ℝ)..A, x ^ a := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hA] at hx
    simp only [eker, clamp_id x hx.1]
  have h0 : (0 : ℝ) ∉ [[(1 : ℝ), A]] := by
    rw [uIcc_of_le hA]; exact fun h => absurd h.1 (by norm_num)
  rw [hcongr, integral_rpow (Or.inr ⟨fun h => ha (by rw [h]; ring), h0⟩)]
  ring

/-! ## The improper value -/

/-- ORACLE: spectral-theory/MellinElem.v : cv_infty_Sn. -/
theorem cv_infty_Sn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/MellinElem.v : eker_improper. `∫₁^∞ eker a = -1/(a+1)`
    for `a < -1` (stated with `ImproperCv1`, the limit of `∫₁^A`). -/
theorem eker_improper (a : ℝ) (ha : a < -1) : ImproperCv1 (eker a) (-(a + 1)⁻¹) := by
  rw [ImproperCv1_iff]
  have hlim : Tendsto (fun A : ℝ => (a + 1)⁻¹ * A ^ (a + 1) - (a + 1)⁻¹ * (1 : ℝ) ^ (a + 1))
      atTop (𝓝 ((a + 1)⁻¹ * 0 - (a + 1)⁻¹ * 1)) := by
    refine (Tendsto.const_mul _ ?_).sub (by simp)
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))
  have hv : (a + 1)⁻¹ * 0 - (a + 1)⁻¹ * 1 = -(a + 1)⁻¹ := by ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  exact (eker_pint a A hA (by linarith)).symm

/-- Identification: the improper value is mathlib's Lebesgue integral
    `∫ x in Ioi 1, x ^ a = -1 ^ (a+1) / (a+1)` (`integral_Ioi_rpow_of_lt` at `c = 1`). -/
theorem eker_improper_Ioi (a : ℝ) (ha : a < -1) :
    ∫ x in Ioi (1 : ℝ), x ^ a = -(a + 1)⁻¹ ∧ ∫ x in Ioi (1 : ℝ), eker a x = -(a + 1)⁻¹ := by
  have h1 : ∫ x in Ioi (1 : ℝ), x ^ a = -(a + 1)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt ha one_pos, Real.one_rpow]; ring
  refine ⟨h1, ?_⟩
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [eker, clamp_id x (le_of_lt hx)]

/-! ## Partial integrals below the improper value -/

/-- ORACLE: spectral-theory/MellinElem.v : pint1_le_improper. The Rocq witness `Hf` becomes
    interval integrability; the proof is `CImproperIntegral.pint1_le_improper` (wave 1's
    re-proof of this lemma) through `ImproperCv1_iff`. -/
theorem pint1_le_improper (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (I : ℝ)
    (HI : ImproperCv1 f I) (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (A : ℝ) (hA : 1 ≤ A) :
    pint1 f A ≤ I :=
  CImproperIntegral.pint1_le_improper f hf ((ImproperCv1_iff f I).1 HI) hpos A hA

/-- `pint1_le_improper` with the literal Rocq objects (`pint1_coq`, `ImproperCv1_coq`) and
    the Rocq witness `Hf`. -/
theorem pint1_le_improper_coq (f : ℝ → ℝ)
    (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b) (I : ℝ) (HI : ImproperCv1_coq f Hf I)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (A : ℝ) (hA : 1 ≤ A) : pint1_coq f Hf A ≤ I := by
  rw [pint1_coq_eq]
  exact pint1_le_improper f (fun a b => (Hf a b).intervalIntegrable) I
    ((ImproperCv1_iff f I).2 ((ImproperCv1_coq_iff f Hf I).1 HI)) hpos A hA

end TDLean.Spectral.MellinElem
