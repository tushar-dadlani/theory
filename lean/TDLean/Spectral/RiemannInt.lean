/-
  TDLean.Spectral.RiemannInt -- the Rocq stdlib Riemann integral, transcribed, and
  identified with mathlib's interval integral (kernel-checked).

  Not a repo file: this is the bridge for Rocq's `Stdlib/Reals/RiemannInt_SF.v` and
  `RiemannInt.v`, on which every integral in spectral-theory rests (`RiemannInt`,
  `Riemann_integrable`, `cont_RI`, `ImproperCv1`, `Cintf`, …).

  Transcription (faithful, field by field).
  * `pos_Rl l i` (0 out of range) is `l.getD i 0`; `ordered_Rlist`, `adapted_couple`
    (subdivision `l` from `min a b` to `max a b`, values `lf`, `f` constant on each open
    cell), `StepFun a b` (Coq: a function with its subdivision and values, which live in
    `Type`), `Int_SF`, `RiemannInt_SF` (signed by `a ≤ b`), `Riemann_integrable f a b`
    (`Type`-valued: for every `ε > 0` a pair `φ, ψ` of step functions with
    `|f - φ| ≤ ψ` on `[min a b, max a b]` and `|∫ψ| < ε`), `RinvN n = 1/(n+1)`,
    `phi_sequence`, and `RiemannInt pr` := the limit of `RiemannInt_SF (phi_sequence pr n)`
    (Coq: the `sig`-witness of `RiemannInt_exists`; here `limUnder`, justified by
    `tendsto_RiemannInt_SF`, which shows the limit exists).

  Bridges (exact).
  * `StepFun.integral_eq`: a Coq step function is interval integrable and its Lebesgue
    integral is `RiemannInt_SF`.
  * `Riemann_integrable.intervalIntegrable`: Coq-Riemann-integrable ⇒ interval integrable.
  * `tendsto_RiemannInt_SF` and `RiemannInt_eq : RiemannInt pr = ∫ x in a..b, f x`.
  This discharges, for every Coq witness `pr`, the convention of `CoqReals`
  (`Riemann_integrable ↦ IntervalIntegrable`, `RiemannInt ↦ ∫`) in the direction the ports
  need: every Lean statement proved under `IntervalIntegrable` hypotheses about
  `∫ x in a..b, f x` applies to the Coq objects. The converse direction (a Lebesgue
  integrable function need not be Riemann integrable, e.g. the indicator of `ℚ`) is the
  expected strict inclusion and is not needed.
  Non-vacuity: `Riemann_integrable_const`, `RiemannInt_const`.

  Proof of measurability (no Lebesgue-criterion needed): with `φₙ, ψₙ` from `pr (1/(n+1))`,
  `L := ⨆ (φₙ - ψₙ) ≤ f ≤ U := ⨅ (φₙ + ψₙ)` on the interval, `0 ≤ ∫ (U - L) ≤ 2∫ψₙ → 0`,
  so `f = U` a.e.
-/
import TDLean.Spectral.CoqReals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.RiemannInt

open MeasureTheory Set Filter Topology Interval

/-! ## Transcription of `RiemannInt_SF.v` -/

/-- Rocq `RList.pos_Rl`: the `i`-th element, `0` out of range. -/
def pos_Rl (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

/-- Rocq `RList.ordered_Rlist`. -/
def ordered_Rlist (l : List ℝ) : Prop := ∀ i, i < l.length - 1 → pos_Rl l i ≤ pos_Rl l (i + 1)

/-- Rocq `RiemannInt_SF.adapted_couple`. -/
def adapted_couple (f : ℝ → ℝ) (a b : ℝ) (l lf : List ℝ) : Prop :=
  ordered_Rlist l ∧ pos_Rl l 0 = min a b ∧ pos_Rl l (l.length - 1) = max a b ∧
    l.length = lf.length + 1 ∧
    ∀ i, i < l.length - 1 → ∀ x, pos_Rl l i < x ∧ x < pos_Rl l (i + 1) → f x = pos_Rl lf i

/-- Rocq `RiemannInt_SF.StepFun` (with `IsStepFun`'s data: subdivision and values). -/
structure StepFun (a b : ℝ) where
  /-- the function -/
  fe : ℝ → ℝ
  /-- Rocq `subdivision` -/
  subdivision : List ℝ
  /-- Rocq `subdivision_val` -/
  subdivision_val : List ℝ
  /-- Rocq `pre` -/
  pre : adapted_couple fe a b subdivision subdivision_val

/-- Rocq `RiemannInt_SF.Int_SF`. -/
def Int_SF : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | _ :: _, [_] => 0
  | a :: l', x :: y :: k' => a * (y - x) + Int_SF l' (y :: k')

/-- Rocq `RiemannInt_SF.RiemannInt_SF`. -/
noncomputable def RiemannInt_SF {a b : ℝ} (φ : StepFun a b) : ℝ :=
  if a ≤ b then Int_SF φ.subdivision_val φ.subdivision
  else -Int_SF φ.subdivision_val φ.subdivision

/-! ## Transcription of `RiemannInt.v` -/

/-- Rocq `RiemannInt.Riemann_integrable` (a `Type`, as in Coq). -/
def Riemann_integrable (f : ℝ → ℝ) (a b : ℝ) : Type :=
  ∀ ε : ℝ, 0 < ε → {p : StepFun a b × StepFun a b //
    (∀ t, min a b ≤ t ∧ t ≤ max a b → |f t - p.1.fe t| ≤ p.2.fe t) ∧ |RiemannInt_SF p.2| < ε}

/-- Rocq `RiemannInt.RinvN`: `/ (INR n + 1)`. -/
noncomputable def RinvN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem RinvN_pos (n : ℕ) : 0 < RinvN n := by unfold RinvN; positivity

theorem RinvN_cv : Tendsto RinvN atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Rocq `RiemannInt.phi_sequence RinvN`. -/
noncomputable def phi_sequence {f : ℝ → ℝ} {a b : ℝ} (pr : Riemann_integrable f a b) (n : ℕ) :
    StepFun a b :=
  (pr (RinvN n) (RinvN_pos n)).1.1

/-- The companion bound `psi` of `phi_sequence` (Rocq `phi_sequence_prop`). -/
noncomputable def psi_sequence {f : ℝ → ℝ} {a b : ℝ} (pr : Riemann_integrable f a b) (n : ℕ) :
    StepFun a b :=
  (pr (RinvN n) (RinvN_pos n)).1.2

set_option linter.dupNamespace false in
/-- Rocq `RiemannInt.RiemannInt`: the limit of `RiemannInt_SF (phi_sequence RinvN pr n)`. -/
noncomputable def RiemannInt {f : ℝ → ℝ} {a b : ℝ} (pr : Riemann_integrable f a b) : ℝ :=
  limUnder atTop fun n => RiemannInt_SF (phi_sequence pr n)

/-! ## Step functions are integrable, with integral `RiemannInt_SF` -/

theorem step_integral (f : ℝ → ℝ) : ∀ (lf l : List ℝ), l.length = lf.length + 1 →
    ordered_Rlist l →
    (∀ i, i < l.length - 1 → ∀ x, pos_Rl l i < x ∧ x < pos_Rl l (i + 1) → f x = pos_Rl lf i) →
    IntervalIntegrable f volume (pos_Rl l 0) (pos_Rl l (l.length - 1)) ∧
      ∫ x in (pos_Rl l 0)..(pos_Rl l (l.length - 1)), f x = Int_SF lf l
  | [], l, hlen, _, _ => by
    match l, hlen with
    | [x], _ => simp [pos_Rl, Int_SF]
  | c :: lf', l, hlen, hord, hconst => by
    match l, hlen with
    | x :: y :: k, hlen =>
      simp only [List.length_cons] at hlen
      have hlen' : (y :: k).length = lf'.length + 1 := by simp; omega
      have hord' : ordered_Rlist (y :: k) := fun i hi => hord (i + 1) (by simp at hi ⊢; omega)
      have hconst' : ∀ i, i < (y :: k).length - 1 → ∀ t,
          pos_Rl (y :: k) i < t ∧ t < pos_Rl (y :: k) (i + 1) → f t = pos_Rl lf' i :=
        fun i hi t ht => hconst (i + 1) (by simp at hi ⊢; omega) t ht
      obtain ⟨hi, hv⟩ := step_integral f lf' (y :: k) hlen' hord' hconst'
      have hxy : x ≤ y := hord 0 (by simp)
      have hc : ∀ t, x < t → t < y → f t = c := fun t h1 h2 =>
        hconst 0 (by simp) t ⟨h1, h2⟩
      have hae : ∀ᵐ t ∂volume, t ∈ Ι x y → f t = c := by
        filter_upwards [Measure.ae_ne volume y] with t hty ht
        rw [uIoc_of_le hxy] at ht
        exact hc t ht.1 (lt_of_le_of_ne ht.2 hty)
      have hpi : IntervalIntegrable f volume x y :=
        (intervalIntegrable_const (c := c)).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).2 (by
            filter_upwards [hae] with t ht hmem using (ht hmem).symm))
      have hpv : ∫ t in x..y, f t = c * (y - x) := by
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
          smul_eq_mul, mul_comm]
      have hlast : pos_Rl (x :: y :: k) ((x :: y :: k).length - 1) =
          pos_Rl (y :: k) ((y :: k).length - 1) := by
        simp only [pos_Rl, List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]
      have h0 : pos_Rl (y :: k) 0 = y := rfl
      rw [hlast]
      rw [h0] at hi hv
      refine ⟨hpi.trans hi, ?_⟩
      rw [show pos_Rl (x :: y :: k) 0 = x from rfl,
        ← intervalIntegral.integral_add_adjacent_intervals hpi hi, hpv, hv]
      rfl

/-- Bridge: a Coq step function is interval integrable, with integral `RiemannInt_SF`. -/
theorem StepFun.integral_eq {a b : ℝ} (φ : StepFun a b) :
    IntervalIntegrable φ.fe volume a b ∧ ∫ x in a..b, φ.fe x = RiemannInt_SF φ := by
  obtain ⟨hord, h0, hlast, hlen, hconst⟩ := φ.pre
  obtain ⟨hi, hv⟩ := step_integral φ.fe φ.subdivision_val φ.subdivision hlen hord hconst
  rw [h0, hlast] at hi hv
  unfold RiemannInt_SF
  split_ifs with hab
  · rw [min_eq_left hab, max_eq_right hab] at hi hv; exact ⟨hi, hv⟩
  · push_neg at hab
    rw [min_eq_right hab.le, max_eq_left hab.le] at hi hv
    exact ⟨hi.symm, by rw [intervalIntegral.integral_symm, hv]⟩

/-! ## Riemann integrable ⇒ interval integrable, and the values agree -/

section Bridge

variable {f : ℝ → ℝ} {a b : ℝ} (pr : Riemann_integrable f a b)
include pr

omit pr in
theorem mem_uIcc_of_uIoc {t : ℝ} (ht : t ∈ Ι a b) : min a b ≤ t ∧ t ≤ max a b :=
  ⟨ht.1.le, ht.2⟩

theorem phi_bound (n : ℕ) (t : ℝ) (ht : t ∈ Ι a b) :
    |f t - (phi_sequence pr n).fe t| ≤ (psi_sequence pr n).fe t :=
  (pr (RinvN n) (RinvN_pos n)).2.1 t (mem_uIcc_of_uIoc ht)

theorem psi_small (n : ℕ) : |RiemannInt_SF (psi_sequence pr n)| < RinvN n :=
  (pr (RinvN n) (RinvN_pos n)).2.2

theorem phi_int (n : ℕ) : Integrable (phi_sequence pr n).fe (volume.restrict (Ι a b)) :=
  (StepFun.integral_eq _).1.def'

theorem psi_int (n : ℕ) : Integrable (psi_sequence pr n).fe (volume.restrict (Ι a b)) :=
  (StepFun.integral_eq _).1.def'

/-- `∫_{Ι a b} ψₙ < 1/(n+1)`. -/
theorem psi_setIntegral (n : ℕ) : ∫ t in Ι a b, (psi_sequence pr n).fe t ≤ RinvN n := by
  have hnn : 0 ≤ ∫ t in Ι a b, (psi_sequence pr n).fe t :=
    setIntegral_nonneg measurableSet_uIoc fun t ht => (abs_nonneg _).trans (phi_bound pr n t ht)
  have h := intervalIntegral.abs_integral_eq_abs_integral_uIoc
    (μ := volume) (a := a) (b := b) (psi_sequence pr n).fe
  rw [(StepFun.integral_eq _).2, abs_of_nonneg hnn] at h
  rw [← h]; exact (psi_small pr n).le

theorem aestronglyMeasurable : AEStronglyMeasurable f (volume.restrict (Ι a b)) := by
  set μ := volume.restrict (Ι a b)
  set φ := fun n => (phi_sequence pr n).fe
  set ψ := fun n => (psi_sequence pr n).fe
  have hup : ∀ n, ∀ t ∈ Ι a b, f t ≤ φ n t + ψ n t := fun n t ht => by
    have := (abs_le.1 (phi_bound pr n t ht)).2; simp only [φ, ψ]; linarith
  have hlo : ∀ n, ∀ t ∈ Ι a b, φ n t - ψ n t ≤ f t := fun n t ht => by
    have := (abs_le.1 (phi_bound pr n t ht)).1; simp only [φ, ψ]; linarith
  set U : ℝ → ℝ := fun t => ⨅ n, (φ n t + ψ n t)
  set L : ℝ → ℝ := fun t => ⨆ n, (φ n t - ψ n t)
  have hbb : ∀ t ∈ Ι a b, BddBelow (range fun n => φ n t + ψ n t) := fun t ht =>
    ⟨f t, by rintro _ ⟨n, rfl⟩; exact hup n t ht⟩
  have hba : ∀ t ∈ Ι a b, BddAbove (range fun n => φ n t - ψ n t) := fun t ht =>
    ⟨f t, by rintro _ ⟨n, rfl⟩; exact hlo n t ht⟩
  have hfU : ∀ t ∈ Ι a b, f t ≤ U t := fun t ht => le_ciInf fun n => hup n t ht
  have hLf : ∀ t ∈ Ι a b, L t ≤ f t := fun t ht => ciSup_le fun n => hlo n t ht
  have hUn : ∀ n, ∀ t ∈ Ι a b, U t ≤ φ n t + ψ n t := fun n t ht => ciInf_le (hbb t ht) n
  have hLn : ∀ n, ∀ t ∈ Ι a b, φ n t - ψ n t ≤ L t := fun n t ht => le_ciSup (hba t ht) n
  have hUm : AEMeasurable U μ :=
    AEMeasurable.iInf fun n => ((phi_int pr n).aemeasurable.add (psi_int pr n).aemeasurable)
  have hLm : AEMeasurable L μ :=
    AEMeasurable.iSup fun n => ((phi_int pr n).aemeasurable.sub (psi_int pr n).aemeasurable)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ι a b := ae_restrict_mem measurableSet_uIoc
  -- `0 ≤ U - L ≤ 2 ψₙ` on the interval
  have hD0 : 0 ≤ᵐ[μ] fun t => U t - L t := by
    filter_upwards [hmem] with t ht
    simp only [Pi.zero_apply, sub_nonneg]; exact (hLf t ht).trans (hfU t ht)
  have hDn : ∀ n, (fun t => U t - L t) ≤ᵐ[μ] fun t => 2 * ψ n t := fun n => by
    filter_upwards [hmem] with t ht
    linarith [hUn n t ht, hLn n t ht]
  have hDi : Integrable (fun t => U t - L t) μ := by
    refine ((psi_int pr 0).const_mul 2).mono' (hUm.sub hLm).aestronglyMeasurable ?_
    filter_upwards [hD0, hDn 0] with t h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hint_le : ∀ n, ∫ t, (U t - L t) ∂μ ≤ 2 * RinvN n := fun n => by
    calc ∫ t, (U t - L t) ∂μ ≤ ∫ t, 2 * ψ n t ∂μ :=
          integral_mono_ae hDi ((psi_int pr n).const_mul 2) (hDn n)
      _ = 2 * ∫ t, ψ n t ∂μ := integral_const_mul 2 _
      _ ≤ 2 * RinvN n := by gcongr; exact psi_setIntegral pr n
  have hint0 : ∫ t, (U t - L t) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hD0)
    have : Tendsto (fun n => 2 * RinvN n) atTop (𝓝 0) := by
      simpa using RinvN_cv.const_mul 2
    exact ge_of_tendsto' this hint_le
  have hDz := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1 hint0
  have hfU' : f =ᵐ[μ] U := by
    filter_upwards [hDz, hmem] with t ht hm
    simp only [Pi.zero_apply, sub_eq_zero] at ht
    exact le_antisymm (hfU t hm) (ht ▸ hLf t hm)
  exact hUm.aestronglyMeasurable.congr hfU'.symm

/-- Bridge: a Coq-Riemann-integrable function is interval integrable. -/
theorem Riemann_integrable.intervalIntegrable : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine (((phi_int pr 0).abs).add (psi_int pr 0)).mono' (aestronglyMeasurable pr) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have h := phi_bound pr 0 t ht
  rw [Real.norm_eq_abs]
  calc |f t| = |(phi_sequence pr 0).fe t + (f t - (phi_sequence pr 0).fe t)| := by ring_nf
    _ ≤ |(phi_sequence pr 0).fe t| + |f t - (phi_sequence pr 0).fe t| := abs_add_le _ _
    _ ≤ |(phi_sequence pr 0).fe t| + (psi_sequence pr 0).fe t := by linarith

/-- `|∫ₐᵇ f - RiemannInt_SF φₙ| ≤ 1/(n+1)`. -/
theorem dist_le (n : ℕ) :
    |RiemannInt_SF (phi_sequence pr n) - ∫ x in a..b, f x| ≤ RinvN n := by
  have hf := Riemann_integrable.intervalIntegrable pr
  obtain ⟨hφi, hφv⟩ := StepFun.integral_eq (phi_sequence pr n)
  rw [← hφv, abs_sub_comm, ← intervalIntegral.integral_sub hf hφi, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume)
    (f := fun x => f x - (phi_sequence pr n).fe x)).trans ?_
  refine (setIntegral_mono_on (hf.def'.sub hφi.def').norm (psi_int pr n) measurableSet_uIoc
    fun t ht => ?_).trans (psi_setIntegral pr n)
  rw [Real.norm_eq_abs]; exact phi_bound pr n t ht

/-- Bridge: the Coq approximating step integrals converge to the interval integral. -/
theorem tendsto_RiemannInt_SF :
    Tendsto (fun n => RiemannInt_SF (phi_sequence pr n)) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact dist_le pr n)
    RinvN_cv

/-- Bridge: Rocq's `RiemannInt pr` is mathlib's `∫ x in a..b, f x`. Exact. -/
theorem RiemannInt_eq : RiemannInt pr = ∫ x in a..b, f x :=
  (tendsto_RiemannInt_SF pr).limUnder_eq

end Bridge

/-! ## Non-vacuity -/

/-- The constant step function `c` on `[a, b]`. -/
def constStep (c a b : ℝ) : StepFun a b where
  fe := fun _ => c
  subdivision := [min a b, max a b]
  subdivision_val := [c]
  pre := ⟨fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      exact min_le_max, rfl, rfl, rfl,
    fun i hi x _ => by
      obtain rfl : i = 0 := by simpa using hi
      rfl⟩

theorem RiemannInt_SF_const (c a b : ℝ) : RiemannInt_SF (constStep c a b) = c * (b - a) := by
  unfold RiemannInt_SF constStep
  simp only [Int_SF]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]; ring
  · push_neg at h; rw [min_eq_right h.le, max_eq_left h.le]; ring

/-- A constant is Coq-Riemann-integrable (witness: `φ = c`, `ψ = 0`). -/
def Riemann_integrable_const (c a b : ℝ) : Riemann_integrable (fun _ => c) a b :=
  fun _ hε => ⟨(constStep c a b, constStep 0 a b),
    fun _ _ => by simp [constStep], by rw [RiemannInt_SF_const]; simpa using hε⟩

theorem RiemannInt_const (c a b : ℝ) :
    RiemannInt (Riemann_integrable_const c a b) = c * (b - a) := by
  rw [RiemannInt_eq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end TDLean.Spectral.RiemannInt
