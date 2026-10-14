/-
  TDLean.Spectral.CoqReals -- the Rocq `Stdlib.Reals` vocabulary used by the spectral-theory
  foundation layer, transcribed and identified with mathlib.

  This is not a port of a repo file: it is the dictionary for the *stdlib* notions that the
  repo files are written in (`Un_cv`, `cv_infty`, `sum_f_R0`, `continuity_pt`,
  `derivable_pt_lim`, `antiderivative`, `ln`, `Rpower`). Each is transcribed from the
  Rocq source (`Stdlib/Reals/{Rseries,Rfunctions,Ranalysis1,Rtopology,RiemannInt,Rpower}.v`)
  and proved equivalent to its mathlib counterpart.

  | Rocq                     | mathlib                                   | status |
  |--------------------------|-------------------------------------------|--------|
  | `Un_cv u l`              | `Tendsto u atTop (𝓝 l)`                   | exact  |
  | `cv_infty u`             | `Tendsto u atTop atTop`                   | exact  |
  | `sum_f_R0 f N`           | `∑ i ∈ range (N+1), f i`                  | exact  |
  | `continuity_pt f x`      | `ContinuousAt f x`                        | exact  |
  | `continuity f`           | `Continuous f`                            | exact  |
  | `derivable_pt_lim f x l` | `HasDerivAt f l x`                        | exact  |
  | `antiderivative f G a b` | `(∀ x ∈ Icc a b, HasDerivAt G (f x) x) ∧ a ≤ b` | exact |
  | `ln x`                   | `Real.log x`                              | `0 < x` |
  | `Rpower x y`             | `x ^ y` (`Real.rpow`)                     | `0 < x` |
  | `/ 0`                    | `(0 : ℝ)⁻¹ = 0`                           | exact  |

  `ln`: Coq's `ln x = 0` for `x ≤ 0`, mathlib's `Real.log x = Real.log |x|`
  (`ln_ne_log_of_neg`). `Rpower x y = 1` for `x ≤ 0` in Coq. `/ 0 = 0` is `RIneq.Rinv_0`.

  The Riemann integral. Rocq's `RiemannInt (pr : Riemann_integrable f a b)` is the
  step-function Riemann integral; its integrability witness `pr` lives in `Type`. It is
  transcribed in `TDLean.Spectral.RiemannInt` and identified with mathlib there,
  kernel-checked, for *every* witness `pr`:
      `Riemann_integrable.intervalIntegrable pr : IntervalIntegrable f volume a b`,
      `RiemannInt_eq pr : RiemannInt pr = ∫ x in a..b, f x`.
  The ports therefore state Coq integral results over `∫ x in a..b, f x` with
  `IntervalIntegrable` hypotheses (weaker than Riemann integrability), which makes every
  ported statement at least as strong as the Coq one.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

namespace TDLean.Spectral.CoqReals

open Filter Topology Finset

/-- Rocq `Rseries.Un_cv`: `∀ eps > 0, ∃ N, ∀ n ≥ N, R_dist (Un n) l < eps`. -/
def Un_cv (u : ℕ → ℝ) (l : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - l| < ε

theorem Un_cv_iff (u : ℕ → ℝ) (l : ℝ) : Un_cv u l ↔ Tendsto u atTop (𝓝 l) := by
  simp [Un_cv, Metric.tendsto_atTop, Real.dist_eq]

/-- Rocq `Rseries.cv_infty`: `∀ M, ∃ N, ∀ n ≥ N, M < Un n`. -/
def cv_infty (u : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M < u n

theorem cv_infty_iff (u : ℕ → ℝ) : cv_infty u ↔ Tendsto u atTop atTop := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h M
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun n hn => (hN n hn).le⟩
  · intro h M
    obtain ⟨N, hN⟩ := h (M + 1)
    exact ⟨N, fun n hn => by linarith [hN n hn]⟩

/-- Rocq `Rfunctions.sum_f_R0`: `f 0 + … + f N` (note: `N + 1` terms). -/
def sum_f_R0 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => sum_f_R0 f n + f (n + 1)

theorem sum_f_R0_eq (f : ℕ → ℝ) (N : ℕ) : sum_f_R0 f N = ∑ i ∈ range (N + 1), f i := by
  induction N with
  | zero => simp [sum_f_R0]
  | succ n ih => rw [sum_f_R0, ih, sum_range_succ _ (n + 1)]

/-- Rocq `Ranalysis1.continuity_pt` unfolded: `limit1_in f (D_x no_cond x) (f x) x`, i.e.
    `∀ eps > 0, ∃ alp > 0, ∀ y, (x ≠ y ∧ |y - x| < alp) → |f y - f x| < eps`. -/
def continuity_pt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ α > 0, ∀ y, (x ≠ y ∧ |y - x| < α) → |f y - f x| < ε

theorem continuity_pt_iff (f : ℝ → ℝ) (x : ℝ) : continuity_pt f x ↔ ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨α, hα, h⟩ := h ε hε
    refine ⟨α, hα, fun {y} hy => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simpa using hε
    · simpa [Real.dist_eq] using h y ⟨hxy, by simpa [Real.dist_eq] using hy⟩
  · intro h ε hε
    obtain ⟨α, hα, h⟩ := h ε hε
    exact ⟨α, hα, fun y hy => by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hy.2)⟩

/-- Rocq `Ranalysis1.continuity`. -/
def continuity (f : ℝ → ℝ) : Prop := ∀ x, continuity_pt f x

theorem continuity_iff (f : ℝ → ℝ) : continuity f ↔ Continuous f := by
  simp [continuity, continuity_pt_iff, continuous_iff_continuousAt]

/-- Rocq `Ranalysis1.derivable_pt_lim`:
    `∀ eps > 0, ∃ delta : posreal, ∀ h, h ≠ 0 → |h| < delta → |(f (x+h) - f x)/h - l| < eps`. -/
def derivable_pt_lim (f : ℝ → ℝ) (x l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → |(f (x + h) - f x) / h - l| < ε

theorem derivable_pt_lim_iff (f : ℝ → ℝ) (x l : ℝ) :
    derivable_pt_lim f x l ↔ HasDerivAt f l x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Real.dist_eq, sub_zero, smul_eq_mul]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun {t} ht htd => by rw [inv_mul_eq_div]; exact h t ht htd⟩
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun t ht htd => by rw [← inv_mul_eq_div]; exact h ht htd⟩

/-- Rocq `RiemannInt.antiderivative`:
    `(∀ x, a ≤ x ≤ b → ∃ pr : derivable_pt G x, f x = derive_pt G x pr) ∧ a ≤ b`. -/
def antiderivative (f G : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x, a ≤ x → x ≤ b → ∃ l, derivable_pt_lim G x l ∧ f x = l) ∧ a ≤ b

theorem antiderivative_iff (f G : ℝ → ℝ) (a b : ℝ) :
    antiderivative f G a b ↔ (∀ x ∈ Set.Icc a b, HasDerivAt G (f x) x) ∧ a ≤ b := by
  unfold antiderivative
  refine and_congr_left fun _ => ⟨fun h x hx => ?_, fun h x hxa hxb => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := h x hx.1 hx.2
    exact (derivable_pt_lim_iff _ _ _).1 hl
  · exact ⟨f x, (derivable_pt_lim_iff _ _ _).2 (h x ⟨hxa, hxb⟩), rfl⟩

/-- Rocq `Rpower.ln`: `Rln` on `(0, ∞)`, and `0` elsewhere. -/
noncomputable def ln (x : ℝ) : ℝ := if 0 < x then Real.log x else 0

theorem ln_of_pos {x : ℝ} (hx : 0 < x) : ln x = Real.log x := if_pos hx

theorem ln_of_nonpos {x : ℝ} (hx : x ≤ 0) : ln x = 0 := if_neg (not_lt.2 hx)

/-- The gap: for `x < 0` and `x ≠ -1`, Coq's `ln x = 0` but mathlib's `Real.log x ≠ 0`. -/
theorem ln_ne_log_of_neg : ln (-2) ≠ Real.log (-2) := by
  rw [ln_of_nonpos (by norm_num), Real.log_neg_eq_log]
  exact (Real.log_pos (by norm_num)).ne

/-- Rocq `Rpower.Rpower x y := exp (y * ln x)`. -/
noncomputable def Rpower (x y : ℝ) : ℝ := Real.exp (y * ln x)

theorem Rpower_eq_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : Rpower x y = x ^ y := by
  rw [Rpower, ln_of_pos hx, Real.rpow_def_of_pos hx, mul_comm]

end TDLean.Spectral.CoqReals
