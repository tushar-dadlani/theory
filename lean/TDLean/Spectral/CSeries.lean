/-
  TDLean.Spectral.CSeries

  ORACLE: spectral-theory/CSeries.v

  What the Rocq file proves. Convergence of complex sequences, `CUn_cv u l` (ε-N with
  `Cmod`), and of complex series, `Cseries_cv a S := CUn_cv (Cpsum a) S` where
  `Cpsum a N = a 0 + … + a N`. It proves: `|Re c|, |Im c| ≤ Cmod c ≤ |Re c| + |Im c|`, the
  reverse triangle inequality, componentwise characterisation of limits and of series
  sums, uniqueness of limits, `Re/Im` of partial sums, the finite and the series triangle
  inequality `|Σ a| ≤ Σ |a|`, and the comparison test (`Rseries_abs_cv`,
  `Cseries_abs_cv`: dominated by a convergent nonnegative real series ⇒ convergent).

  mathlib identification.
  * `CUn_cv u l ↔ Tendsto u atTop (𝓝 l)` -- exact (`CUn_cv_iff`).
  * `Cpsum a N = ∑ i ∈ range (N+1), a i` -- exact (`Cpsum_eq`).
  * `Cseries_cv a S ↔ Tendsto (fun N ↦ ∑ i ∈ range N, a i) atTop (𝓝 S)` -- exact
    (`Cseries_cv_iff`). This is convergence of the partial sums, **not** `HasSum a S`:
      - `HasSum a S → Cseries_cv a S` always (`Cseries_cv_of_hasSum`);
      - `Summable a → (Cseries_cv a S ↔ HasSum a S)` (`Cseries_cv_iff_hasSum`);
      - the converse fails in general: `Cseries_cv_not_hasSum` exhibits the alternating
        harmonic series, which is `Cseries_cv` to some `S` but not `Summable` (mathlib's
        `HasSum` is unconditional summation = absolute summation in `ℂ`).
  * On the real side, `Un_cv (sum_f_R0 b) T ↔ Tendsto (fun N ↦ ∑ i ∈ range N, b i) atTop
    (𝓝 T)` (`Un_cv_sum_f_R0_iff`).
  Statements are restated over `ℂ` with the mathlib objects.

  Findings. `Rseries_abs_cv` and `Cseries_abs_cv` return a `sig` (`{ S | … }`) in Coq;
  the Lean counterparts state `∃ S`, the only meaningful content over classical `ℝ`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.CSeries

open Filter Topology Finset TDLean.Spectral.CoqReals

/-! ## Transcriptions and bridges -/

/-- ORACLE: spectral-theory/CSeries.v : CUn_cv. Transcribed over `ℂ`. -/
def CUn_cv (u : ℕ → ℂ) (l : ℂ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖u n - l‖ < ε

/-- Bridge: `CUn_cv` is `Tendsto … (𝓝 l)`. Exact. -/
theorem CUn_cv_iff (u : ℕ → ℂ) (l : ℂ) : CUn_cv u l ↔ Tendsto u atTop (𝓝 l) := by
  simp [CUn_cv, Metric.tendsto_atTop, dist_eq_norm]

/-- ORACLE: spectral-theory/CSeries.v : Cpsum. `a 0 + … + a N`. -/
def Cpsum (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0
  | n + 1 => Cpsum a n + a (n + 1)

/-- Bridge: `Cpsum a N = ∑ i ∈ range (N+1), a i`. Exact. -/
theorem Cpsum_eq (a : ℕ → ℂ) (N : ℕ) : Cpsum a N = ∑ i ∈ range (N + 1), a i := by
  induction N with
  | zero => simp [Cpsum]
  | succ n ih => rw [Cpsum, ih, sum_range_succ _ (n + 1)]

/-- ORACLE: spectral-theory/CSeries.v : Cseries_cv. -/
def Cseries_cv (a : ℕ → ℂ) (S : ℂ) : Prop := CUn_cv (Cpsum a) S

/-- Bridge: `Cseries_cv` is convergence of the partial sums. Exact. -/
theorem Cseries_cv_iff (a : ℕ → ℂ) (S : ℂ) :
    Cseries_cv a S ↔ Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S) := by
  have : Cpsum a = fun n => (fun N => ∑ i ∈ range N, a i) (n + 1) := funext (Cpsum_eq a)
  rw [Cseries_cv, CUn_cv_iff, this]
  exact tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, a i) 1

/-- Bridge (one direction): an unconditional sum is a Coq series sum. -/
theorem Cseries_cv_of_hasSum {a : ℕ → ℂ} {S : ℂ} (h : HasSum a S) : Cseries_cv a S :=
  (Cseries_cv_iff a S).2 h.tendsto_sum_nat

/-- Bridge (under summability): `Cseries_cv` coincides with `HasSum`. -/
theorem Cseries_cv_iff_hasSum {a : ℕ → ℂ} (ha : Summable a) (S : ℂ) :
    Cseries_cv a S ↔ HasSum a S := by
  refine ⟨fun h => ?_, Cseries_cv_of_hasSum⟩
  have h1 := ha.hasSum.tendsto_sum_nat
  rw [Cseries_cv_iff] at h
  rw [tendsto_nhds_unique h h1]; exact ha.hasSum

/-- Real-side bridge: `Un_cv (sum_f_R0 b) T` is convergence of the partial sums. Exact. -/
theorem Un_cv_sum_f_R0_iff (b : ℕ → ℝ) (T : ℝ) :
    Un_cv (sum_f_R0 b) T ↔ Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 T) := by
  have : sum_f_R0 b = fun n => (fun N => ∑ i ∈ range N, b i) (n + 1) :=
    funext (sum_f_R0_eq b)
  rw [Un_cv_iff, this]
  exact tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, b i) 1

/-- The gap is real: the alternating harmonic series converges in the Coq sense but is not
    `Summable` in mathlib's (unconditional) sense. -/
theorem Cseries_cv_not_hasSum :
    ∃ (a : ℕ → ℂ) (S : ℂ), Cseries_cv a S ∧ ¬ Summable a := by
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hf : Antitone f := fun m n hmn => by
    simp only [f]
    gcongr
  have hf0 : Tendsto f atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨l, hl⟩ := hf.tendsto_alternating_series_of_tendsto_zero hf0
  refine ⟨fun n => (((-1) ^ n * f n : ℝ) : ℂ), (l : ℂ), ?_, ?_⟩
  · rw [Cseries_cv_iff]
    have := (Complex.continuous_ofReal.tendsto l).comp hl
    simpa [Function.comp_def] using this
  · intro hs
    have hn : Summable fun n => ‖(((-1) ^ n * f n : ℝ) : ℂ)‖ := summable_norm_iff.2 hs
    have : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      refine hn.congr fun n => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity)]
    have h2 : Summable fun n : ℕ => 1 / ((n : ℝ)) := by
      rw [← summable_nat_add_iff 1]; simpa using this
    exact Real.not_summable_one_div_natCast h2

/-! ## The Coq results, over `ℂ` -/

/-- ORACLE: spectral-theory/CSeries.v : Cmod_Re_le. -/
theorem Cmod_Re_le (c : ℂ) : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c

/-- ORACLE: spectral-theory/CSeries.v : Cmod_Im_le. -/
theorem Cmod_Im_le (c : ℂ) : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c

/-- ORACLE: spectral-theory/CSeries.v : Cmod_le_sum. -/
theorem Cmod_le_sum (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c

/-- ORACLE: spectral-theory/CSeries.v : Cmod_diff_le. -/
theorem Cmod_diff_le (a b : ℂ) : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b

/-- ORACLE: spectral-theory/CSeries.v : CUn_cv_comp. -/
theorem CUn_cv_comp (u : ℕ → ℂ) (l : ℂ) :
    Tendsto u atTop (𝓝 l) ↔
      Tendsto (fun n => (u n).re) atTop (𝓝 l.re) ∧ Tendsto (fun n => (u n).im) atTop (𝓝 l.im) := by
  refine ⟨fun h => ⟨(Complex.continuous_re.tendsto l).comp h,
    (Complex.continuous_im.tendsto l).comp h⟩, fun ⟨hr, hi⟩ => ?_⟩
  have := (Complex.equivRealProdCLM.symm.continuous.tendsto (l.re, l.im)).comp
    (hr.prodMk_nhds hi)
  simpa [Function.comp_def] using this

/-- ORACLE: spectral-theory/CSeries.v : CUn_cv_unique. -/
theorem CUn_cv_unique {u : ℕ → ℂ} {l1 l2 : ℂ} (h1 : Tendsto u atTop (𝓝 l1))
    (h2 : Tendsto u atTop (𝓝 l2)) : l1 = l2 := tendsto_nhds_unique h1 h2

/-- ORACLE: spectral-theory/CSeries.v : Re_Cpsum. (Stated for all finite ranges.) -/
theorem Re_Cpsum (a : ℕ → ℂ) (N : ℕ) : (∑ i ∈ range N, a i).re = ∑ i ∈ range N, (a i).re :=
  Complex.re_sum _ _

/-- ORACLE: spectral-theory/CSeries.v : Im_Cpsum. (Stated for all finite ranges.) -/
theorem Im_Cpsum (a : ℕ → ℂ) (N : ℕ) : (∑ i ∈ range N, a i).im = ∑ i ∈ range N, (a i).im :=
  Complex.im_sum _ _

/-- ORACLE: spectral-theory/CSeries.v : Cseries_cv_comp. -/
theorem Cseries_cv_comp (a : ℕ → ℂ) (S : ℂ) :
    Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S) ↔
      Tendsto (fun N => ∑ i ∈ range N, (a i).re) atTop (𝓝 S.re) ∧
      Tendsto (fun N => ∑ i ∈ range N, (a i).im) atTop (𝓝 S.im) := by
  rw [CUn_cv_comp]; simp only [Re_Cpsum, Im_Cpsum]

/-- ORACLE: spectral-theory/CSeries.v : Cmod_Cpsum_le. (Stated for all finite ranges.) -/
theorem Cmod_Cpsum_le (a : ℕ → ℂ) (N : ℕ) : ‖∑ i ∈ range N, a i‖ ≤ ∑ i ∈ range N, ‖a i‖ :=
  norm_sum_le _ _

/-- ORACLE: spectral-theory/CSeries.v : Cseries_triangle. -/
theorem Cseries_triangle {a : ℕ → ℂ} {S : ℂ} {T : ℝ}
    (hS : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S))
    (hT : Tendsto (fun N => ∑ i ∈ range N, ‖a i‖) atTop (𝓝 T)) : ‖S‖ ≤ T :=
  le_of_tendsto_of_tendsto' (continuous_norm.tendsto S |>.comp hS) hT
    fun N => Cmod_Cpsum_le a N

/-- ORACLE: spectral-theory/CSeries.v : Rseries_abs_cv. -/
theorem Rseries_abs_cv {c b : ℕ → ℝ} (hcb : ∀ n, |c n| ≤ b n)
    (hb : ∃ T, Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 T)) :
    ∃ S, Tendsto (fun N => ∑ i ∈ range N, c i) atTop (𝓝 S) := by
  obtain ⟨T, hT⟩ := hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => (abs_nonneg _).trans (hcb n)
  have hmono : Monotone fun N => ∑ i ∈ range N, b i :=
    monotone_nat_of_le_succ fun n => by rw [sum_range_succ]; linarith [hb0 n]
  have hbs : Summable b := summable_of_sum_range_le hb0 fun n => hmono.ge_of_tendsto hT n
  have hcs : Summable c := Summable.of_norm_bounded hbs fun n => by
    rw [Real.norm_eq_abs]; exact hcb n
  exact ⟨_, hcs.hasSum.tendsto_sum_nat⟩

/-- ORACLE: spectral-theory/CSeries.v : Cseries_abs_cv. -/
theorem Cseries_abs_cv {a : ℕ → ℂ} {b : ℕ → ℝ} (hab : ∀ n, ‖a n‖ ≤ b n)
    (hb : ∃ T, Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 T)) :
    ∃ S, Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S) := by
  obtain ⟨T, hT⟩ := hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => (norm_nonneg _).trans (hab n)
  have hmono : Monotone fun N => ∑ i ∈ range N, b i :=
    monotone_nat_of_le_succ fun n => by rw [sum_range_succ]; linarith [hb0 n]
  have hbs : Summable b := summable_of_sum_range_le hb0 fun n => hmono.ge_of_tendsto hT n
  exact ⟨_, (Summable.of_norm_bounded hbs hab).hasSum.tendsto_sum_nat⟩

end TDLean.Spectral.CSeries
