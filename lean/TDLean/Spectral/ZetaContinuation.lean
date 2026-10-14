/-
  TDLean.Spectral.ZetaContinuation

  ORACLE: spectral-theory/ZetaContinuation.v

  WHAT IS PROVED. For real `s > 0`, `s ≠ 1`, with
  `gterm s n = (n+1)^{-s} − ((n+2)^{1-s} − (n+1)^{1-s})/(1-s)`:
  * `zeta_EM_identity`: `Zpart s N = ∑_{n ≤ N} gterm s n + ((N+2)^{1-s} − 1)/(1-s)`, where
    `Zpart s N = ∑_{k ≤ N} (k+1)^{-s}` (`HagedornTransition.Zpart`);
  * `g_bound`: `0 ≤ gterm s n ≤ (n+1)^{-s} − (n+2)^{-s}` (mean value theorem), so
    `∑ gterm s` converges (`gterm_cv`);
  * `zeta_analytic_continuation`: `1/(s-1) + ∑_{n ≤ N} gterm s n` converges, and for `s > 1`
    its limit is the limit of `Zpart s`.
  Plus the helper lemmas (derivative of `y ↦ y^c`, telescoping, limit trivia).

  IDENTIFICATION WITH THE REPO'S ζ (the point of this port). `TDLean.Zeta.Continuation` and
  `TDLean.Zeta.Telescope` already build this continuation over `ℂ`:
  * `gterm_eq_zetaDiff : (gterm s n : ℂ) = TDLean.Zeta.zetaDiff s n` (for `s ≠ 1`);
  * `zetaCont_ofReal : TDLean.Zeta.zetaCont s = ((s-1)⁻¹ + ∑' n, gterm s n : ℝ)` for real
    `s ≠ 1`, so the Coq limit is `zetaCont s` (`zeta_analytic_continuation_zetaCont`);
  * hence (repo theorems) it equals `zetaSeries s` for `s > 1`
    (`TDLean.Zeta.zetaCont_eq_zetaSeries`) and IS holomorphic on `Re s > 0`, `s ≠ 1`
    (`TDLean.Zeta.differentiableAt_zetaCont`).

  TRANSCRIPTION. Coq `Rpower` ↦ `Real.rpow` (every base here is `≥ 1`;
  `HagedornTransition.Rpower_eq_rpow`); `Rpower_deriv` and `Rpower_base1` are stated for the
  verbatim `HagedornTransition.Rpower`. `sum_f_R0 f N` ↦ `∑ k ∈ range (N+1), f k`; `Un_cv`
  ↦ `Tendsto … atTop (𝓝 _)`; `/ x` ↦ `x⁻¹`.

  FINDINGS. All statements true as stated. The Coq header's disclaimer ("does NOT prove
  holomorphy") is discharged on the Lean side by the identification above. The value at
  `s = 1/2` of this continuation is the constant of `SqrtSumAsym` (not proved here).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HagedornTransition
import TDLean.Zeta.Telescope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.ZetaContinuation

open Filter Topology Finset TDLean.Spectral.HagedornTransition

/-- ORACLE: spectral-theory/ZetaContinuation.v : Rpower_deriv. For Coq's
  `Rpower y c = exp (c ln y)`: `d/dy y^c = c y^{c-1}` at `x > 0`. -/
theorem Rpower_deriv (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => Rpower y c) (c * Rpower x (c - 1)) x := by
  have h := ((Real.hasDerivAt_log hx.ne').const_mul c).exp
  unfold Rpower
  convert h using 1
  rw [sub_mul, Real.exp_sub, one_mul, Real.exp_log hx]
  field_simp

/-- ORACLE: spectral-theory/ZetaContinuation.v : gterm. -/
noncomputable def gterm (s : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-s) - (((n : ℝ) + 2) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s)) / (1 - s)

/-- ORACLE: spectral-theory/ZetaContinuation.v : g_middle. -/
theorem g_middle (s : ℝ) (n : ℕ) (hs : s ≠ 1) :
    ∃ xi, (n : ℝ) + 1 < xi ∧ xi < (n : ℝ) + 2 ∧
      (((n : ℝ) + 2) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s)) / (1 - s) = xi ^ (-s) := by
  have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  obtain ⟨xi, ⟨ha, hb⟩, hxi⟩ := exists_hasDerivAt_eq_slope (fun y => y ^ (1 - s))
    (fun y => (1 - s) * y ^ (1 - s - 1)) hlt
    (fun y hy => (Real.continuousAt_rpow_const _ _
      (Or.inl (by linarith [hy.1] : y ≠ 0) |>.imp id fun h => h)).continuousWithinAt)
    (fun y hy => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1])))
  refine ⟨xi, ha, hb, ?_⟩
  rw [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring, div_one] at hxi
  rw [← hxi, show 1 - s - 1 = -s by ring]
  field_simp

/-- ORACLE: spectral-theory/ZetaContinuation.v : g_bound. -/
theorem g_bound (s : ℝ) (n : ℕ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    0 ≤ gterm s n ∧ gterm s n ≤ ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) := by
  obtain ⟨xi, ha, hb, hmid⟩ := g_middle s n hs1
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : xi ^ (-s) ≤ ((n : ℝ) + 1) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hp ha.le (by linarith)
  have h2 : ((n : ℝ) + 2) ^ (-s) ≤ xi ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (hp.trans ha) hb.le (by linarith)
  unfold gterm
  rw [hmid]
  constructor <;> linarith

/-- ORACLE: spectral-theory/ZetaContinuation.v : Rpower_base1. -/
theorem Rpower_base1 (y : ℝ) : Rpower 1 y = 1 := by simp [Rpower]

/-- ORACLE: spectral-theory/ZetaContinuation.v : Zpart_tech5. -/
theorem Zpart_tech5 (s : ℝ) (N : ℕ) : Zpart s (N + 1) = Zpart s N + ((N : ℝ) + 2) ^ (-s) := by
  rw [Zpart, sum_range_succ, ← Zpart]
  push_cast; ring_nf

/-- ORACLE: spectral-theory/ZetaContinuation.v : zeta_EM_identity. -/
theorem zeta_EM_identity (s : ℝ) (N : ℕ) (hs : s ≠ 1) :
    Zpart s N = ∑ n ∈ range (N + 1), gterm s n + (((N : ℝ) + 2) ^ (1 - s) - 1) / (1 - s) := by
  have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  induction N with
  | zero =>
    simp only [Zpart, gterm, zero_add, range_one, sum_singleton, CharP.cast_eq_zero]
    norm_num
  | succ N ih =>
    rw [Zpart_tech5, ih, sum_range_succ _ (N + 1), gterm]
    push_cast
    field_simp
    ring_nf

/-- ORACLE: spectral-theory/ZetaContinuation.v : sum_telescope_dec. -/
theorem sum_telescope_dec (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (a n - a (n + 1)) = a 0 - a (N + 1) := by
  rw [sum_range_sub']

theorem gterm_partial_le_one (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) (N : ℕ) :
    ∑ n ∈ range N, gterm s n ≤ 1 := by
  calc ∑ n ∈ range N, gterm s n
      ≤ ∑ n ∈ range N, (((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s)) :=
        sum_le_sum fun n _ => (g_bound s n hs0 hs1).2
    _ = 1 - ((N : ℝ) + 1) ^ (-s) := by
        induction N with
        | zero => simp
        | succ N ih => rw [sum_range_succ, ih]; push_cast; ring_nf
    _ ≤ 1 := by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (-s)]

theorem summable_gterm (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) : Summable (gterm s) :=
  summable_of_sum_range_le (fun n => (g_bound s n hs0 hs1).1) (gterm_partial_le_one s hs0 hs1)

/-- ORACLE: spectral-theory/ZetaContinuation.v : gterm_cv. -/
theorem gterm_cv (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    ∃ L, Tendsto (fun N => ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 L) :=
  ⟨_, ((summable_gterm s hs0 hs1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)⟩

/-- ORACLE: spectral-theory/ZetaContinuation.v : Un_cv_ext. -/
theorem Un_cv_ext (u v : ℕ → ℝ) (L : ℝ) (he : ∀ n, u n = v n) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 L) := hu.congr he

/-- ORACLE: spectral-theory/ZetaContinuation.v : Un_cv_S. -/
theorem Un_cv_S (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := hu.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/ZetaContinuation.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/ZetaContinuation.v : Rpower_neg_cv0. -/
theorem Rpower_neg_cv0 (c : ℝ) (hc : c < 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := -c) (by linarith)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using h

/-- ORACLE: spectral-theory/ZetaContinuation.v : zeta_continuation_extends. -/
theorem zeta_continuation_extends (s Z : ℝ) (hs : 1 < s) (hZ : Tendsto (Zpart s) atTop (𝓝 Z)) :
    Tendsto (fun N => (s - 1)⁻¹ + ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 Z) := by
  have hs1 : s ≠ 1 := hs.ne'
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hpow : Tendsto (fun N : ℕ => ((N : ℝ) + 2) ^ (1 - s)) atTop (𝓝 0) := by
    have := Un_cv_S _ _ (Rpower_neg_cv0 (1 - s) (by linarith))
    refine this.congr fun N => ?_
    push_cast; ring_nf
  have h := hZ.add (hpow.mul_const (s - 1)⁻¹)
  rw [zero_mul, add_zero] at h
  refine h.congr fun N => ?_
  rw [zeta_EM_identity s N hs1]
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaContinuation.v : zeta_analytic_continuation. -/
theorem zeta_analytic_continuation (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    ∃ Z : ℝ, Tendsto (fun N => (s - 1)⁻¹ + ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 Z) ∧
      (1 < s → Tendsto (Zpart s) atTop (𝓝 Z)) := by
  obtain ⟨L, hL⟩ := gterm_cv s hs0 hs1
  have hval := (tendsto_const_nhds (x := (s - 1)⁻¹)).add hL
  refine ⟨_, hval, fun hs => ?_⟩
  obtain ⟨Z', hZ'⟩ := (Zpart_cv s hs)
  have heq := tendsto_nhds_unique hval (zeta_continuation_extends s Z' hs hZ')
  rw [heq]; exact hZ'

/-! ## Identification with the repo's complex continuation `TDLean.Zeta.zetaCont` -/

/-- Coq's `gterm` is the real-axis value of the repo's `zetaDiff`. -/
theorem gterm_eq_zetaDiff (s : ℝ) (hs : s ≠ 1) (n : ℕ) :
    (gterm s n : ℂ) = TDLean.Zeta.zetaDiff (s : ℂ) n := by
  have hs' : (s : ℂ) ≠ 1 := by exact_mod_cast hs
  have hsm : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs'
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs')
  have p1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have p2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  rw [TDLean.Zeta.zetaDiff, TDLean.Zeta.intCpow_idx n hs', gterm]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_cpow p1,
    Complex.ofReal_cpow p2, Complex.ofReal_neg, Complex.ofReal_one]
  field_simp
  ring

/-- The Coq continuation is the repo's `zetaCont` on the real axis. -/
theorem zetaCont_ofReal (s : ℝ) (hs1 : s ≠ 1) :
    TDLean.Zeta.zetaCont (s : ℂ) = (((s - 1)⁻¹ + ∑' n, gterm s n : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaCont, TDLean.Zeta.zetaDiffSum, Complex.ofReal_add,
    Complex.ofReal_tsum]
  push_cast
  rw [one_div]
  congr 1
  exact tsum_congr fun n => (gterm_eq_zetaDiff s hs1 n).symm

/-- `zeta_analytic_continuation` with the limit named: it is `Re (zetaCont s)`. -/
theorem zeta_analytic_continuation_zetaCont (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (fun N => (s - 1)⁻¹ + ∑ n ∈ range (N + 1), gterm s n) atTop
      (𝓝 (TDLean.Zeta.zetaCont (s : ℂ)).re) := by
  rw [zetaCont_ofReal s hs1, Complex.ofReal_re]
  exact tendsto_const_nhds.add
    (((summable_gterm s hs0 hs1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))

/-- For `s > 1`, `Zpart s → Re (zetaSeries s)`, the repo's Dirichlet series. -/
theorem Zpart_tendsto_zetaSeries (s : ℝ) (hs : 1 < s) :
    Tendsto (Zpart s) atTop (𝓝 (TDLean.Zeta.zetaSeries (s : ℂ)).re) := by
  obtain ⟨Z, hZ, hZ'⟩ := zeta_analytic_continuation s (by linarith) hs.ne'
  have h := tendsto_nhds_unique hZ (zeta_analytic_continuation_zetaCont s (by linarith) hs.ne')
  rw [← TDLean.Zeta.zetaCont_eq_zetaSeries (by simpa using hs), ← h]
  exact hZ' hs

end TDLean.Spectral.ZetaContinuation
