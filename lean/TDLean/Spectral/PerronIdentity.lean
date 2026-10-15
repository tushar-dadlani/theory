/-
  TDLean.Spectral.PerronIdentity

  ORACLE: spectral-theory/PerronIdentity.v

  WHAT IS PROVED. All 23 Rocq lemmas/theorems and the definitions `Hc`, `Hphi`, `Sfun`,
  `fterm`, `Mm`. The headline `perron_identity`: for `x > 0`, `c > 1`, `T > 0`,
  `Σ_{n ≥ 1} Λ(n) · Vperron(x/n, c, T) = (1/2π) ∫_{−T}^{T} Φ(c+it) x^{c+it}/(c+it) dt`
  (partial-sum convergence, Rocq's `Cseries_cv`), with `Φ = CVonMangoldtSeries.Phi`, the
  von Mangoldt series `Σ Λ(n) n^{−s}`. Route (Rocq's): termwise integration
  (`PerronSeriesInt.Cintf_series`) of `fterm n t = Λ(n+1) (x/(n+1))^{c+it}/(c+it)`, whose
  pointwise sum is `Φ(c+it) x^{c+it}/(c+it)` (`pterm_Gint`, `Sfun_ptw`), with the Weierstrass
  majorant `Mm n = (x^c/c) · blam n` (`fterm_bd`, `Mm_cv`); continuity of the sum
  (`Sfun_cont`) from `unif_limit_cont` (uniform M-test limits of continuous functions are
  continuous). Generic helpers: `Un_cv_ext`, `Un_cv_scal`, `Cseries_cv_ext`, `Cpsum_scal_r/_l`,
  `Cseries_scal_r/_l`, `Ccont_from_Cmod`, `Ccont_to_Cmod`, `ul_*`, `Rpower_div_base`.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `Ccont` is `Continuous` (`CIntegral2.Ccont_iff`),
  `Cintf f a b` is `∫ t in a..b, f t` (`CIntegral2.Cintf_eq`), `Un_cv` is `Tendsto`,
  `sum_f_R0 M N` is `∑ i ∈ range (N + 1), M i`, `Cseries_cv`, `Cpsum` are kept (`CSeries`),
  `Lam (S n)` is `Λ (n + 1)` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`), `INR (S n)` is
  `(n : ℝ) + 1`, `Rpower` is Rocq's (`CoqReals`). Rocq's `Phi s H` carries the proof `H`;
  `CVonMangoldtSeries.Phi s` does not. The section variables become explicit arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `perron_identity_hasSum`: the series converges unconditionally (`HasSum`).
  * `perron_identity_logDeriv`: with `Φ = −ζ'/ζ` (`CVonMangoldtSeries.Phi_eq_neg_logDeriv`,
    `ζ = TDLean.Zeta.zetaSeries`) and `cpow`:
    `HasSum (n ↦ Λ(n+1) Vperron(x/(n+1), c, T))
       ((2π)⁻¹ ∫_{−T}^{T} (−ζ'(s)/ζ(s)) x^s/s dt)`, `s = c + ti`.
  * `unif_limit_cont` is mathlib's `continuous_tsum` (the sum is the `tsum`, `Sf_eq_tsum`).

  FINDINGS. All true as stated, none vacuous. `T > 0` is used only for `−T ≤ T`; the
  identity is a truncated Perron formula for `ψ` only after `perron_gt1`-type bounds, which
  are not in this file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Spectral.PerronSeriesInt
import TDLean.Spectral.PerronVertical
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CPowMul
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.CLeibniz

namespace TDLean.Spectral.PerronIdentity

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CSeries TDLean.Spectral.CVonMangoldtSeries TDLean.Spectral.PerronVertical
open ArithmeticFunction

/-! ## 0. Generic helpers -/

/-- ORACLE: spectral-theory/PerronIdentity.v : Un_cv_ext. -/
theorem Un_cv_ext (u v : ℕ → ℝ) (l : ℝ) (Heq : ∀ n, u n = v n)
    (Hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) := Hu.congr Heq

/-- ORACLE: spectral-theory/PerronIdentity.v : Un_cv_scal. -/
theorem Un_cv_scal (u : ℕ → ℝ) (l a : ℝ) (Hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => a * u n) atTop (𝓝 (a * l)) := Hu.const_mul a

/-- ORACLE: spectral-theory/PerronIdentity.v : Cseries_cv_ext. -/
theorem Cseries_cv_ext (a a' : ℕ → ℂ) (S : ℂ) (Heq : ∀ n, a n = a' n)
    (Ha : Cseries_cv a S) : Cseries_cv a' S := by
  have : a = a' := funext Heq
  exact this ▸ Ha

/-- ORACLE: spectral-theory/PerronIdentity.v : Cpsum_scal_r. -/
theorem Cpsum_scal_r (a : ℕ → ℂ) (k : ℂ) (N : ℕ) :
    Cpsum (fun n => a n * k) N = Cpsum a N * k := by
  rw [Cpsum_eq, Cpsum_eq, sum_mul]

/-- ORACLE: spectral-theory/PerronIdentity.v : Cpsum_scal_l. -/
theorem Cpsum_scal_l (a : ℕ → ℂ) (k : ℂ) (N : ℕ) :
    Cpsum (fun n => k * a n) N = k * Cpsum a N := by
  rw [Cpsum_eq, Cpsum_eq, mul_sum]

/-- ORACLE: spectral-theory/PerronIdentity.v : Cseries_scal_r. -/
theorem Cseries_scal_r (a : ℕ → ℂ) (P k : ℂ) (Ha : Cseries_cv a P) :
    Cseries_cv (fun n => a n * k) (P * k) := by
  rw [Cseries_cv_iff] at Ha ⊢
  simpa [sum_mul] using Ha.mul_const k

/-- ORACLE: spectral-theory/PerronIdentity.v : Cseries_scal_l. -/
theorem Cseries_scal_l (a : ℕ → ℂ) (P k : ℂ) (Ha : Cseries_cv a P) :
    Cseries_cv (fun n => k * a n) (k * P) := by
  rw [Cseries_cv_iff] at Ha ⊢
  simpa [mul_sum] using Ha.const_mul k

/-! ## 1. Continuity ↔ ε-δ -/

/-- ORACLE: spectral-theory/PerronIdentity.v : Ccont_from_Cmod. -/
theorem Ccont_from_Cmod (F : ℝ → ℂ)
    (HF : ∀ x eps, 0 < eps → ∃ del, 0 < del ∧ ∀ u, |u - x| < del → ‖F u - F x‖ < eps) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro x eps heps
  obtain ⟨del, hdel, h⟩ := HF x eps heps
  exact ⟨del, hdel, fun u hu => by rw [dist_eq_norm]; exact h u (by rwa [← Real.dist_eq])⟩

/-- ORACLE: spectral-theory/PerronIdentity.v : Ccont_to_Cmod. -/
theorem Ccont_to_Cmod (F : ℝ → ℂ) (x eps : ℝ) (Heps : 0 < eps) (HF : Continuous F) :
    ∃ del, 0 < del ∧ ∀ u, |u - x| < del → ‖F u - F x‖ < eps := by
  obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 HF x eps Heps
  exact ⟨del, hdel, fun u hu => by
    rw [← dist_eq_norm]; exact h u (by rwa [Real.dist_eq])⟩

/-! ## 2. Uniform (M-test) limits of continuous functions are continuous -/

section UnifLimit

variable (f : ℕ → ℝ → ℂ) (Sf : ℝ → ℂ) (M : ℕ → ℝ) (SM : ℝ)
  (Hfc : ∀ n, Continuous (f n)) (Hbd : ∀ n t, ‖f n t‖ ≤ M n)
  (HMcv : Tendsto (fun N => ∑ i ∈ range (N + 1), M i) atTop (𝓝 SM))
  (Hptw : ∀ t, Cseries_cv (fun n => f n t) (Sf t))

include Hbd in
/-- ORACLE: spectral-theory/PerronIdentity.v : ul_Mnn. -/
theorem ul_Mnn (n : ℕ) : 0 ≤ M n := (norm_nonneg _).trans (Hbd n 0)

include Hbd HMcv in
/-- ORACLE: spectral-theory/PerronIdentity.v : ul_sumle. -/
theorem ul_sumle (N : ℕ) : ∑ i ∈ range (N + 1), M i ≤ SM := by
  have hmono : Monotone fun N => ∑ i ∈ range (N + 1), M i :=
    monotone_nat_of_le_succ fun n => by
      rw [sum_range_succ _ (n + 1)]; linarith [ul_Mnn f M Hbd (n + 1)]
  exact hmono.ge_of_tendsto HMcv N

include Hfc in
/-- ORACLE: spectral-theory/PerronIdentity.v : ul_pcont. -/
theorem ul_pcont (N : ℕ) : Continuous fun t => Cpsum (fun n => f n t) N := by
  simp only [Cpsum_eq]
  exact continuous_finset_sum _ fun n _ => Hfc n

theorem HMcv_range (HMcv : Tendsto (fun N => ∑ i ∈ range (N + 1), M i) atTop (𝓝 SM)) :
    Tendsto (fun N => ∑ i ∈ range N, M i) atTop (𝓝 SM) :=
  (tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, M i) 1).1 HMcv

include Hbd HMcv Hptw in
/-- ORACLE: spectral-theory/PerronIdentity.v : ul_tail. -/
theorem ul_tail (N : ℕ) (t : ℝ) :
    ‖Sf t - Cpsum (fun n => f n t) N‖ ≤ SM - ∑ i ∈ range (N + 1), M i := by
  rw [Cpsum_eq]
  exact PerronSeriesInt.tail_bound f Sf t t M SM (fun n s _ => Hbd n s)
    (HMcv_range M SM HMcv) (fun s _ => (Cseries_cv_iff _ _).1 (Hptw s)) N t ⟨le_rfl, le_rfl⟩

include Hbd HMcv in
theorem summable_M : Summable M :=
  summable_of_sum_range_le (ul_Mnn f M Hbd) fun n =>
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n))
      fun i _ _ => ul_Mnn f M Hbd i).trans (ul_sumle f M SM Hbd HMcv n)

include Hbd HMcv Hptw in
/-- The pointwise sum is mathlib's `tsum`. -/
theorem Sf_eq_tsum (t : ℝ) : Sf t = ∑' n, f n t := by
  have hs : Summable fun n => f n t :=
    (summable_M f M SM Hbd HMcv).of_norm_bounded fun n => Hbd n t
  exact tendsto_nhds_unique ((Cseries_cv_iff _ _).1 (Hptw t)) hs.hasSum.tendsto_sum_nat

include Hfc Hbd HMcv Hptw in
/-- ORACLE: spectral-theory/PerronIdentity.v : unif_limit_cont.
A Weierstrass-M convergent series of continuous functions has a continuous sum
(mathlib's `continuous_tsum`). -/
theorem unif_limit_cont : Continuous Sf := by
  have e : Sf = fun t => ∑' n, f n t := funext (Sf_eq_tsum f Sf M SM Hbd HMcv Hptw)
  rw [e]
  exact continuous_tsum Hfc (summable_M f M SM Hbd HMcv) Hbd

end UnifLimit

/-! ## 3. The base/exponent algebra -/

/-- ORACLE: spectral-theory/PerronIdentity.v : Rpower_div_base. -/
theorem Rpower_div_base (x m c : ℝ) (Hx : 0 < x) (Hm : 0 < m) :
    Rpower (x / m) c = Rpower x c * Rpower m (-c) := by
  unfold Rpower
  rw [ln_of_pos (div_pos Hx Hm), ln_of_pos Hx, ln_of_pos Hm, Real.log_div Hx.ne' Hm.ne',
    ← Real.exp_add]
  ring_nf

/-- `(n+1)^{−s} · x^s = (x/(n+1))^s` (Rocq's `Cpw`, `x > 0`). -/
theorem Cpw_collapse (x : ℝ) (n : ℕ) (s : ℂ) (Hx : 0 < x) :
    Cpw ((n : ℝ) + 1) (-s) * Cpw x s = Cpw (x / ((n : ℝ) + 1)) s := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Cpw, Cexpf_eq, ← Complex.exp_add]
  congr 1
  rw [ln_of_pos hn, ln_of_pos Hx, ln_of_pos (div_pos Hx hn), Real.log_div Hx.ne' hn.ne']
  push_cast
  ring

/-- ORACLE: spectral-theory/PerronIdentity.v : pterm_Gint.
`pterm (c+it) n · Gint x c t = Λ(n+1) · Gint (x/(n+1)) c t`: `n^{−s} x^s = (x/n)^s`. -/
theorem pterm_Gint (x c t : ℝ) (n : ℕ) (Hx : 0 < x) :
    pterm ⟨c, t⟩ n * Gint x c t = ((Λ (n + 1) : ℝ) : ℂ) * Gint (x / ((n : ℝ) + 1)) c t := by
  rw [pterm, CDirichlet.cterm, CZetaTerm.gC, Gint, Gint, ← Cpw_collapse x n _ Hx]
  ring

/-! ## 4. The identity -/

/-- ORACLE: spectral-theory/PerronIdentity.v : Hc. `c ≠ 0` from `1 < c`. -/
theorem Hc {c : ℝ} (Hc1 : 1 < c) : c ≠ 0 := by positivity

/-- ORACLE: spectral-theory/PerronIdentity.v : Hphi. `1 < Re (c + it)`. -/
theorem Hphi {c : ℝ} (Hc1 : 1 < c) (t : ℝ) : 1 < (⟨c, t⟩ : ℂ).re := Hc1

/-- ORACLE: spectral-theory/PerronIdentity.v : Sfun. `Φ(c+it) · x^{c+it}/(c+it)`. -/
noncomputable def Sfun (x c t : ℝ) : ℂ := Phi ⟨c, t⟩ * Gint x c t

/-- ORACLE: spectral-theory/PerronIdentity.v : fterm. `Λ(n+1) (x/(n+1))^{c+it}/(c+it)`. -/
noncomputable def fterm (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((Λ (n + 1) : ℝ) : ℂ) * Gint (x / ((n : ℝ) + 1)) c t

/-- ORACLE: spectral-theory/PerronIdentity.v : Mm. The majorant `(x^c/c) · blam c n`. -/
noncomputable def Mm (x c : ℝ) (n : ℕ) : ℝ := Rpower x c / c * blam ⟨c, 0⟩ n

/-- ORACLE: spectral-theory/PerronIdentity.v : fterm_cont. -/
theorem fterm_cont (x c : ℝ) (Hc1 : 1 < c) (n : ℕ) : Continuous (fterm x c n) :=
  continuous_const.mul ((CIntegral2.Ccont_iff _).1 (Gint_cont _ c (Hc Hc1)))

/-- `‖Gint y c t‖ ≤ y^c/c` for `c > 0`. -/
theorem norm_Gint_le (y c t : ℝ) (Hc : 0 < c) : ‖Gint y c t‖ ≤ Rpower y c / c := by
  rw [Gint, norm_mul, Cpw_mod, norm_inv]
  have hge : c ≤ ‖(⟨c, t⟩ : ℂ)‖ := by
    have := Complex.abs_re_le_norm (⟨c, t⟩ : ℂ)
    simpa [abs_of_pos Hc] using this
  have hR : 0 ≤ Rpower y c := (Real.exp_pos _).le
  rw [div_eq_mul_inv]
  gcongr

/-- ORACLE: spectral-theory/PerronIdentity.v : fterm_bd. -/
theorem fterm_bd (x c : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (n : ℕ) (t : ℝ) :
    ‖fterm x c n t‖ ≤ Mm x c n := by
  have hc : 0 < c := by linarith
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [fterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have hL : Λ (n + 1) ≤ Real.log ((n : ℝ) + 1) := by
    have := Lam_le_ln (n + 1) (by omega); push_cast at this; exact this
  have hG := norm_Gint_le (x / ((n : ℝ) + 1)) c t hc
  rw [Rpower_div_base x _ c Hx hn] at hG
  have hA : 0 ≤ Rpower x c * Rpower ((n : ℝ) + 1) (-c) / c := by
    have := Real.exp_pos (c * ln x); have := Real.exp_pos (-c * ln ((n : ℝ) + 1))
    unfold Rpower; positivity
  calc Λ (n + 1) * ‖Gint (x / ((n : ℝ) + 1)) c t‖
      ≤ Real.log ((n : ℝ) + 1) * (Rpower x c * Rpower ((n : ℝ) + 1) (-c) / c) :=
        mul_le_mul hL hG (norm_nonneg _) (Real.log_nonneg (by linarith))
    _ = Mm x c n := by rw [Mm, blam]; ring

/-- ORACLE: spectral-theory/PerronIdentity.v : Mm_cv. -/
theorem Mm_cv (x c : ℝ) (Hc1 : 1 < c) :
    ∃ SM, Tendsto (fun N => ∑ i ∈ range (N + 1), Mm x c i) atTop (𝓝 SM) := by
  obtain ⟨Tb, hTb⟩ := blam_sum_cv ⟨c, 0⟩ Hc1
  exact ⟨Rpower x c / c * Tb, by simpa [Mm, ← mul_sum] using hTb.const_mul (Rpower x c / c)⟩

/-- ORACLE: spectral-theory/PerronIdentity.v : Sfun_ptw. -/
theorem Sfun_ptw (x c : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (t : ℝ) :
    Cseries_cv (fun n => fterm x c n t) (Sfun x c t) :=
  Cseries_cv_ext _ _ _ (fun n => pterm_Gint x c t n Hx)
    (Cseries_scal_r _ _ _ (Phi_spec ⟨c, t⟩ (Hphi Hc1 t)))

/-- ORACLE: spectral-theory/PerronIdentity.v : Sfun_cont. -/
theorem Sfun_cont (x c : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) : Continuous (Sfun x c) := by
  obtain ⟨SM, hSM⟩ := Mm_cv x c Hc1
  exact unif_limit_cont (fterm x c) (Sfun x c) (Mm x c) SM (fterm_cont x c Hc1)
    (fterm_bd x c Hx Hc1) hSM (Sfun_ptw x c Hx Hc1)

/-- The interchange, as an unconditional sum:
`HasSum (n ↦ Λ(n+1) Vraw(x/(n+1), c, T)) (∫_{−T}^{T} Sfun)`. -/
theorem perron_identity_raw_hasSum (x c T : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (HT : 0 < T) :
    HasSum (fun n : ℕ => ((Λ (n + 1) : ℝ) : ℂ) * Vraw (x / ((n : ℝ) + 1)) c T (Hc Hc1))
      (∫ t in -T..T, Sfun x c t) := by
  obtain ⟨SM, hSM⟩ := Mm_cv x c Hc1
  have h := PerronSeriesInt.Cintf_series_hasSum (fterm x c) (Sfun x c) (-T) T (Mm x c) SM
    (by linarith) (fterm_cont x c Hc1) (Sfun_cont x c Hx Hc1)
    (fun n t _ => fterm_bd x c Hx Hc1 n t) (HMcv_range _ _ hSM)
    (fun t _ => (Cseries_cv_iff _ _).1 (Sfun_ptw x c Hx Hc1 t))
  refine h.congr_fun fun n => ?_
  simp only [fterm]
  rw [Vraw_eq]
  exact (intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) _ _).symm

/-- ORACLE: spectral-theory/PerronIdentity.v : perron_identity_raw.
`Σ Λ(n) Vraw(x/n, c, T) = ∫_{−T}^{T} Φ(c+it) x^{c+it}/(c+it) dt`. -/
theorem perron_identity_raw (x c T : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (HT : 0 < T) :
    Cseries_cv (fun n => ((Λ (n + 1) : ℝ) : ℂ) * Vraw (x / ((n : ℝ) + 1)) c T (Hc Hc1))
      (∫ t in -T..T, Sfun x c t) :=
  Cseries_cv_of_hasSum (perron_identity_raw_hasSum x c T Hx Hc1 HT)

/-- Unconditional form of `perron_identity`. -/
theorem perron_identity_hasSum (x c T : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (HT : 0 < T) :
    HasSum (fun n : ℕ => ((Λ (n + 1) : ℝ) : ℂ) * Vperron (x / ((n : ℝ) + 1)) c T (Hc Hc1))
      ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t in -T..T, Sfun x c t) := by
  have h := (perron_identity_raw_hasSum x c T Hx Hc1 HT).mul_left
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  refine h.congr_fun fun n => ?_
  rw [Vperron]; ring

/-- ORACLE: spectral-theory/PerronIdentity.v : perron_identity.
**`Σ_{n≥1} Λ(n) Vperron(x/n, c, T) = (1/2π) ∫_{−T}^{T} Φ(c+it) x^{c+it}/(c+it) dt`**
(`x > 0`, `c > 1`, `T > 0`; Rocq's partial-sum convergence). -/
theorem perron_identity (x c T : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (HT : 0 < T) :
    Cseries_cv (fun n => ((Λ (n + 1) : ℝ) : ℂ) * Vperron (x / ((n : ℝ) + 1)) c T (Hc Hc1))
      ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t in -T..T, Sfun x c t) :=
  Cseries_cv_of_hasSum (perron_identity_hasSum x c T Hx Hc1 HT)

/-- `Sfun` over mathlib: `Sfun x c t = (−ζ'(s)/ζ(s)) · x^s/s`, `s = c + ti` (`x > 0`, `c > 1`). -/
theorem Sfun_eq_logDeriv (x c t : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) :
    Sfun x c t = -deriv TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
        / TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
      * ((x : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) := by
  rw [Sfun, Phi_eq_neg_logDeriv _ (Hphi Hc1 t), Gint_eq_cpow Hx, mk_eq_add_mul_I]

/-- **The Perron identity over mathlib and ζ**: for `x > 0`, `c > 1`, `T > 0`,
`Σ_{n≥1} Λ(n) Vperron(x/n, c, T) = (2π)⁻¹ ∫_{−T}^{T} (−ζ'(s)/ζ(s)) x^s/s dt`, `s = c + ti`
(unconditional sum; `ζ = TDLean.Zeta.zetaSeries`). -/
theorem perron_identity_logDeriv (x c T : ℝ) (Hx : 0 < x) (Hc1 : 1 < c) (HT : 0 < T) :
    HasSum (fun n : ℕ => ((Λ (n + 1) : ℝ) : ℂ) * Vperron (x / ((n : ℝ) + 1)) c T (Hc Hc1))
      ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t in -T..T,
        -deriv TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
          / TDLean.Zeta.zetaSeries ((c : ℂ) + t * I)
        * ((x : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))) := by
  have h := perron_identity_hasSum x c T Hx Hc1 HT
  simp only [Sfun_eq_logDeriv x c _ Hx Hc1] at h
  exact h

end TDLean.Spectral.PerronIdentity
