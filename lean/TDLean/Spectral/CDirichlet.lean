/-
  TDLean.Spectral.CDirichlet

  ORACLE: spectral-theory/CDirichlet.v

  WHAT IS PROVED. Not Dirichlet characters: the file is about the complex Dirichlet series of ζ,
  `Σ (n+1)^{-s}`. It shows that for `Re s > 1` its partial sums converge to the Euler–Maclaurin
  continuation `zetaC s` of `CZeta` (`zetaC_eq_dirichlet`). The route: the term `cterm s n =
  (n+1)^{-s}` telescopes against the antiderivative `GC s x = x^{1-s}/(1-s)`
  (`czeta_EM_identity`), `GC s 1 = 1/(1-s)` (`GC_one`), and `GC s (N+2) → 0` for `Re s > 1`
  (`Cmod_GC`, `GC_decay`). Along the way: four limit combinators (`CUn_cv_ext`, `_const`,
  `_add`, `_mod0`), `‖cterm s n‖ = (n+1)^{-Re s}` (`Cmod_cterm`), and absolute convergence
  (`cdirichlet_cv`). All 12 Rocq results (11 lemmas/theorems and `cterm`) are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `CUn_cv u l` is `Tendsto u atTop (𝓝 l)` (`CUn_cv_iff`),
  `Un_cv` likewise; `Cpsum a N` is `∑ i ∈ range (N+1), a i`; `INR (S n)` is `(n : ℝ) + 1`;
  `Cseries_cv` is kept for the headline (it is Rocq's conditional partial-sum convergence) and
  also given in `HasSum` form; `{ S | Cseries_cv … S }` is an `∃`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `cterm s n = 1 / ((n+1 : ℕ) : ℂ) ^ s` (`cterm_eq`); the
  series is the repository's from-scratch `TDLean.Zeta.zetaSeries s = ∑' n, 1/n^s`
  (`hasSum_cterm_zetaSeries`; summability is mathlib's `Complex.summable_one_div_nat_cpow`), so
  the Rocq bridge is `zetaC = zetaCont = zetaSeries` on `Re s > 1` — which `CZeta` already has
  as `zetaC_eq_zetaSeries`; here it is re-derived along the Rocq route and stated as a `HasSum`
  (`zetaC_hasSum_dirichlet`). (mathlib's `riemannZeta`/`LSeries` are banned by the from-scratch
  rule, LEDGER §1.)

  FINDINGS. All true as stated. Hypotheses that are unnecessary in Lean: `Cmod_GC` holds for
  every real `x` and every `s` (`Cmod_GC'`; mathlib's `‖c⁻¹‖ = ‖c‖⁻¹` needs no `c ≠ 0`, and
  Rocq's `Cpw` norm is `Rpower` for all bases); `GC_decay`'s `1 - s ≠ 0` follows from
  `1 < Re s`. `cdirichlet_cv` is absolute convergence, hence also `Summable`. The header's
  "nonvanishing argument" is not in this file. Rocq: classical Reals axioms; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeta
import TDLean.Spectral.CPowMul

namespace TDLean.Spectral.CDirichlet

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZeta

/-! ## 0. Small complex-limit combinators -/

/-- ORACLE: spectral-theory/CDirichlet.v : CUn_cv_ext. -/
theorem CUn_cv_ext (u v : ℕ → ℂ) (l : ℂ) (he : ∀ n, u n = v n)
    (h : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) := by
  rwa [show v = u from funext fun n => (he n).symm]

/-- ORACLE: spectral-theory/CDirichlet.v : CUn_cv_const. -/
theorem CUn_cv_const (c : ℂ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/CDirichlet.v : CUn_cv_add. -/
theorem CUn_cv_add (u v : ℕ → ℂ) (a b : ℂ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) :=
  hu.add hv

/-- ORACLE: spectral-theory/CDirichlet.v : CUn_cv_mod0. -/
theorem CUn_cv_mod0 (u : ℕ → ℂ) (h : Tendsto (fun n => ‖u n‖) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 h

/-! ## 1. The complex Dirichlet term -/

/-- ORACLE: spectral-theory/CDirichlet.v : cterm. `(n+1)^{-s}`. -/
noncomputable def cterm (s : ℂ) (n : ℕ) : ℂ := gC s ((n : ℝ) + 1)

/-- `cterm s n` is mathlib's `1 / (n+1)^s`, the `(n+1)`-st term of `zetaSeries`. -/
theorem cterm_eq (s : ℂ) (n : ℕ) : cterm s n = 1 / (((n + 1 : ℕ) : ℂ)) ^ s := by
  rw [cterm, gC, Cpw_eq_cpow (by positivity), TDLean.Zeta.shifted_term]

/-- ORACLE: spectral-theory/CDirichlet.v : Cmod_cterm. -/
theorem Cmod_cterm (s : ℂ) (n : ℕ) : ‖cterm s n‖ = Rpower ((n : ℝ) + 1) (-s.re) := by
  rw [cterm, gC, Cpw_mod, neg_re]

/-- ORACLE: spectral-theory/CDirichlet.v : cdirichlet_cv.
For `Re s > 1` the series `Σ (n+1)^{-s}` converges (absolutely). -/
theorem cdirichlet_cv (s : ℂ) (hs : 1 < s.re) : ∃ S, CSeries.Cseries_cv (cterm s) S := by
  refine ⟨_, CSeries.Cseries_cv_of_hasSum (Summable.of_norm_bounded
    (summable_pseries s.re hs) fun n => ?_).hasSum⟩
  rw [Cmod_cterm, Rpower_eq_rpow (by positivity)]

/-- The Dirichlet series `Σ (n+1)^{-s}` sums to the repository's `zetaSeries s`. -/
theorem hasSum_cterm_zetaSeries (s : ℂ) (hs : 1 < s.re) :
    HasSum (cterm s) (TDLean.Zeta.zetaSeries s) := by
  have hsum := (TDLean.Zeta.summable_zetaTerm hs).hasSum
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  rw [← hasSum_nat_add_iff' 1] at hsum
  have e : cterm s = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ)) ^ s := funext (cterm_eq s)
  rw [e, TDLean.Zeta.zetaSeries]
  simpa [Finset.sum_range_one, zero_cpow hs0] using hsum

/-! ## 2. `GC s 1 = 1/(1-s)` -/

/-- ORACLE: spectral-theory/CDirichlet.v : GC_one. (Every `s`.) -/
theorem GC_one (s : ℂ) : GC s 1 = (1 - s)⁻¹ := by
  rw [GC, CPowMul.Cpw_one, one_mul]

/-! ## 3. The telescoping identity -/

/-- ORACLE: spectral-theory/CDirichlet.v : czeta_EM_identity. -/
theorem czeta_EM_identity (s : ℂ) (N : ℕ) :
    ∑ i ∈ range (N + 1), cterm s i
      = ∑ i ∈ range (N + 1), gtermC s i + (GC s ((N : ℝ) + 2) - GC s 1) := by
  induction N with
  | zero => simp only [zero_add, sum_range_one, cterm, gtermC, Nat.cast_zero]; ring
  | succ N ih =>
    rw [sum_range_succ (cterm s), ih, sum_range_succ (gtermC s) (N + 1), cterm, gtermC]
    push_cast
    ring_nf

/-! ## 4. The tail `GC s (N+2) → 0` -/

/-- `Cmod_GC` with no hypotheses (every real `x`, every `s`). -/
theorem Cmod_GC' (s : ℂ) (x : ℝ) : ‖GC s x‖ = Rpower x (1 - s.re) * ‖1 - s‖⁻¹ := by
  rw [GC, norm_mul, Cpw_mod, norm_inv]; simp

/-- ORACLE: spectral-theory/CDirichlet.v : Cmod_GC. -/
theorem Cmod_GC (s : ℂ) (x : ℝ) (_hx : 0 < x) (_hs : 1 - s ≠ 0) :
    ‖GC s x‖ = Rpower x (1 - s.re) * ‖1 - s‖⁻¹ :=
  Cmod_GC' s x

/-- ORACLE: spectral-theory/CDirichlet.v : GC_decay. -/
theorem GC_decay (s : ℂ) (hs : 1 < s.re) (_hs1 : 1 - s ≠ 0) :
    Tendsto (fun N : ℕ => GC s ((N : ℝ) + 2)) atTop (𝓝 0) := by
  apply CUn_cv_mod0
  have h := ((ZetaContinuation.Rpower_neg_cv0 (1 - s.re) (by linarith)).comp
    (tendsto_add_atTop_nat 1)).mul_const ‖1 - s‖⁻¹
  rw [zero_mul] at h
  refine h.congr fun N => ?_
  rw [Cmod_GC', Rpower_eq_rpow (by positivity)]
  simp only [Function.comp_apply]
  push_cast
  ring_nf

/-! ## 5. The bridge -/

/-- ORACLE: spectral-theory/CDirichlet.v : zetaC_eq_dirichlet.
For `Re s > 1` the partial sums of `Σ (n+1)^{-s}` converge to `zetaC s`. -/
theorem zetaC_eq_dirichlet (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hs : 1 < s.re) :
    CSeries.Cseries_cv (cterm s) (zetaC s H0 H1) := by
  rw [CSeries.Cseries_cv_iff]
  have hz : zetaC s H0 H1 = Classical.choose (gtermC_cv s H0 H1) + (0 - GC s 1) := by
    rw [zetaC, GC_one]
    have : (s - 1)⁻¹ = -(1 - s)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [this]; ring
  have hg := (CSeries.Cseries_cv_iff _ _).1 (zetaC_series_cv s H0 H1)
  have hlim := ((tendsto_add_atTop_iff_nat 1).2 hg).add
    ((GC_decay s hs H1).sub (CUn_cv_const (GC s 1)))
  rw [← hz] at hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hlim.congr fun N => (czeta_EM_identity s N).symm

/-- `zetaC_eq_dirichlet` as a `HasSum` (the series converges absolutely). -/
theorem zetaC_hasSum_dirichlet (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hs : 1 < s.re) :
    HasSum (cterm s) (zetaC s H0 H1) := by
  rw [zetaC_eq_zetaSeries s H0 H1 hs]; exact hasSum_cterm_zetaSeries s hs

/-- Non-vacuity: at `s = 2`. -/
theorem zetaC_eq_dirichlet_two :
    CSeries.Cseries_cv (cterm 2) (zetaC 2 (by norm_num) (by norm_num)) :=
  zetaC_eq_dirichlet 2 _ _ (by norm_num)

end TDLean.Spectral.CDirichlet
