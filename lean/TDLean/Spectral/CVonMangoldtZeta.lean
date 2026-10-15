/-
  TDLean.Spectral.CVonMangoldtZeta

  ORACLE: spectral-theory/CVonMangoldtZeta.v

  WHAT IS PROVED. For `Re s > 1`, with `A_d = Λ(d) d^{−s}` (`aterm`) and `B_m = m^{−s}`
  (`bterm`): both series converge to `Phi s` and `zetaC s` (`aterm_cv`, `bterm_cv`), absolutely
  (`aterm_abs_cv`, `bterm_abs_cv`); the Dirichlet-convolution coefficient is
  `Σ_{d ∣ n} A_d B_{n/d} = log n · n^{−s}` (`conv_term_eq`, from `Σ_{d∣n} Λ(d) = log n`);
  so `CDirichletProduct.cdirichlet_product` gives `Phi(s) ζ(s) = −Σ dcterm s n`
  (`phi_zeta_eq_neg_zeta'`), and dividing by `ζ(s) ≠ 0` (`CEulerProductZeta.zetaC_nonzero`)
  `Phi(s) = −(Σ dcterm s n) / ζ(s)` (`phi_eq_neg_zeta_ratio`). All 18 Rocq results and the two
  definitions are ported, including the generic bridges `CUn_cv_pred_S`, `Un_cv_pred_S`,
  `Rls_seq_S_eq_sumf`, `Cpsum_opp`, `Cpsum_ext`, `CUn_cv_opp`, `Cls_RtoC`, `Cls_scal_r`.

  TRANSCRIPTION (`DICTIONARY.md`). Rocq `CUn_cv`/`Un_cv` are `Tendsto … atTop (𝓝 ·)` (exact);
  `seq 1 N` is `List.range' 1 N`; `INR (S k)` is `(k : ℝ) + 1`; Rocq `ln (INR n)` is
  `Real.log n` (positive argument, or `0 = 0` at `n = 0`); `Lam` is mathlib's `Λ`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`, exact), as in `CVonMangoldtSeries`;
  `proj1_sig (dcterm_cv s H)` is `∑' n, dcterm s n` (absolutely convergent); Rocq's `{T | …}`
  is `∃ T`; `Phi s H` is `CVonMangoldtSeries.Phi s` (no proof argument).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). The Rocq file never says what
  `Σ dcterm s n` is; with `CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaSeries` it is `ζ'(s)`, so
  the capstone is literally `Phi(s) ζ(s) = −ζ'(s)` and `Phi(s) = −ζ'(s)/ζ(s)` for the
  repository's `TDLean.Zeta.zetaSeries` (`phi_mul_zetaSeries`, `phi_eq_neg_logDeriv`), proved
  here by the Rocq route (Dirichlet product); it agrees with the independent proof
  `CVonMangoldtSeries.Phi_eq_neg_logDeriv` (through `TDLean.Zeta.LS_vonMangoldt_eq`).
  `conv_term_eq` is `LambdaConv.lambda_conv_mathlib` at `G(n) = n^{−s}` (mathlib's
  `vonMangoldt_sum`; as `ArithmeticFunction`s, `Λ * ζ = log`).

  FINDINGS. All true as stated, nothing vacuous. The hypotheses `0 < Re s` and `1 − s ≠ 0`
  of `bterm_cv`, `phi_zeta_eq_neg_zeta'`, `phi_eq_neg_zeta_ratio` follow from `1 < Re s`;
  they only serve to name `zetaC s`. `conv_term_eq` holds also at `n = 0` (both sides `0`).
  The Rocq header calls the right side "`-zeta'(s)`"; that identification is not in the Rocq
  file and is supplied here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDirichletProduct
import TDLean.Spectral.CZetaDerivDirichlet
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.LambdaConv

namespace TDLean.Spectral.CVonMangoldtZeta

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CoqReals (Un_cv sum_f_R0 sum_f_R0_eq)
open TDLean.Spectral.CSeries (Cpsum Cseries_cv)
open TDLean.Spectral.CListSum (Cls Cls_cons Cls_ext Cls_scal Cpsum_shift_eq_Cls)
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_app)
open TDLean.Spectral.VonMangoldtGlobal (divisors in_divisors)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CZetaTerm (gC)
open TDLean.Spectral.CDirichlet (cterm)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CVonMangoldtSeries (pterm Phi Phi_spec)
open TDLean.Spectral.CZetaDerivDirichlet (dcterm)

/-! ## 0. generic bridges: index shift and linearity -/

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : CUn_cv_pred_S. -/
theorem CUn_cv_pred_S (u : ℕ → ℂ) (L : ℂ) (H : Tendsto (fun N => u (N + 1)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) :=
  (tendsto_add_atTop_iff_nat 1).1 H

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Un_cv_pred_S. -/
theorem Un_cv_pred_S (u : ℕ → ℝ) (L : ℝ) (H : Tendsto (fun N => u (N + 1)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) :=
  (tendsto_add_atTop_iff_nat 1).1 H

/-- `Σ_{n ∈ seq 1 N} g n = Σ_{i < N} g (i + 1)`. -/
theorem Rls_range'_one (g : ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 N) g = ∑ i ∈ range N, g (i + 1) := by
  induction N with
  | zero => simp [Rls]
  | succ N ih =>
    rw [List.range'_concat, Rls_app, ih, Rls_cons, sum_range_succ]
    simp [Rls, add_comm]

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Rls_seq_S_eq_sumf. -/
theorem Rls_seq_S_eq_sumf (g : ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 (N + 1)) g = sum_f_R0 (fun k => g (k + 1)) N := by
  rw [Rls_range'_one, sum_f_R0_eq]

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Cpsum_opp. -/
theorem Cpsum_opp (f : ℕ → ℂ) (N : ℕ) : Cpsum (fun k => -f k) N = -Cpsum f N := by
  rw [CSeries.Cpsum_eq, CSeries.Cpsum_eq, sum_neg_distrib]

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Cpsum_ext. -/
theorem Cpsum_ext (f g : ℕ → ℂ) (N : ℕ) (Hfg : ∀ k, f k = g k) : Cpsum f N = Cpsum g N := by
  rw [funext Hfg]

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : CUn_cv_opp. -/
theorem CUn_cv_opp (u : ℕ → ℂ) (L : ℂ) (H : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => -u n) atTop (𝓝 (-L)) :=
  H.neg

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Cls_RtoC. -/
theorem Cls_RtoC {A : Type*} (l : List A) (f : A → ℝ) :
    Cls l (fun x => (f x : ℂ)) = (Rls l f : ℂ) := by
  induction l with
  | nil => simp [Cls, Rls]
  | cons a l ih => rw [Cls_cons, ih, Rls_cons]; push_cast; ring

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : Cls_scal_r. -/
theorem Cls_scal_r {A : Type*} (l : List A) (f : A → ℂ) (c : ℂ) :
    Cls l (fun d => f d * c) = Cls l f * c := by
  rw [mul_comm, Cls_scal]
  exact Cls_ext _ _ _ fun _ _ => mul_comm _ _

/-! ## 1. the two Dirichlet-series terms (1-based) -/

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : aterm. `Λ(n) n^{−s}`. -/
noncomputable def aterm (s : ℂ) (n : ℕ) : ℂ := (Λ n : ℂ) * gC s n

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : bterm. `n^{−s}`. -/
noncomputable def bterm (s : ℂ) (n : ℕ) : ℂ := gC s n

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : aterm_S. -/
theorem aterm_S (s : ℂ) (k : ℕ) : aterm s (k + 1) = pterm s k := by
  simp [aterm, pterm, cterm]

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : bterm_S. -/
theorem bterm_S (s : ℂ) (k : ℕ) : bterm s (k + 1) = cterm s k := by
  simp [bterm, cterm]

/-- Partial sums over `seq 1 N` of a sequence whose shift has a series limit. -/
theorem Cls_tendsto_of_Cseries (g : ℕ → ℂ) (L : ℂ) (H : Cseries_cv (fun k => g (k + 1)) L) :
    Tendsto (fun N => Cls (List.range' 1 N) g) atTop (𝓝 L) := by
  apply CUn_cv_pred_S
  rw [Cseries_cv, CSeries.CUn_cv_iff] at H
  exact H.congr fun N => Cpsum_shift_eq_Cls g N

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : aterm_cv. -/
theorem aterm_cv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun N => Cls (List.range' 1 N) (aterm s)) atTop (𝓝 (Phi s)) :=
  Cls_tendsto_of_Cseries _ _ (by simpa only [aterm_S] using Phi_spec s H)

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : bterm_cv. -/
theorem bterm_cv (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    Tendsto (fun N => Cls (List.range' 1 N) (bterm s)) atTop (𝓝 (zetaC s H0 H1)) :=
  Cls_tendsto_of_Cseries _ _
    (by simpa only [bterm_S] using CDirichlet.zetaC_eq_dirichlet s H0 H1 H)

/-- Absolute partial sums over `seq 1 N` converge when the shifted norms are summable. -/
theorem Rls_abs_cv (g : ℕ → ℂ) (h : Summable fun k => ‖g (k + 1)‖) :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun m => ‖g m‖)) atTop (𝓝 T) :=
  ⟨_, h.hasSum.tendsto_sum_nat.congr fun N => (Rls_range'_one _ N).symm⟩

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : bterm_abs_cv. -/
theorem bterm_abs_cv (s : ℂ) (H : 1 < s.re) :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun m => ‖bterm s m‖)) atTop (𝓝 T) :=
  Rls_abs_cv _ (by
    simpa only [bterm_S] using
      summable_norm_iff.2 (CDirichlet.hasSum_cterm_zetaSeries s H).summable)

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : aterm_abs_cv. -/
theorem aterm_abs_cv (s : ℂ) (H : 1 < s.re) :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun d => ‖aterm s d‖)) atTop (𝓝 T) :=
  Rls_abs_cv _ (by
    simpa only [aterm_S] using summable_norm_iff.2 (CVonMangoldtSeries.summable_pterm s H))

/-! ## 2. the convolution coefficient collapses to `log n · n^{−s}` -/

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : conv_term_eq. -/
theorem conv_term_eq (s : ℂ) (n : ℕ) (Hn : 1 ≤ n) :
    Cls (divisors n) (fun d => aterm s d * bterm s (n / d)) = (Real.log n : ℂ) * gC s n := by
  rw [Cls_ext _ (fun d => ((Λ d : ℝ) : ℂ) * gC s n) _ fun d hd => ?_]
  · rw [Cls_scal_r, Cls_RtoC, ← VonMangoldtGlobal.vonmangoldt_identity n Hn,
      VonMangoldtGlobal.dsum, VonMangoldtGlobal.Lam_eq_vonMangoldt']
    rfl
  · obtain ⟨⟨hd1, -⟩, ⟨q, hq⟩⟩ := (in_divisors n d).1 hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · omega
      · exact h
    have hdiv : n / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [aterm, bterm, hdiv, mul_assoc, gC, gC, gC,
      ← CPowMul.Cpw_base_mul _ _ _ (by positivity) (by positivity), hq]
    push_cast; rfl

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : cterm_conv_S. -/
theorem cterm_conv_S (s : ℂ) (k : ℕ) :
    (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * gC s ((k + 1 : ℕ) : ℝ) = -dcterm s k := by
  have hx : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [dcterm, CZetaDeriv2.dsk, gC, CoqReals.ln_of_pos hx]
  push_cast; ring

/-! ## 3. the product identity `Phi · ζ = −Σ dcterm` -/

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : phi_zeta_eq_neg_zeta'.
`Phi(s) ζ(s) = −Σ_{n≥1} (−log n) n^{−s}` for `Re s > 1`. -/
theorem phi_zeta_eq_neg_zeta' (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    Phi s * zetaC s H0 H1 = -∑' n, dcterm s n := by
  obtain ⟨TA, HTA⟩ := aterm_abs_cv s H
  obtain ⟨TB, HTB⟩ := bterm_abs_cv s H
  have Hcp := CDirichletProduct.cdirichlet_product (aterm s) (bterm s) _ _ TA TB
    (aterm_cv s H) (bterm_cv s H0 H1 H) HTA HTB
  have Hconv : Tendsto (fun N => Cls (List.range' 1 N)
      (fun n => (Real.log n : ℂ) * gC s n)) atTop (𝓝 (Phi s * zetaC s H0 H1)) :=
    Hcp.congr fun N => Cls_ext _ _ _ fun n hn =>
      conv_term_eq s n (by rw [List.mem_range'_1] at hn; omega)
  have Hneg : Tendsto (fun N => Cls (List.range' 1 N)
      (fun n => (Real.log n : ℂ) * gC s n)) atTop (𝓝 (-∑' n, dcterm s n)) := by
    apply Cls_tendsto_of_Cseries
    have h := CSeries.Cseries_cv_of_hasSum
      (CZetaDerivDirichlet.summable_dcterm s H).hasSum.neg
    convert h using 2 with k
    exact cterm_conv_S s k
  exact tendsto_nhds_unique Hconv Hneg

/-! ## 4. divide by ζ: `Phi = −ζ'/ζ` -/

/-- ORACLE: spectral-theory/CVonMangoldtZeta.v : phi_eq_neg_zeta_ratio. -/
theorem phi_eq_neg_zeta_ratio (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    Phi s = -((∑' n, dcterm s n) * (zetaC s H0 H1)⁻¹) := by
  have Hk := phi_zeta_eq_neg_zeta' s H0 H1 H
  have Hnz := CEulerProductZeta.zetaC_nonzero s H H0 H1
  rw [← neg_mul, ← Hk, mul_assoc, mul_inv_cancel₀ Hnz, mul_one]

/-! ## Beyond Rocq: the right side is `−ζ'(s)` -/

/-- **`Phi(s) ζ(s) = −ζ'(s)`** for `Re s > 1` (`ζ = TDLean.Zeta.zetaSeries`), by the Rocq route. -/
theorem phi_mul_zetaSeries (s : ℂ) (H : 1 < s.re) :
    Phi s * TDLean.Zeta.zetaSeries s = -deriv TDLean.Zeta.zetaSeries s := by
  have H0 : 0 < s.re := by linarith
  have H1 := CZetaDerivDirichlet.one_sub_ne_zero s H
  rw [← CZeta.zetaC_eq_zetaSeries s H0 H1 H, phi_zeta_eq_neg_zeta' s H0 H1 H,
    (CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaSeries s H).tsum_eq]

/-- **`Phi(s) = −ζ'(s)/ζ(s)`** for `Re s > 1`, by the Dirichlet-product route. -/
theorem phi_eq_neg_logDeriv (s : ℂ) (H : 1 < s.re) :
    Phi s = -deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s := by
  have Hnz := CEulerProductZeta.zetaSeries_ne_zero' s H
  rw [eq_div_iff Hnz, phi_mul_zetaSeries s H]

end TDLean.Spectral.CVonMangoldtZeta
