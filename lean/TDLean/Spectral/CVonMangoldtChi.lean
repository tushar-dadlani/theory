/-
  TDLean.Spectral.CVonMangoldtChi

  ORACLE: spectral-theory/CVonMangoldtChi.v

  WHAT IS PROVED. All six Rocq results and the three definitions. With `χ = dchar p g A` and
  `Re s > 1`, the twisted von Mangoldt series `Phi(s, χ) = Σ_{n ≥ 1} Λ(n) χ(n) n^{−s}` converges
  (`pchi_cv`, `Phichi_spec`) and converges absolutely in the `seq 1 N` form that
  `CDirichletProduct.cdirichlet_product` consumes (`achi_abs_cv`), by domination of the term by
  the untwisted majorant `log(n+1)·(n+1)^{−Re s}` (`Cmod_pchi_le`, from `‖χ(n)‖ ≤ 1`).
  `Un_cv_unshift_R` and `achi_S` are the index-shift helpers.

  TRANSCRIPTION. Rocq `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`, exact);
  `Gchi`, `Lterm`, `blam` are the ported `CTwistedCoeff.Gchi`, `CLSeries.Lterm`,
  `CVonMangoldtSeries.blam`; `Cseries_cv` is `CSeries.Cseries_cv`; `seq 1 N` is
  `List.range' 1 N`; Rocq's `{x | P x}` is `∃ x, P x`; `Phichi := proj1_sig pchi_cv` is
  `Σ' n, pchi n` (no proof argument).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Phichi_eq_tsum_dcharMC`: `Phi(s, χ) = Σ'_n Λ(n) χ(n) / n^s` with
    `χ = dcharMC … : DirichletCharacter ℂ p` (mathlib's `LSeries` is banned).
  * `Phichi_mul_LC`: the product identity the Rocq header announces as the next step,
    `Phi(s, χ) · L(s, χ) = Σ_{n ≥ 1} log(n) χ(n) n^{−s}`, proved by the Dirichlet product
    (`Σ_{d ∣ n} Λ(d) = log n` and complete multiplicativity of `χ(n) n^{−s}`). Identifying the
    right side with `−L'(s, χ)` (termwise differentiation) is not done here.

  FINDINGS. All true as stated, none vacuous. The section hypotheses `1 ≤ g ≤ p − 1` and
  `ord p g = p − 1` are unused: `‖χ(n)‖ ≤ 1` holds for every `p, g, A`
  (`CharModulus.Cmod_dchar_le`); they (and `p` prime) are needed only for `Phichi_mul_LC` and
  the `dcharMC` identification.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLSeries
import TDLean.Spectral.CVonMangoldtZeta

namespace TDLean.Spectral.CVonMangoldtChi

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CSeries (Cseries_cv)
open TDLean.Spectral.CListSum (Cls Cls_ext)
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.VonMangoldtGlobal (divisors in_divisors)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CVonMangoldtSeries (blam)

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : Un_cv_unshift_R. -/
theorem Un_cv_unshift_R (u : ℕ → ℝ) (l : ℝ) (H : Tendsto (fun N => u (N + 1)) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) :=
  (tendsto_add_atTop_iff_nat 1).1 H

section VMChi

variable (p g A : ℕ) (s : ℂ)

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : achi. `Λ(n) χ(n) n^{−s}` (1-indexed). -/
noncomputable def achi (n : ℕ) : ℂ := ((Λ n : ℝ) : ℂ) * Gchi p g A s n

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : pchi. `Λ(n+1) χ(n+1) (n+1)^{−s}`. -/
noncomputable def pchi (n : ℕ) : ℂ := ((Λ (n + 1) : ℝ) : ℂ) * Lterm p g A s n

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : achi_S. -/
theorem achi_S (k : ℕ) : achi p g A s (k + 1) = pchi p g A s k := rfl

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : Cmod_pchi_le.
`‖Λ(n+1) χ(n+1) (n+1)^{−s}‖ ≤ log(n+1)·(n+1)^{−Re s}`; no hypothesis is needed. -/
theorem Cmod_pchi_le (n : ℕ) : ‖pchi p g A s n‖ ≤ blam s n := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pchi, blam, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg, CoqReals.Rpower_eq_rpow h1]
  have hL := CLSeries.Lterm_bound p g A s n
  push_cast at hL
  have hΛ : Λ (n + 1) ≤ Real.log ((n : ℝ) + 1) := by
    have := vonMangoldt_le_log (n := n + 1); push_cast at this; exact this
  exact mul_le_mul hΛ hL (norm_nonneg _) (Real.log_nonneg (by linarith))

theorem summable_norm_pchi (hs : 1 < s.re) : Summable fun n => ‖pchi p g A s n‖ :=
  (CVonMangoldtSeries.summable_blam s hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    (Cmod_pchi_le p g A s)

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : pchi_cv. -/
theorem pchi_cv (hs : 1 < s.re) : ∃ P, Cseries_cv (pchi p g A s) P :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_norm_pchi p g A s hs).of_norm.hasSum⟩

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : Phichi.
`Phi(s, χ) = Σ' n, Λ(n+1) χ(n+1) (n+1)^{−s}` (no proof argument). -/
noncomputable def Phichi : ℂ := ∑' n, pchi p g A s n

theorem Phichi_hasSum (hs : 1 < s.re) : HasSum (pchi p g A s) (Phichi p g A s) :=
  (summable_norm_pchi p g A s hs).of_norm.hasSum

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : Phichi_spec. -/
theorem Phichi_spec (hs : 1 < s.re) : Cseries_cv (pchi p g A s) (Phichi p g A s) :=
  CSeries.Cseries_cv_of_hasSum (Phichi_hasSum p g A s hs)

/-- ORACLE: spectral-theory/CVonMangoldtChi.v : achi_abs_cv. -/
theorem achi_abs_cv (hs : 1 < s.re) :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun d => ‖achi p g A s d‖)) atTop (𝓝 T) :=
  CVonMangoldtZeta.Rls_abs_cv _ (summable_norm_pchi p g A s hs)

/-! ## Beyond Rocq -/

/-- **`Phi(s, χ) = Σ'_n Λ(n) χ(n) / n^s`** with the mathlib Dirichlet character `dcharMC`. -/
theorem Phichi_eq_tsum_dcharMC (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    Phichi p g A s
      = ∑' n : ℕ, (Λ n : ℂ) * DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ s := by
  have e : ∀ n : ℕ, (Λ n : ℂ) * DirichletModP.dcharMC p g hp hg hord A n / (n : ℂ) ^ s
      = achi p g A s n := fun n => by
    rw [achi, CTwistedCoeff.Gchi_eq_dcharMC A s hp hg hord, mul_div_assoc]
  simp_rw [e]
  have hsum : Summable (achi p g A s) := by
    rw [← summable_nat_add_iff 1]; exact (summable_norm_pchi p g A s hs).of_norm
  rw [hsum.tsum_eq_zero_add, achi, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul,
    zero_add]
  rfl

/-- The convolution coefficient: `Σ_{d ∣ n} Λ(d) χ(d) d^{−s} · χ(n/d) (n/d)^{−s}
= log n · χ(n) n^{−s}`. -/
theorem conv_term_chi (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (n : ℕ) (hn : 1 ≤ n) :
    Cls (divisors n) (fun d => achi p g A s d * Gchi p g A s (n / d))
      = (Real.log n : ℂ) * Gchi p g A s n := by
  rw [Cls_ext _ (fun d => ((Λ d : ℝ) : ℂ) * Gchi p g A s n) _ fun d hd => ?_]
  · rw [CVonMangoldtZeta.Cls_scal_r, CVonMangoldtZeta.Cls_RtoC,
      ← VonMangoldtGlobal.vonmangoldt_identity n hn, VonMangoldtGlobal.dsum,
      VonMangoldtGlobal.Lam_eq_vonMangoldt']
    rfl
  · obtain ⟨-, hdvd⟩ := (in_divisors n d).1 hd
    rw [achi, mul_assoc, ← CTwistedCoeff.Gchi_mul A s hp hg hord, Nat.mul_div_cancel' hdvd]

/-- **`Phi(s, χ) · L(s, χ) = Σ_{n ≥ 1} log(n) χ(n) n^{−s}`** for `Re s > 1` (by the Dirichlet
product). -/
theorem Phichi_mul_LC (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (hs : 1 < s.re) :
    Phichi p g A s * LC p g A s
      = ∑' n, (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A s n := by
  obtain ⟨TA, HTA⟩ := achi_abs_cv p g A s hs
  obtain ⟨TB, HTB⟩ := CVonMangoldtZeta.Rls_abs_cv (Gchi p g A s)
    (CLSeries.summable_norm_Lterm p g A s hs)
  have hA := CVonMangoldtZeta.Cls_tendsto_of_Cseries (achi p g A s) _ (Phichi_spec p g A s hs)
  have hB := CVonMangoldtZeta.Cls_tendsto_of_Cseries (Gchi p g A s) _
    (CLSeries.L_is_series_coq p g A s hs)
  have Hcp := CDirichletProduct.cdirichlet_product _ _ _ _ TA TB hA hB HTA HTB
  have Hconv : Tendsto (fun N => Cls (List.range' 1 N)
      (fun n => (Real.log n : ℂ) * Gchi p g A s n)) atTop
      (𝓝 (Phichi p g A s * LC p g A s)) :=
    Hcp.congr fun N => Cls_ext _ _ _ fun n hn =>
      conv_term_chi p g A s hp hg hord n (by rw [List.mem_range'_1] at hn; omega)
  have hsum : Summable fun n => (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A s n := by
    refine Summable.of_norm_bounded (CVonMangoldtSeries.summable_blam s hs) fun n => ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, blam, CoqReals.Rpower_eq_rpow h1]
    have hL := CLSeries.Lterm_bound p g A s n
    push_cast at hL ⊢
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact mul_le_mul_of_nonneg_left hL (Real.log_nonneg (by linarith))
  have Hser := CVonMangoldtZeta.Cls_tendsto_of_Cseries
    (fun n => (Real.log n : ℂ) * Gchi p g A s n) _ (CSeries.Cseries_cv_of_hasSum hsum.hasSum)
  exact tendsto_nhds_unique Hconv Hser

end VMChi

end TDLean.Spectral.CVonMangoldtChi
