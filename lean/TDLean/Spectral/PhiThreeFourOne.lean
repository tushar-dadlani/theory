/-
  TDLean.Spectral.PhiThreeFourOne
  ORACLE: spectral-theory/PhiThreeFourOne.v

  WHAT IS PROVED. The 3-4-1 inequality in additive form for `Phi s = Σ Λ(n) n^{-s}`:
  for real `σ, t` with `σ > 1`,
  `0 ≤ 3 Re Phi(σ) + 4 Re Phi(σ + it) + Re Phi(σ + 2it)` (`tfo_phi`). Route as in Rocq: the
  real part of the `n`-th term is `Λ(n) n^{-σ} cos(t log n)` (`Re_pterm`), so the combination
  is termwise `Λ(n) n^{-σ} · 2(1 + cos(t log n))² ≥ 0` (`comb_nonneg`, from
  `EulerFactorLog.three_four_one`), every partial sum is `≥ 0` (`psum_nonneg`), and the limit
  keeps the sign. All 11 Rocq results are ported.

  TRANSCRIPTION. `mkC sg u` is `(⟨sg, u⟩ : ℂ)`; `Lam` is `Λ` (`VonMangoldtGlobal`); `INR (S n)`
  is `(n : ℝ) + 1`; `ln` of it is `Real.log` (positive argument); `Rpower` is
  `CoqReals.Rpower`; `sum_f_R0 f N` and `Cpsum a N` are `Σ_{range (N+1)}`; `Un_cv` is
  `Tendsto · atTop (𝓝 ·)`; `Phi s H` is `CVonMangoldtSeries.Phi s` (no proof argument).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). `Re_Cexpf` is `Complex.exp_re`.
  With `Phi s = −ζ'(s)/ζ(s)` (`CVonMangoldtSeries.Phi_eq_neg_logDeriv`, `ζ` the repository's
  `TDLean.Zeta.zetaSeries`): `tfo_logDeriv`,
  `0 ≤ 3 Re(−ζ'/ζ)(σ) + 4 Re(−ζ'/ζ)(σ+it) + Re(−ζ'/ζ)(σ+2it)` for `σ > 1`.

  FINDINGS. True as stated, not vacuous. The three hypotheses `H0, H1, H2` of `tfo_phi` are
  the same condition `1 < σ` (each `Re` is `σ`). Nothing about zeros of ζ, the
  de la Vallée Poussin region or the partial-fraction expansion of `ζ'/ζ` is proved here;
  the header's discussion of those is commentary.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Spectral.EulerFactorLog
import TDLean.Spectral.CPowBase

namespace TDLean.Spectral.PhiThreeFourOne

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CoqReals (Rpower)
open TDLean.Spectral.CVonMangoldtSeries (pterm Phi Phi_spec)

/-! ## Part A — real parts of the complex pieces -/

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Re_Cexpf.
(`Cexpf = exp` by `CexpFull.Cexpf_eq`; this is mathlib's `Complex.exp_re`.) -/
theorem Re_Cexpf (w : ℂ) : (CexpFull.Cexpf w).re = Real.exp w.re * Real.cos w.im := by
  rw [CexpFull.Cexpf_eq]; exact exp_re w

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Re_RtoC_mul. -/
theorem Re_RtoC_mul (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := re_ofReal_mul a z

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Re_pterm.
`Re pterm (σ + iu) n = Λ(n+1) · ((n+1)^{−σ} cos(u log(n+1)))`. -/
theorem Re_pterm (sg u : ℝ) (n : ℕ) :
    (pterm ⟨sg, u⟩ n).re
      = Λ (n + 1) * (Rpower ((n : ℝ) + 1) (-sg) * Real.cos (u * Real.log ((n : ℝ) + 1))) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pterm, re_ofReal_mul, CDirichlet.cterm, CZetaTerm.gC, CPowBase.Re_Cpw,
    CoqReals.ln_of_pos hpos]
  simp [neg_mul, Real.cos_neg]

/-! ## Part B — the termwise inequality -/

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : comb_nonneg. -/
theorem comb_nonneg (sg t : ℝ) (n : ℕ) :
    0 ≤ 3 * (pterm ⟨sg, 0⟩ n).re + 4 * (pterm ⟨sg, t⟩ n).re + (pterm ⟨sg, 2 * t⟩ n).re := by
  rw [Re_pterm, Re_pterm, Re_pterm]
  set R := Rpower ((n : ℝ) + 1) (-sg)
  set L := Real.log ((n : ℝ) + 1)
  have HR : 0 < R := Real.exp_pos _
  have HL : 0 ≤ Λ (n + 1) := vonMangoldt_nonneg
  have hkey := EulerFactorLog.three_four_one (t * L)
  have h2 : 2 * t * L = 2 * (t * L) := by ring
  rw [zero_mul, Real.cos_zero, h2]
  have : 3 * (Λ (n + 1) * (R * 1)) + 4 * (Λ (n + 1) * (R * Real.cos (t * L)))
      + Λ (n + 1) * (R * Real.cos (2 * (t * L)))
      = Λ (n + 1) * R * (2 * (1 + Real.cos (t * L)) ^ 2) := by
    rw [← hkey]; ring
  rw [this]; positivity

/-! ## Part C — partial sums -/

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : comb_sum. -/
theorem comb_sum (f g h : ℕ → ℝ) (N : ℕ) :
    3 * ∑ k ∈ range (N + 1), f k + 4 * ∑ k ∈ range (N + 1), g k + ∑ k ∈ range (N + 1), h k
      = ∑ k ∈ range (N + 1), (3 * f k + 4 * g k + h k) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : sum_f_R0_nonneg. -/
theorem sum_f_R0_nonneg (f : ℕ → ℝ) (N : ℕ) (H : ∀ k, 0 ≤ f k) :
    0 ≤ ∑ k ∈ range (N + 1), f k :=
  sum_nonneg fun k _ => H k

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : psum_nonneg. -/
theorem psum_nonneg (sg t : ℝ) (N : ℕ) :
    0 ≤ 3 * (∑ k ∈ range (N + 1), pterm ⟨sg, 0⟩ k).re
      + 4 * (∑ k ∈ range (N + 1), pterm ⟨sg, t⟩ k).re
      + (∑ k ∈ range (N + 1), pterm ⟨sg, 2 * t⟩ k).re := by
  simp only [re_sum]
  rw [comb_sum]
  exact sum_f_R0_nonneg _ N fun k => comb_nonneg sg t k

/-! ## Part D — to the limit -/

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Un_cv_const0. -/
theorem Un_cv_const0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Un_cv_scal. -/
theorem Un_cv_scal (u : ℕ → ℝ) (l c : ℝ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => c * u n) atTop (𝓝 (c * l)) :=
  H.const_mul c

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : Re_psum_cv. -/
theorem Re_psum_cv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun N => (∑ k ∈ range (N + 1), pterm s k).re) atTop (𝓝 (Phi s).re) := by
  have h := (CSeries.CUn_cv_iff _ _).1 (Phi_spec s H)
  have e : CSeries.Cpsum (pterm s) = fun N => ∑ k ∈ range (N + 1), pterm s k :=
    funext (CSeries.Cpsum_eq _)
  rw [e] at h
  exact (continuous_re.tendsto _).comp h

/-- ORACLE: spectral-theory/PhiThreeFourOne.v : tfo_phi.
**The additive 3-4-1 inequality**:
`0 ≤ 3 Re Phi(σ) + 4 Re Phi(σ+it) + Re Phi(σ+2it)` for `σ > 1`. -/
theorem tfo_phi (sg t : ℝ) (H0 : 1 < (⟨sg, 0⟩ : ℂ).re) (H1 : 1 < (⟨sg, t⟩ : ℂ).re)
    (H2 : 1 < (⟨sg, 2 * t⟩ : ℂ).re) :
    0 ≤ 3 * (Phi ⟨sg, 0⟩).re + 4 * (Phi ⟨sg, t⟩).re + (Phi ⟨sg, 2 * t⟩).re := by
  have h := (((Re_psum_cv _ H0).const_mul 3).add ((Re_psum_cv _ H1).const_mul 4)).add
    (Re_psum_cv _ H2)
  exact ge_of_tendsto h (Eventually.of_forall fun N => psum_nonneg sg t N)

/-! ## Beyond Rocq: the statement for `−ζ'/ζ` -/

/-- **The 3-4-1 inequality for `−ζ'/ζ`**: for `σ > 1`,
`0 ≤ 3 Re(−ζ'/ζ)(σ) + 4 Re(−ζ'/ζ)(σ+it) + Re(−ζ'/ζ)(σ+2it)` (`ζ = TDLean.Zeta.zetaSeries`). -/
theorem tfo_logDeriv (σ t : ℝ) (hσ : 1 < σ) :
    let Ψ : ℂ → ℂ := fun s => -deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s
    0 ≤ 3 * (Ψ ⟨σ, 0⟩).re + 4 * (Ψ ⟨σ, t⟩).re + (Ψ ⟨σ, 2 * t⟩).re := by
  intro Ψ
  have h := tfo_phi σ t hσ hσ hσ
  simp only [Ψ]
  rwa [← CVonMangoldtSeries.Phi_eq_neg_logDeriv _ hσ,
    ← CVonMangoldtSeries.Phi_eq_neg_logDeriv _ hσ,
    ← CVonMangoldtSeries.Phi_eq_neg_logDeriv _ hσ]

end TDLean.Spectral.PhiThreeFourOne
