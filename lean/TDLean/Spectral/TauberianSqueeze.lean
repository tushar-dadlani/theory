/-
  TDLean.Spectral.TauberianSqueeze

  ORACLE: spectral-theory/TauberianSqueeze.v

  WHAT THE ROCQ FILE PROVES. With `tint t = (ψ(t) − t)/t²` (`PsiRIntegrable.tint`) and
  `TintCauchy` the Cauchy criterion for `∫₁^∞ tint` (for every `ε > 0` some `X ≥ 1` with
  `|∫ₓʸ tint| < ε` for all `X ≤ x ≤ y` and every Riemann witness):
  * `tauberian_no_overshoot`: `TintCauchy → λ > 1 → eventually ψ(x) < λx`;
  * `tauberian_no_undershoot`: `TintCauchy → 0 < μ < 1 → eventually μx < ψ(x)`;
  * `tauberian_squeeze_real`: `TintCauchy → |ψ(x)/x − 1| < ε` eventually (real `x`);
  * `psiR_at_nat`: `psiR n = ψ(n)`;
  * `tauberian_psi_cv`: `TintCauchy → Vrem → 0`;
  * `pnt_of_tint_cauchy`: `TintCauchy → π(N)/(N/ln N) → 1`.
  All six are ported with the same statements (`Un_cv` as `Tendsto`, `CoqReals.Un_cv_iff`,
  exact; `_coq` forms give the literal `Un_cv`).

  BEYOND ROCQ: THE HYPOTHESIS IS A THEOREM.
  * `tint_cauchy : TintCauchy`, unconditionally: through `t = eˢ`
    (`TauberianBlock.tint_integral_eq_fNewman`) it is the repository's Newman tail bound
    `TDLean.PNT.cauchy_tail`, i.e. the contour argument the header calls outstanding is done.
  * `tint_integral_tendsto`: the improper integral converges (mathlib form):
    `∫₁ᵀ (ψ(t) − t)/t² dt → Re (gNewman 0)` as `T → ∞`.
  * `tauberian_squeeze`, `tauberian_psi`, `pnt`: the three conclusions with no hypothesis.

  FINDINGS. All six true, none vacuous: `TintCauchy` holds (`tint_cauchy`), so the file is a
  correct real-analysis half of Newman's proof whose input is also proved here. The header's
  "independent of the contour work still outstanding (CNewman.v)" is out of date for the
  repository (`TDLean.PNT.tendsto_integral_fNewman'`). Axioms: Rocq classical Reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.NewmanTauber
import TDLean.Spectral.NewmanBlock
import TDLean.Spectral.TauberianBlock
import TDLean.Spectral.CIdentityProp
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.PNTConditional

namespace TDLean.Spectral.TauberianSqueeze

open Real Filter Topology MeasureTheory TDLean.Spectral.RiemannInt
  TDLean.Spectral.ChebyshevPsiR TDLean.Spectral.PsiRIntegrable
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg)
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.PrimePowerReindex (pi_count)

/-- ORACLE (definition): spectral-theory/TauberianSqueeze.v : TintCauchy.
The Cauchy criterion for the tail of `∫₁^∞ (ψ(t) − t)/t² dt`, for every Riemann witness. -/
def TintCauchy : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ X : ℝ, 1 ≤ X ∧
    ∀ x y (_Hx : X ≤ x) (_Hxy : x ≤ y) (pr : Riemann_integrable tint x y),
      |RiemannInt pr| < eps

/-- ORACLE: spectral-theory/TauberianSqueeze.v : tauberian_no_overshoot.
`TintCauchy`, `λ > 1` ⟹ some `X > 0` with `ψ(x) < λx` for all `x ≥ X`. -/
theorem tauberian_no_overshoot (HC : TintCauchy) (lam : ℝ) (Hlam : 1 < lam) :
    ∃ X, 0 < X ∧ ∀ x, X ≤ x → psiR x < lam * x := by
  obtain ⟨X, HX1, HXb⟩ := HC (lam - 1 - Real.log lam) (NewmanTauber.gap_pos_gt lam Hlam)
  refine ⟨X, by linarith, fun x Hx => ?_⟩
  have Hx0 : 0 < x := by linarith
  by_contra Hge
  push_neg at Hge
  have Hab : x ≤ lam * x := by nlinarith
  let pr := tint_integrable x (lam * x) Hx0 Hab
  have Hlow := TauberianBlock.block_lower x lam Hx0 Hlam.le Hge pr
  have Hsmall := HXb x (lam * x) Hx Hab pr
  rw [abs_lt] at Hsmall
  linarith

/-- ORACLE: spectral-theory/TauberianSqueeze.v : tauberian_no_undershoot.
`TintCauchy`, `0 < μ < 1` ⟹ some `X > 0` with `μx < ψ(x)` for all `x ≥ X`. -/
theorem tauberian_no_undershoot (HC : TintCauchy) (mu : ℝ) (Hmu : 0 < mu) (Hmu1 : mu < 1) :
    ∃ X, 0 < X ∧ ∀ x, X ≤ x → mu * x < psiR x := by
  obtain ⟨X, HX1, HXb⟩ := HC (mu - 1 - Real.log mu) (NewmanTauber.gap_pos_lt mu Hmu Hmu1)
  refine ⟨X / mu, div_pos (by linarith) Hmu, fun x Hx => ?_⟩
  have Hx0 : 0 < x := lt_of_lt_of_le (div_pos (by linarith) Hmu) Hx
  by_contra Hle
  push_neg at Hle
  have Hax : X ≤ mu * x := by rwa [div_le_iff₀ Hmu, mul_comm] at Hx
  have Hab : mu * x ≤ x := by nlinarith
  let pr := tint_integrable (mu * x) x (by positivity) Hab
  have Hup := TauberianBlock.block_upper x mu Hx0 Hmu Hmu1.le Hle pr
  have Hsmall := HXb (mu * x) x Hax Hab pr
  rw [abs_lt] at Hsmall
  linarith

/-- ORACLE: spectral-theory/TauberianSqueeze.v : tauberian_squeeze_real.
`TintCauchy` ⟹ for every `ε > 0` some `X > 0` with `|ψ(x)/x − 1| < ε` for all `x ≥ X`. -/
theorem tauberian_squeeze_real (HC : TintCauchy) (eps : ℝ) (He : 0 < eps) :
    ∃ X, 0 < X ∧ ∀ x, X ≤ x → |psiR x / x - 1| < eps := by
  set e := min eps (1 / 2) with he
  have He0 : 0 < e := lt_min He (by norm_num)
  have He1 : e ≤ eps := min_le_left _ _
  have He2 : e ≤ 1 / 2 := min_le_right _ _
  obtain ⟨X1, HX1, Hover⟩ := tauberian_no_overshoot HC (1 + e) (by linarith)
  obtain ⟨X2, HX2, Hunder⟩ := tauberian_no_undershoot HC (1 - e) (by linarith) (by linarith)
  refine ⟨max X1 X2, lt_max_of_lt_left HX1, fun x Hx => ?_⟩
  have Hx0 : 0 < x := lt_of_lt_of_le HX1 (le_trans (le_max_left _ _) Hx)
  have Hu := Hover x (le_trans (le_max_left _ _) Hx)
  have Hl := Hunder x (le_trans (le_max_right _ _) Hx)
  have heq : psiR x / x - 1 = (psiR x - x) / x := by field_simp
  rw [heq, abs_div, abs_of_pos Hx0, div_lt_iff₀ Hx0, abs_lt]
  constructor <;> nlinarith

/-- ORACLE: spectral-theory/TauberianSqueeze.v : psiR_at_nat. `psiR n = ψ(n)`. -/
theorem psiR_at_nat (N : ℕ) : psiR (N : ℝ) = psi N :=
  psiR_step N N ⟨le_rfl, by push_cast; linarith⟩

/-- ORACLE: spectral-theory/TauberianSqueeze.v : tauberian_psi_cv.
`TintCauchy ⟹ Vrem → 0`, `Vrem n = |ψ(n) − n|/n`. -/
theorem tauberian_psi_cv (HC : TintCauchy) : Tendsto Vrem atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps He
  obtain ⟨X, HX, Hb⟩ := tauberian_squeeze_real HC eps He
  obtain ⟨N0, HN0⟩ := exists_nat_gt X
  refine ⟨max N0 1, fun n Hn => ?_⟩
  have Hn1 : 1 ≤ n := le_trans (le_max_right _ _) Hn
  have Hxn : X ≤ (n : ℝ) :=
    le_trans HN0.le (by exact_mod_cast le_trans (le_max_left _ _) Hn)
  have Hbb := Hb n Hxn
  rw [psiR_at_nat, PsiAsymp.abs_psi_div_sub_one n Hn1] at Hbb
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Vrem_nonneg n)]

/-- `tauberian_psi_cv` with Rocq's literal `Un_cv`. -/
theorem tauberian_psi_cv_coq (HC : TintCauchy) : CoqReals.Un_cv Vrem 0 :=
  (CoqReals.Un_cv_iff _ _).2 (tauberian_psi_cv HC)

/-- ORACLE: spectral-theory/TauberianSqueeze.v : pnt_of_tint_cauchy.
`TintCauchy ⟹ π(N)/(N/ln N) → 1`. -/
theorem pnt_of_tint_cauchy (HC : TintCauchy) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  PNTConditional.pi_asymp_of_psi (PsiAsymp.psi_asymp_cv (tauberian_psi_cv HC))

/-- `pnt_of_tint_cauchy` with Rocq's literal `Un_cv`. -/
theorem pnt_of_tint_cauchy_coq (HC : TintCauchy) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pnt_of_tint_cauchy HC)

/-! ## Beyond Rocq: the hypothesis `TintCauchy` is a theorem -/

/-- `∫ₓʸ tint = ∫_{log x}^{log y} fNewman` for `0 < x ≤ y`, for every Rocq witness. -/
theorem RiemannInt_tint_eq_fNewman (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (pr : Riemann_integrable tint x y) :
    RiemannInt pr = ∫ s in (Real.log x)..(Real.log y), TDLean.PNT.fNewman s := by
  rw [RiemannInt_eq, ← TauberianBlock.tint_integral_eq_fNewman x y hx hxy]
  simp only [TauberianBlock.tint_eq]

/-- **`TintCauchy` holds.** From the repository's Newman tail bound `TDLean.PNT.cauchy_tail`
through `t = eˢ`. -/
theorem tint_cauchy : TintCauchy := by
  intro eps He
  obtain ⟨M, hM⟩ := TDLean.PNT.cauchy_tail He
  refine ⟨max 1 (Real.exp M), le_max_left _ _, fun x y Hx Hxy pr => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) Hx)
  have hMx : M ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact le_trans (le_max_right _ _) Hx
  have hMy : M ≤ Real.log y := le_trans hMx (Real.log_le_log hx0 Hxy)
  have h := hM _ _ hMx hMy
  rw [TDLean.PNT.integral_ofReal_fNewman, Complex.norm_real, Real.norm_eq_abs] at h
  rwa [RiemannInt_tint_eq_fNewman x y hx0 Hxy pr]

/-- **The improper integral converges** (mathlib form):
`∫₁ᵀ (ψ(t) − t)/t² dt → Re (gNewman 0)` as `T → ∞`. -/
theorem tint_integral_tendsto :
    Tendsto (fun T : ℝ => ∫ t in (1 : ℝ)..T, (TDLean.PNT.psi t - t) / (t * t)) atTop
      (𝓝 (TDLean.PNT.gNewman 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (TDLean.PNT.tendsto_integral_fNewman'.comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simp only [Function.comp_apply]
  rw [TauberianBlock.tint_integral_eq_fNewman 1 T one_pos hT, Real.log_one,
    TDLean.PNT.integral_ofReal_fNewman, Complex.ofReal_re]

/-- **`ψ(x)/x → 1` over the reals**, unconditionally (`tauberian_squeeze_real` at
`tint_cauchy`). -/
theorem tauberian_squeeze : Tendsto (fun x : ℝ => psiR x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro eps He
  obtain ⟨X, -, Hb⟩ := tauberian_squeeze_real tint_cauchy eps He
  exact ⟨X, fun x hx => by rw [Real.dist_eq]; exact Hb x hx⟩

/-- `Vrem → 0`, unconditionally (`tauberian_psi_cv` at `tint_cauchy`). -/
theorem tauberian_psi : Tendsto Vrem atTop (𝓝 0) := tauberian_psi_cv tint_cauchy

/-- **The prime number theorem** `π(N)/(N/ln N) → 1`, by this file's route with its
hypothesis discharged (`pnt_of_tint_cauchy tint_cauchy`). -/
theorem pnt : Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  pnt_of_tint_cauchy tint_cauchy

end TDLean.Spectral.TauberianSqueeze
