/-
  TDLean.Spectral.TauberianBlock

  ORACLE: spectral-theory/TauberianBlock.v

  WHAT IS PROVED. The two monotonicity blocks of Newman's Tauberian squeeze, in the
  `x`-coordinates of `∫ (ψ(t) − t)/t² dt`, plus the comparison integral:
  * `block_cont_c`, `cmp_integrable`: `t ↦ (c − t)/t²` is continuous on `(0, ∞)` and Rocq-
    Riemann integrable on `[a, b] ⊆ (0, ∞)` (a `def`: the witness, as in Rocq);
  * `gen_block_int`: `∫_a^b (c − t)/t² dt = (−c/b − log b) − (−c/a − log a)` for every Rocq
    witness (`0 < a ≤ b`, any `c`);
  * `block_lower` (overshoot): `ψ(x) ≥ λx`, `λ ≥ 1`, `x > 0` ⇒
    `∫_x^{λx} (ψ(t) − t)/t² dt ≥ λ − 1 − log λ`;
  * `block_upper` (undershoot): `ψ(x) ≤ μx`, `0 < μ ≤ 1` ⇒
    `∫_{μx}^x (ψ(t) − t)/t² dt ≤ −(μ − 1 − log μ)`.
  Rocq-literal forms take every integrability witness `pr` (`RiemannInt pr`); mathlib forms
  (`…_integral`) are interval integrals of `TDLean.PNT.psi`. All 5 Rocq results ported.
  The contradiction with a convergent improper integral (the squeeze itself) is NOT in the
  Rocq file; it is the repository's `TDLean.PNT.no_overshoot` / `no_undershoot`.

  REPOSITORY / MATHLIB IDENTIFICATIONS.
  * `psiR = TDLean.PNT.psi` (`ChebyshevPsiR.psiR_eq_PNT_psi`), `tint t = (ψ(t) − t)/t²`
    (`PsiRIntegrable.tint`), Rocq `RiemannInt` = `∫ x in a..b` (`RiemannInt.RiemannInt_eq`).
  * Change of variables `t = eˢ` (`tint_integral_eq_fNewman`, via mathlib's
    `integral_image_eq_integral_deriv_smul_of_monotoneOn`, which needs nothing of the step
    function `ψ`): `∫_a^b (ψ(t) − t)/t² dt = ∫_{log a}^{log b} fNewman`, with
    `TDLean.PNT.fNewman s = ψ(eˢ)e^{−s} − 1` Newman's integrand. Under it `block_lower` is the
    repository's `TDLean.PNT.integral_ge_overshoot` (`block_lower_of_PNT` re-derives it so,
    for `λ > 1`), and `block_upper` is `TDLean.PNT.integral_le_undershoot`.
  * `gen_block_int` with `c = λa`, `b = λa` is wave 4's `NewmanBlock.block_int`.

  FINDINGS. All true as stated, none vacuous. The overshoot/undershoot hypotheses `λ ≥ 1`,
  `μ ≤ 1` only orient the interval; the boundary cases `λ = 1`, `μ = 1` give `0 ≤ 0`. The
  header's "dually" is exact: the undershoot needs the comparison constant at the LEFT
  endpoint, which `gen_block_int` provides. Rocq: classical Reals; Lean `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanBlock
import TDLean.Spectral.PsiRIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace TDLean.Spectral.TauberianBlock

open MeasureTheory Set Real TDLean.Spectral.RiemannInt TDLean.Spectral.ChebyshevPsiR
  TDLean.Spectral.PsiRIntegrable

/-- ORACLE: spectral-theory/TauberianBlock.v : block_cont_c. -/
theorem block_cont_c (c x : ℝ) (hx : 0 < x) : ContinuousAt (fun t => (c - t) / (t * t)) x :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hx hx).ne'

theorem cmp_continuousOn (c a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t => (c - t) / (t * t)) (Icc a b) :=
  fun x hx => (block_cont_c c x (ha.trans_le hx.1)).continuousWithinAt

/-- ORACLE: spectral-theory/TauberianBlock.v : cmp_integrable. (A witness, as in Rocq.) -/
noncomputable def cmp_integrable (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Riemann_integrable (fun t => (c - t) / (t * t)) a b :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn hab (cmp_continuousOn c a b ha)

/-- mathlib form of `gen_block_int`. -/
theorem gen_block_integral (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (c - t) / (t * t) = (-c / b - log b) - (-c / a - log a) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact ha.trans_le hx.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -c / u - log u)
    (fun x hx => ?_) ((cmp_continuousOn c a b ha).intervalIntegrable_of_Icc hab)
  have hx0 := (hpos x hx).ne'
  have h := (NewmanBlock.div_const_deriv (-c) x hx0).sub (Real.hasDerivAt_log hx0)
  convert h using 1
  field_simp

/-- ORACLE: spectral-theory/TauberianBlock.v : gen_block_int.
    `∫_a^b (c − t)/t² dt = (−c/b − log b) − (−c/a − log a)`, every witness. -/
theorem gen_block_int (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (pr : Riemann_integrable (fun t => (c - t) / (t * t)) a b) :
    RiemannInt pr = (-c / b - log b) - (-c / a - log a) := by
  rw [RiemannInt_eq]; exact gen_block_integral c a b ha hab

theorem tint_eq (t : ℝ) : tint t = (TDLean.PNT.psi t - t) / (t * t) := by
  rw [tint, psiR_eq_PNT_psi]

/-- mathlib form of `block_lower`. -/
theorem block_lower_integral (x lam : ℝ) (hx : 0 < x) (hlam : 1 ≤ lam)
    (hpsi : lam * x ≤ TDLean.PNT.psi x) :
    lam - 1 - log lam ≤ ∫ t in x..(lam * x), (TDLean.PNT.psi t - t) / (t * t) := by
  have hab : x ≤ lam * x := by nlinarith
  have hval := gen_block_integral (lam * x) x (lam * x) hx hab
  rw [log_mul (by linarith) hx.ne'] at hval
  have hv : (-(lam * x) / (lam * x) - (log lam + log x)) - (-(lam * x) / x - log x)
      = lam - 1 - log lam := by
    field_simp; ring
  rw [hv] at hval
  rw [← hval]
  refine intervalIntegral.integral_mono_on hab
    ((cmp_continuousOn _ x _ hx).intervalIntegrable_of_Icc hab) ?_ fun t ht => ?_
  · have hf : (fun t => (TDLean.PNT.psi t - t) / (t * t)) = tint :=
      funext fun t => (tint_eq t).symm
    rw [hf]; exact tint_intervalIntegrable x (lam * x) hx hab
  · have ht0 : 0 < t := hx.trans_le ht.1
    have hp : lam * x ≤ TDLean.PNT.psi t := hpsi.trans (TDLean.PNT.psi_mono ht.1)
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos ht0 ht0).le

/-- ORACLE: spectral-theory/TauberianBlock.v : block_lower.
    Overshoot: `ψ(x) ≥ λx` (`λ ≥ 1`) forces `∫_x^{λx} (ψ(t) − t)/t² dt ≥ λ − 1 − log λ`. -/
theorem block_lower (x lam : ℝ) (hx : 0 < x) (hlam : 1 ≤ lam) (hpsi : lam * x ≤ psiR x)
    (pr : Riemann_integrable tint x (lam * x)) : lam - 1 - log lam ≤ RiemannInt pr := by
  rw [RiemannInt_eq]; simp only [tint_eq]
  rw [psiR_eq_PNT_psi] at hpsi
  exact block_lower_integral x lam hx hlam hpsi

/-- mathlib form of `block_upper`. -/
theorem block_upper_integral (x mu : ℝ) (hx : 0 < x) (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (hpsi : TDLean.PNT.psi x ≤ mu * x) :
    ∫ t in (mu * x)..x, (TDLean.PNT.psi t - t) / (t * t) ≤ -(mu - 1 - log mu) := by
  have hax : 0 < mu * x := mul_pos hmu hx
  have hab : mu * x ≤ x := by nlinarith
  have hval := gen_block_integral (mu * x) (mu * x) x hax hab
  rw [log_mul hmu.ne' hx.ne'] at hval
  have hv : (-(mu * x) / x - log x) - (-(mu * x) / (mu * x) - (log mu + log x))
      = -(mu - 1 - log mu) := by
    field_simp; ring
  rw [hv] at hval
  rw [← hval]
  refine intervalIntegral.integral_mono_on hab ?_
    ((cmp_continuousOn _ _ x hax).intervalIntegrable_of_Icc hab) fun t ht => ?_
  · have hf : (fun t => (TDLean.PNT.psi t - t) / (t * t)) = tint :=
      funext fun t => (tint_eq t).symm
    rw [hf]; exact tint_intervalIntegrable (mu * x) x hax hab
  · have ht0 : 0 < t := hax.trans_le ht.1
    have hp : TDLean.PNT.psi t ≤ mu * x := (TDLean.PNT.psi_mono ht.2).trans hpsi
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos ht0 ht0).le

/-- ORACLE: spectral-theory/TauberianBlock.v : block_upper.
    Undershoot: `ψ(x) ≤ μx` (`0 < μ ≤ 1`) forces
    `∫_{μx}^x (ψ(t) − t)/t² dt ≤ −(μ − 1 − log μ)`. -/
theorem block_upper (x mu : ℝ) (hx : 0 < x) (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (hpsi : psiR x ≤ mu * x) (pr : Riemann_integrable tint (mu * x) x) :
    RiemannInt pr ≤ -(mu - 1 - log mu) := by
  rw [RiemannInt_eq]; simp only [tint_eq]
  rw [psiR_eq_PNT_psi] at hpsi
  exact block_upper_integral x mu hx hmu hmu1 hpsi

/-! ## The substitution `t = eˢ`: these are the repository's Newman-route blocks -/

theorem exp_image_Ioc (a b : ℝ) (ha : 0 < a) :
    Real.exp '' Ioc (log a) (log b) = Ioc a (Real.exp (log b)) := by
  ext y; constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, Real.exp_le_exp.mpr h2⟩
    have := Real.exp_lt_exp.mpr h1; rwa [Real.exp_log ha] at this
  · rintro ⟨h1, h2⟩
    have hy : 0 < y := ha.trans h1
    refine ⟨log y, ⟨log_lt_log ha h1, ?_⟩, Real.exp_log hy⟩
    have := log_le_log hy h2; rwa [log_exp] at this

/-- `∫_a^b (ψ(t) − t)/t² dt = ∫_{log a}^{log b} (ψ(eˢ)e^{−s} − 1) ds`, `0 < a ≤ b`. -/
theorem tint_integral_eq_fNewman (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (TDLean.PNT.psi t - t) / (t * t)
      = ∫ s in (log a)..(log b), TDLean.PNT.fNewman s := by
  have hb : 0 < b := ha.trans_le hab
  have hlog : log a ≤ log b := log_le_log ha hab
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hlog]
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (s := Ioc (log a) (log b))
    (f := Real.exp) (f' := Real.exp) measurableSet_Ioc
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)
    (fun t => (TDLean.PNT.psi t - t) / (t * t))
  rw [exp_image_Ioc a b ha, Real.exp_log hb] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  simp only [smul_eq_mul, TDLean.PNT.fNewman, Real.exp_neg]
  have := Real.exp_pos s
  field_simp

/-- `block_lower` re-derived from the repository's t-coordinate bound
`TDLean.PNT.integral_ge_overshoot` through `t = eˢ` (`λ > 1`). -/
theorem block_lower_of_PNT (x lam : ℝ) (hx : 0 < x) (hlam : 1 < lam)
    (hpsi : lam * x ≤ TDLean.PNT.psi x) :
    lam - 1 - log lam ≤ ∫ t in x..(lam * x), (TDLean.PNT.psi t - t) / (t * t) := by
  have hab : x ≤ lam * x := by nlinarith
  rw [tint_integral_eq_fNewman x (lam * x) hx hab, log_mul (by linarith) hx.ne', add_comm]
  refine TDLean.PNT.integral_ge_overshoot hlam ?_
  rwa [Real.exp_log hx]

end TDLean.Spectral.TauberianBlock
