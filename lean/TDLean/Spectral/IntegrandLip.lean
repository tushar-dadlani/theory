/-
  TDLean.Spectral.IntegrandLip

  ORACLE: spectral-theory/IntegrandLip.v

  WHAT THE ROCQ FILE PROVES. For the integrand `gint t x = ψ(eˣ)·e^{x/4}·cos(t x/2)`
  (`ψ = RiemannPsi.Psi`, `GPsi x = ψ(eˣ)`), with explicit derivative `dgint t x`
  (`gint_deriv`, `x ≥ 0`): `dgint t` is `Mfin t L`-Lipschitz on `[0, L]` (`dgint_lip`), so the
  one-panel midpoint rule `MidpointQuad.midpoint_single` applies:
  `|∫_{c−r}^{c+r} gint t − 2r·gint t c| ≤ Mfin t L · r³/3` for `0 ≤ c − r`, `c + r ≤ L`
  (`gint_midpoint`). `Mfin t L` is an explicit expression in `Kg1`, `Kg2`, `MP`, `e^{L/4}`,
  `|t|/2`. The rest is bookkeeping: bounds and Lipschitz constants of `e^{x/4}`, `cos(tx/2)`
  and their derivatives (`Qe_*`, `Ct_*`), joint bounds `|ψ(eˣ) e^{x/4}| ≤ MP`,
  `|ψ'(eˣ)eˣ e^{x/4}| ≤ Kg1` (`GPsiQe_bdd`, `DGQe_bdd`), and `gint_RI` (a Rocq
  Riemann-integrability witness on `[a, b] ⊂ [0, ∞)`). All 39 Rocq results and the 14
  definitions are ported with their names.

  TRANSCRIPTION. `derivable_pt_lim f x l` is `HasDerivAt f l x`
  (`CoqReals.derivable_pt_lim_iff`); `continuity_pt` is `ContinuousAt`; `/ 4 * x` is `4⁻¹ * x`;
  `PI` is `π`; `BddOn`, `LipOn`, `Riemann_integrable`, `RiemannInt` are `LipCalc`'s and
  `RiemannInt`'s. `gint_RI` is a `def` (Rocq's `Riemann_integrable` is a `Type`), built with
  `RiemannSumGeneral.riemann_integrable_of_continuousOn` (Rocq `continuity_implies_RiemannInt`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `gint_midpoint_integral`: the same bound for mathlib's `∫ x in c−r..c+r` (no witness).
  * `dgint_lipschitzOnWith`: `LipschitzOnWith (Mfin t L) (dgint t) (Icc 0 L)`.
  * `gint_intervalIntegrable`: `IntervalIntegrable (gint t) volume a b` for `0 ≤ a ≤ b`.

  FINDINGS. All true as stated, nothing vacuous. `SB L` does not depend on `L`. The header's
  numerics are STALE: it says `Mfin ≈ 190` at `t = 16`, `L = ln 5` (a factor 76 over
  `max|g''| ≈ 2.5`, "~8000 nodes"); with the sharp `Kg1 ≈ 0.136`, `Kg2 ≈ 0.563` actually
  proved in `PsiXDeriv`, `Mfin 16 (ln 5) ≈ 6.04`, and `Mfin_16_log5_lt : Mfin 16 (log 5) < 9`
  is proved here. (The max of `|g''|` itself is not checked.)
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.ThetaDeriv2
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.LipCalc
import TDLean.Spectral.MidpointQuad
import TDLean.Spectral.RiemannSumGeneral

namespace TDLean.Spectral.IntegrandLip

open Real Set MeasureTheory TDLean.Spectral.LipCalc TDLean.Spectral.PsiXDeriv
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)

/-! ## A. The pieces -/

/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Qe. `e^{x/4}`. -/
noncomputable def Qe (x : ℝ) : ℝ := Real.exp (4⁻¹ * x)
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Qe'. -/
noncomputable def Qe' (x : ℝ) : ℝ := 4⁻¹ * Qe x
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Qe''. -/
noncomputable def Qe'' (x : ℝ) : ℝ := 4⁻¹ * Qe' x

/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Ct. `cos (t x / 2)`. -/
noncomputable def Ct (t x : ℝ) : ℝ := Real.cos (t / 2 * x)
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Ct'. -/
noncomputable def Ct' (t x : ℝ) : ℝ := -(t / 2 * Real.sin (t / 2 * x))
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Ct''. -/
noncomputable def Ct'' (t x : ℝ) : ℝ := -(t / 2 * (t / 2 * Real.cos (t / 2 * x)))

/-- ORACLE (definition): spectral-theory/IntegrandLip.v : gint. `ψ(eˣ) e^{x/4} cos(tx/2)`. -/
noncomputable def gint (t x : ℝ) : ℝ := GPsi x * Qe x * Ct t x
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : dgint. -/
noncomputable def dgint (t x : ℝ) : ℝ :=
  (DG x * Qe x + GPsi x * Qe' x) * Ct t x + GPsi x * Qe x * Ct' t x

/-- ORACLE: spectral-theory/IntegrandLip.v : dexp_scal. -/
theorem dexp_scal (a x : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * x)) x := by
  convert ((hasDerivAt_id x).const_mul a).exp using 1
  simp [mul_comm]

/-- ORACLE: spectral-theory/IntegrandLip.v : dsin_scal. -/
theorem dsin_scal (a x : ℝ) :
    HasDerivAt (fun s => Real.sin (a * s)) (a * Real.cos (a * x)) x := by
  convert ((hasDerivAt_id x).const_mul a).sin using 1
  simp [mul_comm]

/-- ORACLE: spectral-theory/IntegrandLip.v : dcos_scal. -/
theorem dcos_scal (a x : ℝ) :
    HasDerivAt (fun s => Real.cos (a * s)) (-(a * Real.sin (a * x))) x := by
  convert ((hasDerivAt_id x).const_mul a).cos using 1
  simp [mul_comm]

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe_deriv. -/
theorem Qe_deriv (x : ℝ) : HasDerivAt Qe (Qe' x) x := dexp_scal 4⁻¹ x

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe'_deriv. -/
theorem Qe'_deriv (x : ℝ) : HasDerivAt Qe' (Qe'' x) x := (Qe_deriv x).const_mul 4⁻¹

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct_deriv. -/
theorem Ct_deriv (t x : ℝ) : HasDerivAt (Ct t) (Ct' t x) x := dcos_scal (t / 2) x

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct'_deriv. -/
theorem Ct'_deriv (t x : ℝ) : HasDerivAt (Ct' t) (Ct'' t x) x :=
  ((dsin_scal (t / 2) x).const_mul (t / 2)).neg

/-! ## B. Bounds on `[0, L]` -/

/-- ORACLE (definition): spectral-theory/IntegrandLip.v : MP. `e^{−π} + e^{−4π} + 2e^{−9π}`. -/
noncomputable def MP : ℝ := Real.exp (-π) + Real.exp (-(4 * π)) + 2 * Real.exp (-(9 * π))

/-- ORACLE: spectral-theory/IntegrandLip.v : MP_nonneg. -/
theorem MP_nonneg : 0 ≤ MP := by unfold MP; positivity

/-- ORACLE: spectral-theory/IntegrandLip.v : GPsi_bdd. `|ψ(eˣ)| ≤ MP` on `[0, L]`. -/
theorem GPsi_bdd (L : ℝ) : BddOn GPsi 0 L MP := by
  intro x hx
  have hu : 1 ≤ Real.exp x := Real.one_le_exp hx.1
  have hpi := Real.pi_pos
  obtain ⟨_, hhi⟩ := PsiXSpace.Psi_simple (Real.exp x) hu
  have H1 : Real.exp (-(π * Real.exp x)) ≤ Real.exp (-π) := Real.exp_le_exp.2 (by nlinarith)
  have H2 : Real.exp (-(π * 4 * Real.exp x)) ≤ Real.exp (-(4 * π)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have H3 : Real.exp (-(9 * (π * Real.exp x))) ≤ Real.exp (-(9 * π)) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [GPsi, abs_of_nonneg (Psi_nonneg _), MP]
  linarith

/-- ORACLE: spectral-theory/IntegrandLip.v : DG_bdd. -/
theorem DG_bdd (L : ℝ) : BddOn DG 0 L Kg1 := fun x hx => DG_bound x hx.1

/-- ORACLE: spectral-theory/IntegrandLip.v : DGQe_bdd. Joint bound, no `e^{L/4}` factor. -/
theorem DGQe_bdd (L : ℝ) : BddOn (fun x => DG x * Qe x) 0 L Kg1 := fun x hx =>
  DG_Qe_bound x hx.1

/-- ORACLE: spectral-theory/IntegrandLip.v : GPsi_lip. -/
theorem GPsi_lip (L : ℝ) : LipOn GPsi 0 L Kg1 :=
  lip_of_deriv GPsi DG 0 L Kg1 (fun x hx => GPsi_deriv x hx.1) (DG_bdd L)

/-- ORACLE: spectral-theory/IntegrandLip.v : DG_lip. -/
theorem DG_lip (L : ℝ) : LipOn DG 0 L Kg2 := fun x y hx hy => DG_lipschitz x y hx.1 hy.1

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe_pos. -/
theorem Qe_pos (x : ℝ) : 0 < Qe x := Real.exp_pos _

/-- ORACLE: spectral-theory/IntegrandLip.v : GPsiQe_bdd. Joint bound `|ψ(eˣ) e^{x/4}| ≤ MP`. -/
theorem GPsiQe_bdd (L : ℝ) : BddOn (fun x => GPsi x * Qe x) 0 L MP := by
  intro x hx
  have hx0 := hx.1
  have hu : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hpi := Real.pi_gt_three
  obtain ⟨_, hhi⟩ := PsiXSpace.Psi_simple (Real.exp x) hu
  have hex : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have Habs : ∀ d, π ≤ d → Real.exp (-(d * Real.exp x)) * Qe x ≤ Real.exp (-d) := by
    intro d hd
    rw [Qe, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : d * x ≤ d * (Real.exp x - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have A1 := Habs π le_rfl
  have A2 : Real.exp (-(π * 4 * Real.exp x)) * Qe x ≤ Real.exp (-(4 * π)) := by
    have := Habs (4 * π) (by linarith); rwa [show 4 * π * Real.exp x = π * 4 * Real.exp x by ring]
      at this
  have A3 : Real.exp (-(9 * (π * Real.exp x))) * Qe x ≤ Real.exp (-(9 * π)) := by
    have := Habs (9 * π) (by linarith)
    rwa [show 9 * π * Real.exp x = 9 * (π * Real.exp x) by ring] at this
  have hq := Qe_pos x
  dsimp only
  rw [GPsi, abs_of_nonneg (mul_nonneg (Psi_nonneg _) hq.le), MP]
  have hmul := mul_le_mul_of_nonneg_right hhi hq.le
  nlinarith

/-- ORACLE: spectral-theory/IntegrandLip.v : GPsiQe'_bdd. -/
theorem GPsiQe'_bdd (L : ℝ) : BddOn (fun x => GPsi x * Qe' x) 0 L (4⁻¹ * MP) := by
  intro x hx
  have E : GPsi x * Qe' x = 4⁻¹ * (GPsi x * Qe x) := by rw [Qe']; ring
  dsimp only
  rw [E, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
  exact mul_le_mul_of_nonneg_left (GPsiQe_bdd L x hx) (by norm_num)

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe_bdd. -/
theorem Qe_bdd (L : ℝ) : BddOn Qe 0 L (Real.exp (4⁻¹ * L)) := by
  intro x hx
  rw [abs_of_pos (Qe_pos x), Qe]
  exact Real.exp_le_exp.2 (by linarith [hx.2])

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe'_bdd. -/
theorem Qe'_bdd (L : ℝ) : BddOn Qe' 0 L (4⁻¹ * Real.exp (4⁻¹ * L)) := by
  intro x hx
  have h := Qe_bdd L x hx
  rw [abs_of_pos (Qe_pos x)] at h
  rw [Qe', abs_of_pos (mul_pos (by norm_num) (Qe_pos x))]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe''_bdd. -/
theorem Qe''_bdd (L : ℝ) : BddOn Qe'' 0 L (16⁻¹ * Real.exp (4⁻¹ * L)) := by
  intro x hx
  have h := Qe'_bdd L x hx
  rw [Qe'', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
  calc 4⁻¹ * |Qe' x| ≤ 4⁻¹ * (4⁻¹ * Real.exp (4⁻¹ * L)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16⁻¹ * Real.exp (4⁻¹ * L) := by ring

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe_lip. -/
theorem Qe_lip (L : ℝ) : LipOn Qe 0 L (4⁻¹ * Real.exp (4⁻¹ * L)) :=
  lip_of_deriv Qe Qe' 0 L _ (fun x _ => Qe_deriv x) (Qe'_bdd L)

/-- ORACLE: spectral-theory/IntegrandLip.v : Qe'_lip. -/
theorem Qe'_lip (L : ℝ) : LipOn Qe' 0 L (16⁻¹ * Real.exp (4⁻¹ * L)) :=
  lip_of_deriv Qe' Qe'' 0 L _ (fun x _ => Qe'_deriv x) (Qe''_bdd L)

/-- ORACLE: spectral-theory/IntegrandLip.v : Rabs_half. -/
theorem Rabs_half (t : ℝ) : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]

/-- ORACLE: spectral-theory/IntegrandLip.v : abs_cos_le1. -/
theorem abs_cos_le1 (x : ℝ) : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x

/-- ORACLE: spectral-theory/IntegrandLip.v : abs_sin_le1. -/
theorem abs_sin_le1 (x : ℝ) : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct_bdd. -/
theorem Ct_bdd (t L : ℝ) : BddOn (Ct t) 0 L 1 := fun _ _ => abs_cos_le1 _

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct'_bdd. -/
theorem Ct'_bdd (t L : ℝ) : BddOn (Ct' t) 0 L (|t| / 2) := by
  intro x _
  rw [Ct', abs_neg, abs_mul, Rabs_half]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le1 _)

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct''_bdd. -/
theorem Ct''_bdd (t L : ℝ) : BddOn (Ct'' t) 0 L (|t| / 2 * (|t| / 2)) := by
  intro x _
  rw [Ct'', abs_neg, abs_mul, abs_mul, Rabs_half]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_cos_le1 _))
    (by positivity)

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct_lip. -/
theorem Ct_lip (t L : ℝ) : LipOn (Ct t) 0 L (|t| / 2) :=
  lip_of_deriv (Ct t) (Ct' t) 0 L _ (fun x _ => Ct_deriv t x) (Ct'_bdd t L)

/-- ORACLE: spectral-theory/IntegrandLip.v : Ct'_lip. -/
theorem Ct'_lip (t L : ℝ) : LipOn (Ct' t) 0 L (|t| / 2 * (|t| / 2)) :=
  lip_of_deriv (Ct' t) (Ct'' t) 0 L _ (fun x _ => Ct'_deriv t x) (Ct''_bdd t L)

/-! ## C. The derivative of the integrand -/

/-- ORACLE: spectral-theory/IntegrandLip.v : gint_deriv. -/
theorem gint_deriv (t x : ℝ) (hx : 0 ≤ x) : HasDerivAt (gint t) (dgint t x) x :=
  ((GPsi_deriv x hx).mul (Qe_deriv x)).mul (Ct_deriv t x)

/-- ORACLE: spectral-theory/IntegrandLip.v : gint_cont. -/
theorem gint_cont (t x : ℝ) (hx : 0 ≤ x) : ContinuousAt (gint t) x :=
  (gint_deriv t x hx).continuousAt

/-- ORACLE: spectral-theory/IntegrandLip.v : gint_RI. A Rocq Riemann-integrability witness
on `[a, b]`, `0 ≤ a ≤ b` (a `def`: Rocq's `Riemann_integrable` is a `Type`). -/
noncomputable def gint_RI (t a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Riemann_integrable (gint t) a b :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn hab fun x hx =>
    (gint_cont t x (ha.trans hx.1)).continuousWithinAt

/-- `gint t` is interval integrable on `[a, b] ⊂ [0, ∞)`. -/
theorem gint_intervalIntegrable (t a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (gint t) volume a b :=
  (gint_RI t a b ha hab).intervalIntegrable

/-! ## D. The Lipschitz constant of the derivative -/

/-- ORACLE (definition): spectral-theory/IntegrandLip.v : EL. `e^{L/4}`. -/
noncomputable def EL (L : ℝ) : ℝ := Real.exp (4⁻¹ * L)
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Tt. `|t|/2`. -/
noncomputable def Tt (t : ℝ) : ℝ := |t| / 2
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : SB. (Independent of `L`.) -/
noncomputable def SB (_L : ℝ) : ℝ := Kg1 + 4⁻¹ * MP
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : SL. -/
noncomputable def SL (L : ℝ) : ℝ := (Kg1 * (4⁻¹ * EL L) + EL L * Kg2) + 4⁻¹ * SB L
/-- ORACLE (definition): spectral-theory/IntegrandLip.v : Mfin. -/
noncomputable def Mfin (t L : ℝ) : ℝ :=
  (SB L * Tt t + 1 * SL L) + (MP * (Tt t * Tt t) + Tt t * SB L)

/-- ORACLE: spectral-theory/IntegrandLip.v : EL_pos. -/
theorem EL_pos (L : ℝ) : 0 < EL L := Real.exp_pos _

/-- ORACLE: spectral-theory/IntegrandLip.v : Tt_nonneg. -/
theorem Tt_nonneg (t : ℝ) : 0 ≤ Tt t := by unfold Tt; positivity

/-- ORACLE: spectral-theory/IntegrandLip.v : SB_nonneg. -/
theorem SB_nonneg (L : ℝ) : 0 ≤ SB L := by
  unfold SB; have := Kg1_nonneg; have := MP_nonneg; positivity

/-- ORACLE: spectral-theory/IntegrandLip.v : SL_nonneg. -/
theorem SL_nonneg (L : ℝ) : 0 ≤ SL L := by
  unfold SL
  have := Kg1_nonneg; have := Kg2_nonneg; have := (EL_pos L).le; have := SB_nonneg L
  positivity

/-- ORACLE: spectral-theory/IntegrandLip.v : Mfin_nonneg. -/
theorem Mfin_nonneg (t L : ℝ) : 0 ≤ Mfin t L := by
  unfold Mfin
  have := Tt_nonneg t; have := MP_nonneg; have := SB_nonneg L; have := SL_nonneg L
  positivity

/-- ORACLE: spectral-theory/IntegrandLip.v : dgint_lip. `dgint t` is `Mfin t L`-Lipschitz on
`[0, L]`. -/
theorem dgint_lip (t L : ℝ) : LipOn (dgint t) 0 L (Mfin t L) := by
  have HE := EL_pos L
  have HT := Tt_nonneg t
  have HK1 := Kg1_nonneg
  have HK2 := Kg2_nonneg
  have HMP := MP_nonneg
  have HSB := SB_nonneg L
  have HSL := SL_nonneg L
  have HA_l : LipOn (fun x => DG x * Qe x) 0 L (Kg1 * (4⁻¹ * EL L) + EL L * Kg2) :=
    lip_mult DG Qe 0 L Kg1 (EL L) Kg2 (4⁻¹ * EL L) HK1 HE.le HK2 (by positivity)
      (DG_bdd L) (Qe_bdd L) (DG_lip L) (Qe_lip L)
  have HS_b : BddOn (fun x => DG x * Qe x + GPsi x * Qe' x) 0 L (SB L) :=
    bdd_plus _ _ 0 L _ _ (DGQe_bdd L) (GPsiQe'_bdd L)
  have HP_b : BddOn (fun x => GPsi x * Qe x) 0 L MP := GPsiQe_bdd L
  have HP_l : LipOn (fun x => GPsi x * Qe x) 0 L (SB L) :=
    lip_of_deriv _ (fun x => DG x * Qe x + GPsi x * Qe' x) 0 L (SB L)
      (fun y hy => (GPsi_deriv y hy.1).mul (Qe_deriv y)) HS_b
  have HB_l : LipOn (fun x => GPsi x * Qe' x) 0 L (4⁻¹ * SB L) := by
    intro y z hy hz
    have E : GPsi y * Qe' y - GPsi z * Qe' z = 4⁻¹ * (GPsi y * Qe y - GPsi z * Qe z) := by
      rw [Qe', Qe']; ring
    rw [E, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_left (HP_l y z hy hz) (by norm_num)
  have HS_l : LipOn (fun x => DG x * Qe x + GPsi x * Qe' x) 0 L (SL L) :=
    lip_plus _ _ 0 L _ _ HA_l HB_l
  exact lip_plus _ _ 0 L _ _
    (lip_mult (fun x => DG x * Qe x + GPsi x * Qe' x) (Ct t) 0 L (SB L) 1 (SL L) (Tt t)
      HSB zero_le_one HSL HT HS_b (Ct_bdd t L) HS_l (Ct_lip t L))
    (lip_mult (fun x => GPsi x * Qe x) (Ct' t) 0 L MP (Tt t) (SB L) (Tt t * Tt t)
      HMP HT HSB (by positivity) HP_b (Ct'_bdd t L) HP_l (Ct'_lip t L))

/-- `dgint_lip` as mathlib's `LipschitzOnWith` on `Icc 0 L`. -/
theorem dgint_lipschitzOnWith (t L : ℝ) :
    LipschitzOnWith ⟨Mfin t L, Mfin_nonneg t L⟩ (dgint t) (Icc 0 L) :=
  (lipOn_iff_lipschitzOnWith _ _ _ _ (Mfin_nonneg t L)).1 (dgint_lip t L)

/-! ## E. `midpoint_single`, discharged -/

/-- `gint_midpoint` for mathlib's interval integral (no integrability witness). -/
theorem gint_midpoint_integral (t L c r : ℝ) (hr : 0 ≤ r) (hlo : 0 ≤ c - r)
    (hhi : c + r ≤ L) :
    |(∫ x in c - r..c + r, gint t x) - 2 * r * gint t c| ≤ Mfin t L * r ^ 3 / 3 :=
  MidpointQuad.midpoint_single (gint t) (dgint t) c (Mfin t L) r hr (Mfin_nonneg t L)
    (fun y hy => gint_deriv t y (by linarith [hy.1]))
    (fun y z hy hz => dgint_lip t L y z ⟨by linarith [hy.1], by linarith [hy.2]⟩
      ⟨by linarith [hz.1], by linarith [hz.2]⟩)

/-- ORACLE: spectral-theory/IntegrandLip.v : gint_midpoint. For every Rocq witness `prf`:
`|∫_{c−r}^{c+r} gint t − 2r·gint t c| ≤ Mfin t L · r³/3` when `0 ≤ c − r`, `c + r ≤ L`. -/
theorem gint_midpoint (t L c r : ℝ) (prf : Riemann_integrable (gint t) (c - r) (c + r))
    (hr : 0 ≤ r) (hlo : 0 ≤ c - r) (hhi : c + r ≤ L) :
    |RiemannInt prf - 2 * r * gint t c| ≤ Mfin t L * r ^ 3 / 3 := by
  rw [RiemannInt_eq]; exact gint_midpoint_integral t L c r hr hlo hhi

/-! ## Beyond Rocq: the constant at `t = 16`, `L = ln 5` -/

theorem MP_lt : MP < 51 / 1000 := by
  have hq : Real.exp (-π) < 1 / 20 := ThetaTailBounds.exp_neg_pi_lt
  have h4 : Real.exp (-(4 * π)) = Real.exp (-π) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h9 : Real.exp (-(9 * π)) ≤ Real.exp (-(4 * π)) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_pos])
  have hq0 := Real.exp_pos (-π)
  have hp : Real.exp (-π) ^ 4 ≤ (1 / 20) ^ 4 := pow_le_pow_left₀ hq0.le hq.le 4
  unfold MP
  rw [h4] at h9 ⊢
  norm_num at hp
  linarith

theorem EL_log5_lt : EL (Real.log 5) < 3 / 2 := by
  have h4 : EL (Real.log 5) ^ 4 = 5 := by
    rw [EL, ← Real.exp_nat_mul]; norm_num
    rw [← mul_assoc]; norm_num [Real.exp_log]
  by_contra h
  push_neg at h
  have := pow_le_pow_left₀ (by norm_num) h 4
  rw [h4] at this
  norm_num at this

/-- At `t = 16`, `L = ln 5`: `Mfin < 9` (numerically `≈ 6.04`; the Rocq header says `≈ 190`). -/
theorem Mfin_16_log5_lt : Mfin 16 (Real.log 5) < 9 := by
  have hK1 := Kg1_lt
  have hK2 := Kg2_lt
  have hK1' := Kg1_nonneg
  have hK2' := Kg2_nonneg
  have hMP := MP_lt
  have hMP' := MP_nonneg
  have hE := EL_log5_lt
  have hE' := (EL_pos (Real.log 5)).le
  have hT : Tt 16 = 8 := by unfold Tt; norm_num
  have hSB : SB (Real.log 5) < 1 / 5 + 4⁻¹ * (51 / 1000) := by unfold SB; linarith
  have hSB' := SB_nonneg (Real.log 5)
  have p1 : Kg1 * EL (Real.log 5) ≤ 1 / 5 * (3 / 2) :=
    mul_le_mul hK1.le hE.le hE' (by norm_num)
  have p2 : EL (Real.log 5) * Kg2 ≤ 3 / 2 * 1 := mul_le_mul hE.le hK2.le hK2' (by norm_num)
  unfold Mfin SL
  rw [hT]
  nlinarith

end TDLean.Spectral.IntegrandLip
