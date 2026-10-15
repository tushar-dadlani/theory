/-
  TDLean.Spectral.PsiXDeriv3

  ORACLE: spectral-theory/PsiXDeriv3.v

  WHAT THE ROCQ FILE PROVES. For `GPsi x = ψ(eˣ)` and the moment sums
  `Sig i x = Σ_{k≥1} (πk²eˣ)^i e^{−πk²eˣ}` (`XMomentSum`), with
    `D1G = −Sig 1`, `D2G = Sig 2 − Sig 1`, `D3G = −Sig 3 + 3 Sig 2 − Sig 1`,
    `D4G = Sig 4 − 6 Sig 3 + 7 Sig 2 − Sig 1`,
  * the derivative chain: `D1G_eq_DG` (`x ≥ 0`), `GPsi_deriv1` (`GPsi' = D1G`, `x ≥ 0`),
    `D1G_deriv`, `D2G_deriv`, `D3G_deriv` (`D_k G' = D_{k+1} G`, `x ≥ −1/4`);
  * weighted bounds, jointly with `e^{x/4}`: slack `sl`, `sl_nonneg`, constants
    `KM i = πⁱe^{−π}e^{sl i} + (4π)ⁱe^{−4π} + Cm i · Ktail`, the geometric tail `tail_geo`,
    the per-term bounds `mterm_tail_Qe`, `mterm_head0_Qe`, `mterm_head1_Qe`, the partial-sum
    bound `mpartial_Qe_bound`, and `Sig_Qe_bound : Sig i x · e^{x/4} ≤ KM i` (`i ≤ 4`, `x ≥ 0`);
  * `B0 … B4`, `KM_nonneg`, `B_nonneg`, and `GPsi_Qe_bdd`, `D1G_Qe_bdd` … `D4G_Qe_bdd`:
    `|D_k G x · e^{x/4}| ≤ B_k` on `[0, L]`.
  All 19 Rocq results and the 11 definitions are ported with their names.

  TRANSCRIPTION. `derivable_pt_lim f x l` is `HasDerivAt f l x`, `INR` is the cast,
  `sum_f_R0 f N` is `∑ k ∈ range (N + 1), f k`, `exp (/ 4 * x)` is `exp (4⁻¹ * x)`, `- / 4` is
  `-4⁻¹`, `PI` is `π`, `/ 100` is `1 / 100`. `Sig`, `mterm`, `mpartial` are `XMomentSum`'s,
  `Cm` is `XMomentMajorant.Cm`, `Ktail`, `qt` are `PsiXDeriv`'s, `BddOn`, `LipOn` are `LipCalc`'s.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `iteratedDeriv_GPsi`: on `x > −1/2`, `iteratedDeriv k GPsi x = D_k G x` for
    `k = 1, 2, 3, 4` (so `D_k G` really are the derivatives of `x ↦ ψ(eˣ)`).
  * `iteratedDeriv_GPsi_Qe_bound`: `|GPsi^{(k)}(x) e^{x/4}| ≤ B_k` for `x ≥ 0`, `k ≤ 4`.
  * `D3G_lipOn`, `D3G_lipschitzOnWith`: `D3G = GPsi'''` is `B4`-Lipschitz on `[0, L]`
    (the use the Rocq comment announces, via `lip_of_deriv`).

  FINDINGS. All true, none vacuous. The derivative statements hold on `x > −1/2`, not only
  `x ≥ −1/4` resp. `x ≥ 0` (`*_of_gt`), and `D1G_eq_DG` on `x ≥ −1/2`. `KM_nonneg` does not
  need `i ≤ 4` (`KM_nonneg_all`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.ThetaDeriv2
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.XMomentMajorant
import TDLean.Spectral.XMomentSum
import TDLean.Spectral.LipCalc

namespace TDLean.Spectral.PsiXDeriv3

open Real Filter Topology Finset
open TDLean.Spectral.XMomentSum (Sig mterm mpartial Sig_deriv Sig_deriv_of_gt Sig_spec
  Sig_nonneg mterm_nonneg)
open TDLean.Spectral.XMomentMajorant (Cm Cm_pos wpow_half mterm_joint_at0
  mterm_joint_at0_clean)
open TDLean.Spectral.PsiXDeriv (GPsi DG Ktail qt qt_bounds Ktail_nonneg)
open TDLean.Spectral.LipCalc (BddOn LipOn)

/-! ## The derivative chain -/

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D1G. `−Sig 1`. -/
noncomputable def D1G (x : ℝ) : ℝ := -Sig 1 x

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D2G. `Sig 2 − Sig 1`. -/
noncomputable def D2G (x : ℝ) : ℝ := Sig 2 x - Sig 1 x

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D3G. `−Sig 3 + 3 Sig 2 − Sig 1`. -/
noncomputable def D3G (x : ℝ) : ℝ := -Sig 3 x + 3 * Sig 2 x - Sig 1 x

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D4G. `Sig 4 − 6 Sig 3 + 7 Sig 2 − Sig 1`. -/
noncomputable def D4G (x : ℝ) : ℝ := Sig 4 x - 6 * Sig 3 x + 7 * Sig 2 x - Sig 1 x

/-- `D1G = DG` on `x ≥ −1/2`. -/
theorem D1G_eq_DG_of_ge (x : ℝ) (Hx : -2⁻¹ ≤ x) : D1G x = DG x := by
  rw [D1G, XMomentSum.Sig1_eq_neg_DG x Hx, neg_neg]

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D1G_eq_DG. -/
theorem D1G_eq_DG (x : ℝ) (Hx : 0 ≤ x) : D1G x = DG x :=
  D1G_eq_DG_of_ge x (by linarith)

/-- `GPsi' = D1G` on `x > −1/2`. -/
theorem GPsi_deriv1_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt GPsi (D1G x) x :=
  XMomentSum.hasDerivAt_GPsi x Hx

/-- ORACLE: spectral-theory/PsiXDeriv3.v : GPsi_deriv1. -/
theorem GPsi_deriv1 (x : ℝ) (Hx : 0 ≤ x) : HasDerivAt GPsi (D1G x) x := by
  rw [D1G_eq_DG x Hx]; exact PsiXDeriv.GPsi_deriv x Hx

theorem D1G_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt D1G (D2G x) x := by
  have h := (Sig_deriv_of_gt 1 x (by norm_num) Hx).neg
  convert h using 1; simp [D2G]

theorem D2G_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt D2G (D3G x) x := by
  have h := (Sig_deriv_of_gt 2 x (by norm_num) Hx).sub (Sig_deriv_of_gt 1 x (by norm_num) Hx)
  convert h using 1; simp only [D3G]; push_cast; ring

theorem D3G_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt D3G (D4G x) x := by
  have h := (((Sig_deriv_of_gt 3 x (by norm_num) Hx).neg).add
    ((Sig_deriv_of_gt 2 x (by norm_num) Hx).const_mul 3)).sub
    (Sig_deriv_of_gt 1 x (by norm_num) Hx)
  convert h using 1
  simp only [D4G]; push_cast; ring

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D1G_deriv. -/
theorem D1G_deriv (x : ℝ) (Hx : -4⁻¹ ≤ x) : HasDerivAt D1G (D2G x) x :=
  D1G_deriv_of_gt x (by linarith)

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D2G_deriv. -/
theorem D2G_deriv (x : ℝ) (Hx : -4⁻¹ ≤ x) : HasDerivAt D2G (D3G x) x :=
  D2G_deriv_of_gt x (by linarith)

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D3G_deriv. -/
theorem D3G_deriv (x : ℝ) (Hx : -4⁻¹ ≤ x) : HasDerivAt D3G (D4G x) x :=
  D3G_deriv_of_gt x (by linarith)

/-! ## The `D_k G` are the iterated derivatives of `GPsi x = ψ(eˣ)` -/

theorem deriv_GPsi_eqOn (x : ℝ) (Hx : -2⁻¹ < x) : deriv GPsi =ᶠ[𝓝 x] D1G :=
  (lt_mem_nhds Hx).mono fun y hy => (GPsi_deriv1_of_gt y hy).deriv

theorem deriv2_GPsi_eqOn (x : ℝ) (Hx : -2⁻¹ < x) : deriv (deriv GPsi) =ᶠ[𝓝 x] D2G :=
  (lt_mem_nhds Hx).mono fun y hy =>
    ((D1G_deriv_of_gt y hy).congr_of_eventuallyEq (deriv_GPsi_eqOn y hy)).deriv

theorem deriv3_GPsi_eqOn (x : ℝ) (Hx : -2⁻¹ < x) :
    deriv (deriv (deriv GPsi)) =ᶠ[𝓝 x] D3G :=
  (lt_mem_nhds Hx).mono fun y hy =>
    ((D2G_deriv_of_gt y hy).congr_of_eventuallyEq (deriv2_GPsi_eqOn y hy)).deriv

theorem deriv4_GPsi_eq (x : ℝ) (Hx : -2⁻¹ < x) :
    deriv (deriv (deriv (deriv GPsi))) x = D4G x :=
  ((D3G_deriv_of_gt x Hx).congr_of_eventuallyEq (deriv3_GPsi_eqOn x Hx)).deriv

/-- **`D_k G = GPsi^{(k)}`** for `k = 1, …, 4` on `x > −1/2` (`GPsi x = ψ(eˣ)`). -/
theorem iteratedDeriv_GPsi (x : ℝ) (Hx : -2⁻¹ < x) :
    iteratedDeriv 1 GPsi x = D1G x ∧ iteratedDeriv 2 GPsi x = D2G x
      ∧ iteratedDeriv 3 GPsi x = D3G x ∧ iteratedDeriv 4 GPsi x = D4G x := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero,
    id]
  exact ⟨(deriv_GPsi_eqOn x Hx).eq_of_nhds, (deriv2_GPsi_eqOn x Hx).eq_of_nhds,
    (deriv3_GPsi_eqOn x Hx).eq_of_nhds, deriv4_GPsi_eq x Hx⟩

/-! ## Weighted bounds -/

/-- ORACLE: spectral-theory/PsiXDeriv3.v : sl. The slack `1/100` at `i = 3`, `1/2` at `i = 4`. -/
noncomputable def sl : ℕ → ℝ
  | 3 => 1 / 100
  | 4 => 1 / 2
  | _ => 0

/-- ORACLE: spectral-theory/PsiXDeriv3.v : sl_nonneg. -/
theorem sl_nonneg (i : ℕ) : 0 ≤ sl i := by
  unfold sl; split <;> norm_num

/-- ORACLE: spectral-theory/PsiXDeriv3.v : KM. -/
noncomputable def KM (i : ℕ) : ℝ :=
  π ^ i * Real.exp (-π) * Real.exp (sl i) + (4 * π) ^ i * Real.exp (-(4 * π)) + Cm i * Ktail

/-- ORACLE: spectral-theory/PsiXDeriv3.v : tail_geo. -/
theorem tail_geo (j : ℕ) :
    Real.exp (-(π * ((j : ℝ) + 3) ^ 2 / 2)) ≤ Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hpi := Real.pi_pos
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg hpi.le (mul_nonneg hj hj), mul_nonneg hpi.le hj]

/-- ORACLE: spectral-theory/PsiXDeriv3.v : mterm_tail_Qe. -/
theorem mterm_tail_Qe (i j : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    mterm i x (2 + j) * Real.exp (4⁻¹ * x)
      ≤ Cm i * (Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set a := π * ((j : ℝ) + 3) ^ 2 with ha_def
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h9 : 9 ≤ ((j : ℝ) + 3) ^ 2 := by nlinarith
  have ha9 : 9 * π ≤ a := by rw [ha_def]; nlinarith
  have ha : 0 < a := by linarith
  have hi4 : (i : ℝ) ≤ 4 := by exact_mod_cast Hi
  have hjoint : mterm i x (2 + j) * Real.exp (4⁻¹ * x) ≤ a ^ i * Real.exp (-a) := by
    have e : mterm i x (2 + j) = (a * Real.exp x) ^ i * Real.exp (-(a * Real.exp x)) := by
      simp only [mterm, PsiXDeriv.cast_tail, ha_def]
    rw [e]
    exact mterm_joint_at0_clean i a x Hx ha (by linarith)
  have hsplit : Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpoly := wpow_half i a Hi ha.le
  have hgeo : Real.exp (-(a / 2)) ≤ Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j := by
    have := tail_geo j
    rwa [show -(π * ((j : ℝ) + 3) ^ 2 / 2) = -(a / 2) by rw [ha_def]; try ring] at this
  have he : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  refine hjoint.trans ?_
  rw [hsplit, ← mul_assoc]
  calc a ^ i * Real.exp (-(a / 2)) * Real.exp (-(a / 2))
      ≤ Cm i * Real.exp (-(a / 2)) := mul_le_mul_of_nonneg_right hpoly he.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (Cm_pos i).le

/-- ORACLE: spectral-theory/PsiXDeriv3.v : mterm_head0_Qe. -/
theorem mterm_head0_Qe (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    mterm i x 0 * Real.exp (4⁻¹ * x) ≤ π ^ i * Real.exp (-π) * Real.exp (sl i) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have e : mterm i x 0 = (π * Real.exp x) ^ i * Real.exp (-(π * Real.exp x)) := by
    simp [mterm]
  rw [e]
  interval_cases i
  · simp only [sl, Real.exp_zero, mul_one]
    exact mterm_joint_at0_clean 0 π x Hx hpi (by norm_num; linarith)
  · simp only [sl, Real.exp_zero, mul_one]
    exact mterm_joint_at0_clean 1 π x Hx hpi (by norm_num; linarith)
  · simp only [sl, Real.exp_zero, mul_one]
    exact mterm_joint_at0_clean 2 π x Hx hpi (by norm_num; linarith)
  · exact mterm_joint_at0 3 π (1 / 100) x Hx hpi (by norm_num)
      (by push_cast; exact XMomentMajorant.slack_three)
  · exact mterm_joint_at0 4 π (1 / 2) x Hx hpi (by norm_num)
      (by push_cast; exact XMomentMajorant.slack_four)

/-- ORACLE: spectral-theory/PsiXDeriv3.v : mterm_head1_Qe. -/
theorem mterm_head1_Qe (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    mterm i x 1 * Real.exp (4⁻¹ * x) ≤ (4 * π) ^ i * Real.exp (-(4 * π)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have e : mterm i x 1 = ((4 * π) * Real.exp x) ^ i * Real.exp (-((4 * π) * Real.exp x)) := by
    simp only [mterm]; push_cast; ring_nf
  rw [e]
  have hi4 : (i : ℝ) ≤ 4 := by exact_mod_cast Hi
  exact mterm_joint_at0_clean i (4 * π) x Hx (by positivity) (by linarith)

/-- ORACLE: spectral-theory/PsiXDeriv3.v : mpartial_Qe_bound. -/
theorem mpartial_Qe_bound (i : ℕ) (x : ℝ) (N : ℕ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    mpartial i x N * Real.exp (4⁻¹ * x) ≤ KM i := by
  rw [mpartial, Finset.sum_mul]
  have h := PsiXDeriv.sum_le_maj (fun n => mterm i x n * Real.exp (4⁻¹ * x))
    (π ^ i * Real.exp (-π) * Real.exp (sl i)) ((4 * π) ^ i * Real.exp (-(4 * π)))
    (Cm i * Real.exp (-(9 * π / 2))) N
    (fun n => mul_nonneg (mterm_nonneg i x n) (Real.exp_pos _).le)
    (mterm_head0_Qe i x Hi Hx) (mterm_head1_Qe i x Hi Hx)
    (fun j => by
      have := mterm_tail_Qe i j x Hi Hx
      rwa [← mul_assoc] at this)
  refine h.trans (le_of_eq ?_)
  rw [KM, Ktail, mul_div_assoc]

/-- ORACLE: spectral-theory/PsiXDeriv3.v : Sig_Qe_bound.
`Sig i x · e^{x/4} ≤ KM i` for `i ≤ 4`, `x ≥ 0`. -/
theorem Sig_Qe_bound (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    Sig i x * Real.exp (4⁻¹ * x) ≤ KM i :=
  le_of_tendsto' ((Sig_spec i x Hi (by linarith)).mul_const _)
    fun N => mpartial_Qe_bound i x N Hi Hx

/-! ## The derivative bounds -/

/-- ORACLE: spectral-theory/PsiXDeriv3.v : B0. -/
noncomputable def B0 : ℝ := KM 0
/-- ORACLE: spectral-theory/PsiXDeriv3.v : B1. -/
noncomputable def B1 : ℝ := KM 1
/-- ORACLE: spectral-theory/PsiXDeriv3.v : B2. -/
noncomputable def B2 : ℝ := KM 2 + KM 1
/-- ORACLE: spectral-theory/PsiXDeriv3.v : B3. -/
noncomputable def B3 : ℝ := KM 3 + 3 * KM 2 + KM 1
/-- ORACLE: spectral-theory/PsiXDeriv3.v : B4. -/
noncomputable def B4 : ℝ := KM 4 + 6 * KM 3 + 7 * KM 2 + KM 1

/-- `KM i ≥ 0` for every `i`. -/
theorem KM_nonneg_all (i : ℕ) : 0 ≤ KM i := by
  have hpi := Real.pi_pos
  have := Cm_pos i
  have := Ktail_nonneg
  unfold KM; positivity

/-- ORACLE: spectral-theory/PsiXDeriv3.v : KM_nonneg. (`i ≤ 4` is unused: `KM_nonneg_all`.) -/
theorem KM_nonneg (i : ℕ) (_Hi : i ≤ 4) : 0 ≤ KM i := KM_nonneg_all i

/-- ORACLE: spectral-theory/PsiXDeriv3.v : B_nonneg. -/
theorem B_nonneg : 0 ≤ B0 ∧ 0 ≤ B1 ∧ 0 ≤ B2 ∧ 0 ≤ B3 ∧ 0 ≤ B4 := by
  have h0 := KM_nonneg_all 0; have h1 := KM_nonneg_all 1; have h2 := KM_nonneg_all 2
  have h3 := KM_nonneg_all 3; have h4 := KM_nonneg_all 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [B0, B1, B2, B3, B4] <;> linarith

/-- The weighted moment `Sig i x · e^{x/4}` lies in `[0, KM i]` (`i ≤ 4`, `x ≥ 0`). -/
theorem Sig_Qe_mem (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : 0 ≤ x) :
    0 ≤ Sig i x * Real.exp (4⁻¹ * x) ∧ Sig i x * Real.exp (4⁻¹ * x) ≤ KM i :=
  ⟨mul_nonneg (Sig_nonneg i x Hi (by linarith)) (Real.exp_pos _).le, Sig_Qe_bound i x Hi Hx⟩

/-- ORACLE: spectral-theory/PsiXDeriv3.v : GPsi_Qe_bdd. -/
theorem GPsi_Qe_bdd (L : ℝ) : BddOn (fun x => GPsi x * Real.exp (4⁻¹ * x)) 0 L B0 := by
  intro x ⟨Hx0, _⟩
  simp only
  rw [← XMomentSum.Sig0_eq_GPsi x (by linarith)]
  obtain ⟨h0, h1⟩ := Sig_Qe_mem 0 x (by norm_num) Hx0
  rw [abs_of_nonneg h0]; exact h1

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D1G_Qe_bdd. -/
theorem D1G_Qe_bdd (L : ℝ) : BddOn (fun x => D1G x * Real.exp (4⁻¹ * x)) 0 L B1 := by
  intro x ⟨Hx0, _⟩
  obtain ⟨a0, a1⟩ := Sig_Qe_mem 1 x (by norm_num) Hx0
  simp only [D1G, B1]
  rw [abs_le]; constructor <;> nlinarith

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D2G_Qe_bdd. -/
theorem D2G_Qe_bdd (L : ℝ) : BddOn (fun x => D2G x * Real.exp (4⁻¹ * x)) 0 L B2 := by
  intro x ⟨Hx0, _⟩
  obtain ⟨a0, a1⟩ := Sig_Qe_mem 1 x (by norm_num) Hx0
  obtain ⟨b0, b1⟩ := Sig_Qe_mem 2 x (by norm_num) Hx0
  simp only [D2G, B2]
  rw [abs_le]; constructor <;> nlinarith

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D3G_Qe_bdd. -/
theorem D3G_Qe_bdd (L : ℝ) : BddOn (fun x => D3G x * Real.exp (4⁻¹ * x)) 0 L B3 := by
  intro x ⟨Hx0, _⟩
  obtain ⟨a0, a1⟩ := Sig_Qe_mem 1 x (by norm_num) Hx0
  obtain ⟨b0, b1⟩ := Sig_Qe_mem 2 x (by norm_num) Hx0
  obtain ⟨c0, c1⟩ := Sig_Qe_mem 3 x (by norm_num) Hx0
  simp only [D3G, B3]
  rw [abs_le]; constructor <;> nlinarith

/-- ORACLE: spectral-theory/PsiXDeriv3.v : D4G_Qe_bdd. -/
theorem D4G_Qe_bdd (L : ℝ) : BddOn (fun x => D4G x * Real.exp (4⁻¹ * x)) 0 L B4 := by
  intro x ⟨Hx0, _⟩
  obtain ⟨a0, a1⟩ := Sig_Qe_mem 1 x (by norm_num) Hx0
  obtain ⟨b0, b1⟩ := Sig_Qe_mem 2 x (by norm_num) Hx0
  obtain ⟨c0, c1⟩ := Sig_Qe_mem 3 x (by norm_num) Hx0
  obtain ⟨d0, d1⟩ := Sig_Qe_mem 4 x (by norm_num) Hx0
  simp only [D4G, B4]
  rw [abs_le]; constructor <;> nlinarith

/-! ## Beyond Rocq: bounds on the iterated derivatives of `ψ(eˣ)`, Lipschitz `GPsi'''` -/

/-- **`|GPsi^{(k)}(x) e^{x/4}| ≤ B_k`** for `x ≥ 0`, `k = 0, …, 4` (`GPsi x = ψ(eˣ)`). -/
theorem iteratedDeriv_GPsi_Qe_bound (x : ℝ) (Hx : 0 ≤ x) :
    |iteratedDeriv 0 GPsi x * Real.exp (4⁻¹ * x)| ≤ B0
      ∧ |iteratedDeriv 1 GPsi x * Real.exp (4⁻¹ * x)| ≤ B1
      ∧ |iteratedDeriv 2 GPsi x * Real.exp (4⁻¹ * x)| ≤ B2
      ∧ |iteratedDeriv 3 GPsi x * Real.exp (4⁻¹ * x)| ≤ B3
      ∧ |iteratedDeriv 4 GPsi x * Real.exp (4⁻¹ * x)| ≤ B4 := by
  obtain ⟨e1, e2, e3, e4⟩ := iteratedDeriv_GPsi x (by linarith)
  rw [iteratedDeriv_zero, e1, e2, e3, e4]
  exact ⟨GPsi_Qe_bdd x x ⟨Hx, le_rfl⟩, D1G_Qe_bdd x x ⟨Hx, le_rfl⟩, D2G_Qe_bdd x x ⟨Hx, le_rfl⟩,
    D3G_Qe_bdd x x ⟨Hx, le_rfl⟩, D4G_Qe_bdd x x ⟨Hx, le_rfl⟩⟩

/-- Unweighted: `|D4G| ≤ B4` on `[0, L]` (the weight `e^{x/4} ≥ 1` there). -/
theorem D4G_bdd (L : ℝ) : BddOn D4G 0 L B4 := by
  intro x hx
  have h := D4G_Qe_bdd L x hx
  have hw : 1 ≤ Real.exp (4⁻¹ * x) := Real.one_le_exp (by linarith [hx.1])
  simp only at h
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h
  nlinarith [abs_nonneg (D4G x)]

/-- **`D3G = GPsi'''` is `B4`-Lipschitz on `[0, L]`** (`lip_of_deriv` on `D4G`). -/
theorem D3G_lipOn (L : ℝ) : LipOn D3G 0 L B4 :=
  LipCalc.lip_of_deriv D3G D4G 0 L B4 (fun x hx => D3G_deriv x (by linarith [hx.1]))
    (D4G_bdd L)

/-- `D3G_lipOn` as mathlib's `LipschitzOnWith`. -/
theorem D3G_lipschitzOnWith (L : ℝ) :
    LipschitzOnWith ⟨B4, B_nonneg.2.2.2.2⟩ D3G (Set.Icc 0 L) :=
  (LipCalc.lipOn_iff_lipschitzOnWith D3G 0 L B4 B_nonneg.2.2.2.2).1 (D3G_lipOn L)

end TDLean.Spectral.PsiXDeriv3
