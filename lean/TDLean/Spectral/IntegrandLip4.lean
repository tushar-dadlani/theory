/-
  TDLean.Spectral.IntegrandLip4

  ORACLE: spectral-theory/IntegrandLip4.v

  WHAT THE ROCQ FILE PROVES. For the integrand `gint t x = ψ(eˣ)·e^{x/4}·cos(t x/2)`
  (`IntegrandLip.gint`), written as `PG0 · Ct t` with `PG0 = GPsi · Qe`:
  * `Ct3`, `Ct4`: the third and fourth derivatives of `cos(t x/2)` (`Ct''_deriv`,
    `Ct3_deriv`), bounded by `(|t|/2)³`, `(|t|/2)⁴` (`Ct3_bdd`, `Ct4_bdd`);
  * `PG1 … PG4`: the derivatives of `PG0`, `PG_j = Qe · Σ_m C(j,m)(1/4)^{j−m} GPsi^{(m)}`
    (`PG0_deriv` … `PG3_deriv`, `x ≥ 0`), with joint bounds `|PG_j| ≤ A_j` on `[0, L]`
    (`PG0_bdd` … `PG4_bdd`), where `A_j` are combinations of `PsiXDeriv3.B0 … B4`;
  * `G1 … G4`: the Leibniz derivatives of `gint t` (`gint_deriv_1` … `gint_deriv_4`),
    `|G4 t| ≤ M4fin t` on `[0, L]` (`G4_bdd`), `M4fin_nonneg`, so `G3 t` is
    `M4fin t`-Lipschitz on `[0, L]` (`d3gint_lip`), and Simpson's one-panel bound
    `|∫_{c−r}^{c+r} gint t − r/3·(g(c−r) + 4g(c) + g(c+r))| ≤ 2·M4fin t·r⁵/45`
    for `0 ≤ c − r`, `c + r ≤ L` (`gint_simpson`);
  * the bookkeeping lemmas `abs_prod_le`, `abs_scal_le`, `abs2` … `abs5`.
  All 27 Rocq results and the 17 definitions are ported with their names.

  TRANSCRIPTION. `derivable_pt_lim f x l` is `HasDerivAt f l x`
  (`CoqReals.derivable_pt_lim_iff`); `/ 4` is `4⁻¹`; `BddOn`, `LipOn` are `LipCalc`'s;
  `Riemann_integrable`, `RiemannInt` are `RiemannInt`'s (`RiemannInt_eq`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `iteratedDeriv_gint`: on `x > −1/2`, `iteratedDeriv k (gint t) x = G_k t x`, `k = 1…4`
    (so `G_k` really are the derivatives of the integrand).
  * `d3gint_lipschitzOnWith`: `LipschitzOnWith (M4fin t) (G3 t) (Icc 0 L)`.
  * `gint_simpson_integral`: `gint_simpson` for mathlib's `∫ x in c−r..c+r` (no witness).

  FINDINGS. All true, nothing vacuous. The derivative statements hold on `x > −1/2`, not only
  `x ≥ 0` (`*_of_gt`). The header's `LipOn (G3 t) 0 L (M4fin t L)` has a stray `L`: `M4fin`
  depends on `t` only (as the theorem states). The numerics in the header (`M4fin ≈ 2040` at
  `t = 22`) are not checked here. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.XMomentMajorant
import TDLean.Spectral.XMomentSum
import TDLean.Spectral.PsiXDeriv3
import TDLean.Spectral.LipCalc
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.SimpsonQuad

namespace TDLean.Spectral.IntegrandLip4

open Real Set Filter Topology MeasureTheory TDLean.Spectral.LipCalc
open TDLean.Spectral.PsiXDeriv (GPsi)
open TDLean.Spectral.PsiXDeriv3 (D1G D2G D3G D4G B0 B1 B2 B3 B4 B_nonneg)
open TDLean.Spectral.IntegrandLip (Qe Qe' Ct Ct' Ct'' gint Tt Qe_deriv Ct_deriv Ct'_deriv
  dsin_scal dcos_scal Rabs_half abs_cos_le1 abs_sin_le1 Ct_bdd Ct'_bdd Ct''_bdd)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)

/-! ## A. The two extra cosine derivatives -/

/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : Ct3. -/
noncomputable def Ct3 (t x : ℝ) : ℝ := t / 2 * (t / 2 * (t / 2 * Real.sin (t / 2 * x)))
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : Ct4. -/
noncomputable def Ct4 (t x : ℝ) : ℝ :=
  t / 2 * (t / 2 * (t / 2 * (t / 2 * Real.cos (t / 2 * x))))

/-- ORACLE: spectral-theory/IntegrandLip4.v : Ct''_deriv. -/
theorem Ct''_deriv (t x : ℝ) : HasDerivAt (Ct'' t) (Ct3 t x) x := by
  have h := ((dcos_scal (t / 2) x).const_mul (t / 2 * (t / 2))).neg
  convert h using 1
  · funext s; simp [Ct'']; ring
  · simp [Ct3]; ring

/-- ORACLE: spectral-theory/IntegrandLip4.v : Ct3_deriv. -/
theorem Ct3_deriv (t x : ℝ) : HasDerivAt (Ct3 t) (Ct4 t x) x := by
  have h := (dsin_scal (t / 2) x).const_mul (t / 2 * (t / 2 * (t / 2)))
  convert h using 1
  · funext s; simp [Ct3]; ring
  · simp [Ct4]; ring

/-- ORACLE: spectral-theory/IntegrandLip4.v : Ct3_bdd. -/
theorem Ct3_bdd (t L : ℝ) : BddOn (Ct3 t) 0 L (Tt t * (Tt t * Tt t)) := by
  intro x _
  have hs := abs_sin_le1 (t / 2 * x)
  have hT : 0 ≤ |t| / 2 := by positivity
  rw [Ct3, Tt, abs_mul, abs_mul, abs_mul, Rabs_half]
  gcongr
  calc |t| / 2 * |Real.sin (t / 2 * x)| ≤ |t| / 2 * 1 := by gcongr
    _ = |t| / 2 := mul_one _

/-- ORACLE: spectral-theory/IntegrandLip4.v : Ct4_bdd. -/
theorem Ct4_bdd (t L : ℝ) : BddOn (Ct4 t) 0 L (Tt t * (Tt t * (Tt t * Tt t))) := by
  intro x _
  have hc := abs_cos_le1 (t / 2 * x)
  have hT : 0 ≤ |t| / 2 := by positivity
  rw [Ct4, Tt, abs_mul, abs_mul, abs_mul, abs_mul, Rabs_half]
  gcongr
  calc |t| / 2 * |Real.cos (t / 2 * x)| ≤ |t| / 2 * 1 := by gcongr
    _ = |t| / 2 := mul_one _

/-! ## B. The profile `P = GPsi · Qe` and its four derivatives -/

/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : PG0. -/
noncomputable def PG0 (x : ℝ) : ℝ := GPsi x * Qe x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : PG1. -/
noncomputable def PG1 (x : ℝ) : ℝ := (D1G x + 4⁻¹ * GPsi x) * Qe x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : PG2. -/
noncomputable def PG2 (x : ℝ) : ℝ := (D2G x + 2⁻¹ * D1G x + 16⁻¹ * GPsi x) * Qe x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : PG3. -/
noncomputable def PG3 (x : ℝ) : ℝ :=
  (D3G x + 3 / 4 * D2G x + 3 / 16 * D1G x + 64⁻¹ * GPsi x) * Qe x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : PG4. -/
noncomputable def PG4 (x : ℝ) : ℝ :=
  (D4G x + D3G x + 3 / 8 * D2G x + 16⁻¹ * D1G x + 256⁻¹ * GPsi x) * Qe x

open TDLean.Spectral.PsiXDeriv3 (GPsi_deriv1_of_gt D1G_deriv_of_gt D2G_deriv_of_gt
  D3G_deriv_of_gt) in
theorem PG0_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt PG0 (PG1 x) x := by
  have h := (GPsi_deriv1_of_gt x Hx).mul (Qe_deriv x)
  convert h using 1; simp only [PG1, Qe']; ring

open TDLean.Spectral.PsiXDeriv3 (GPsi_deriv1_of_gt D1G_deriv_of_gt D2G_deriv_of_gt
  D3G_deriv_of_gt) in
theorem PG1_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt PG1 (PG2 x) x := by
  have h := ((D1G_deriv_of_gt x Hx).add ((GPsi_deriv1_of_gt x Hx).const_mul 4⁻¹)).mul
    (Qe_deriv x)
  convert h using 1; simp only [PG2, Qe', Pi.add_apply]; ring

open TDLean.Spectral.PsiXDeriv3 (GPsi_deriv1_of_gt D1G_deriv_of_gt D2G_deriv_of_gt
  D3G_deriv_of_gt) in
theorem PG2_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt PG2 (PG3 x) x := by
  have h := (((D2G_deriv_of_gt x Hx).add ((D1G_deriv_of_gt x Hx).const_mul 2⁻¹)).add
    ((GPsi_deriv1_of_gt x Hx).const_mul 16⁻¹)).mul (Qe_deriv x)
  convert h using 1; simp only [PG3, Qe', Pi.add_apply]; ring

open TDLean.Spectral.PsiXDeriv3 (GPsi_deriv1_of_gt D1G_deriv_of_gt D2G_deriv_of_gt
  D3G_deriv_of_gt) in
theorem PG3_deriv_of_gt (x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt PG3 (PG4 x) x := by
  have h := ((((D3G_deriv_of_gt x Hx).add ((D2G_deriv_of_gt x Hx).const_mul (3 / 4))).add
    ((D1G_deriv_of_gt x Hx).const_mul (3 / 16))).add
    ((GPsi_deriv1_of_gt x Hx).const_mul 64⁻¹)).mul (Qe_deriv x)
  convert h using 1; simp only [PG4, Qe', Pi.add_apply]; ring

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG0_deriv. -/
theorem PG0_deriv (x : ℝ) (Hx : 0 ≤ x) : HasDerivAt PG0 (PG1 x) x :=
  PG0_deriv_of_gt x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG1_deriv. -/
theorem PG1_deriv (x : ℝ) (Hx : 0 ≤ x) : HasDerivAt PG1 (PG2 x) x :=
  PG1_deriv_of_gt x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG2_deriv. -/
theorem PG2_deriv (x : ℝ) (Hx : 0 ≤ x) : HasDerivAt PG2 (PG3 x) x :=
  PG2_deriv_of_gt x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG3_deriv. -/
theorem PG3_deriv (x : ℝ) (Hx : 0 ≤ x) : HasDerivAt PG3 (PG4 x) x :=
  PG3_deriv_of_gt x (by linarith)

/-! ## C. Bounds on the profile (joint with the weight; `L` does not enter) -/

/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : A0. -/
noncomputable def A0 : ℝ := B0
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : A1. -/
noncomputable def A1 : ℝ := B1 + 4⁻¹ * B0
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : A2. -/
noncomputable def A2 : ℝ := B2 + 2⁻¹ * B1 + 16⁻¹ * B0
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : A3. -/
noncomputable def A3 : ℝ := B3 + 3 / 4 * B2 + 3 / 16 * B1 + 64⁻¹ * B0
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : A4. -/
noncomputable def A4 : ℝ := B4 + B3 + 3 / 8 * B2 + 16⁻¹ * B1 + 256⁻¹ * B0

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs_prod_le. -/
theorem abs_prod_le (u v U V : ℝ) (Hu : |u| ≤ U) (Hv : |v| ≤ V) : |u * v| ≤ U * V := by
  rw [abs_mul]; exact mul_le_mul Hu Hv (abs_nonneg _) ((abs_nonneg _).trans Hu)

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs_scal_le. -/
theorem abs_scal_le (c u U : ℝ) (Hc : 0 ≤ c) (Hu : |u| ≤ U) : |c * u| ≤ c * U := by
  rw [abs_mul, abs_of_nonneg Hc]; exact mul_le_mul_of_nonneg_left Hu Hc

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs2. -/
theorem abs2 (a b A B : ℝ) (Ha : |a| ≤ A) (Hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add Ha Hb)

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs3. -/
theorem abs3 (a b c A B C : ℝ) (Ha : |a| ≤ A) (Hb : |b| ≤ B) (Hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C :=
  abs2 _ _ _ _ (abs2 a b A B Ha Hb) Hc

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs4. -/
theorem abs4 (a b c d A B C D : ℝ) (Ha : |a| ≤ A) (Hb : |b| ≤ B) (Hc : |c| ≤ C)
    (Hd : |d| ≤ D) : |a + b + c + d| ≤ A + B + C + D :=
  abs2 _ _ _ _ (abs3 a b c A B C Ha Hb Hc) Hd

/-- ORACLE: spectral-theory/IntegrandLip4.v : abs5. -/
theorem abs5 (a b c d e A B C D E : ℝ) (Ha : |a| ≤ A) (Hb : |b| ≤ B) (Hc : |c| ≤ C)
    (Hd : |d| ≤ D) (He : |e| ≤ E) : |a + b + c + d + e| ≤ A + B + C + D + E :=
  abs2 _ _ _ _ (abs4 a b c d A B C D Ha Hb Hc Hd) He

open TDLean.Spectral.PsiXDeriv3 (GPsi_Qe_bdd D1G_Qe_bdd D2G_Qe_bdd D3G_Qe_bdd D4G_Qe_bdd)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG0_bdd. -/
theorem PG0_bdd (L : ℝ) : BddOn PG0 0 L A0 := fun x hx => GPsi_Qe_bdd L x hx

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG1_bdd. -/
theorem PG1_bdd (L : ℝ) : BddOn PG1 0 L A1 := by
  intro x hx
  have H1 := D1G_Qe_bdd L x hx; have H0 := GPsi_Qe_bdd L x hx
  simp only at H1 H0
  rw [PG1, A1, Qe, show (D1G x + 4⁻¹ * GPsi x) * Real.exp (4⁻¹ * x) =
    D1G x * Real.exp (4⁻¹ * x) + 4⁻¹ * (GPsi x * Real.exp (4⁻¹ * x)) by ring]
  exact abs2 _ _ _ _ H1 (abs_scal_le _ _ _ (by norm_num) H0)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG2_bdd. -/
theorem PG2_bdd (L : ℝ) : BddOn PG2 0 L A2 := by
  intro x hx
  have H2 := D2G_Qe_bdd L x hx; have H1 := D1G_Qe_bdd L x hx; have H0 := GPsi_Qe_bdd L x hx
  simp only at H2 H1 H0
  rw [PG2, A2, Qe, show (D2G x + 2⁻¹ * D1G x + 16⁻¹ * GPsi x) * Real.exp (4⁻¹ * x) =
    D2G x * Real.exp (4⁻¹ * x) + 2⁻¹ * (D1G x * Real.exp (4⁻¹ * x))
      + 16⁻¹ * (GPsi x * Real.exp (4⁻¹ * x)) by ring]
  exact abs3 _ _ _ _ _ _ H2 (abs_scal_le _ _ _ (by norm_num) H1)
    (abs_scal_le _ _ _ (by norm_num) H0)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG3_bdd. -/
theorem PG3_bdd (L : ℝ) : BddOn PG3 0 L A3 := by
  intro x hx
  have H3 := D3G_Qe_bdd L x hx; have H2 := D2G_Qe_bdd L x hx
  have H1 := D1G_Qe_bdd L x hx; have H0 := GPsi_Qe_bdd L x hx
  simp only at H3 H2 H1 H0
  rw [PG3, A3, Qe, show (D3G x + 3 / 4 * D2G x + 3 / 16 * D1G x + 64⁻¹ * GPsi x)
      * Real.exp (4⁻¹ * x) = D3G x * Real.exp (4⁻¹ * x) + 3 / 4 * (D2G x * Real.exp (4⁻¹ * x))
      + 3 / 16 * (D1G x * Real.exp (4⁻¹ * x)) + 64⁻¹ * (GPsi x * Real.exp (4⁻¹ * x)) by ring]
  exact abs4 _ _ _ _ _ _ _ _ H3 (abs_scal_le _ _ _ (by norm_num) H2)
    (abs_scal_le _ _ _ (by norm_num) H1) (abs_scal_le _ _ _ (by norm_num) H0)

/-- ORACLE: spectral-theory/IntegrandLip4.v : PG4_bdd. -/
theorem PG4_bdd (L : ℝ) : BddOn PG4 0 L A4 := by
  intro x hx
  have H4 := D4G_Qe_bdd L x hx; have H3 := D3G_Qe_bdd L x hx; have H2 := D2G_Qe_bdd L x hx
  have H1 := D1G_Qe_bdd L x hx; have H0 := GPsi_Qe_bdd L x hx
  simp only at H4 H3 H2 H1 H0
  rw [PG4, A4, Qe, show (D4G x + D3G x + 3 / 8 * D2G x + 16⁻¹ * D1G x + 256⁻¹ * GPsi x)
      * Real.exp (4⁻¹ * x) = D4G x * Real.exp (4⁻¹ * x) + D3G x * Real.exp (4⁻¹ * x)
      + 3 / 8 * (D2G x * Real.exp (4⁻¹ * x)) + 16⁻¹ * (D1G x * Real.exp (4⁻¹ * x))
      + 256⁻¹ * (GPsi x * Real.exp (4⁻¹ * x)) by ring]
  exact abs5 _ _ _ _ _ _ _ _ _ _ H4 H3 (abs_scal_le _ _ _ (by norm_num) H2)
    (abs_scal_le _ _ _ (by norm_num) H1) (abs_scal_le _ _ _ (by norm_num) H0)

/-! ## D. The integrand's derivatives: Leibniz over `gint t = PG0 · Ct t` -/

/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : G1. -/
noncomputable def G1 (t x : ℝ) : ℝ := PG1 x * Ct t x + PG0 x * Ct' t x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : G2. -/
noncomputable def G2 (t x : ℝ) : ℝ :=
  PG2 x * Ct t x + 2 * (PG1 x * Ct' t x) + PG0 x * Ct'' t x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : G3. -/
noncomputable def G3 (t x : ℝ) : ℝ :=
  PG3 x * Ct t x + 3 * (PG2 x * Ct' t x) + 3 * (PG1 x * Ct'' t x) + PG0 x * Ct3 t x
/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : G4. -/
noncomputable def G4 (t x : ℝ) : ℝ :=
  PG4 x * Ct t x + 4 * (PG3 x * Ct' t x) + 6 * (PG2 x * Ct'' t x)
  + 4 * (PG1 x * Ct3 t x) + PG0 x * Ct4 t x

theorem gint_eq (t : ℝ) : gint t = fun x => PG0 x * Ct t x := rfl

theorem gint_deriv_1_of_gt (t x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt (gint t) (G1 t x) x :=
  (PG0_deriv_of_gt x Hx).mul (Ct_deriv t x)

theorem gint_deriv_2_of_gt (t x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt (G1 t) (G2 t x) x := by
  have h := ((PG1_deriv_of_gt x Hx).mul (Ct_deriv t x)).add
    ((PG0_deriv_of_gt x Hx).mul (Ct'_deriv t x))
  convert h using 1; simp only [G2]; ring

theorem gint_deriv_3_of_gt (t x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt (G2 t) (G3 t x) x := by
  have h := (((PG2_deriv_of_gt x Hx).mul (Ct_deriv t x)).add
    (((PG1_deriv_of_gt x Hx).mul (Ct'_deriv t x)).const_mul 2)).add
    ((PG0_deriv_of_gt x Hx).mul (Ct''_deriv t x))
  convert h using 1; simp only [G3]; ring

theorem gint_deriv_4_of_gt (t x : ℝ) (Hx : -2⁻¹ < x) : HasDerivAt (G3 t) (G4 t x) x := by
  have h := ((((PG3_deriv_of_gt x Hx).mul (Ct_deriv t x)).add
    (((PG2_deriv_of_gt x Hx).mul (Ct'_deriv t x)).const_mul 3)).add
    (((PG1_deriv_of_gt x Hx).mul (Ct''_deriv t x)).const_mul 3)).add
    ((PG0_deriv_of_gt x Hx).mul (Ct3_deriv t x))
  convert h using 1; simp only [G4]; ring

/-- ORACLE: spectral-theory/IntegrandLip4.v : gint_deriv_1. -/
theorem gint_deriv_1 (t x : ℝ) (Hx : 0 ≤ x) : HasDerivAt (gint t) (G1 t x) x :=
  gint_deriv_1_of_gt t x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : gint_deriv_2. -/
theorem gint_deriv_2 (t x : ℝ) (Hx : 0 ≤ x) : HasDerivAt (G1 t) (G2 t x) x :=
  gint_deriv_2_of_gt t x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : gint_deriv_3. -/
theorem gint_deriv_3 (t x : ℝ) (Hx : 0 ≤ x) : HasDerivAt (G2 t) (G3 t x) x :=
  gint_deriv_3_of_gt t x (by linarith)

/-- ORACLE: spectral-theory/IntegrandLip4.v : gint_deriv_4. -/
theorem gint_deriv_4 (t x : ℝ) (Hx : 0 ≤ x) : HasDerivAt (G3 t) (G4 t x) x :=
  gint_deriv_4_of_gt t x (by linarith)

/-- **`G_k t` is the `k`-th derivative of the integrand** `x ↦ ψ(eˣ) e^{x/4} cos(tx/2)`,
`k = 1, …, 4`, on `x > −1/2`. -/
theorem iteratedDeriv_gint (t x : ℝ) (Hx : -2⁻¹ < x) :
    iteratedDeriv 1 (gint t) x = G1 t x ∧ iteratedDeriv 2 (gint t) x = G2 t x
      ∧ iteratedDeriv 3 (gint t) x = G3 t x ∧ iteratedDeriv 4 (gint t) x = G4 t x := by
  have e1 : deriv (gint t) =ᶠ[𝓝 x] G1 t :=
    (lt_mem_nhds Hx).mono fun y hy => (gint_deriv_1_of_gt t y hy).deriv
  have e2 : deriv (deriv (gint t)) =ᶠ[𝓝 x] G2 t :=
    (lt_mem_nhds Hx).mono fun y hy => ((gint_deriv_2_of_gt t y hy).congr_of_eventuallyEq
      ((lt_mem_nhds hy).mono fun z hz => (gint_deriv_1_of_gt t z hz).deriv)).deriv
  have e3 : deriv (deriv (deriv (gint t))) =ᶠ[𝓝 x] G3 t :=
    (lt_mem_nhds Hx).mono fun y hy => ((gint_deriv_3_of_gt t y hy).congr_of_eventuallyEq
      ((lt_mem_nhds hy).mono fun z hz => ((gint_deriv_2_of_gt t z hz).congr_of_eventuallyEq
        ((lt_mem_nhds hz).mono fun w hw => (gint_deriv_1_of_gt t w hw).deriv)).deriv)).deriv
  have e4 : deriv (deriv (deriv (deriv (gint t)))) x = G4 t x :=
    ((gint_deriv_4_of_gt t x Hx).congr_of_eventuallyEq e3).deriv
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero,
    id]
  exact ⟨e1.eq_of_nhds, e2.eq_of_nhds, e3.eq_of_nhds, e4⟩

/-! ## E. The constant -/

/-- ORACLE (definition): spectral-theory/IntegrandLip4.v : M4fin.
`A4 + 4A3·T + 6A2·T² + 4A1·T³ + A0·T⁴`, `T = |t|/2`. -/
noncomputable def M4fin (t : ℝ) : ℝ :=
  A4 + 4 * (A3 * Tt t) + 6 * (A2 * (Tt t * Tt t))
  + 4 * (A1 * (Tt t * (Tt t * Tt t)))
  + A0 * (Tt t * (Tt t * (Tt t * Tt t)))

/-- ORACLE: spectral-theory/IntegrandLip4.v : G4_bdd. -/
theorem G4_bdd (t L : ℝ) : BddOn (G4 t) 0 L (M4fin t) := by
  intro x hx
  have P4 := PG4_bdd L x hx; have P3 := PG3_bdd L x hx; have P2 := PG2_bdd L x hx
  have P1 := PG1_bdd L x hx; have P0 := PG0_bdd L x hx
  have C0 := Ct_bdd t L x hx; have C1 := Ct'_bdd t L x hx; have C2 := Ct''_bdd t L x hx
  have C3 := Ct3_bdd t L x hx; have C4 := Ct4_bdd t L x hx
  unfold Tt at C3 C4
  rw [G4, M4fin, Tt]
  apply abs5
  · rw [← mul_one A4]; exact abs_prod_le _ _ _ _ P4 C0
  · exact abs_scal_le _ _ _ (by norm_num) (abs_prod_le _ _ _ _ P3 C1)
  · exact abs_scal_le _ _ _ (by norm_num) (abs_prod_le _ _ _ _ P2 C2)
  · exact abs_scal_le _ _ _ (by norm_num) (abs_prod_le _ _ _ _ P1 C3)
  · exact abs_prod_le _ _ _ _ P0 C4

/-- ORACLE: spectral-theory/IntegrandLip4.v : M4fin_nonneg. -/
theorem M4fin_nonneg (t : ℝ) : 0 ≤ M4fin t := by
  obtain ⟨N0, N1, N2, N3, N4⟩ := B_nonneg
  have HT : 0 ≤ Tt t := IntegrandLip.Tt_nonneg t
  unfold M4fin A0 A1 A2 A3 A4
  positivity

/-- ORACLE: spectral-theory/IntegrandLip4.v : d3gint_lip. `G3 t` is `M4fin t`-Lipschitz on
`[0, L]`, from the bound on `G4 t` by the mean value theorem. -/
theorem d3gint_lip (t L : ℝ) : LipOn (G3 t) 0 L (M4fin t) :=
  lip_of_deriv (G3 t) (G4 t) 0 L _ (fun y hy => gint_deriv_4 t y hy.1) (G4_bdd t L)

/-- `d3gint_lip` as mathlib's `LipschitzOnWith` on `Icc 0 L`. -/
theorem d3gint_lipschitzOnWith (t L : ℝ) :
    LipschitzOnWith ⟨M4fin t, M4fin_nonneg t⟩ (G3 t) (Icc 0 L) :=
  (lipOn_iff_lipschitzOnWith _ _ _ _ (M4fin_nonneg t)).1 (d3gint_lip t L)

/-! ## F. Simpson, discharged for the integrand -/

/-- `gint_simpson` for mathlib's interval integral (no integrability witness). -/
theorem gint_simpson_integral (t L c r : ℝ) (hr : 0 ≤ r) (hlo : 0 ≤ c - r)
    (hhi : c + r ≤ L) :
    |(∫ x in c - r..c + r, gint t x)
        - r / 3 * (gint t (c - r) + 4 * gint t c + gint t (c + r))|
      ≤ 2 * M4fin t * r ^ 5 / 45 :=
  SimpsonQuad.simpson_single (gint t) (G1 t) (G2 t) (G3 t) c (M4fin t) r hr (M4fin_nonneg t)
    (fun y hy => gint_deriv_1 t y (by linarith [hy.1]))
    (fun y hy => gint_deriv_2 t y (by linarith [hy.1]))
    (fun y hy => gint_deriv_3 t y (by linarith [hy.1]))
    (fun y z hy hz => d3gint_lip t L y z ⟨by linarith [hy.1], by linarith [hy.2]⟩
      ⟨by linarith [hz.1], by linarith [hz.2]⟩)

/-- ORACLE: spectral-theory/IntegrandLip4.v : gint_simpson. For every Rocq witness `prf`:
Simpson's one-panel error for the integrand is `≤ 2·M4fin t·r⁵/45` on `[0, L]`. -/
theorem gint_simpson (t L c r : ℝ) (prf : Riemann_integrable (gint t) (c - r) (c + r))
    (hr : 0 ≤ r) (hlo : 0 ≤ c - r) (hhi : c + r ≤ L) :
    |RiemannInt prf - r / 3 * (gint t (c - r) + 4 * gint t c + gint t (c + r))|
      ≤ 2 * M4fin t * r ^ 5 / 45 := by
  rw [RiemannInt_eq]; exact gint_simpson_integral t L c r hr hlo hhi

end TDLean.Spectral.IntegrandLip4
