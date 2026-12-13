/-
  TDLean.Spectral.XiHadamardGlue

  ORACLE: spectral-theory/XiHadamardGlue.v

  WHAT THE ROCQ FILE PROVES. In a section with `ZeroEnumG ρ Gseq` and `Hlow : ∀ n, 1 ≤ ‖ρₙ‖`:
  one cofactor `Hglob` on all of `ℂ`, defined outright as
  `Hglob z = Hcof (Mz z) z · (TM (Mz z) z)⁻¹` with the truncation `Mz z = Msel (‖z‖ + 1)`
  (`XiTMSelect.Msel`), and
  * `TM_Mz_ne0`, `TM_up_ne0` (raising the truncation keeps the tail test);
  * `Hglob_fixed` (near `z0`, `Hglob` is the fixed-truncation function `Hval (Msel (‖z0‖ + 2))`,
    by `XiHcofCoh.Hcof_TM_indep`);
  * `Hglob_holo` (entire), `Hglob_ne0` (zero-free), `Hglob_id` (`ξ z = Hglob z · Pinf z`), and
    the bundle `xi_hadamard_global`.
  All 7 results and the 3 definitions `Mz`, `Hval`, `Hglob` are ported with their names.

  BEYOND ROCQ. `Hglob_eq_exp`: Rocq's `Hglob` IS Hadamard's cofactor `e^{A+Bz}`
  (`XiHcofCoh.Hcof_TM_eq_exp`), where `ξ = e^{A+Bz} · hadProd ρ` (`XiProdFactor.xi_hadamard`).
  `XiHadamardLocal.xi_hadamard_global` (a different declaration with the same short name, in
  its own namespace) states the existence of such a cofactor; this file builds Rocq's specific
  one.

  FINDINGS. All true as stated, none vacuous (`XiGreedyEnum.xi_zero_enumG_exists`,
  `XiHadamardUncond.enumG_Hlow`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardLocal

namespace TDLean.Spectral.XiHadamardGlue

open Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHadamardProd (Efac hadProd)
open TDLean.Spectral.XiHcof (ZeroEnumG Hcof Hcof_id)
open TDLean.Spectral.XiTailProd (Ttl)
open TDLean.Spectral.XiTMHolo (TM)
open TDLean.Spectral.XiTMSelect (Msel u0)
open TDLean.Spectral.XiHadamardProd (KR)
open TDLean.Spectral.XiHadamardLocal (HE Pinf Pinf_split Pinf_eq_hadProd)

section Glue

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE (definition): spectral-theory/XiHadamardGlue.v : Mz.
The truncation attached to a point: `Msel (‖z‖ + 1)`. -/
noncomputable def Mz (z : ℂ) : ℕ := Msel rho (‖z‖ + 1)

/-- ORACLE (definition): spectral-theory/XiHadamardGlue.v : Hval.
`Hcof M z · (TM M z)⁻¹`. -/
noncomputable def Hval (M : ℕ) (z : ℂ) : ℂ :=
  Hcof rho Gseq M z * (TM rho (HE rho Gseq HZ) Hlow M z)⁻¹

/-- ORACLE (definition): spectral-theory/XiHadamardGlue.v : Hglob.
The global cofactor: `Hval (Mz z) z`. -/
noncomputable def Hglob (z : ℂ) : ℂ := Hval rho Gseq HZ Hlow (Mz rho z) z

/-- ORACLE: spectral-theory/XiHadamardGlue.v : TM_Mz_ne0. -/
theorem TM_Mz_ne0 (z : ℂ) : TM rho (HE rho Gseq HZ) Hlow (Mz rho z) z ≠ 0 :=
  XiTMSelect.TM_Msel_ne0 rho (HE rho Gseq HZ) Hlow _ (by positivity) z (by linarith)

/-- ORACLE: spectral-theory/XiHadamardGlue.v : TM_up_ne0. -/
theorem TM_up_ne0 (r : ℝ) (M : ℕ) (hr : 0 < r) (hsm : KR r * Ttl rho M < u0) (N : ℕ)
    (hMN : M ≤ N) (z : ℂ) (hz : ‖z‖ < r) : TM rho (HE rho Gseq HZ) Hlow N z ≠ 0 := by
  refine XiTMSelect.TM_ne0_disk rho (HE rho Gseq HZ) Hlow r hr N ?_ z hz
  have hd := XiTailProd.Ttl_decr rho Hlow M N hMN
  have hK := XiTMSelect.KR_pos r hr
  nlinarith

/-- ORACLE: spectral-theory/XiHadamardGlue.v : Hglob_fixed.
Near `z0`, `Hglob` is the fixed-truncation function `Hval (Msel (‖z0‖ + 2))`. -/
theorem Hglob_fixed (z0 z : ℂ) (hz : ‖z - z0‖ < 1) :
    Hglob rho Gseq HZ Hlow z = Hval rho Gseq HZ Hlow (Msel rho (‖z0‖ + 2)) z := by
  have hb : ‖z‖ < ‖z0‖ + 2 := by
    have := norm_le_norm_add_norm_sub' z z0
    linarith
  exact XiHcofCoh.Hcof_TM_indep rho (HE rho Gseq HZ) Hlow Gseq HZ _ _ z
    (TM_Mz_ne0 rho Gseq HZ Hlow z)
    (XiTMSelect.TM_Msel_ne0 rho (HE rho Gseq HZ) Hlow _ (by positivity) z hb)

/-- ORACLE: spectral-theory/XiHadamardGlue.v : Hglob_holo. `Hglob` is entire. -/
theorem Hglob_holo (z0 : ℂ) : ∃ d, HasDerivAt (Hglob rho Gseq HZ Hlow) d z0 := by
  set M := Msel rho (‖z0‖ + 2)
  have hne : TM rho (HE rho Gseq HZ) Hlow M z0 ≠ 0 :=
    XiTMSelect.TM_Msel_ne0 rho (HE rho Gseq HZ) Hlow _ (by positivity) z0 (by linarith)
  have hd : DifferentiableAt ℂ (Hval rho Gseq HZ Hlow M) z0 :=
    (XiHcof.Hcof_differentiable rho Gseq HZ M z0).mul
      ((XiTMHolo.TM_differentiable rho (HE rho Gseq HZ) Hlow M z0).inv hne)
  have hev : Hglob rho Gseq HZ Hlow =ᶠ[𝓝 z0] Hval rho Gseq HZ Hlow M := by
    filter_upwards [Metric.ball_mem_nhds z0 one_pos] with z hz
    exact Hglob_fixed rho Gseq HZ Hlow z0 z (by simpa [dist_eq_norm] using hz)
  exact ⟨_, (hd.congr_of_eventuallyEq hev).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiHadamardGlue.v : Hglob_ne0. `Hglob` is zero-free. -/
theorem Hglob_ne0 (z : ℂ) : Hglob rho Gseq HZ Hlow z ≠ 0 := by
  set r := ‖z‖ + 1 with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨N0, HN0⟩ := XiHcof.Hcof_ne0 rho Gseq HZ r hr
  set N := max (Mz rho z) N0
  have hTN : TM rho (HE rho Gseq HZ) Hlow N z ≠ 0 :=
    TM_up_ne0 rho Gseq HZ Hlow r (Mz rho z) hr
      (XiTMSelect.Msel_spec rho (HE rho Gseq HZ) Hlow r hr) N (le_max_left _ _) z
      (by rw [hrdef]; linarith)
  have heq : Hglob rho Gseq HZ Hlow z = Hval rho Gseq HZ Hlow N z :=
    XiHcofCoh.Hcof_TM_indep rho (HE rho Gseq HZ) Hlow Gseq HZ _ _ z
      (TM_Mz_ne0 rho Gseq HZ Hlow z) hTN
  rw [heq]
  exact mul_ne_zero (HN0 N (le_max_right _ _) z (by rw [hrdef]; linarith)) (inv_ne_zero hTN)

/-- ORACLE: spectral-theory/XiHadamardGlue.v : Hglob_id. `ξ z = Hglob z · Pinf z`. -/
theorem Hglob_id (z : ℂ) : XiC z = Hglob rho Gseq HZ Hlow z * Pinf rho Gseq HZ Hlow z := by
  have hne := TM_Mz_ne0 rho Gseq HZ Hlow z
  rw [Pinf_split rho Gseq HZ Hlow (Mz rho z) z, Hcof_id rho Gseq HZ (Mz rho z) z]
  simp only [Hglob, Hval]
  field_simp

/-- ORACLE: spectral-theory/XiHadamardGlue.v : xi_hadamard_global. -/
theorem xi_hadamard_global :
    (∀ z, ∃ d, HasDerivAt (Hglob rho Gseq HZ Hlow) d z) ∧
      (∀ z, Hglob rho Gseq HZ Hlow z ≠ 0) ∧
      ∀ z, XiC z = Hglob rho Gseq HZ Hlow z * Pinf rho Gseq HZ Hlow z :=
  ⟨Hglob_holo rho Gseq HZ Hlow, Hglob_ne0 rho Gseq HZ Hlow, Hglob_id rho Gseq HZ Hlow⟩

/-- `Hglob` is entire (mathlib form). -/
theorem Hglob_differentiable : Differentiable ℂ (Hglob rho Gseq HZ Hlow) := fun z =>
  (Hglob_holo rho Gseq HZ Hlow z).choose_spec.differentiableAt

/-! ## Beyond Rocq: `Hglob` is Hadamard's cofactor -/

/-- **`Hglob z = e^{A+Bz}`**, with `ξ = e^{A+Bz} · hadProd ρ`. -/
theorem Hglob_eq_exp : ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
    ∀ z, Hglob rho Gseq HZ Hlow z = Complex.exp (A + B * z) := by
  obtain ⟨A, B, hAB, h⟩ := XiHcofCoh.Hcof_TM_eq_exp rho (HE rho Gseq HZ) Hlow Gseq HZ
  exact ⟨A, B, hAB, fun z => h _ z (TM_Mz_ne0 rho Gseq HZ Hlow z)⟩

end Glue

end TDLean.Spectral.XiHadamardGlue
