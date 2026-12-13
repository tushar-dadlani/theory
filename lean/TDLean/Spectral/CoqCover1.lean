/-
  TDLean.Spectral.CoqCover1 -- unnamed-results wave (agAB), spectral-theory.

  The Newman cut-off layer (`NewmanCutoff.v`, `NewmanKernelCut.v`, `NewmanDeform.v`) was left
  unported by `wave_spectral_newman.md` as an artefact of Coq's global-continuity path
  integrals. Its elementary facts are ported here on `Spectral.CCutoff.psi`, so the
  dispositions can point at checked statements. They are still not used by the Lean Newman
  proof (`TDLean.PNT.NewmanBricks`).

  Tier: L1 (`propext`, `Classical.choice`, `Quot.sound`), as in `Spectral.CCutoff`.
-/
import TDLean.Spectral.CCutoff
import TDLean.Newman.Kernel
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TDLean.Spectral.CoqCover1

open TDLean.Spectral.CCutoff Filter Topology

/-! ### `NewmanCutoff.v`: the two-sided cut-off `tcut` -/

/-- ORACLE (definition): spectral-theory/NewmanCutoff.v : tcut. -/
noncomputable def tcut (R del : ℝ) (z : ℂ) : ℝ :=
  psi R (R + 1) ‖z‖ * psi (del / 2) del (-z.re)

/-- ORACLE: spectral-theory/NewmanCutoff.v : tcut_bounds -/
theorem tcut_bounds (R del : ℝ) (z : ℂ) : 0 ≤ tcut R del z ∧ tcut R del z ≤ 1 := by
  obtain ⟨a, b⟩ := psi_bounds R (R + 1) ‖z‖
  obtain ⟨c, d⟩ := psi_bounds (del / 2) del (-z.re)
  exact ⟨mul_nonneg a c, mul_le_one₀ b c d⟩

/-- ORACLE: spectral-theory/NewmanCutoff.v : tcut_one -/
theorem tcut_one {R del : ℝ} {z : ℂ} (hdel : 0 < del) (hz : ‖z‖ ≤ R)
    (hre : -(del / 2) ≤ z.re) : tcut R del z = 1 := by
  rw [tcut, psi_one (by linarith) hz, psi_one (by linarith) (by linarith), one_mul]

/-- ORACLE: spectral-theory/NewmanCutoff.v : tcut_lip -/
theorem tcut_lip (R del : ℝ) (w z : ℂ) (hdel : 0 < del) :
    |tcut R del w - tcut R del z| ≤ (1 + 2 / del) * ‖w - z‖ := by
  have hp : |psi R (R + 1) ‖w‖ - psi R (R + 1) ‖z‖| ≤ ‖w - z‖ := by
    have := psi_lip (r1 := R) (rc := R + 1) ‖w‖ ‖z‖ (by linarith)
    rw [show R + 1 - R = 1 by ring, inv_one, one_mul] at this
    exact this.trans (abs_norm_sub_norm_le w z)
  have hq : |psi (del / 2) del (-w.re) - psi (del / 2) del (-z.re)| ≤ 2 / del * ‖w - z‖ := by
    have := psi_lip (r1 := del / 2) (rc := del) (-w.re) (-z.re) (by linarith)
    rw [show del - del / 2 = del / 2 by ring, inv_div] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show -w.re - -z.re = -(w - z).re by rw [Complex.sub_re]; ring, abs_neg]
    exact Complex.abs_re_le_norm _
  have hq1 := psi_bounds (del / 2) del (-w.re)
  have hp2 := psi_bounds R (R + 1) ‖z‖
  unfold tcut
  generalize psi R (R + 1) ‖w‖ = p1 at hp ⊢
  generalize psi R (R + 1) ‖z‖ = p2 at hp hp2 ⊢
  generalize psi (del / 2) del (-w.re) = q1 at hq hq1 ⊢
  generalize psi (del / 2) del (-z.re) = q2 at hq ⊢
  have a1 : |q1| ≤ 1 := abs_le.2 ⟨by linarith [hq1.1], hq1.2⟩
  have a2 : |p2| ≤ 1 := abs_le.2 ⟨by linarith [hp2.1], hp2.2⟩
  calc |p1 * q1 - p2 * q2| = |(p1 - p2) * q1 + p2 * (q1 - q2)| := by ring_nf
    _ ≤ |p1 - p2| * |q1| + |p2| * |q1 - q2| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ‖w - z‖ * 1 + 1 * (2 / del * ‖w - z‖) :=
        add_le_add (mul_le_mul hp a1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul a2 hq (abs_nonneg _) zero_le_one)
    _ = (1 + 2 / del) * ‖w - z‖ := by ring

/-- `PtcontR` is continuity; the cut-off is continuous.
    ORACLE: spectral-theory/NewmanCutoff.v : tcut_ptcont -/
theorem tcut_continuous (R del : ℝ) (hdel : 0 < del) : Continuous (tcut R del) :=
  ((psi_lipschitzWith (by linarith : R < R + 1)).continuous.comp continuous_norm).mul
    ((psi_lipschitzWith (by linarith : del / 2 < del)).continuous.comp
      Complex.continuous_re.neg)

/-! ### `NewmanKernelCut.v`: the inner cut-off `chir` and the cut kernel `Kcut` -/

/-- ORACLE (definition): spectral-theory/NewmanKernelCut.v : chir. -/
noncomputable def chir (d : ℝ) (z : ℂ) : ℝ := 1 - psi (d / 4) (d / 2) ‖z‖

/-- ORACLE: spectral-theory/NewmanKernelCut.v : chir_bounds -/
theorem chir_bounds (d : ℝ) (z : ℂ) : 0 ≤ chir d z ∧ chir d z ≤ 1 := by
  obtain ⟨a, b⟩ := psi_bounds (d / 4) (d / 2) ‖z‖
  exact ⟨by unfold chir; linarith, by unfold chir; linarith⟩

/-- ORACLE: spectral-theory/NewmanKernelCut.v : chir_one -/
theorem chir_one {d : ℝ} {z : ℂ} (hd : 0 < d) (hz : d / 2 ≤ ‖z‖) : chir d z = 1 := by
  rw [chir, psi_zero (by linarith) hz, sub_zero]

/-- ORACLE: spectral-theory/NewmanKernelCut.v : chir_zero -/
theorem chir_zero {d : ℝ} {z : ℂ} (hd : 0 < d) (hz : ‖z‖ ≤ d / 4) : chir d z = 0 := by
  rw [chir, psi_one (by linarith) hz, sub_self]

/-- ORACLE: spectral-theory/NewmanKernelCut.v : chir_ptcont -/
theorem chir_continuous {d : ℝ} (hd : 0 < d) : Continuous (chir d) :=
  continuous_const.sub
    ((psi_lipschitzWith (by linarith : d / 4 < d / 2)).continuous.comp continuous_norm)

/-- ORACLE (definition): spectral-theory/NewmanKernelCut.v : Kcut. -/
noncomputable def Kcut (R d : ℝ) (z : ℂ) : ℂ :=
  z⁻¹ * ((chir d z : ℝ) : ℂ) + z * (((R * R)⁻¹ : ℝ) : ℂ)

/-- Away from the inner disc the cut kernel is Newman's kernel `1/z + z/R²`.
    ORACLE: spectral-theory/NewmanKernelCut.v : Kcut_eq -/
theorem Kcut_eq {R d : ℝ} {z : ℂ} (hd : 0 < d) (hz : d / 2 ≤ ‖z‖) :
    Kcut R d z = TDLean.Newman.newmanKernel R z := by
  rw [Kcut, chir_one hd hz, TDLean.Newman.newmanKernel]
  push_cast
  ring

/-- ORACLE: spectral-theory/NewmanKernelCut.v : Kcut_holo -/
theorem Kcut_holo {R d : ℝ} {z : ℂ} (hd : 0 < d) (hz : d / 2 < ‖z‖) :
    DifferentiableAt ℂ (Kcut R d) z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at hz
    linarith
  have hK : DifferentiableAt ℂ (TDLean.Newman.newmanKernel R) z :=
    (differentiableAt_inv hz0).add (differentiableAt_id.div_const _)
  refine hK.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact Kcut_eq hd (le_of_lt hw)

/-! ### `NewmanDeform.v`: the left disc and the chord parameter -/

/-- ORACLE (definition): spectral-theory/NewmanDeform.v : LeftDisk. -/
def LeftDisk (R h : ℝ) : Set ℂ := {z | ‖z‖ < R} ∩ {z | z.re < -h}

/-- ORACLE: spectral-theory/NewmanDeform.v : LeftDisk_convex -/
theorem LeftDisk_convex (R h : ℝ) : Convex ℝ (LeftDisk R h) := by
  have hb : {z : ℂ | ‖z‖ < R} = Metric.ball 0 R := by ext z; simp
  rw [LeftDisk, hb]
  exact (convex_ball 0 R).inter (convex_halfSpace_lt Complex.reLm.isLinear (-h))

/-- ORACLE: spectral-theory/NewmanDeform.v : LeftDisk_open -/
theorem LeftDisk_open (R h : ℝ) : IsOpen (LeftDisk R h) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The chord's distance `d` from the imaginary axis is at most the radius.
    ORACLE: spectral-theory/NewmanDeform.v : d_le_Rr -/
theorem d_le_Rr {R d α : ℝ} (hR : 0 < R) (hchord : R * Real.cos α = -d) : d ≤ R := by
  nlinarith [Real.neg_one_le_cos α]

end TDLean.Spectral.CoqCover1
