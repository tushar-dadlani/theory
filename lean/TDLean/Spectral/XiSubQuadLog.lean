/-
  TDLean.Spectral.XiSubQuadLog

  ORACLE: spectral-theory/XiSubQuadLog.v

  WHAT THE ROCQ FILE PROVES. `SubQuadLog Hglob`, hence the Hadamard factorisation of `ξ`
  given `ZeroEnumG ρ Gseq` and `Hlow`:
  * `msh t = max t 0 + Rbase` and `Rbase_ge`, `msh_ge`, `msh_mono`, `msh_id`;
  * the majorant `Mf t = log 4 + Lxi (4 msh t) + Cu · msh t · log² (msh t)` with `Cu_nonneg`,
    `Mf_mono`, `Mf_subquad` (`Mf = o(r²)`), `Mf_dominates` (`log ‖Hglob z‖ ≤ Mf ‖z‖`, from
    `XiHDiskBound.xi_H_disk_bound` at `r = ‖z‖ + Rbase` and `XiBubBound.negLBexp_bound`);
  * `xi_subquadlog : SubQuadLog Hglob`;
  * `xi_hadamard_final : ∃ A b, A ≠ 0 ∧ ∀ z, ξ z = A e^{bz} · Pinf z`.
  All 11 results and the definitions `msh`, `Mf` are ported with their names, by the Rocq
  route (`XiLxiMajor.Lxi_le` gives the `Lxi` piece the bound `|log M0| + 40 r log² r`).

  FINDINGS. All true as stated, none vacuous. The Rocq header's "still hypothetical:
  ZeroEnumG" is discharged in `XiGreedyEnum.xi_zero_enumG_exists`; see
  `XiHadamardUncond.xi_hadamard_unconditional`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHDiskBound
import TDLean.Spectral.XiHadamardOrderOne
import TDLean.Spectral.XiBubBound
import TDLean.Spectral.XiLxiMajor
import TDLean.Spectral.RSubQuad

namespace TDLean.Spectral.XiSubQuadLog

open Real
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiLnBound (Lxi)
open TDLean.Spectral.XiHgrow (M0 agrow agrow_nonneg)
open TDLean.Spectral.XiBubBound (Rbase Cu negLBexp_bound)
open TDLean.Spectral.XiLxiMajor (ln_ge1 ln_scal_le Lxi_mono)
open TDLean.Spectral.RSubQuad (SubQuad SubQuad_plus SubQuad_const SubQuad_le SubQuad_scal
  SubQuad_rln2)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.XiHadamardLocal (Pinf)
open TDLean.Spectral.XiHadamardGlue (Hglob)

/-- ORACLE (definition): spectral-theory/XiSubQuadLog.v : msh. `max t 0 + Rbase`. -/
noncomputable def msh (t : ℝ) : ℝ := max t 0 + Rbase

/-- ORACLE: spectral-theory/XiSubQuadLog.v : Rbase_ge. -/
theorem Rbase_ge : 2700 ≤ Rbase := by
  unfold Rbase; linarith [abs_nonneg (Real.log M0)]

/-- ORACLE: spectral-theory/XiSubQuadLog.v : msh_ge. -/
theorem msh_ge (t : ℝ) : Rbase ≤ msh t := by
  unfold msh; linarith [le_max_right t 0]

/-- ORACLE: spectral-theory/XiSubQuadLog.v : msh_mono. -/
theorem msh_mono (a b : ℝ) (hab : a ≤ b) : msh a ≤ msh b := by
  unfold msh; linarith [max_le_max hab (le_refl (0 : ℝ))]

/-- ORACLE: spectral-theory/XiSubQuadLog.v : msh_id. -/
theorem msh_id (t : ℝ) (ht : 0 ≤ t) : msh t = t + Rbase := by
  unfold msh; rw [max_eq_left ht]

/-- ORACLE (definition): spectral-theory/XiSubQuadLog.v : Mf. The majorant of `log ‖Hglob‖`. -/
noncomputable def Mf (t : ℝ) : ℝ :=
  Real.log 4 + Lxi (4 * msh t) + Cu * (msh t * Real.log (msh t) ^ 2)

/-- ORACLE: spectral-theory/XiSubQuadLog.v : Cu_nonneg. -/
theorem Cu_nonneg : 0 ≤ Cu := by
  unfold Cu; linarith [abs_nonneg (Real.log M0), agrow_nonneg]

/-! ## A. `Mf` is monotone -/

/-- ORACLE: spectral-theory/XiSubQuadLog.v : Mf_mono. -/
theorem Mf_mono (a b : ℝ) (hab : a ≤ b) : Mf a ≤ Mf b := by
  unfold Mf
  have hR := Rbase_ge
  have ha := msh_ge a
  have hm := msh_mono a b hab
  have hCu := Cu_nonneg
  have h1 : Lxi (4 * msh a) ≤ Lxi (4 * msh b) := Lxi_mono _ _ (by linarith) (by linarith)
  have hlna : 1 ≤ Real.log (msh a) := ln_ge1 _ (by linarith)
  have hlnb : Real.log (msh a) ≤ Real.log (msh b) := Real.log_le_log (by linarith) hm
  have hsq : Real.log (msh a) ^ 2 ≤ Real.log (msh b) ^ 2 := by nlinarith
  have h2 : msh a * Real.log (msh a) ^ 2 ≤ msh b * Real.log (msh b) ^ 2 :=
    mul_le_mul hm hsq (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hCu
  linarith

/-! ## B. `Mf` is `o(r²)` -/

/-- ORACLE: spectral-theory/XiSubQuadLog.v : Mf_subquad. -/
theorem Mf_subquad : SubQuad Mf := by
  have hg : SubQuad fun r => (Real.log 4 + |Real.log M0|) + (40 + 8 * Cu) * (r * Real.log r ^ 2) :=
    SubQuad_plus _ _ (SubQuad_const _)
      (SubQuad_scal _ _ (by linarith [Cu_nonneg]) SubQuad_rln2)
  refine SubQuad_le Mf _ hg ⟨Rbase, fun r hr => ?_⟩
  have hRb := Rbase_ge
  have hCu := Cu_nonneg
  have hr0 : 0 ≤ r := by linarith
  have hm : msh r = r + Rbase := msh_id r hr0
  have hlnr : 1 ≤ Real.log r := ln_ge1 r (by linarith)
  -- the Lxi piece
  have hL := XiLxiMajor.Lxi_le (4 * (r + Rbase)) (by linarith)
  have hln8 : Real.log (4 * (r + Rbase)) ≤ 2 * Real.log r :=
    (Real.log_le_log (by linarith) (by linarith : 4 * (r + Rbase) ≤ 8 * r)).trans
      (ln_scal_le 8 r (by norm_num) (by linarith))
  have hln0 : 0 ≤ Real.log (4 * (r + Rbase)) := Real.log_nonneg (by linarith)
  have hpr : 4 * (r + Rbase) * Real.log (4 * (r + Rbase)) ≤ 8 * r * (2 * Real.log r) :=
    mul_le_mul (by linarith) hln8 hln0 (by linarith)
  have hs1 : Real.log r ≤ r * Real.log r ^ 2 := by nlinarith
  have hs2 : r * Real.log r ≤ r * Real.log r ^ 2 := by nlinarith
  have hM0 := le_abs_self (Real.log M0)
  -- the r log² r piece
  have hln2 : Real.log (r + Rbase) ≤ 2 * Real.log r :=
    (Real.log_le_log (by linarith) (by linarith : r + Rbase ≤ 2 * r)).trans
      (ln_scal_le 2 r (by norm_num) (by linarith))
  have hln0' : 0 ≤ Real.log (r + Rbase) := Real.log_nonneg (by linarith)
  have hsq : Real.log (r + Rbase) ^ 2 ≤ 4 * Real.log r ^ 2 := by nlinarith
  have hpr2 : (r + Rbase) * Real.log (r + Rbase) ^ 2 ≤ 2 * r * (4 * Real.log r ^ 2) :=
    mul_le_mul (by linarith) hsq (by positivity) (by linarith)
  have hfin := mul_le_mul_of_nonneg_left hpr2 hCu
  change Mf r ≤ _
  unfold Mf
  rw [hm]
  linarith

section Final

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-! ## C. `Mf` dominates `log ‖Hglob‖` -/

/-- ORACLE: spectral-theory/XiSubQuadLog.v : Mf_dominates. -/
theorem Mf_dominates (z : ℂ) : Real.log ‖Hglob rho Gseq HZ Hlow z‖ ≤ Mf ‖z‖ := by
  have hRb := Rbase_ge
  have hz0 := norm_nonneg z
  set r := ‖z‖ + Rbase with hrdef
  obtain ⟨rr, del, K, hlo, hhi, hd0, hdr, hdb, hK1, hK2, hbd⟩ :=
    XiHDiskBound.xi_H_disk_bound rho Gseq HZ Hlow r (by linarith)
  have hln := hbd z (by linarith)
  have hL : Lxi rr ≤ Lxi (4 * r) := Lxi_mono _ _ (by linarith) hhi
  have hU := negLBexp_bound r rr del K (by linarith) hlo hhi hd0 hdr hdb hK1 hK2
  unfold Mf
  rw [msh_id ‖z‖ hz0, ← hrdef]
  linarith

/-- ORACLE: spectral-theory/XiSubQuadLog.v : xi_subquadlog. -/
theorem xi_subquadlog : COrderOne.SubQuadLog (Hglob rho Gseq HZ Hlow) :=
  ⟨Mf, Mf_mono, Mf_dominates rho Gseq HZ Hlow, Mf_subquad⟩

/-! ## D. The factorisation, no longer conditional on `SubQuadLog` -/

/-- ORACLE: spectral-theory/XiSubQuadLog.v : xi_hadamard_final. -/
theorem xi_hadamard_final :
    ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, XiC z = A * Complex.exp (b * z) * Pinf rho Gseq HZ Hlow z :=
  XiHadamardOrderOne.xi_hadamard_factor rho Gseq HZ Hlow (xi_subquadlog rho Gseq HZ Hlow)

end Final

end TDLean.Spectral.XiSubQuadLog
