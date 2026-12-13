/-
  TDLean.Spectral.XiHDiskBound

  ORACLE: spectral-theory/XiHDiskBound.v

  WHAT THE ROCQ FILE PROVES. For the global cofactor `Hglob` of `XiHadamardGlue`:
  * `Hg_ptcont`;
  * `xi_H_disk_bound`: for every `r ≥ 8` there are `rr ∈ [2r, 4r]`, `del`, `K` (with the
    constraints `XiProdLower.xi_prod_lower_circle` produces) such that
    `log ‖Hglob z‖ ≤ log 4 + Lxi rr − LBexp rr del K` for EVERY `‖z‖ ≤ r`.
    On the zero-avoiding circle `‖w‖ = rr`: `‖Hglob w‖ · e^{LBexp} ≤ ‖Hglob w‖ ‖Pinf w‖ = ‖ξ w‖
    ≤ XiM rr`; carried inward by `CCauchyEstimate.disk_value_bound`, then `XiM_ln_bound`.
  Both results are ported with their names, by the Rocq route.

  FINDINGS. True as stated, none vacuous. The bound is far from sharp: `Hglob = e^{A+Bz}`
  (`XiHadamardGlue.Hglob_eq_exp`), so `log ‖Hglob z‖ = O(r)`; the point of the Rocq chain is to
  get `o(r²)` without knowing that. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardGlue
import TDLean.Spectral.XiProdLower
import TDLean.Spectral.XiLnBound
import TDLean.Spectral.CCauchyEstimate

namespace TDLean.Spectral.XiHDiskBound

open Filter Topology
open TDLean.Spectral.CPathIntegral (arc)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.XiZeroDensity (Bxi)
open TDLean.Spectral.XiLnBound (Lxi)
open TDLean.Spectral.XiProdLower (LBexp)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.XiHadamardLocal (HE Pinf Pinf_spec)
open TDLean.Spectral.XiHadamardGlue (Hglob Hglob_holo Hglob_ne0 Hglob_id)

section HBound

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE: spectral-theory/XiHDiskBound.v : Hg_ptcont. -/
theorem Hg_ptcont : ptcont (Hglob rho Gseq HZ Hlow) :=
  (ptcont_iff _).2 (XiHadamardGlue.Hglob_differentiable rho Gseq HZ Hlow).continuous

/-- ORACLE: spectral-theory/XiHDiskBound.v : xi_H_disk_bound.
`log ‖Hglob z‖ ≤ log 4 + Lxi rr − LBexp rr del K` on the whole disc `‖z‖ ≤ r`. -/
theorem xi_H_disk_bound (r : ℝ) (hr : 8 ≤ r) :
    ∃ (rr del : ℝ) (K : ℕ), 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ 0 < del ∧ del ≤ r ∧
      r / (Bxi (80 * r) + 1) ≤ del ∧ 10 * rr ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 20 * rr ∧
      ∀ z : ℂ, ‖z‖ ≤ r →
        Real.log ‖Hglob rho Gseq HZ Hlow z‖ ≤ Real.log 4 + Lxi rr - LBexp rr del K := by
  obtain ⟨rr, del, K, hlo, hhi, hd0, hdr, hdb, hK1, hK2, hlb⟩ :=
    XiProdLower.xi_prod_lower_circle rho (HE rho Gseq HZ) Hlow r (by linarith)
  refine ⟨rr, del, K, hlo, hhi, hd0, hdr, hdb, hK1, hK2, fun z hz => ?_⟩
  have hRr : 0 < rr := by linarith
  have hXM : 0 < XiM rr := XiZeroDensity.XiM_pos rr hRr.le
  set B := XiM rr * Real.exp (-LBexp rr del K) with hBdef
  have hB : 0 < B := mul_pos hXM (Real.exp_pos _)
  -- the circle bound
  have hcirc : ∀ w : ℂ, ‖w‖ = rr → ‖Hglob rho Gseq HZ Hlow w‖ ≤ B := by
    intro w hw
    have hP := hlb w hw _ (Pinf_spec rho Gseq HZ Hlow w)
    have hxi : ‖XiC w‖ ≤ XiM rr := by
      have := XiGrowthBound.XiC_growth w
      rw [hw] at this
      exact this
    have hfac : ‖XiC w‖ = ‖Hglob rho Gseq HZ Hlow w‖ * ‖Pinf rho Gseq HZ Hlow w‖ := by
      rw [Hglob_id rho Gseq HZ Hlow w, norm_mul]
    have hstep : ‖Hglob rho Gseq HZ Hlow w‖ * Real.exp (LBexp rr del K) ≤ XiM rr :=
      (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans (hfac ▸ hxi)
    rw [hBdef, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hstep
  -- carried inward
  have hdisk : ‖Hglob rho Gseq HZ Hlow z‖ ≤ 4 * B :=
    CCauchyEstimate.disk_value_bound _ rr B z hRr (Hg_ptcont rho Gseq HZ Hlow)
      (fun u => hcirc _ (XiZeroCount.norm_arc rr u hRr.le)) (by linarith)
      (fun w _ => Hglob_holo rho Gseq HZ Hlow w)
  -- logarithms
  have hne : 0 < ‖Hglob rho Gseq HZ Hlow z‖ := norm_pos_iff.2 (Hglob_ne0 rho Gseq HZ Hlow z)
  have hln := XiLnBound.XiM_ln_bound rr (by linarith)
  calc Real.log ‖Hglob rho Gseq HZ Hlow z‖ ≤ Real.log (4 * B) := Real.log_le_log hne hdisk
    _ = Real.log 4 + Real.log (XiM rr) - LBexp rr del K := by
      rw [hBdef, Real.log_mul (by norm_num) hB.ne', Real.log_mul hXM.ne' (Real.exp_pos _).ne',
        Real.log_exp]; ring
    _ ≤ Real.log 4 + Lxi rr - LBexp rr del K := by linarith

end HBound

end TDLean.Spectral.XiHDiskBound
