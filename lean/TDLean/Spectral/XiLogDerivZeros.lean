/-
  TDLean.Spectral.XiLogDerivZeros

  ORACLE: spectral-theory/XiLogDerivZeros.v

  WHAT THE ROCQ FILE PROVES. With `ZeroEnumG ρ Gseq`, `Hlow`, the tail products
  `T_M = XiTMHolo.TM M` and their derivatives `Td M = CDerivGlobal.Fderiv (T_M)`:
  * `CUn_cv_mod_le` (a limit of a sequence bounded in modulus is bounded);
  * `Tf_holo`, `Td_spec`, `Td_holo`, `Td_cc`;
  * `Tdev_le`: `‖T_M z − 1‖ ≤ exp (KR Rr · Ttl M) − 1` on `‖z‖ ≤ Rr`;
  * `Td_bound`: `‖Td M z‖ ≤ 8 (exp (KR Rr · Ttl M) − 1)/Rr` on `‖z‖ ≤ Rr/2` (Cauchy estimate
    applied to the DEVIATION `T_M − 1`);
  * `Pinf_logderiv`: off the zeros, the partial traces `Σ_{n ≤ N} (1/(z − ρₙ) + 1/ρₙ)` converge
    to `P'(z)/P(z)`, `P = Pinf`;
  * `Hg_holo`, `Hg_ptc`, and `xi_logderiv_zeros`: off the zeros,
    `ξ'/ξ (z) − Hglob'/Hglob (z) = Σₙ (1/(z − ρₙ) + 1/ρₙ)` (as a limit of partial sums).
  All 11 results are ported with their names. `Pinf_logderiv` is proved through
  `CSpecDet.hadProd_logDeriv` (locally uniform convergence of the products, mathlib) rather than
  Rocq's truncation identity; `Tdev_le` and `Td_bound` are ported by the Rocq route.

  FINDINGS. All true as stated, none vacuous. As the Rocq header says, no `SubQuadLog` is used;
  with it, `Hglob'/Hglob` is the constant `B` (`XiLogDerivUncond.xi_logderiv_const`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardOrderOne
import TDLean.Spectral.CSpecDet
import TDLean.Spectral.CCauchyEstimate

namespace TDLean.Spectral.XiLogDerivZeros

open Filter Topology
open TDLean.Spectral.CSegInt (CcontC CcontC_of_continuous)
open TDLean.Spectral.CPathIntegral (arc)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.CSeries (Cpsum)
open TDLean.Spectral.CSpecDet (lterm)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHadamardProd (Efac hadProd KR)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.XiTailProd (Ttl rsh)
open TDLean.Spectral.XiTMHolo (TM)
open TDLean.Spectral.XiHadamardLocal (HE Pinf Pinf_eq_hadProd Pinf_eq_zero_iff)
open TDLean.Spectral.XiHadamardGlue (Hglob Hglob_holo Hglob_ne0 Hglob_id Hglob_differentiable)
open TDLean.Spectral.CDerivGlobal (Fderiv)

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : CUn_cv_mod_le. -/
theorem CUn_cv_mod_le (u : ℕ → ℂ) (l : ℂ) (c : ℝ) (N0 : ℕ) (hcv : Tendsto u atTop (𝓝 l))
    (hb : ∀ n, N0 ≤ n → ‖u n‖ ≤ c) : ‖l‖ ≤ c :=
  le_of_tendsto hcv.norm (eventually_atTop.2 ⟨N0, hb⟩)

section LogDeriv

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Tf_holo. -/
theorem Tf_holo (M : ℕ) (z : ℂ) : ∃ d, HasDerivAt (TM rho (HE rho Gseq HZ) Hlow M) d z :=
  XiTMHolo.TM_holo rho (HE rho Gseq HZ) Hlow M z

theorem Tf_ptc (M : ℕ) : ptcont (TM rho (HE rho Gseq HZ) Hlow M) :=
  (ptcont_iff _).2 (XiTMHolo.TM_differentiable rho (HE rho Gseq HZ) Hlow M).continuous

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Td_spec. -/
theorem Td_spec (M : ℕ) (z : ℂ) :
    HasDerivAt (TM rho (HE rho Gseq HZ) Hlow M) (Fderiv (TM rho (HE rho Gseq HZ) Hlow M) z) z :=
  CDerivGlobal.Fderiv_spec (Tf_ptc rho Gseq HZ Hlow M) (Tf_holo rho Gseq HZ Hlow M) z

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Td_holo. -/
theorem Td_holo (M : ℕ) (z : ℂ) :
    ∃ d, HasDerivAt (Fderiv (TM rho (HE rho Gseq HZ) Hlow M)) d z :=
  CDerivGlobal.Fderiv_holo (Tf_ptc rho Gseq HZ Hlow M) (Tf_holo rho Gseq HZ Hlow M) z

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Td_cc. -/
theorem Td_cc (M : ℕ) : CcontC (Fderiv (TM rho (HE rho Gseq HZ) Hlow M)) :=
  CcontC_of_continuous (CDerivGlobal.differentiable_Fderiv
    (XiTMHolo.TM_differentiable rho (HE rho Gseq HZ) Hlow M)).continuous

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Tdev_le.
The tail's deviation from `1` is uniformly small on the disc. -/
theorem Tdev_le (Rr : ℝ) (hR : 0 < Rr) (M : ℕ) (z : ℂ) (hz : ‖z‖ ≤ Rr) :
    ‖TM rho (HE rho Gseq HZ) Hlow M z - 1‖ ≤ Real.exp (KR Rr * Ttl rho M) - 1 :=
  CUn_cv_mod_le _ _ _ 0 ((XiTMHolo.TM_spec rho (HE rho Gseq HZ) Hlow M z).sub_const 1)
    fun n _ => XiTailProd.tail_prod_near1 rho (HE rho Gseq HZ) Hlow Rr hR M z hz n

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Td_bound.
`‖T_M'(z)‖ ≤ 8 (exp (KR Rr · Ttl M) − 1)/Rr` on `‖z‖ ≤ Rr/2`. -/
theorem Td_bound (Rr : ℝ) (hR : 0 < Rr) (M : ℕ) (z : ℂ) (hz : ‖z‖ ≤ Rr / 2) :
    ‖Fderiv (TM rho (HE rho Gseq HZ) Hlow M) z‖ ≤ 8 * (Real.exp (KR Rr * Ttl rho M) - 1) / Rr := by
  set T := TM rho (HE rho Gseq HZ) Hlow M
  have hGd : ∀ w, HasDerivAt (fun w' => T w' - 1) (Fderiv T w) w := fun w =>
    (Td_spec rho Gseq HZ Hlow M w).sub_const 1
  have hGptc : ptcont fun w => T w - 1 :=
    (ptcont_iff _).2 ((XiTMHolo.TM_differentiable rho (HE rho Gseq HZ) Hlow M).continuous.sub
      continuous_const)
  exact CCauchyEstimate.disk_deriv_bound (fun w => T w - 1) Rr _ z hR hGptc
    (fun u => Tdev_le rho Gseq HZ Hlow Rr hR M _ (XiZeroCount.norm_arc Rr u hR.le).le) hz
    (Fderiv T) hGd (Td_holo rho Gseq HZ Hlow M) (Td_cc rho Gseq HZ Hlow M)

/-! ## The trace -/

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Pinf_logderiv.
Off the zeros, `Σ_{n ≤ N} (1/(z − ρₙ) + 1/ρₙ) → P'(z)/P(z)`. -/
theorem Pinf_logderiv (z : ℂ) (hz : ∀ n, z ≠ rho n) :
    ∃ d, HasDerivAt (Pinf rho Gseq HZ Hlow) d z ∧
      Tendsto (Cpsum (lterm rho z)) atTop (𝓝 (d * (Pinf rho Gseq HZ Hlow z)⁻¹)) := by
  have hs := XiHadamardProd.zeroEnum_hadSeq (HE rho Gseq HZ)
  have hd := XiHadamardProd.hadProd_differentiable hs
  refine ⟨deriv (hadProd rho) z, ?_, ?_⟩
  · rw [Pinf_eq_hadProd]; exact (hd z).hasDerivAt
  · have := CSpecDet.hadProd_logDeriv hs hz
    rw [logDeriv_apply, div_eq_mul_inv] at this
    rw [Pinf_eq_hadProd]
    exact this

/-! ## The payoff: `ξ'/ξ` as a sum over zeros, with no `SubQuadLog` -/

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Hg_holo. -/
theorem Hg_holo (z : ℂ) : ∃ d, HasDerivAt (Hglob rho Gseq HZ Hlow) d z :=
  Hglob_holo rho Gseq HZ Hlow z

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : Hg_ptc. -/
theorem Hg_ptc : ptcont (Hglob rho Gseq HZ Hlow) :=
  (ptcont_iff _).2 (Hglob_differentiable rho Gseq HZ Hlow).continuous

/-- ORACLE: spectral-theory/XiLogDerivZeros.v : xi_logderiv_zeros.
Off the zeros, `Σ_{n ≤ N} (1/(z − ρₙ) + 1/ρₙ) → ξ'(z)/ξ(z) − Hglob'(z)/Hglob(z)`. -/
theorem xi_logderiv_zeros (z : ℂ) (hz : ∀ n, z ≠ rho n) :
    ∃ dxi, HasDerivAt XiC dxi z ∧
      Tendsto (Cpsum (lterm rho z)) atTop
        (𝓝 (dxi * (XiC z)⁻¹ -
          Fderiv (Hglob rho Gseq HZ Hlow) z * (Hglob rho Gseq HZ Hlow z)⁻¹)) := by
  obtain ⟨dP, hdP, hcv⟩ := Pinf_logderiv rho Gseq HZ Hlow z hz
  have hHne := Hglob_ne0 rho Gseq HZ Hlow z
  have hPne : Pinf rho Gseq HZ Hlow z ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (Pinf_eq_zero_iff rho Gseq HZ Hlow z).1 h0
    exact hz n hn.symm
  have hxi : XiC = fun w => Hglob rho Gseq HZ Hlow w * Pinf rho Gseq HZ Hlow w :=
    funext (Hglob_id rho Gseq HZ Hlow)
  have hHd := XiHadamardOrderOne.Hgp_spec rho Gseq HZ Hlow z
  refine ⟨Fderiv (Hglob rho Gseq HZ Hlow) z * Pinf rho Gseq HZ Hlow z +
    Hglob rho Gseq HZ Hlow z * dP, ?_, ?_⟩
  · rw [hxi]; exact hHd.mul hdP
  · convert hcv using 2
    rw [Hglob_id rho Gseq HZ Hlow z]
    field_simp
    ring

end LogDeriv

end TDLean.Spectral.XiLogDerivZeros
