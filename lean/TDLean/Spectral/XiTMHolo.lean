/-
  TDLean.Spectral.XiTMHolo

  ORACLE: spectral-theory/XiTMHolo.v

  WHAT THE ROCQ FILE PROVES. With `Efac w r = (1 − w/r) e^{w/r}` (`XiHadamardProd.Efac`):
  * `is_Cderiv_val3` (rewrite the value of a derivative), `Efac_holo_z` (each factor is entire
    in `w`), `Pprod_Efac_holo` (so is each partial product `∏_{j ≤ n} Efac w (rr j)`),
    `Pprod_Efac_ptcont` (ε-δ continuity), `Pprod_Efac_CcontC`;
  * in a section with `ZeroEnum ρ`, `Hlow : ∀ n, 1 ≤ ‖ρₙ‖` and `M : ℕ`: `TM z`, the limit of the
    tail products `∏_{j ≤ k} Efac z (ρ (M + j + 1))` (`XiTailProd.tail_prod_cv`), with
    `TM_spec`, `TM_unif_local` (uniform convergence on the unit disc about every point),
    `TM_ptcont`, `TM_CcontC` and `TM_holo : ∀ z, ∃ d, TM` has derivative `d` at `z`.
  All 10 results and the definition `TM` are ported with their names. `is_Cderiv F z d` is
  `HasDerivAt F d z` and `CUn_cv` is `Tendsto … atTop (𝓝 ·)` (DICTIONARY); `CcontC` is
  `CSegInt.CcontC`. Rocq's `TM` is a `proj1_sig`; here it is `Classical.choose` of the `∃`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `TM_eq_hadProd`: `TM = hadProd (rsh M)`, the
  canonical product `∏'ₙ Efac z (ρ (M + n + 1))` (mathlib `tprod`); hence `TM_differentiable`
  (`Differentiable ℂ TM`, from `XiHadamardProd.hadProd_differentiable`), `TM_eq_zero_iff`
  (the zeros of `TM` are exactly the tail `ρ (M + n + 1)`), `TM_head_tail`
  (`hadProd ρ = (∏_{k ≤ M} Efac · ρₖ) · TM`) and `TM_tendstoLocallyUniformly`.

  FINDINGS. All true as stated, none vacuous (`ZeroEnum` exists: `XiZeroEnum.zeroEnum_exists`;
  `Hlow` is a theorem: `XiTailProd.Hlow_of_enum`). `Efac_holo_z`, `Pprod_Efac_holo` need no
  hypothesis on `r` (Rocq `Cinv 0 = 0`, as mathlib). The header's construction
  `H := Hcof M · T_M⁻¹` is not carried out in this file; `ξ = H · hadProd` with `H` entire and
  zero-free is `XiHadamardProd.xi_eq_hadProd_mul`. Nothing about where the zeros of `ξ` lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiTailProd
import TDLean.Spectral.CSegInt

namespace TDLean.Spectral.XiTMHolo

open Filter Topology Metric
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.CSegInt (CcontC CcontC_of_continuous)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHadamardProd (Efac hadProd differentiable_Efac)
open TDLean.Spectral.XiTailProd (rsh tail_prod_cv tail_prod_unif)

/-- ORACLE: spectral-theory/XiTMHolo.v : is_Cderiv_val3. -/
theorem is_Cderiv_val3 (F : ℂ → ℂ) (z d d' : ℂ) (H : HasDerivAt F d z) (E : d = d') :
    HasDerivAt F d' z := E ▸ H

/-! ## A. Each factor, and each partial product, is entire -/

/-- ORACLE: spectral-theory/XiTMHolo.v : Efac_holo_z. -/
theorem Efac_holo_z (r z : ℂ) : ∃ d, HasDerivAt (fun w => Efac w r) d z :=
  ⟨_, ((differentiable_Efac r) z).hasDerivAt⟩

theorem differentiable_Pprod_Efac (rr : ℕ → ℂ) (n : ℕ) :
    Differentiable ℂ fun w => Pprod (fun j => Efac w (rr j)) n := by
  unfold Pprod
  exact Differentiable.fun_finset_prod fun i _ => differentiable_Efac (rr i)

/-- ORACLE: spectral-theory/XiTMHolo.v : Pprod_Efac_holo. -/
theorem Pprod_Efac_holo (rr : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ∃ d, HasDerivAt (fun w => Pprod (fun j => Efac w (rr j)) n) d z :=
  ⟨_, ((differentiable_Pprod_Efac rr n) z).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiTMHolo.v : Pprod_Efac_ptcont. -/
theorem Pprod_Efac_ptcont (rr : ℕ → ℂ) (n : ℕ) (z : ℂ) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del →
      ‖Pprod (fun j => Efac z' (rr j)) n - Pprod (fun j => Efac z (rr j)) n‖ < eps := by
  obtain ⟨del, hdel, h⟩ :=
    Metric.continuous_iff.1 (differentiable_Pprod_Efac rr n).continuous z eps heps
  exact ⟨del, hdel, fun z' hz' => by simpa [dist_eq_norm] using h z' (by simpa [dist_eq_norm])⟩

/-- ORACLE: spectral-theory/XiTMHolo.v : Pprod_Efac_CcontC. -/
theorem Pprod_Efac_CcontC (rr : ℕ → ℂ) (n : ℕ) :
    CcontC fun w => Pprod (fun j => Efac w (rr j)) n :=
  CcontC_of_continuous (differentiable_Pprod_Efac rr n).continuous

/-! ## B. The tail product as a function, and its regularity -/

section TMHolo

variable (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖) (M : ℕ)

/-- ORACLE (definition): spectral-theory/XiTMHolo.v : TM.
The limit of the tail products `∏_{j ≤ k} Efac z (ρ (M + j + 1))`. -/
noncomputable def TM (z : ℂ) : ℂ := (tail_prod_cv rho Henum Hlow M z).choose

/-- ORACLE: spectral-theory/XiTMHolo.v : TM_spec. -/
theorem TM_spec (z : ℂ) :
    Tendsto (Pprod fun j => Efac z (rsh rho M j)) atTop (𝓝 (TM rho Henum Hlow M z)) :=
  (tail_prod_cv rho Henum Hlow M z).choose_spec

/-- ORACLE: spectral-theory/XiTMHolo.v : TM_unif_local.
Uniform convergence on the unit disc about every point. -/
theorem TM_unif_local (z0 : ℂ) : ∃ r, 0 < r ∧ ∀ eps, 0 < eps →
    ∃ N, ∀ n, N ≤ n → ∀ w, ‖w - z0‖ < r →
      ‖Pprod (fun j => Efac w (rsh rho M j)) n - TM rho Henum Hlow M w‖ ≤ eps := by
  refine ⟨1, one_pos, fun eps heps => ?_⟩
  obtain ⟨N, hN⟩ := tail_prod_unif rho Henum Hlow (‖z0‖ + 1) (by positivity) M
    (TM rho Henum Hlow M) (TM_spec rho Henum Hlow M) eps heps
  refine ⟨N, fun n hn w hw => (hN n hn w ?_).le⟩
  have := norm_le_norm_add_norm_sub' w z0
  linarith [norm_sub_rev w z0]

/-- `TM` is the locally uniform limit of the tail products. -/
theorem TM_tendstoLocallyUniformly :
    TendstoLocallyUniformly (fun n w => Pprod (fun j => Efac w (rsh rho M j)) n)
      (TM rho Henum Hlow M) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro eps heps z0
  obtain ⟨r, hr, h⟩ := TM_unif_local rho Henum Hlow M z0
  obtain ⟨N, hN⟩ := h (eps / 2) (half_pos heps)
  refine ⟨ball z0 r, ball_mem_nhds z0 hr, eventually_atTop.2 ⟨N, fun n hn w hw => ?_⟩⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact (hN n hn w (by simpa [dist_eq_norm] using hw)).trans_lt (half_lt_self heps)

theorem TM_continuous : Continuous (TM rho Henum Hlow M) :=
  (TM_tendstoLocallyUniformly rho Henum Hlow M).continuous
    (Frequently.of_forall fun n => (differentiable_Pprod_Efac (rsh rho M) n).continuous)

/-- ORACLE: spectral-theory/XiTMHolo.v : TM_ptcont. -/
theorem TM_ptcont (z : ℂ) (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ z', ‖z' - z‖ < del → ‖TM rho Henum Hlow M z' - TM rho Henum Hlow M z‖ < eps := by
  obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 (TM_continuous rho Henum Hlow M) z eps heps
  exact ⟨del, hdel, fun z' hz' => by simpa [dist_eq_norm] using h z' (by simpa [dist_eq_norm])⟩

/-- ORACLE: spectral-theory/XiTMHolo.v : TM_CcontC. -/
theorem TM_CcontC : CcontC (TM rho Henum Hlow M) :=
  CcontC_of_continuous (TM_continuous rho Henum Hlow M)

/-- `TM` is entire (`Differentiable ℂ`), as a locally uniform limit of entire functions. -/
theorem TM_differentiable : Differentiable ℂ (TM rho Henum Hlow M) := by
  rw [← differentiableOn_univ]
  exact (tendstoLocallyUniformlyOn_univ.2 (TM_tendstoLocallyUniformly rho Henum Hlow M))
    |>.differentiableOn (Eventually.of_forall fun n =>
      (differentiable_Pprod_Efac (rsh rho M) n).differentiableOn) isOpen_univ

/-! ## C. `T_M` is entire -/

/-- ORACLE: spectral-theory/XiTMHolo.v : TM_holo. `T_M` has a complex derivative everywhere. -/
theorem TM_holo (z : ℂ) : ∃ d, HasDerivAt (TM rho Henum Hlow M) d z :=
  ⟨_, (TM_differentiable rho Henum Hlow M z).hasDerivAt⟩

/-! ## Beyond Rocq: `T_M` is the canonical tail product -/

/-- **`T_M = hadProd (rsh M)`**: `T_M z = ∏'ₙ Efac z (ρ (M + n + 1))` (mathlib `tprod`). -/
theorem TM_eq_hadProd : TM rho Henum Hlow M = hadProd (rsh rho M) :=
  funext fun z => tendsto_nhds_unique (TM_spec rho Henum Hlow M z)
    (XiTailProd.tail_prod_tendsto Henum M z)

/-- The zeros of `T_M` are exactly the tail `ρ (M + n + 1)`. -/
theorem TM_eq_zero_iff (z : ℂ) : TM rho Henum Hlow M z = 0 ↔ ∃ n, rho (M + n + 1) = z := by
  rw [TM_eq_hadProd, XiHadamardProd.hadProd_eq_zero_iff (XiTailProd.hadSeq_rsh Henum M)]
  rfl

/-- Head times tail: `hadProd ρ z = (∏_{k ≤ M} Efac z ρₖ) · T_M z`. -/
theorem TM_head_tail (z : ℂ) :
    hadProd rho z = Pprod (fun k => Efac z (rho k)) M * TM rho Henum Hlow M z := by
  rw [TM_eq_hadProd]; exact XiTailProd.hadProd_head_tail Henum M z

end TMHolo

end TDLean.Spectral.XiTMHolo
