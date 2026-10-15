/-
  TDLean.Spectral.XiHadamardLocal

  ORACLE: spectral-theory/XiHadamardLocal.v

  WHAT THE ROCQ FILE PROVES. In a section with `ZeroEnumG ρ Gseq` (`XiHcof`) and
  `Hlow : ∀ n, 1 ≤ ‖ρₙ‖`:
  * `CUn_cv_shift`: a convergent sequence shifted by `M + 1` has the same limit;
  * definitions `HE` (the `ZeroEnum` underlying `ZeroEnumG`) and `Pinf z`, the limit of the
    Hadamard partial products `∏_{k ≤ N} Efac z ρₖ`; `Pinf_spec` (it is that limit);
  * `Pinf_split`: `Pinf z = (∏_{k ≤ M} Efac z ρₖ) · T_M z` (`XiTMHolo.TM`);
  * `xi_hadamard_local`: for every `R > 0` there is `H`, complex-differentiable and zero-free
    on `‖z‖ < R`, with `ξ z = H z · Pinf z` there. As in Rocq, `H = Hcof M · (T_M)⁻¹` for
    `M = max N0 (Msel R)` (`XiHcof.Hcof_ne0`, `XiTMSelect.Msel_spec`, `XiTailProd.Ttl_decr`).
  All 4 results and the 2 definitions are ported with their names.

  BEYOND ROCQ (mathlib / repository identifications).
  * `Pinf_eq_hadProd`: `Pinf = hadProd ρ` (mathlib `tprod`); `Pinf_eq_zero_iff`: its zeros
    are exactly the `ρₙ`.
  * `local_H_eq_exp`: EVERY `H` as in `xi_hadamard_local` (not just the constructed one) equals
    Hadamard's cofactor `e^{A+Bz}` on the whole disc, where `ξ = e^{A+Bz} · hadProd ρ`
    (`XiProdFactor.xi_hadamard`): the local cofactors are restrictions of one entire function.
  * `xi_hadamard_global`: the gluing step the Rocq header leaves open, done: one entire,
    zero-free `H` with `ξ = H · Pinf` on all of `ℂ`, namely `H z = e^{A+Bz}`.

  FINDINGS. All true as stated; none vacuous (`XiHcof.zeroEnumG_exists`; `Hlow` is a theorem,
  `XiTailProd.Hlow_of_enum`). The header's "axiom-clean" is about Rocq; here the axioms are
  `[propext, Classical.choice, Quot.sound]`. Nothing is said about where the zeros of `ξ` lie.
-/
import TDLean.Spectral.XiHcofCoh
import TDLean.Spectral.XiTMSelect

namespace TDLean.Spectral.XiHadamardLocal

open Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHadamardProd (Efac KR hadProd hadamard_prod_cv)
open TDLean.Spectral.XiHcof (ZeroEnumG Hcof Hcof_id ZeroEnumG_ZeroEnum)
open TDLean.Spectral.XiTMHolo (TM)
open TDLean.Spectral.XiTailProd (Ttl)
open TDLean.Spectral.XiTMSelect (Msel u0)

/-- ORACLE: spectral-theory/XiHadamardLocal.v : CUn_cv_shift.
If `u → l` then `k ↦ u (M + k + 1)` also tends to `l`. -/
theorem CUn_cv_shift (u : ℕ → ℂ) (l : ℂ) (M : ℕ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun k => u (M + k + 1)) atTop (𝓝 l) :=
  XiHcofCoh.CUn_cv_shiftk u l M h

section Assembly

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq)
  (Hlow : ∀ n, 1 ≤ ‖rho n‖)

include HZ in
include HZ in
/-- ORACLE (definition): spectral-theory/XiHadamardLocal.v : HE.
The `ZeroEnum` underlying `ZeroEnumG`. -/
theorem HE : ZeroEnum rho := ZeroEnumG_ZeroEnum rho Gseq HZ

/-- ORACLE (definition): spectral-theory/XiHadamardLocal.v : Pinf.
The limit of the Hadamard partial products `∏_{k ≤ N} Efac z ρₖ`. -/
noncomputable def Pinf (z : ℂ) : ℂ :=
  (hadamard_prod_cv rho (HE rho Gseq HZ) Hlow z).choose

/-- ORACLE: spectral-theory/XiHadamardLocal.v : Pinf_spec. -/
theorem Pinf_spec (z : ℂ) :
    Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 (Pinf rho Gseq HZ Hlow z)) :=
  (hadamard_prod_cv rho (HE rho Gseq HZ) Hlow z).choose_spec

/-- **`Pinf = hadProd ρ`** (the canonical product, mathlib's `tprod`). -/
theorem Pinf_eq_hadProd : Pinf rho Gseq HZ Hlow = hadProd rho :=
  funext fun z => tendsto_nhds_unique (Pinf_spec rho Gseq HZ Hlow z)
    (XiHadamardProd.hadProd_tendsto (XiHadamardProd.zeroEnum_hadSeq (HE rho Gseq HZ)) z)

/-- The zeros of `Pinf` are exactly the `ρₙ`. -/
theorem Pinf_eq_zero_iff (z : ℂ) : Pinf rho Gseq HZ Hlow z = 0 ↔ ∃ n, rho n = z := by
  rw [Pinf_eq_hadProd]
  exact XiHadamardProd.hadProd_eq_zero_iff (XiHadamardProd.zeroEnum_hadSeq (HE rho Gseq HZ)) z

/-- ORACLE: spectral-theory/XiHadamardLocal.v : Pinf_split.
`Pinf z = (∏_{k ≤ M} Efac z ρₖ) · T_M z`. -/
theorem Pinf_split (M : ℕ) (z : ℂ) :
    Pinf rho Gseq HZ Hlow z =
      Pprod (fun k => Efac z (rho k)) M * TM rho (HE rho Gseq HZ) Hlow M z := by
  rw [Pinf_eq_hadProd]
  exact XiTMHolo.TM_head_tail rho (HE rho Gseq HZ) Hlow M z

/-- ORACLE: spectral-theory/XiHadamardLocal.v : xi_hadamard_local.
For every `R > 0` there is `H`, complex-differentiable and zero-free on `‖z‖ < R`, with
`ξ z = H z · Pinf z` on `‖z‖ < R`. -/
theorem xi_hadamard_local (R : ℝ) (hR : 0 < R) :
    ∃ H : ℂ → ℂ,
      (∀ z, ‖z‖ < R → ∃ d, HasDerivAt H d z) ∧
      (∀ z, ‖z‖ < R → H z ≠ 0) ∧
      (∀ z, ‖z‖ < R → XiC z = H z * Pinf rho Gseq HZ Hlow z) := by
  set HE' := HE rho Gseq HZ
  obtain ⟨N0, HN0⟩ := XiHcof.Hcof_ne0 rho Gseq HZ R hR
  set M := max N0 (Msel rho R)
  have HMN0 : N0 ≤ M := le_max_left _ _
  have HTMne : ∀ z, ‖z‖ < R → TM rho HE' Hlow M z ≠ 0 := by
    intro z hz
    refine XiTMSelect.TM_ne0_disk rho HE' Hlow R hR M ?_ z hz
    have hs := XiTMSelect.Msel_spec rho HE' Hlow R hR
    have hd := XiTailProd.Ttl_decr rho Hlow (Msel rho R) M (le_max_right _ _)
    have hK := XiTMSelect.KR_pos R hR
    nlinarith
  refine ⟨fun z => Hcof rho Gseq M z * (TM rho HE' Hlow M z)⁻¹, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨_, ((XiHcof.Hcof_differentiable rho Gseq HZ M z).mul
      ((XiTMHolo.TM_differentiable rho HE' Hlow M z).inv (HTMne z hz))).hasDerivAt⟩
  · intro z hz
    exact mul_ne_zero (HN0 M HMN0 z hz) (inv_ne_zero (HTMne z hz))
  · intro z hz
    have hne := HTMne z hz
    rw [Hcof_id rho Gseq HZ M z, Pinf_split rho Gseq HZ Hlow M z]
    field_simp

/-! ## Beyond Rocq: every local cofactor is Hadamard's `e^{A+Bz}`; the global gluing -/

/-- **The local cofactors are restrictions of `e^{A+Bz}`.** With `A B` Hadamard's constants
(`ξ = e^{A+Bz} · hadProd ρ`), every `H` with the three properties of `xi_hadamard_local` (only
continuity and the identity are used) equals `e^{A+Bz}` on the whole disc `‖z‖ < R`. -/
theorem local_H_eq_exp : ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
    ∀ (R : ℝ) (H : ℂ → ℂ), (∀ z, ‖z‖ < R → ∃ d, HasDerivAt H d z) →
      (∀ z, ‖z‖ < R → XiC z = H z * Pinf rho Gseq HZ Hlow z) →
      ∀ z, ‖z‖ < R → H z = Complex.exp (A + B * z) := by
  have hs := XiHadamardProd.zeroEnum_hadSeq (HE rho Gseq HZ)
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard (HE rho Gseq HZ)
  refine ⟨A, B, hAB, fun R H hH hid z hz => ?_⟩
  -- agreement off the (countable) zero set, inside the disc
  have hagree : ∀ w, ‖w‖ < R → w ∈ (Set.range rho)ᶜ → H w = Complex.exp (A + B * w) := by
    intro w hw hwz
    have hP : hadProd rho w ≠ 0 := fun h0 =>
      hwz ((XiHadamardProd.hadProd_eq_zero_iff hs w).1 h0)
    have h1 := hid w hw
    rw [Pinf_eq_hadProd, hAB] at h1
    exact (mul_right_cancel₀ hP h1).symm
  have hd : Dense (Set.range rho)ᶜ := (Set.countable_range rho).dense_compl ℂ
  haveI : (𝓝[(Set.range rho)ᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd z)
  have hcH : ContinuousAt H z := (hH z hz).choose_spec.continuousAt
  have hcE : ContinuousAt (fun w => Complex.exp (A + B * w)) z := by fun_prop
  have hball : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  have hev : ∀ᶠ w in 𝓝[(Set.range rho)ᶜ] z, H w = Complex.exp (A + B * w) := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hwz
    exact hagree w hw hwz
  exact tendsto_nhds_unique (hcH.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcE.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun w hw => hw.symm))

/-- **The global factorisation** (the gluing step the Rocq header defers): one entire,
zero-free `H`, namely `H z = e^{A+Bz}`, with `ξ z = H z · Pinf z` for every `z ∈ ℂ`. -/
theorem xi_hadamard_global : ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧
    (∀ z, XiC z = H z * Pinf rho Gseq HZ Hlow z) ∧
    ∃ A B : ℂ, ∀ z, H z = Complex.exp (A + B * z) := by
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard (HE rho Gseq HZ)
  refine ⟨fun z => Complex.exp (A + B * z), by fun_prop, fun z => Complex.exp_ne_zero _,
    fun z => ?_, A, B, fun z => rfl⟩
  rw [Pinf_eq_hadProd, hAB]

end Assembly

end TDLean.Spectral.XiHadamardLocal
