/-
  TDLean.Spectral.XiHcofCoh

  ORACLE: spectral-theory/XiHcofCoh.v

  WHAT THE ROCQ FILE PROVES. With `ZeroEnumG ρ Gseq`, the cofactor `Hcof ρ Gseq N`
  (`XiHcof`), the tail product `TM M` (`XiTMHolo`) and the block of Weierstrass factors
  `Qblk ρ M k z = ∏_{j ≤ k} Efac z ρ_{M+j+1}` strictly after index `M`:
  * helpers `CUn_cv_shiftk`, `Pprod_ext`, `Pprod_ne0_le`, `Qblk_holo`;
  * `Hcof_coh`: `Hcof M z = Hcof (M+k+1) z · Qblk M k z` for EVERY `z` (zeros included);
  * `TM_split`: `TM M z = Qblk M k z · TM (M+k+1) z`;
  * `Hcof_TM_step`, `Hcof_TM_indep`: `Hcof M z · (TM M z)⁻¹` does not depend on `M`, over the
    `M` with `TM M z ≠ 0`.
  All 8 results and the definition `Qblk` are ported with their names. `Hcof_coh` is proved,
  as in Rocq, by agreement off a finite set plus continuity (here `Continuous.ext_on` on the
  dense complement of the countable set `range ρ`).

  BEYOND ROCQ (mathlib / repository identifications).
  * `Qblk_eq_prod`: `Qblk` is a `Finset.prod` over `range (k+1)`; `Qblk_differentiable`.
  * `Hcof_eq_exp_mul_TM`: there are `A B` with `ξ = e^{A+Bz} · hadProd ρ` and
    `Hcof M z = e^{A+Bz} · TM M z` for every `M` and every `z`.
  * `Hcof_TM_eq_exp`: hence the `M`-independent value of `Hcof_TM_indep` IS Hadamard's
    cofactor: `Hcof M z · (TM M z)⁻¹ = e^{A+Bz}` whenever `TM M z ≠ 0`. The global `H` the
    Rocq header aims at is `z ↦ e^{A+Bz}` (`XiProdFactor.xi_hadamard`).

  FINDINGS. All true as stated; none vacuous (`XiHcof.zeroEnumG_exists`; the section
  hypothesis `Hlow` is a theorem, `XiTailProd.Hlow_of_enum`). `Hcof_TM_indep` only constrains
  `M` with `TM M z ≠ 0`; by `XiTMHolo.TM_eq_zero_iff` that excludes exactly the `M` below the
  last index `n` with `ρₙ = z`. Nothing about where the zeros of `ξ` lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHcof
import TDLean.Spectral.XiTMHolo

namespace TDLean.Spectral.XiHcofCoh

open Finset Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHadamardProd (Efac hadProd)
open TDLean.Spectral.XiTailProd (rsh)
open TDLean.Spectral.XiHcof (ZeroEnumG Hcof Hcof_id ZeroEnumG_ZeroEnum)
open TDLean.Spectral.XiTMHolo (TM TM_spec)

/-- ORACLE: spectral-theory/XiHcofCoh.v : CUn_cv_shiftk. -/
theorem CUn_cv_shiftk (u : ℕ → ℂ) (l : ℂ) (k : ℕ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun i => u (k + i + 1)) atTop (𝓝 l) :=
  h.comp (tendsto_atTop_mono (f := id) (g := fun i => k + i + 1) (fun i => by simp; omega)
    tendsto_id)

/-- ORACLE: spectral-theory/XiHcofCoh.v : Pprod_ext. -/
theorem Pprod_ext (f g : ℕ → ℂ) (n : ℕ) (h : ∀ j, f j = g j) : Pprod f n = Pprod g n := by
  rw [funext h]

/-- ORACLE: spectral-theory/XiHcofCoh.v : Pprod_ne0_le. -/
theorem Pprod_ne0_le (f : ℕ → ℂ) (N : ℕ) (hf : ∀ k, k ≤ N → f k ≠ 0) : Pprod f N ≠ 0 :=
  prod_ne_zero_iff.2 fun k hk => hf k (by simpa [Nat.lt_succ_iff] using hk)

/-- ORACLE (definition): spectral-theory/XiHcofCoh.v : Qblk.
The block `∏_{j ≤ k} Efac z ρ_{M+j+1}` of factors strictly after index `M`. -/
noncomputable def Qblk (rho : ℕ → ℂ) (M k : ℕ) (z : ℂ) : ℂ :=
  Pprod (fun j => Efac z (rho (M + j + 1))) k

/-- `Qblk` is a `Finset.prod`. -/
theorem Qblk_eq_prod (rho : ℕ → ℂ) (M k : ℕ) (z : ℂ) :
    Qblk rho M k z = ∏ j ∈ range (k + 1), Efac z (rho (M + j + 1)) := rfl

theorem Qblk_differentiable (rho : ℕ → ℂ) (M k : ℕ) : Differentiable ℂ (Qblk rho M k) :=
  XiTMHolo.differentiable_Pprod_Efac (fun j => rho (M + j + 1)) k

/-- ORACLE: spectral-theory/XiHcofCoh.v : Qblk_holo. -/
theorem Qblk_holo (rho : ℕ → ℂ) (M k : ℕ) (z : ℂ) : ∃ d, HasDerivAt (Qblk rho M k) d z :=
  ⟨_, (Qblk_differentiable rho M k z).hasDerivAt⟩

/-- The head product up to `M + k + 1` is the head up to `M` times the block. -/
theorem Pprod_head_Qblk (rho : ℕ → ℂ) (M k : ℕ) (z : ℂ) :
    Pprod (fun j => Efac z (rho j)) (M + k + 1) =
      Pprod (fun j => Efac z (rho j)) M * Qblk rho M k z :=
  CInfProd.Pprod_split _ M k

/-! ## A. ξ's cofactors cohere -/

/-- ORACLE: spectral-theory/XiHcofCoh.v : Hcof_coh.
`Hcof M z = Hcof (M+k+1) z · Qblk M k z` for every `z ∈ ℂ`. -/
theorem Hcof_coh (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (M k : ℕ)
    (z : ℂ) : Hcof rho Gseq M z = Hcof rho Gseq (M + k + 1) z * Qblk rho M k z := by
  have hd : Dense (Set.range rho)ᶜ := (Set.countable_range rho).dense_compl ℂ
  have h1 := (XiHcof.Hcof_differentiable rho Gseq HZ M).continuous
  have h2 : Continuous fun w => Hcof rho Gseq (M + k + 1) w * Qblk rho M k w :=
    (XiHcof.Hcof_differentiable rho Gseq HZ _).continuous.mul
      (Qblk_differentiable rho M k).continuous
  refine congrFun (Continuous.ext_on hd h1 h2 fun w hw => ?_) z
  have hne : Pprod (fun j => Efac w (rho j)) M ≠ 0 :=
    Pprod_ne0_le _ M fun j _ => XiProdLimit.Efac_ne0 w _ (HZ.1 j) fun e => hw ⟨j, e.symm⟩
  refine mul_right_cancel₀ hne ?_
  change Hcof rho Gseq M w * _ = Hcof rho Gseq (M + k + 1) w * Qblk rho M k w * _
  rw [← Hcof_id rho Gseq HZ M w, Hcof_id rho Gseq HZ (M + k + 1) w, Pprod_head_Qblk]
  ring

/-! ## B. The tail product splits at the same place -/

section Split

variable (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE: spectral-theory/XiHcofCoh.v : TM_split.
`TM M z = Qblk M k z · TM (M+k+1) z`. -/
theorem TM_split (M k : ℕ) (z : ℂ) :
    TM rho Henum Hlow M z = Qblk rho M k z * TM rho Henum Hlow (M + k + 1) z := by
  have hsub := CUn_cv_shiftk _ _ k (TM_spec rho Henum Hlow M z)
  have hre : ∀ i, Pprod (fun j => Efac z (rsh rho M j)) (k + i + 1) =
      Qblk rho M k z * Pprod (fun j => Efac z (rsh rho (M + k + 1) j)) i := fun i => by
    rw [CInfProd.Pprod_split]
    congr 1
    refine Pprod_ext _ _ i fun j => ?_
    simp only [rsh]
    congr 2
    omega
  have hlim := (TM_spec rho Henum Hlow (M + k + 1) z).const_mul (Qblk rho M k z)
  exact tendsto_nhds_unique (hsub.congr hre) hlim

/-! ## C. M-independence -/

variable (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq)

include HZ in
/-- ORACLE: spectral-theory/XiHcofCoh.v : Hcof_TM_step. -/
theorem Hcof_TM_step (M k : ℕ) (z : ℂ) (hne : TM rho Henum Hlow M z ≠ 0) :
    Hcof rho Gseq M z * (TM rho Henum Hlow M z)⁻¹ =
      Hcof rho Gseq (M + k + 1) z * (TM rho Henum Hlow (M + k + 1) z)⁻¹ := by
  have hsp := TM_split rho Henum Hlow M k z
  have hQ : Qblk rho M k z ≠ 0 := fun h => hne (by rw [hsp, h, zero_mul])
  have hN : TM rho Henum Hlow (M + k + 1) z ≠ 0 := fun h => hne (by rw [hsp, h, mul_zero])
  rw [Hcof_coh rho Gseq HZ M k z, hsp]
  field_simp

include HZ in
/-- ORACLE: spectral-theory/XiHcofCoh.v : Hcof_TM_indep.
`Hcof M z · (TM M z)⁻¹` is the same for all `M` with `TM M z ≠ 0`. -/
theorem Hcof_TM_indep (M N : ℕ) (z : ℂ) (hM : TM rho Henum Hlow M z ≠ 0)
    (hN : TM rho Henum Hlow N z ≠ 0) :
    Hcof rho Gseq M z * (TM rho Henum Hlow M z)⁻¹ =
      Hcof rho Gseq N z * (TM rho Henum Hlow N z)⁻¹ := by
  have up : ∀ M N, M ≤ N → TM rho Henum Hlow M z ≠ 0 →
      Hcof rho Gseq M z * (TM rho Henum Hlow M z)⁻¹ =
        Hcof rho Gseq N z * (TM rho Henum Hlow N z)⁻¹ := by
    intro M N hMN hne
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, N = M + k + 1 := ⟨N - M - 1, by omega⟩
      exact Hcof_TM_step rho Henum Hlow Gseq HZ M k z hne
  rcases le_total M N with h | h
  · exact up M N h hM
  · exact (up N M h hN).symm

/-! ## Beyond Rocq: the common value is Hadamard's cofactor `e^{A+Bz}` -/

include HZ in
/-- **`Hcof M = e^{A+Bz} · TM M` on all of `ℂ`**, with `A B` Hadamard's constants. -/
theorem Hcof_eq_exp_mul_TM : ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
    ∀ M z, Hcof rho Gseq M z = Complex.exp (A + B * z) * TM rho Henum Hlow M z := by
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard Henum
  refine ⟨A, B, hAB, fun M z => ?_⟩
  have hid : ∀ w, XiC w = hadProd rho w * Complex.exp (A + B * w) := fun w => by
    rw [hAB, mul_comm]
  rw [XiHcof.Hcof_eq_tail HZ (by fun_prop) hid M z, XiTMHolo.TM_eq_hadProd]

include HZ in
/-- **The `M`-independent value is `e^{A+Bz}`**: `Hcof M z · (TM M z)⁻¹ = e^{A+Bz}` whenever
`TM M z ≠ 0`, where `ξ = e^{A+Bz} · hadProd ρ`. -/
theorem Hcof_TM_eq_exp : ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
    ∀ M z, TM rho Henum Hlow M z ≠ 0 →
      Hcof rho Gseq M z * (TM rho Henum Hlow M z)⁻¹ = Complex.exp (A + B * z) := by
  obtain ⟨A, B, hAB, h⟩ := Hcof_eq_exp_mul_TM rho Henum Hlow Gseq HZ
  exact ⟨A, B, hAB, fun M z hne => by rw [h M z, mul_assoc, mul_inv_cancel₀ hne, mul_one]⟩

end Split

end TDLean.Spectral.XiHcofCoh
