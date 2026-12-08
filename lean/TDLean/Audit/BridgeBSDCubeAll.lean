/-
  TDLean.Audit.BridgeBSDCubeAll -- **the functional equation with explicit root number of every cube sum
  `x³ + y³ = N`, from the finite-adelic local data** (classical; item F3).

  * **`cube_FE2_eps`** (`p ≡ 2 mod 9`): `sextic_FE_X` at `E = −27p²` reproduces
    `BridgeBSDCube2FE.cube_FE2` exactly, root number `ε = s₃ · λ̃₃(p) · λ_T(−√−3) = (−1)(−1)(1) = +1`
    computed from the local data (`BSDAdelCubeAll1.lamTm_Ec_kap`: `tameF p (−√−3)² = tameF p (−3) = 1`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDSexticFE
import TDLean.Millennium.BSDAdelCubeAll1

namespace TDLean.Audit.BridgeBSDCubeAll

set_option linter.style.longLine false
set_option linter.style.show false

open TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX.CS.AD (SF6 tcond tW lam3X lamTm s3X f3X k3X e3X k3cX k3v lam3c chi3W
  lam3X_eq lam3c_int lamTm_Ec_kap)
open TDLean.Millennium.BSD.SX.CS (delC delK Ec kapW)
open TDLean.Audit.BridgeBSDSexticFE (QX sextic_FE_X sf6_27p2 tcond_27p2 v3_Ec tW_Ec)

/-! ## 1. `p ≡ 2 (mod 9)`: the root number `+1` from the local data -/

section Two

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp9 : p % 9 = 2)
include hp h5 hp9

theorem k3cX_EcK : k3cX (Ec p) = 2 := by
  unfold k3cX
  rw [(v3_Ec hp h5).2]
  have h9 : (p * p) % 9 = 4 := by rw [Nat.mul_mod, hp9]
  generalize p * p = m at h9 ⊢
  have : ((m : ℤ) % 9) = 4 := by omega
  unfold SX.e9
  rw [this]
  decide

theorem cls_EcK2 : s3X (Ec p) = -1 ∧ f3X (Ec p) = -kapW := by
  have hc := k3cX_EcK hp h5 hp9
  have hv := (v3_Ec hp h5).1
  exact ⟨by unfold s3X; rw [hc, hv]; rfl, by unfold f3X; rw [hc, hv]; decide⟩

/-- `λ̃₃(p) = χ₋₃(p) = −1` in the class `(2, 0)`. -/
theorem lam3X_EcK : lam3X (Ec p) (tW (Ec p)) = -1 := by
  have hE : Ec p ≠ 0 := Int.natAbs_pos.mp (by rw [SX.CS.Ec_natAbs]; positivity)
  rw [tW_Ec hp h5, lam3X_eq hE, k3cX_EcK hp h5 hp9, (v3_Ec hp h5).1,
    show ((p : ℕ) : SX.ZW) = (((p : ℤ)) : SX.ZW) from (Int.cast_natCast p).symm,
    lam3c_int (by decide) (by decide) (by omega)]
  unfold chi3W
  rw [if_neg (by omega)]

/-- **The root number of `x³ + y³ = p`, `p ≡ 2 (mod 9)`, from the local data**: `ε = +1`. -/
theorem eps_EcK {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : (ε : SX.ZW) = s3X (Ec p) * lam3X (Ec p) (tW (Ec p)) * lamTm (Ec p) (f3X (Ec p))) : ε = 1 := by
  obtain ⟨hs, hf⟩ := cls_EcK2 hp h5 hp9
  rw [hs, lam3X_EcK hp h5 hp9, hf, lamTm_Ec_kap h5] at h
  rcases hε with e | e
  · exact e
  · exfalso; rw [e] at h; revert h; decide

end Two

/-- **Acceptance (`p ≡ 2 mod 9`), with the root number**: `sextic_FE_X` at `E = −27p²` (class `(2, 0)`,
`κ₃ = √−3`, `Q = 3p`) gives exactly `BridgeBSDCube2FE.cube_FE2`: conductor `Q² = 9p²` and
`ε = s₃ λ̃₃(p) λ_T(−√−3) = (−1)(−1)(1) = +1`. -/
theorem cube_FE2_eps (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (9 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s := by
  have h5 := SX.CS.p_ge5K hp hp9 hp2
  have hE := BridgeBSDCube2FE.kC_eqK hp hp2
  obtain ⟨hk, he⟩ := BridgeBSDSexticFE.cls_EcK hp h5 hp9
  have hsf : SF6 (4 * BridgeBSDCubeFE.kC p + 1).natAbs := by
    rw [hE, SX.CS.Ec_natAbs]; exact sf6_27p2 hp h5
  have hQ : QX (Ec p) = 3 * p := by
    unfold QX; rw [he, SX.CS.Ec_natAbs, tcond_27p2 hp h5, pow_one]
  have h1 : k3X (4 * BridgeBSDCubeFE.kC p + 1) = false →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delC) := by
    intro h; rw [hE, hk] at h; exact absurd h (by decide)
  have hK : k3X (4 * BridgeBSDCubeFE.kC p + 1) = true →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delK) := by
    intro _
    rw [hE, hQ]
    have e := eqv_iff.1 (SX.CS.shiftLK hp hp9 hp2 (R.ofQ 0))
    refine eqv_iff.2 ?_
    rw [show 2 * (3 * p) - 1 = 2 * (p * 3) - 1 by ring_nf]
    show toReal (SX.CS.ellK p) = _
    generalize SX.CS.ellK p = X at e ⊢
    generalize R.lnat (2 * (p * 3) - 1) = Y at e ⊢
    generalize delK = d at e ⊢
    rw [toReal_add, toReal_neg, toReal_neg, toReal_add, toReal_neg, toReal_add, toReal_neg] at e
    rw [toReal_add]
    linarith
  obtain ⟨ε, hε, hεu, Λ, hd, hfe, hL⟩ := sextic_FE_X (BridgeBSDCubeFE.kC p) hsf _ h1 hK
  rw [hE] at hεu
  have hε1 := eps_EcK hp h5 hp9 hε hεu
  refine ⟨Λ, hd, fun s => by rw [hfe, hε1]; simp, fun s hs' => ?_⟩
  rw [hL s hs', hE, hk, if_pos rfl, hQ]
  have e : (((3 * p : ℕ) : ℝ)) ^ 2 = 9 * (p : ℝ) ^ 2 := by push_cast; ring
  rw [e]
  rfl

end TDLean.Audit.BridgeBSDCubeAll

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.cube_FE2_eps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.cube_FE2_eps
