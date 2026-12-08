import TDLean.Millennium.BSDAdelFE4

/-!
# Adelic-lite layer over `ℤ[ω]`, G3 (acceptance): the cube-sum theta functional equations through the
generic adapter, choice-free

Re-derivation of `thetaFE_C` (`BSDCubeFE4`, `p ≡ 5 (mod 9)`) and `thetaFE_CK` (`BSDCube2FE4`,
`p ≡ 2 (mod 9)`) through `SelfDual ⇒ ThetaFEPE` (`BSDAdelFE4`), with exactly the original statements:

* `sd5`: `λ = lamC p` is self-dual with `(Q, κ, f, ε) = (3p, 1, 3p, 1)` (box identity `dftW_lamC`);
* `sd2`: `λ = lamC p` is self-dual with `(Q, κ, f, ε) = (3p, 1 + 2ω, −pκ, 1)` (box identities `dftW_lamK`,
  `dftW_offK`; the unit equivariance `lamC_uWK` is new here);
* `thetaFE_C'`, `thetaFE_CK'`: the theta functional equations at the scales `scC p`, `scK p`.

Only the four inputs of the package are taken from the cube-sum chains (periodicity, unit/conjugation
equivariance, the box identity, and `Σ Re λ Tr = 3 c_θ`); the transforms mod `8Q`, the dual coefficients,
the constants and the theta transformation are the λ-parametric ones of `BSDAdelFE1-3`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

theorem lamC_UZ (p : ℕ) (z : ZW) : UZ (lamC p z) := by
  obtain ⟨k, hk⟩ := lamC_isU p z
  rcases Nat.lt_or_ge k 6 with h | h
  · exact Or.inr ⟨k, h, hk⟩
  · exact Or.inl (by rw [hk]; exact uW_big k h)

/-- `ℓ_C = log 6p + (1/2) log(3/128)`. -/
theorem ellC_eq {p : ℕ} (hp1 : 1 ≤ p) : R.Eqv (ellC p) (R.lnat (2 * (p * 3) - 1) + delC) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects SXT.lnat_3'))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm (R.eqv_trans (SXT.lnat_2M (by omega))
    (R.add_respects (R.eqv_refl _) (lnat_3p hp1)))) (R.mul_respects (R.eqv_refl _)
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm lnat_127)))))
  exact RE.eqv [R.lnat (p - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 1))))
      (.mul (.const (mq 3 * invSucc 1)) (.add (.var 2) (.neg (.var 1))))) (.var 1))
    (e2 := .add (.add (.var 1) (.add (.var 2) (.var 0)))
      (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.mul (.const (mq 7)) (.var 1))))))
    fun w => by qringP

/-- `ℓ_K = log 6p − (1/2) log 128`. -/
theorem ellK_eq {p : ℕ} (hp1 : 1 ≤ p) : R.Eqv (ellK p) (R.lnat (2 * (p * 3) - 1) + delK) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects SXT.lnat_3'))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm (R.eqv_trans (SXT.lnat_2M (by omega))
    (R.add_respects (R.eqv_refl _) (lnat_3p hp1)))) (R.neg_respects (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm lnat_127))))
  exact RE.eqv [R.lnat (p - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 1))))
      (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1))))) (.mul (.const (invSucc 1)) (.var 2)))
    (e2 := .add (.add (.var 1) (.add (.var 2) (.var 0)))
      (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 7)) (.var 1)))))
    fun w => by qringP

/-! ## 1. `p ≡ 5 (mod 9)` -/

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

/-- **`lamC p` is self-dual**: `(Q, κ, f, ε) = (3p, 1, 3p, 1)`. -/
theorem sd5 : SelfDual (p * 3) 1 ((p * 3 : ℕ) : ZW) 1 (lamC p) :=
  selfDual1_of (by have := p_ge5 hp hp9; omega) (fun h => lamC_eqv hp hp9 h) (lamC_UZ p)
    (fun _ z hj => lamC_uW hp hp9 hj z) (lamC_cj hp hp9)
    (fun g => by rw [one_mul]; exact dftW_lamC hp hp9 (by have := p_ge5 hp hp9; omega) g)

/-- `Σ_{Nγ = m} Re λ(γ) Tr γ = 3 c_θ(m)`. -/
theorem hc3_5 (m : ℕ) : circ m (fun z => (lamC p z).re * trW z) = 3 * thetaG (chiI p) m :=
  (cUK_TC_circ hp hp9 (c := 4) (by decide) m).symm.trans (cUK_TC24 hp hp9 m)

/-- **Acceptance (`p ≡ 5`)**: `thetaFE_C` through the generic adapter. -/
theorem thetaFE_C' : ThetaFEPE (scC p (p_ge5C hp hp9)) 1 (thetaG (chiI p)) (tI_bd hp hp9) := by
  have hp1 : 1 ≤ p := by have := p_ge5 hp hp9; omega
  have S := sd5 hp hp9
  have H := hc3_5 hp hp9
  have L : R.Eqv (scC p (p_ge5C hp hp9)).ℓ (R.lnat (2 * (p * 3) - 1) + delC) := ellC_eq hp1
  exact thetaFE_of_selfDual1 S H (scC p (p_ge5C hp hp9)) L (tI_bd hp hp9)

end P5

/-! ## 2. `p ≡ 2 (mod 9)` -/

theorem lamU_finK : ∀ j, j < 6 → etaF2 (kP (uW j)) * cjW (uW ((4 * j) % 6)) = cjW (uW j) := by decide +kernel

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

/-- **`λ(εγ) = ε̄ λ(γ)`** for the six units, `p ≡ 2 (mod 9)`. -/
theorem lamC_uWK {j : ℕ} (hj : j < 6) (z : ZW) : lamC p (uW j * z) = cjW (uW j) * lamC p z := by
  rw [lamC_mulK hp hp9 hp2, lamC_eq hp (p3K hp hp9 hp2), etaC_eqK hp hp9 hp2, chiI_uWkK hp hp9 hp2 hj,
    lamU_finK j hj]

/-- **`lamC p` is self-dual**: `(Q, κ, f, ε) = (3p, 1 + 2ω, −pκ, 1)`. -/
theorem sd2 : SelfDual (p * 3) kapW (-(((p : ℤ) : ZW) * kapW)) 1 (lamC p) := by
  have h5 := p_ge11 hp hp9 hp2
  refine selfDualK_of (by omega) (lamC_kapK hp hp9 hp2) (lamC_UZ p) (fun _ z hj => lamC_uWK hp hp9 hp2 hj z)
    (lamC_cjK hp hp9 hp2) (fun g => ?_) (fun g h6 => dftW_offK hp hp9 hp2 (by omega) h6)
  refine eqv_trans (dftW_lamK hp hp9 hp2 (by omega) g) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm (ofW_intCast _)) (eqv_refl _))
    (eqv_symm (ofW_mul _ _)))) ?_
  refine eqv_trans (eqv_symm (ofW_mul _ _)) (ofW_eq ?_)
  generalize cjW (lamC p g) = x
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast, kapW] <;> push_cast <;> ring

/-- `Σ_{Nγ = m} Re λ(γ) Tr γ = 3 c_θ(m)`. -/
theorem hc3_2 (m : ℕ) : circ m (fun z => (lamC p z).re * trW z) = 3 * thetaG (chiI p) m :=
  (cUK_TC_circK hp hp9 hp2 (c := 4) (by decide) m).symm.trans (cUK_TC24K hp hp9 hp2 m)

/-- **Acceptance (`p ≡ 2`)**: `thetaFE_CK` through the generic adapter. -/
theorem thetaFE_CK' : ThetaFEPE (scK p (p_ge5K hp hp9 hp2)) 1 (thetaG (chiI p)) (tI_bdK hp hp9 hp2) := by
  have hp1 : 1 ≤ p := by have := p_ge11 hp hp9 hp2; omega
  have S := sd2 hp hp9 hp2
  have H := hc3_2 hp hp9 hp2
  have L : R.Eqv (scK p (p_ge5K hp hp9 hp2)).ℓ (R.lnat (2 * (p * 3) - 1) + delK) := ellK_eq hp1
  exact thetaFE_of_selfDualK S H (scK p (p_ge5K hp hp9 hp2)) L (tI_bdK hp hp9 hp2)

end P2

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_C'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_C'

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_CK'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_CK'

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sd5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sd5

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sd2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sd2
