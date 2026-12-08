import TDLean.Millennium.BSDCube2FE3
import TDLean.Millennium.BSDCubeFE4

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, functional equation IV: `Λ_p(2 − w) = Λ_p(w)`, choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2`, and `c_θ = thetaG (chiI p)` (`= 2aₙ` of the minimal model
`y² + y = x³ − (27p² + 1)/4`, `BSDCubeChar.thetaG_cube`):

* `scK`: the scale `ℓ = (1/2) log(9p²/32)` as a `ScaleE`;
* **`thetaFE_CK`**: `Φ_{c_θ}(−v − ℓ) = e^{2v} Φ_{c_θ}(v − ℓ)` (root number `+1`): the two-table
  transformation `PhiS_feq` (`M = 3p`, `N = 24p`) with its dual side collapsed (`PhiKK`,
  `Phi_sparse192`): `3 Φ(−u − log 6p) = 384 e^{2u} Φ(u − log 9p + log 192)`, shifted by
  `δ = −(1/2) log 128`;
* **`LamCK_feq`**: `Λ_p = LamCKE` is entire, `Λ_p(2 − w) = Λ_p(w)`, and on `Re w ≥ 3 + 1/(j+1)`
  `Λ_p(w) = e^{−w(lB − ℓ)} Γ(w) Σ c_θ(n) n^{−w}`;
* **`scK_N`**: `32 e^{2ℓ} = 9p²`, so `e^{ℓ − lB} = √(9p²)/2π` (conductor `9p²`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The scale `ℓ = (1/2) log(9p²/32)` -/

/-- `ℓ = (log p − log 4) + (1/2)(log 3 − log 2) + (1/2) log 3 = log p + log 3 − (5/2) log 2`. -/
abbrev ellK (p : ℕ) : R :=
  (R.lnat (p - 1) + -R.lnat 3) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 1) + R.ofQ (invSucc 1) * R.lnat 2

theorem ellK_le {p : ℕ} (hp1 : 1 ≤ p) : R.Le (ellK p) (R.lnat (18 * p - 1)) := by
  have hY : R.Le (R.ofQ 0) (R.lnat 3 + (R.lnat 2 + R.ofQ (mq 3 * invSucc 1) * R.lnat 1)) :=
    R.add_nonneg' (R.lnat_nonneg 3) (R.add_nonneg' (R.lnat_nonneg 2)
      (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.lnat_nonneg 1)))
  have e : R.Eqv (ellK p) ((R.lnat (p - 1) + (R.lnat 2 + (R.lnat 2 + R.lnat 1))) +
      -(R.lnat 3 + (R.lnat 2 + R.ofQ (mq 3 * invSucc 1) * R.lnat 1))) :=
    RE.eqv [R.lnat (p - 1), R.lnat 1, R.lnat 2, R.lnat 3]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 3))) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))
        (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.add (.var 0) (.add (.var 2) (.add (.var 2) (.var 1))))
        (.neg (.add (.var 3) (.add (.var 2) (.mul (.const (mq 3 * invSucc 1)) (.var 1))))))
      fun v => by qringP
  refine R.le_of_eqv_of_le e (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg hY)) ?_)
  refine R.eqv_trans ?_ (R.eqv_symm (lnat_18p hp1))
  exact RE.eqv [R.lnat (p - 1) + (R.lnat 2 + (R.lnat 2 + R.lnat 1))] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by qringP

/-- **The scale of `Λ_p`**, `p ≡ 2 (mod 9)`: `ℓ = (1/2) log(9p²/32)`, `0 ≤ ℓ ≤ 2^{18p − 1}`, `e^ℓ ≤ 18p`. -/
def scK (p : ℕ) (hp5 : 5 ≤ p) : ScaleE where
  ℓ := ellK p
  J := 18 * p - 1
  K := 18 * p - 1 + 1
  h0 := R.add_nonneg' (R.add_nonneg' (R.sub_nonneg (R.lnat_le (by omega)))
    (R.mul_nonneg (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.sub_nonneg (R.lnat_le (by omega)))))
    (R.mul_nonneg (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.lnat_nonneg 2))
  hJ := R.le_trans (ellK_le (by omega)) (lnat_le_pow _)
  hK := R.le_trans (R.exp_mono (ellK_le (by omega))) (R.le_of_eqv (R.exp_lnat _))

/-! ## 2. The self-dual theta transformation -/

/-- The shift `δ = −(1/2) log 128`. -/
abbrev delK : R := -(R.ofQ (invSucc 1) * R.lnat 127)

/-- `e^{2(v + δ)} · 384 = 3 e^{2v}`. -/
theorem expShiftK (v : R) :
    Eqv (exp (ofR (R.ofQ (mq 2) * (v + delK))) * ofZ 384) (ofZ 3 * exp (ofR (R.ofQ (mq 2) * v))) := by
  have h128 := R.exp_lnat 127
  have h3 := R.exp_lnat 2
  have c : R.Eqv (R.ofQ (mq 384)) (R.ofQ (mq (127 + 1)) * R.ofQ (mq (2 + 1))) :=
    RE.eqv [] (e1 := .const (mq 384)) (e2 := .mul (.const (mq (127 + 1))) (.const (mq (2 + 1)))) fun v => by qrCube
  refine eqv_trans (mul_respects (exp_ofR _) (eqv_refl _)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (exp_ofR _)))
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (eqv_trans (ofR_respects' ?_) (ofR_mul' _ _))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans c (R.mul_respects (R.eqv_symm h128) (R.eqv_symm h3)))) ?_
  refine R.eqv_trans ?_ (R.mul_respects h3 (R.eqv_refl _))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) ?_
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
  exact RE.eqv [v, R.lnat 2, R.lnat 127]
    (e1 := .add (.mul (.const (mq 2)) (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 2))))) (.add (.var 2) (.var 1)))
    (e2 := .add (.var 1) (.mul (.const (mq 2)) (.var 0))) fun w => by qringP

theorem lnat_191 : R.Eqv (R.lnat 191) (R.ofQ (mq 6) * R.lnat 1 + R.lnat 2) := by
  have h1 := lnat_add 63 2
  rw [show (63 + 1) * (2 + 1) - 1 = 191 from rfl] at h1
  exact R.eqv_trans (R.eqv_symm h1) (R.add_respects lnat_63 (R.eqv_refl _))

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

theorem p_ge5K : 5 ≤ p := by have := p_ge11 hp hp9 hp2; omega

/-- `−v − ℓ = −(v + δ) − log 6p`. -/
theorem shiftLK (v : R) : R.Eqv (-v + -ellK p) (-(v + delK) + -R.lnat (2 * (p * 3) - 1)) := by
  have h5 := p_ge11 hp hp9 hp2
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.add_respects
    (R.add_respects (R.eqv_refl _) (R.neg_respects SXT.lnat_3')) (R.eqv_refl _)) (R.eqv_refl _)))) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm lnat_127))))) (R.neg_respects (R.eqv_symm
      (R.eqv_trans (SXT.lnat_2M (by omega)) (R.add_respects (R.eqv_refl _) (lnat_3p (by omega)))))))
  exact RE.eqv [v, R.lnat (p - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.neg (.var 0)) (.neg (.add (.add (.add (.var 1) (.neg (.add (.var 2) (.var 2))))
      (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 2))))) (.mul (.const (invSucc 1)) (.var 3)))))
    (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 7)) (.var 2))))))
      (.neg (.add (.var 2) (.add (.var 3) (.var 1))))) fun w => by qringP

/-- `(v + δ) − log 9p + log 192 = v − ℓ`. -/
theorem shiftRK (v : R) : R.Eqv ((v + delK) + -R.lnat (3 * (p * 3) - 1) + R.lnat 191) (v + -ellK p) := by
  have h5 := p_ge11 hp hp9 hp2
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.mul_respects (R.eqv_refl _) lnat_127)))
      (R.neg_respects (R.eqv_trans (SXT.lnat_3M (by omega)) (R.add_respects (R.eqv_refl _) (lnat_3p (by omega))))))
    lnat_191) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.add_respects
    (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm SXT.lnat_3'))) (R.eqv_refl _)) (R.eqv_refl _))))
  exact RE.eqv [v, R.lnat (p - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 7)) (.var 2)))))
      (.neg (.add (.var 3) (.add (.var 3) (.var 1))))) (.add (.mul (.const (mq 6)) (.var 2)) (.var 3)))
    (e2 := .add (.var 0) (.neg (.add (.add (.add (.var 1) (.neg (.add (.var 2) (.var 2))))
      (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 2))))) (.mul (.const (invSucc 1)) (.var 3))))) fun w => by qringP

/-- **The self-dual theta transformation of `x³ + y³ = p`**, `p ≡ 2 (mod 9)` prime:
`Φ(−v − ℓ) = e^{2v} Φ(v − ℓ)` for `Φ = Φ_{c_θ}`, `ℓ = (1/2) log(9p²/32)` (root number `+1`). -/
theorem thetaFE_CK : ThetaFEPE (scK p (p_ge5K hp hp9 hp2)) 1 (thetaG (chiI p)) (tI_bdK hp hp9 hp2) := by
  have h5 := p_ge11 hp hp9 hp2
  have hN : p * 3 * 2 * 4 - 1 + 1 = p * 3 * 2 * 4 := by omega
  intro v
  show Eqv (MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (-v + -ellK p))
    (ofZ 1 * (exp (ofR (R.ofQ (mq 2) * v)) * MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (v + -ellK p)))
  have F := SXT.PhiS_feq (M := p * 3) (P := p * 3 * 2 * 4 - 1) (by omega) (by omega) (T := TC p)
    (fun r _ s _ => TC_bd p r s) (c := fun m => 3 * thetaG (chiI p) m)
    (fun m => by rw [hN]; exact (cUK_TC24K hp hp9 hp2 (m + 1)).symm)
    (fun n hn => by rw [hN]; exact cUK_TC24_offK hp hp9 hp2 n hn) (t3_bdK hp hp9 hp2) (v + delK)
  have A := PhiKK hp hp9 hp2 hN ((v + delK) + -R.lnat (3 * (p * 3) - 1))
  have Sp := Phi_sparse192 (tI_bdK hp hp9 hp2) (tsp192_bd hp hp9 hp2) ((v + delK) + -R.lnat (3 * (p * 3) - 1))
  have T3 := Phi_three (tI_bdK hp hp9 hp2) (t3_bdK hp hp9 hp2) (-(v + delK) + -R.lnat (2 * (p * 3) - 1))
  have r1 := MCx.Phi_respects (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (shiftLK hp hp9 hp2 v)
  have r2 := MCx.Phi_respects (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (shiftRK hp hp9 hp2 v)
  have K : Eqv (ofZ 3 * MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (-(v + delK) + -R.lnat (2 * (p * 3) - 1)))
      (ofZ 3 * (exp (ofR (R.ofQ (mq 2) * v)) * MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (v + -ellK p))) := by
    refine eqv_trans (eqv_symm T3) (eqv_trans F ?_)
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans A (mul_respects (eqv_refl _) (eqv_trans Sp r2)))) ?_
    refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (eqv_trans (mul_respects (expShiftK v) (eqv_refl _)) ?_)
    exact Cx.mul_assoc _ _ _
  generalize MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (-(v + delK) + -R.lnat (2 * (p * 3) - 1)) = X at r1 K
  generalize exp (ofR (R.ofQ (mq 2) * v)) * MCx.Phi (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (v + -ellK p) = Y at K ⊢
  refine eqv_trans r1 ?_
  refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 2)) (.mul (.const (ofInt 3)) (.var 0)))
    (fun w => by cering2) (fun w => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) K) ?_
  exact CE.eqv [Y] (e1 := .mul (.const (invSucc 2)) (.mul (.const (ofInt 3)) (.var 0)))
    (e2 := .mul (.const (ofInt 1)) (.var 0)) (fun w => by cering2) (fun w => by cering2)

/-! ## 3. The completed `L`-function -/

/-- **`Λ_p(w) = (√(9p²)/2π)^w Γ(w) Σ c_θ(n) n^{−w}`**, continued (`c_θ = 2aₙ(x³ + y³ = p)`). -/
def LamCKE (w : Cx) : Cx := LamPE (scK p (p_ge5K hp hp9 hp2)) 1 (thetaG (chiI p)) (tI_bdK hp hp9 hp2) w

/-- **The functional equation of `x³ + y³ = p`**, `p ≡ 2 (mod 9)` prime, `p ≠ 2`: `Λ_p` is entire,
`Λ_p(2 − w) = Λ_p(w)`, and on `Re w ≥ 3 + 1/(j+1)`, `Λ_p(w) = e^{−w(lB − ℓ)} Γ(w) Σ c_θ(n) n^{−w}`
with `32 e^{2ℓ} = 9p²` (`scK_N`). -/
theorem LamCK_feq :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamCKE hp hp9 hp2 w)) ∧
    (∀ w : Cx, Eqv (LamCKE hp hp9 hp2 (MCx.two + -w)) (ofZ 1 * LamCKE hp hp9 hp2 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamCKE hp hp9 hp2 w)
        ((exp (-(w * ofR (lB + -(scK p (p_ge5K hp hp9 hp2)).ℓ))) * Gam 1 S w (zstripB hσ) hS) *
          LB (thetaG (chiI p)) (tI_bdK hp hp9 hp2) hσ) :=
  LamP_continuationE _ _ _ _ rfl (thetaFE_CK hp hp9 hp2)

omit hp hp9 hp2 in
/-- **`32 e^{2ℓ} = 9p²`**: the scale of `Λ_p` is `e^{ℓ − lB} = √(9p²)/2π`, the conductor `9p²`. -/
theorem scK_N (hp5 : 5 ≤ p) :
    R.Eqv (R.ofQ (mq 32) * R.exp ((scK p hp5).ℓ + (scK p hp5).ℓ)) (R.ofQ (mq (9 * (p * p)))) := by
  show R.Eqv (R.ofQ (mq 32) * R.exp (ellK p + ellK p)) _
  have hq := R.exp_lnat (p - 1)
  rw [show p - 1 + 1 = p by omega] at hq
  have h1 := R.exp_lnat 1
  have h2 := R.exp_lnat 2
  have h3 := R.exp_lnat 3
  have c32 : R.Eqv (R.ofQ (mq 32)) (R.ofQ (mq (3 + 1)) * R.ofQ (mq (3 + 1)) * R.ofQ (mq (1 + 1))) :=
    RE.eqv [] (e1 := .const (mq 32)) (e2 := .mul (.mul (.const (mq (3 + 1))) (.const (mq (3 + 1)))) (.const (mq (1 + 1))))
      fun v => by qrCube
  have c9 : R.Eqv (R.ofQ (mq p) * R.ofQ (mq p) * R.ofQ (mq (2 + 1)) * R.ofQ (mq (2 + 1)))
      (R.ofQ (mq (9 * (p * p)))) :=
    RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq p)) (.const (mq p))) (.const (mq (2 + 1)))) (.const (mq (2 + 1))))
      (e2 := .const (mq (9 * (p * p)))) fun v => by qrCube
  refine R.eqv_trans (R.mul_respects (R.eqv_trans c32 (R.mul_respects (R.mul_respects (R.eqv_symm h3) (R.eqv_symm h3))
    (R.eqv_symm h1))) (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ c9
  refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.mul_respects hq hq) h2) h2)
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) ?_
  refine R.eqv_trans ?_ (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _)))
  refine R.exp_respects ?_
  exact RE.eqv [R.lnat (p - 1), R.lnat 1, R.lnat 2, R.lnat 3]
    (e1 := .add (.add (.add (.var 3) (.var 3)) (.var 1))
      (.add (.add (.add (.add (.var 0) (.neg (.var 3))) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))
          (.mul (.const (invSucc 1)) (.var 2)))
        (.add (.add (.add (.var 0) (.neg (.var 3))) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))
          (.mul (.const (invSucc 1)) (.var 2)))))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.var 2)) (.var 2)) fun v => by qringP

end P2

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.scK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.scK

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaFE_CK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaFE_CK

/-- info: 'TDLean.Millennium.BSD.SX.CS.LamCK_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.LamCK_feq

/-- info: 'TDLean.Millennium.BSD.SX.CS.scK_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.scK_N
