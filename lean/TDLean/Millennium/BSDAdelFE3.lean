import TDLean.Millennium.BSDAdelFE2
import TDLean.Millennium.BSDCube2FE4

/-!
# Adelic-lite layer over `ℤ[ω]`, G2 (adapter) III: the theta functional equation from a self-dual package,
choice-free

The λ-parametric version of `BSDCubeFE3/4` / `BSDCube2FE3/4`. From the finite transforms of `BSDAdelFE1`
and the lattice coefficients of `BSDAdelFE2`, the generic `PhiS_feq` (any box modulus `M = Q`) gives:

* `thetaFE_L` (`κ = 1`): `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)` for `ℓ = log 2Q + δ`, `δ = (1/2) log(3/128)`,
  i.e. `ℓ = (1/2) log(3Q²/32)`;
* `thetaFE_LK` (`κ = 1 + 2ω`, `Q = 3Q'`): the same with `δ = −(1/2) log 128`, i.e. `ℓ = (1/2) log(Q²/32)`.

In both cases `ℓ = (1/2) log(N/32)` with `N = 3 N(f)` the conductor. The adapters `thetaFE_of_selfDual1` and
`thetaFE_of_selfDualK` consume the `SelfDual` package of `BSDAdelGlue` (the global box identity
`L(λ, κγ) = N(κ) conj λ(γ) ε f̄`) plus the definition of the theta coefficients `c` as circle sums
(`Σ_{Nγ = m} Re λ(γ) Tr γ = 3 c(m)`), and return `ThetaFEPE sc ε c`.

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

/-! ## 1. Constants -/

/-- `e^{KKs Q} · √3 · 8Q · (1/3) · 384Q = 128`. -/
theorem constA {Q : ℕ} (hp1 : 1 ≤ Q) :
    R.Eqv (R.exp (SXT.KKs (Q)) * sq3 * (R.ofQ (mq (Q * 2 * 4)) * R.ofQ (invSucc 2) * R.ofQ (mq (384 * Q))))
      (R.ofQ (mq 128)) := by
  have h1 := R.exp_lnat 1
  have hm := R.exp_lnat (Q - 1)
  rw [show Q - 1 + 1 = Q by omega] at hm
  have eA : R.Eqv (R.exp (SXT.KKs (Q)) * sq3) (R.exp (-(R.ofQ (mq 3) * R.lnat 1) + -(R.ofQ (mq 2) * R.lnat (Q - 1)))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat 1, R.lnat (Q - 1), R.lnat 2]
      (e1 := .add (.add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
        (.neg (.mul (.const (invSucc 1)) (.var 2)))) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1)))) fun v => by qringP))
  have eQ' : R.Eqv (R.ofQ (mq (Q * 2 * 4)) * R.ofQ (invSucc 2) * R.ofQ (mq (384 * Q)))
      (R.ofQ (mq 128) * (R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) *
        R.ofQ (mq (Q)) * R.ofQ (mq (Q)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq (Q * 2 * 4))) (.const (invSucc 2))) (.const (mq (384 * Q))))
      (e2 := .mul (.const (mq 128)) (.mul (.mul (.mul (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1))))
        (.const (mq (1 + 1)))) (.const (mq (Q)))) (.const (mq (Q))))) fun v => by qrCube
  refine R.eqv_trans (R.mul_respects eA eQ') ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm h1) (R.eqv_symm h1)) (R.eqv_symm h1))
      (R.eqv_symm hm)) (R.eqv_symm hm)))) ?_
  generalize R.lnat 1 = a
  generalize R.lnat (Q - 1) = b
  have e5 : R.Eqv (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) * (R.exp a * R.exp a * R.exp a * R.exp b * R.exp b))
      (R.ofQ 1) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))) (R.eqv_refl _))))) ?_
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [a, b] (e1 := .add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
      (.add (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 1)) (.var 1))) (e2 := .const 0) fun v => by qringP
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects e5 (R.eqv_refl (R.ofQ (mq 128)))) ?_)
  · generalize R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) = X
    generalize R.exp a = A
    generalize R.exp b = B
    exact RE.eqv [X, A, B] (e1 := .mul (.var 0) (.mul (.const (mq 128)) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2)))) (e2 := .mul (.mul (.var 0) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2))) (.const (mq 128))) fun v => by qringP
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq 128))) (e2 := .const (mq 128)) fun v => by qrCube

/-- `e^{KKs Q} · √3 · 8Q · 384Q = 384`. -/
theorem constAK {Q : ℕ} (hp1 : 1 ≤ Q) :
    R.Eqv (R.exp (SXT.KKs (Q)) * sq3 * (R.ofQ (mq (Q * 2 * 4)) * R.ofQ (mq (384 * Q))))
      (R.ofQ (mq 384)) := by
  have h1 := R.exp_lnat 1
  have hm := R.exp_lnat (Q - 1)
  rw [show Q - 1 + 1 = Q by omega] at hm
  have eA : R.Eqv (R.exp (SXT.KKs (Q)) * sq3) (R.exp (-(R.ofQ (mq 3) * R.lnat 1) + -(R.ofQ (mq 2) * R.lnat (Q - 1)))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat 1, R.lnat (Q - 1), R.lnat 2]
      (e1 := .add (.add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
        (.neg (.mul (.const (invSucc 1)) (.var 2)))) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1)))) fun v => by qringP))
  have eQ' : R.Eqv (R.ofQ (mq (Q * 2 * 4)) * R.ofQ (mq (384 * Q)))
      (R.ofQ (mq 384) * (R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) *
        R.ofQ (mq (Q)) * R.ofQ (mq (Q)))) :=
    RE.eqv [] (e1 := .mul (.const (mq (Q * 2 * 4))) (.const (mq (384 * Q))))
      (e2 := .mul (.const (mq 384)) (.mul (.mul (.mul (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1))))
        (.const (mq (1 + 1)))) (.const (mq (Q)))) (.const (mq (Q))))) fun v => by qrCube
  refine R.eqv_trans (R.mul_respects eA eQ') ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm h1) (R.eqv_symm h1)) (R.eqv_symm h1))
      (R.eqv_symm hm)) (R.eqv_symm hm)))) ?_
  generalize R.lnat 1 = a
  generalize R.lnat (Q - 1) = b
  have e5 : R.Eqv (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) * (R.exp a * R.exp a * R.exp a * R.exp b * R.exp b))
      (R.ofQ 1) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))) (R.eqv_refl _))))) ?_
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [a, b] (e1 := .add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
      (.add (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 1)) (.var 1))) (e2 := .const 0) fun v => by qringP
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects e5 (R.eqv_refl (R.ofQ (mq 384)))) ?_)
  · generalize R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) = X
    generalize R.exp a = A
    generalize R.exp b = B
    exact RE.eqv [X, A, B] (e1 := .mul (.var 0) (.mul (.const (mq 384)) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2)))) (e2 := .mul (.mul (.var 0) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2))) (.const (mq 384))) fun v => by qringP
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq 384))) (e2 := .const (mq 384)) fun v => by qrCube


/-- The weight constant `e^{KKs} · 8Q · i(1 + 2ω)/3`. -/
abbrev C1L (P : ℕ) (Q : ℕ) : Cx := ofR (R.exp (SXT.KKs (Q))) * ofR (R.ofQ (mq (P + 1))) *
  (I * (ofR (R.ofQ 1) + ofZ 2 * Wc) * ofR (R.ofQ (invSucc 2)))

theorem C1L_val {Q P : ℕ} (hP : P + 1 = Q * 2 * 4) (X : ℤ) :
    Eqv (C1L P Q * ofZ (-(((384 * Q : ℕ) : ℤ) * X))) (ofZ (128 * X)) := by
  have hp1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; simp at hP
    · exact h
  unfold C1L
  rw [hP]
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects Zc (eqv_refl _)))
    (eqv_trans (ofZ_negE _) (neg_respects (ofZ_mul _ _)))) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (Q))), ofR (R.ofQ (mq (Q * 2 * 4))), ofR sq3,
      ofR (R.ofQ (invSucc 2)), ofZ ((384 * Q : ℕ) : ℤ), ofZ X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.neg (.var 2)) (.var 3))) (.neg (.mul (.var 4) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 1) (.var 3)) (.var 4))) (.var 5))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _))
    (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)) (eqv_symm (ofR_mul' _ _))))
    (eqv_symm (ofR_mul' _ _))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (ofR_respects' (constA hp1)) (eqv_refl _)) ?_
  exact eqv_symm (ofZ_mul _ _)


/-- The weight constant `e^{KKs} · 8Q · √3`. -/
abbrev C2L (P : ℕ) (Q : ℕ) : Cx := ofR (R.exp (SXT.KKs (Q))) * ofR (R.ofQ (mq (P + 1))) * ofR sq3

theorem C2L_val {Q P : ℕ} (hP : P + 1 = Q * 2 * 4) (X : ℤ) :
    Eqv (C2L P Q * ofZ (((384 * Q : ℕ) : ℤ) * X)) (ofZ (384 * X)) := by
  have hp1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; simp at hP
    · exact h
  unfold C2L
  rw [hP]
  refine eqv_trans (mul_respects (eqv_refl _) (ofZ_mul _ _)) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (Q))), ofR (R.ofQ (mq (Q * 2 * 4))), ofR sq3,
      ofZ ((384 * Q : ℕ) : ℤ), ofZ X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _))
    (eqv_symm (ofR_mul' _ _))) (eqv_symm (ofR_mul' _ _))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (ofR_respects' (constAK hp1)) (eqv_refl _)) ?_
  exact eqv_symm (ofZ_mul _ _)


/-- `E₁ · 128 = 3 E₂` carries the root number `ε` along. -/
theorem epsShift {E1 E2 Z128 Z3 Ze F : Cx} (h : Eqv (E1 * Z128) (Z3 * E2)) :
    Eqv (E1 * ((Z128 * Ze) * F)) (Z3 * (Ze * (E2 * F))) := by
  refine eqv_trans (CE.eqv [E1, Z128, Ze, F] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects h (eqv_refl _)) ?_
  exact CE.eqv [Z3, E2, Ze, F] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))) (fun v => by cering2) (fun v => by cering2)

/-- `X = (1/3)(3X)`, and `3X = 3Y ⇒ X = Y`. -/
theorem third_cancel {X Y : Cx} (h : Eqv (ofZ 3 * X) (ofZ 3 * Y)) : Eqv X Y := by
  refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 2)) (.mul (.const (ofInt 3)) (.var 0)))
    (fun w => by cering2) (fun w => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) h) ?_
  exact CE.eqv [Y] (e1 := .mul (.const (invSucc 2)) (.mul (.const (ofInt 3)) (.var 0)))
    (e2 := .var 0) (fun w => by cering2) (fun w => by cering2)

/-! ## 2. The scale -/

/-- `−v − ℓ = −(v + δ) − log 2Q` for `ℓ = log 2Q + δ`. -/
theorem shiftL1 {Q : ℕ} {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delC)) (v : R) :
    R.Eqv (-v + -ℓ) (-(v + delC) + -R.lnat (2 * Q - 1)) := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hℓ)) ?_
  exact RE.eqv [v, R.lnat (2 * Q - 1), R.lnat 2, R.lnat 127]
    (e1 := .add (.neg (.var 0)) (.neg (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 3)))))))
    (e2 := .add (.neg (.add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 3)))))) (.neg (.var 1)))
    fun w => by qringP

/-- `(v + δ) − log 3Q + log 64 = v − ℓ` for `ℓ = log 2Q + δ`, `δ = (1/2) log(3/128)`. -/
theorem shiftR1 {Q : ℕ} (hQ : 1 ≤ Q) {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delC)) (v : R) :
    R.Eqv ((v + delC) + -R.lnat (3 * Q - 1) + R.lnat 63) (v + -ℓ) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) (R.neg_respects lnat_127)))) (R.neg_respects (SXT.lnat_3M hQ))) lnat_63) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (R.eqv_trans hℓ
    (R.add_respects (SXT.lnat_2M hQ) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.neg_respects lnat_127))))))))
  exact RE.eqv [v, R.lnat (Q - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.mul (.const (mq 7)) (.var 2))))))
      (.neg (.add (.var 3) (.var 1)))) (.mul (.const (mq 6)) (.var 2)))
    (e2 := .add (.var 0) (.neg (.add (.add (.var 2) (.var 1))
      (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.mul (.const (mq 7)) (.var 2))))))))
    fun w => by qringP

/-- `−v − ℓ = −(v + δ) − log 2Q` for `ℓ = log 2Q + δ` (`κ = 1 + 2ω`). -/
theorem shiftLK1 {Q : ℕ} {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delK)) (v : R) :
    R.Eqv (-v + -ℓ) (-(v + delK) + -R.lnat (2 * Q - 1)) := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hℓ)) ?_
  exact RE.eqv [v, R.lnat (2 * Q - 1), R.lnat 127]
    (e1 := .add (.neg (.var 0)) (.neg (.add (.var 1) (.neg (.mul (.const (invSucc 1)) (.var 2))))))
    (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 2))))) (.neg (.var 1)))
    fun w => by qringP

/-- `(v + δ) − log 3Q + log 192 = v − ℓ` for `ℓ = log 2Q + δ`, `δ = −(1/2) log 128`. -/
theorem shiftRK1 {Q : ℕ} (hQ : 1 ≤ Q) {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (2 * Q - 1) + delK)) (v : R) :
    R.Eqv ((v + delK) + -R.lnat (3 * Q - 1) + R.lnat 191) (v + -ℓ) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.mul_respects (R.eqv_refl _) lnat_127))) (R.neg_respects (SXT.lnat_3M hQ))) lnat_191) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (R.eqv_trans hℓ
    (R.add_respects (SXT.lnat_2M hQ) (R.neg_respects (R.mul_respects (R.eqv_refl _) lnat_127)))))))
  exact RE.eqv [v, R.lnat (Q - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 7)) (.var 2)))))
      (.neg (.add (.var 3) (.var 1)))) (.add (.mul (.const (mq 6)) (.var 2)) (.var 3)))
    (e2 := .add (.var 0) (.neg (.add (.add (.var 2) (.var 1))
      (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 7)) (.var 2)))))))
    fun w => by qringP

/-! ## 3. `κ = 1` -/

section One

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hu : ∀ z, UZ (lam z))
  (huE : ∀ {j : ℕ}, j < 6 → ∀ z, lam (uW j * z) = cjW (uW j) * lam z)
  (hcE : ∀ z, lam (cjW z) = cjW (lam z)) (hneg : ∀ z, lam (-z) = -lam z)
  (hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q)))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
include hQ hper hu huE hcE hneg hon hc3

/-- `cUK 2 0 (8Q) V n = −384Q · ε [64 ∣ n] c(n/64)`. -/
theorem cUK_VL_sp (n : ℕ) :
    SXT.cUK 2 0 (Q * 2 * 4) (VL ε Q lam) n = -(((384 * Q : ℕ) : ℤ) * (ε * SXT.spK 64 c n)) := by
  unfold SXT.spK
  by_cases h : n % 64 = 0
  · rw [if_pos h]
    have e := cUK_VL (ε := ε) hQ hper huE hcE hc3 (n / 64)
    rw [show 64 * (n / 64) = n by omega] at e
    rw [e]; push_cast; ring
  · rw [if_neg h, cUK_VL_off (ε := ε) hQ hper n h]; ring

/-- **The finite identity**: `Σ_{k,l<N} κ_{kl} c'_{kl}(n) = 128 ε · [64 ∣ n] c(n/64)`, `N = 8Q`. -/
theorem kap_sumL {P : ℕ} (hP : P + 1 = Q * 2 * 4) (n : ℕ) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS Q P (TL lam) k l * ofZ (SXT.csS (P + 1) k l n)) (P + 1)) (P + 1))
      (ofZ (128 * (ε * SXT.spK 64 c n))) := by
  have hPm : Q * 2 * 4 - 1 = P := by omega
  have t1 : ∀ k l, Eqv (SXT.kapS Q P (TL lam) k l * ofZ (SXT.csS (P + 1) k l n))
      (C1L P Q * ofZ (VL ε Q lam k l * SXT.csS (P + 1) k l n)) := fun k l => by
    have hU := Uh_TL hQ hper hcE hneg hon k l
    rw [hPm] at hU
    unfold SXT.kapS SXT.KcS
    refine eqv_trans (mul_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) negI_split))
      (eqv_refl _)) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs Q)), ofR (R.ofQ (mq (P + 1))), ofR (R.ofQ 1) + ofZ 2 * Wc,
        I * (ofR (R.ofQ 1) + ofZ 2 * Wc) * ofR (R.ofQ (invSucc 2)), QTh.Uh P (TL lam) k l, ofZ (SXT.csS (P + 1) k l n)]
      (e1 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 4)) (.var 5))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 2) (.var 4)) (.var 5)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    exact mul_respects (eqv_refl _) (eqv_trans (mul_respects hU (eqv_refl _)) (eqv_symm (ofZ_mul _ _)))
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_respects' fun l _ => t1 k l)
    (eqv_symm (mul_esum' _ _ _))) ?_
  refine eqv_trans (eqv_symm (mul_esum' _ _ _)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun k _ => esum_ofZ _ _) (esum_ofZ _ _))) ?_
  have e : chIsum (fun k => chIsum (fun l => VL ε Q lam k l * SXT.csS (P + 1) k l n) (P + 1)) (P + 1) =
      -(((384 * Q : ℕ) : ℤ) * (ε * SXT.spK 64 c n)) := by
    rw [cUK_ind_lin (Nat.succ_pos P) 2 0 (VL ε Q lam) n, show P.succ = Q * 2 * 4 from hP]
    exact cUK_VL_sp hQ hper hu huE hcE hneg hon hc3 n
  rw [e]
  exact C1L_val hP _


/-- `|c(n)| ≤ 8n`. -/
theorem tL_bd : CBd c 8 := fun m => by
  have h := SXT.cUK_lin (N := Q * 2 * 4) (by omega) 0 2 (fun r _ s _ => TL_bd hu r s) (4 * (m + 1))
  rw [cUK_TL4 hQ hper hc3, Int.natAbs_mul] at h
  generalize (c (m + 1)).natAbs = X at h ⊢
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this] at h
  omega

theorem t3L_bd : CBd (fun m => 3 * c m) 24 := fun m => by
  have h := tL_bd hQ hper hu huE hcE hneg hon hc3 m
  show (3 * c (m + 1)).natAbs ≤ 24 * (m + 1)
  rw [Int.natAbs_mul]
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this]; omega

theorem tspL_bd : CBd (SXT.spK 64 c) 8 := fun m => by
  show (if (m + 1) % 64 = 0 then c ((m + 1) / 64) else 0).natAbs ≤ 8 * (m + 1)
  by_cases h : (m + 1) % 64 = 0
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 64 = j + 1 := ⟨(m + 1) / 64 - 1, by omega⟩
    have hb := tL_bd hQ hper hu huE hcE hneg hon hc3 j
    rw [hj]
    generalize (c (j + 1)).natAbs = X at hb ⊢
    omega
  · rw [if_neg h]; exact Nat.zero_le _

/-- **The dual side collapses**: `Σ_{k,l<8Q} κ_{kl} Φ_{c'_{kl}}(t) = 128 ε Φ_{c₆₄}(t)`. -/
theorem PhiKL {P : ℕ} (hP : P + 1 = Q * 2 * 4) (u : R) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS Q P (TL lam) k l *
        MCx.Phi (SXT.csS (P + 1) k l) (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1))
      (ofZ (128 * ε) * MCx.Phi (SXT.spK 64 (c)) (tspL_bd hQ hper hu huE hcE hneg hon hc3) u) := by
  unfold MCx.Phi
  have i0 : ∀ k, Eqv (esum (fun l => SXT.kapS Q P (TL lam) k l * dLim (qB (SXT.csS (P + 1) k l) u)
        (qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u)) (P + 1))
      (dLim (fun m => esum (fun l => SXT.kapS Q P (TL lam) k l * qB (SXT.csS (P + 1) k l) u m) (P + 1))
        (QG.dbLin (SXT.kapS Q P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
          (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
          (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1))) := fun k =>
    QG.dLin (SXT.kapS Q P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)
  refine eqv_trans (esum_respects' fun k _ => i0 k) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_symm (QG.one_mulC _)) ?_
  refine eqv_trans (QG.dLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => QG.dbLin (SXT.kapS Q P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1)) ?_
  refine eqv_trans ?_ (dLim_cmul _ _ (DBound_cmul _ (qB_dbound (tspL_bd hQ hper hu huE hcE hneg hon hc3) u)))
  refine dLim_congr _ _ fun m => ?_
  show Eqv (esum (fun k => ofR (R.ofQ 1) * esum (fun l => SXT.kapS Q P (TL lam) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))) (P + 1)) (P + 1))
    (ofZ (128 * ε) * (ofZ (SXT.spK 64 (c) (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))))
  generalize exp (-ofR (R.exp (Lb m) * R.exp u)) = E
  have i1 : ∀ k, Eqv (ofR (R.ofQ 1) * esum (fun l => SXT.kapS Q P (TL lam) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * E)) (P + 1))
      (esum (fun l => SXT.kapS Q P (TL lam) k l * ofZ (SXT.csS (P + 1) k l (m + 1))) (P + 1) * E) := fun k =>
    eqv_trans (QG.one_mulC _) (eqv_trans (esum_respects' fun l _ => eqv_symm (Cx.mul_assoc _ _ _))
      (QG.esum_mulR _ _ _))
  refine eqv_trans (eqv_trans (esum_respects' fun k _ => i1 k) (QG.esum_mulR _ _ _)) ?_
  refine eqv_trans (mul_respects (kap_sumL hQ hper hu huE hcE hneg hon hc3 hP (m + 1)) (eqv_refl _)) ?_
  rw [show (128 : ℤ) * (ε * SXT.spK 64 c (m + 1)) = 128 * ε * SXT.spK 64 c (m + 1) by ring]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)


/-- **The theta functional equation** (`κ = 1`): `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)` for `ℓ = log 2Q + δ`. -/
theorem thetaFE_L (sc : ScaleE) (hℓ : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC)) {B : ℕ} (hc : CBd c B) :
    ThetaFEPE sc ε c hc := by
  have hN : Q * 2 * 4 - 1 + 1 = Q * 2 * 4 := by omega
  intro v
  show Eqv (MCx.Phi c hc (-v + -sc.ℓ)) (ofZ ε * (exp (ofR (R.ofQ (mq 2) * v)) * MCx.Phi c hc (v + -sc.ℓ)))
  have F := SXT.PhiS_feq (M := Q) (P := Q * 2 * 4 - 1) hQ (by omega) (T := TL lam)
    (fun r _ s _ => TL_bd hu r s) (c := fun m => 3 * c m)
    (fun m => by rw [hN]; exact (cUK_TL4 hQ hper hc3 (m + 1)).symm)
    (fun n hn => by rw [hN]; exact cUK_TL_off hQ hper n hn) (t3L_bd hQ hper hu huE hcE hneg hon hc3) (v + delC)
  have A := PhiKL hQ hper hu huE hcE hneg hon hc3 hN ((v + delC) + -R.lnat (3 * Q - 1))
  have Sp := Phi_sparse64 hc (tspL_bd hQ hper hu huE hcE hneg hon hc3) ((v + delC) + -R.lnat (3 * Q - 1))
  have T3 := Phi_three hc (t3L_bd hQ hper hu huE hcE hneg hon hc3) (-(v + delC) + -R.lnat (2 * Q - 1))
  have r1 := MCx.Phi_respects c hc (shiftL1 hℓ v)
  have r2 := MCx.Phi_respects c hc (shiftR1 hQ hℓ v)
  refine eqv_trans r1 (third_cancel ?_)
  refine eqv_trans (eqv_symm T3) (eqv_trans F ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans A (mul_respects (ofZ_mul _ _) (eqv_trans Sp r2)))) ?_
  exact epsShift (expShiftC v)

end One

/-! ## 4. `κ = 1 + 2ω` -/

section Kap

variable {Q' : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ' : 1 ≤ Q')
  (hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z)
  (hu : ∀ z, UZ (lam z))
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hon : ∀ g, Eqv (dftW (Q' * 3 - 1) lam (kapW * g))
    (ofW (cjW (lam g) * (((ε * ((Q' * 3 : ℕ) : ℤ) : ℤ) : ZW) * kapW))))
  (hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q' * 3 - 1) lam g) (ofR (R.ofQ 0)))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)
include hQ' hperK hu hcE hon hoff hc3

/-- `cUK 2 0 (8Q) V n = 384Q · ε [192 ∣ n] c(n/192)`. -/
theorem cUK_VLK_sp (n : ℕ) :
    SXT.cUK 2 0 (Q' * 3 * 2 * 4) (VLK ε (Q' * 3) lam) n = ((384 * (Q' * 3) : ℕ) : ℤ) * (ε * SXT.spK 192 c n) := by
  unfold SXT.spK
  by_cases h : n % 192 = 0
  · rw [if_pos h]
    have e := cUK_VLK (ε := ε) hQ' hperK hcE hc3 (n / 192)
    rw [show 192 * (n / 192) = n by omega] at e
    rw [e]; push_cast; ring
  · rw [if_neg h, cUK_VLK_off (ε := ε) hQ' hperK n h]; ring

/-- **The finite identity**: `Σ_{k,l<N} κ_{kl} c'_{kl}(n) = 384 ε · [192 ∣ n] c(n/192)`, `N = 8Q`. -/
theorem kap_sumLK {P : ℕ} (hP : P + 1 = Q' * 3 * 2 * 4) (n : ℕ) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l * ofZ (SXT.csS (P + 1) k l n)) (P + 1)) (P + 1))
      (ofZ (384 * (ε * SXT.spK 192 c n))) := by
  have hPm : Q' * 3 * 2 * 4 - 1 = P := by omega
  have t1 : ∀ k l, Eqv (SXT.kapS (Q' * 3) P (TL lam) k l * ofZ (SXT.csS (P + 1) k l n))
      (C2L P (Q' * 3) * ofZ (VLK ε (Q' * 3) lam k l * SXT.csS (P + 1) k l n)) := fun k l => by
    have hU := Uh_TLK (Q := Q' * 3) (by omega) (per_of_perK hperK) hcE hon hoff k l
    rw [hPm] at hU
    unfold SXT.kapS SXT.KcS
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) hU) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (Q' * 3))), ofR (R.ofQ (mq (P + 1))), ofR (R.ofQ 1) + ofZ 2 * Wc,
        ofZ (VLK ε (Q' * 3) lam k l), ofZ (SXT.csS (P + 1) k l n)]
      (e1 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.neg .ci))) (.mul (.var 2) (.var 3))) (.var 4))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.neg (.mul .ci (.var 2)))) (.mul (.var 3) (.var 4)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (neg_respects Zc)) (eqv_symm (ofZ_mul _ _))) ?_
    refine mul_respects ?_ (eqv_refl _)
    have hc : ∀ E0 N0 S : Cx, Eqv ((E0 * N0) * - -S) ((E0 * N0) * S) := fun E0 N0 S =>
      CE.eqv [E0, N0, S] (e1 := .mul (.mul (.var 0) (.var 1)) (.neg (.neg (.var 2))))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering2) (fun v => by cering2)
    exact hc _ _ _
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_respects' fun l _ => t1 k l)
    (eqv_symm (mul_esum' _ _ _))) ?_
  refine eqv_trans (eqv_symm (mul_esum' _ _ _)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun k _ => esum_ofZ _ _) (esum_ofZ _ _))) ?_
  have e : chIsum (fun k => chIsum (fun l => VLK ε (Q' * 3) lam k l * SXT.csS (P + 1) k l n) (P + 1)) (P + 1) =
      ((384 * (Q' * 3) : ℕ) : ℤ) * (ε * SXT.spK 192 c n) := by
    rw [cUK_ind_lin (Nat.succ_pos P) 2 0 (VLK ε (Q' * 3) lam) n, show P.succ = Q' * 3 * 2 * 4 from hP]
    exact cUK_VLK_sp hQ' hperK hu hcE hon hoff hc3 n
  rw [e]
  exact C2L_val hP _


/-- `|c(n)| ≤ 8n`. -/
theorem tLK_bd : CBd c 8 := fun m => by
  have h := SXT.cUK_lin (N := Q' * 3 * 2 * 4) (by omega) 0 2 (fun r _ s _ => TL_bd hu r s) (4 * (m + 1))
  rw [cUK_TL4 (Q := Q' * 3) (by omega) (per_of_perK hperK) hc3, Int.natAbs_mul] at h
  generalize (c (m + 1)).natAbs = X at h ⊢
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this] at h
  omega

theorem t3LK_bd : CBd (fun m => 3 * c m) 24 := fun m => by
  have h := tLK_bd hQ' hperK hu hcE hon hoff hc3 m
  show (3 * c (m + 1)).natAbs ≤ 24 * (m + 1)
  rw [Int.natAbs_mul]
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this]; omega

theorem tsp192L_bd : CBd (SXT.spK 192 c) 8 := fun m => by
  show (if (m + 1) % 192 = 0 then c ((m + 1) / 192) else 0).natAbs ≤ 8 * (m + 1)
  by_cases h : (m + 1) % 192 = 0
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 192 = j + 1 := ⟨(m + 1) / 192 - 1, by omega⟩
    have hb := tLK_bd hQ' hperK hu hcE hon hoff hc3 j
    rw [hj]
    generalize (c (j + 1)).natAbs = X at hb ⊢
    omega
  · rw [if_neg h]; exact Nat.zero_le _

/-- **The dual side collapses**: `Σ_{k,l<8Q} κ_{kl} Φ_{c'_{kl}}(t) = 384 ε Φ_{c₁₉₂}(t)`. -/
theorem PhiKLK {P : ℕ} (hP : P + 1 = Q' * 3 * 2 * 4) (u : R) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l *
        MCx.Phi (SXT.csS (P + 1) k l) (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1))
      (ofZ (384 * ε) * MCx.Phi (SXT.spK 192 (c)) (tsp192L_bd hQ' hperK hu hcE hon hoff hc3) u) := by
  unfold MCx.Phi
  have i0 : ∀ k, Eqv (esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l * dLim (qB (SXT.csS (P + 1) k l) u)
        (qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u)) (P + 1))
      (dLim (fun m => esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l * qB (SXT.csS (P + 1) k l) u m) (P + 1))
        (QG.dbLin (SXT.kapS (Q' * 3) P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
          (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
          (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1))) := fun k =>
    QG.dLin (SXT.kapS (Q' * 3) P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)
  refine eqv_trans (esum_respects' fun k _ => i0 k) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_symm (QG.one_mulC _)) ?_
  refine eqv_trans (QG.dLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => QG.dbLin (SXT.kapS (Q' * 3) P (TL lam) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1)) ?_
  refine eqv_trans ?_ (dLim_cmul _ _ (DBound_cmul _ (qB_dbound (tsp192L_bd hQ' hperK hu hcE hon hoff hc3) u)))
  refine dLim_congr _ _ fun m => ?_
  show Eqv (esum (fun k => ofR (R.ofQ 1) * esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))) (P + 1)) (P + 1))
    (ofZ (384 * ε) * (ofZ (SXT.spK 192 (c) (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))))
  generalize exp (-ofR (R.exp (Lb m) * R.exp u)) = E
  have i1 : ∀ k, Eqv (ofR (R.ofQ 1) * esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * E)) (P + 1))
      (esum (fun l => SXT.kapS (Q' * 3) P (TL lam) k l * ofZ (SXT.csS (P + 1) k l (m + 1))) (P + 1) * E) := fun k =>
    eqv_trans (QG.one_mulC _) (eqv_trans (esum_respects' fun l _ => eqv_symm (Cx.mul_assoc _ _ _))
      (QG.esum_mulR _ _ _))
  refine eqv_trans (eqv_trans (esum_respects' fun k _ => i1 k) (QG.esum_mulR _ _ _)) ?_
  refine eqv_trans (mul_respects (kap_sumLK hQ' hperK hu hcE hon hoff hc3 hP (m + 1)) (eqv_refl _)) ?_
  rw [show (384 : ℤ) * (ε * SXT.spK 192 c (m + 1)) = 384 * ε * SXT.spK 192 c (m + 1) by ring]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)


/-- **The theta functional equation** (`κ = 1 + 2ω`, `Q = 3Q'`): `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)`,
`ℓ = log 2Q − (1/2) log 128`. -/
theorem thetaFE_LK (sc : ScaleE) (hℓ : R.Eqv sc.ℓ (R.lnat (2 * (Q' * 3) - 1) + delK)) {B : ℕ} (hc : CBd c B) :
    ThetaFEPE sc ε c hc := by
  have hN : Q' * 3 * 2 * 4 - 1 + 1 = Q' * 3 * 2 * 4 := by omega
  intro v
  show Eqv (MCx.Phi c hc (-v + -sc.ℓ)) (ofZ ε * (exp (ofR (R.ofQ (mq 2) * v)) * MCx.Phi c hc (v + -sc.ℓ)))
  have F := SXT.PhiS_feq (M := Q' * 3) (P := Q' * 3 * 2 * 4 - 1) (by omega) (by omega) (T := TL lam)
    (fun r _ s _ => TL_bd hu r s) (c := fun m => 3 * c m)
    (fun m => by rw [hN]; exact (cUK_TL4 (Q := Q' * 3) (by omega) (per_of_perK hperK) hc3 (m + 1)).symm)
    (fun n hn => by rw [hN]; exact cUK_TL_off (Q := Q' * 3) (by omega) (per_of_perK hperK) n hn)
    (t3LK_bd hQ' hperK hu hcE hon hoff hc3) (v + delK)
  have A := PhiKLK hQ' hperK hu hcE hon hoff hc3 hN ((v + delK) + -R.lnat (3 * (Q' * 3) - 1))
  have Sp := Phi_sparse192 hc (tsp192L_bd hQ' hperK hu hcE hon hoff hc3) ((v + delK) + -R.lnat (3 * (Q' * 3) - 1))
  have T3 := Phi_three hc (t3LK_bd hQ' hperK hu hcE hon hoff hc3) (-(v + delK) + -R.lnat (2 * (Q' * 3) - 1))
  have r1 := MCx.Phi_respects c hc (shiftLK1 hℓ v)
  have r2 := MCx.Phi_respects c hc (shiftRK1 (Q := Q' * 3) (by omega) hℓ v)
  refine eqv_trans r1 (third_cancel ?_)
  refine eqv_trans (eqv_symm T3) (eqv_trans F ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans A (mul_respects (ofZ_mul _ _) (eqv_trans Sp r2)))) ?_
  exact epsShift (expShiftK v)

end Kap

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_L

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_LK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_LK
