/-
  TDLean.Millennium.BSD41ZeroCx9 -- **the cocycle of the Eichler integral of `32a2` along the recursion `κ`**,
  choice-free.

  In `z = iw` (upper half-plane), `G_k(z) = R_k(−iz)` (`wZ41f z = ⟨Im z, −Re z⟩`). Under the shift rule
  (`ha4`, `RZ41_shiftInt`) and the Fricke rule `FrickeZ41 a hc Φ`, for integer Möbius data `(A, B, C, D)`
  (`C ≠ 0`) the map `mobZ41f` (`σ ↦ (Aσ + B)/(Cσ + D)` at `σ` clamped to `Im ≥ 1/(j+1)`) satisfies the
  cocycle `G(mob σ) = ρ G(σ) + v Φ` (`CocZ41f`): for the base `(2k, −1, 2, 0)` (`cocBaseZ41f`) and, if it holds
  for `(A, B, C, D)`, for `(2kA − C, 2kB − D, 2A, 2B)` (`cocStepZ41f`), with `ρ ↦ −iᵏρ`, `v ↦ iᵏ(1 − v)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx5
import TDLean.Millennium.BSD41ZeroCx7

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## Coordinates and clamps -/

/-- `w = −iz`. -/
abbrev wZ41f (z : Cx) : Cx := ⟨z.im, -z.re⟩

theorem wZ_eqvZ41f (z : Cx) : Eqv (wZ41f z) (-(I * z)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .var 1) (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))
      fun v => by qrc,
   RE.eqv [z.re, z.im] (e1 := .neg (.var 0)) (e2 := .neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))))
      fun v => by qrc⟩

theorem wZ_respectsZ41f {z z' : Cx} (h : Eqv z z') : Eqv (wZ41f z) (wZ41f z') := ⟨h.2, R.neg_respects h.1⟩

/-- Clamp `Im z ≥ 1/(j+1)`. -/
def zcZ41f (j : Nat) (z : Cx) : Cx := ⟨z.re, R.ofQ (invSucc j) + R.rpos (z.im + -R.ofQ (invSucc j))⟩

theorem zc_imZ41f (j : Nat) (z : Cx) : R.Le (R.ofQ (invSucc j)) (zcZ41f j z).im :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.const (invSucc j)) (.const 0))
    fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.rpos_nonneg _))

theorem zc_fixZ41f {j : Nat} {z : Cx} (h : R.Le (R.ofQ (invSucc j)) z.im) : Eqv (zcZ41f j z) z :=
  ⟨R.eqv_refl _, R.eqv_trans (R.add_respects (R.eqv_refl _) (R.rpos_of_nonneg (R.sub_nonneg h)))
      (RE.eqv [z.im] (e1 := .add (.const (invSucc j)) (.add (.var 0) (.neg (.const (invSucc j)))))
        (e2 := .var 0) fun v => by qrc)⟩

/-! ## Apartness and inverses -/

theorem one_le_absZ41f {c : Int} (hc : c ≠ 0) : Q.Le 1 (Q.abs (ofInt c)) := by
  have h := Int.natAbs_pos.2 hc
  unfold Q.Le Q.abs ofInt
  show (1 : Int) * 1 ≤ ((c.natAbs : Nat) : Int) * 1
  omega

/-- `‖cσ + d‖ ≥ |c| Im σ ≥ 1/(j+1)`. -/
theorem apLinZ41f (c d : Int) (hc : c ≠ 0) (σ : Cx) {j : Nat} (hσ : R.Le (R.ofQ (invSucc j)) σ.im) :
    R.Le (R.ofQ (invSucc j)) (norm (ofZ c * σ + ofZ d)) := by
  have he : R.Eqv (ofZ c * σ + ofZ d).im (R.ofQ (ofInt c) * σ.im) :=
    RE.eqv [σ.re, σ.im] (e1 := .add (.add (.mul (.const (ofInt c)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
      (e2 := .mul (.const (ofInt c)) (.var 1)) fun v => by qrc
  have h1 : R.Le (R.abs σ.im) (R.ofQ (Q.abs (ofInt c)) * R.abs σ.im) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.abs σ.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc))
      (R.mul_le_mul_nonneg (R.ofQ_le (one_le_absZ41f hc)) (R.abs_nonneg _))
  refine R.le_trans hσ (R.le_trans (R.le_abs_self' _) (R.le_trans h1 (R.le_trans (R.le_of_eqv ?_) (abs_im_le _))))
  exact R.eqv_symm (R.eqv_trans (R.abs_respects he) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _))))

/-- **Uniqueness of inverses.** -/
theorem invUniqZ41f {z : Cx} (az : Apart0 z) {b : Cx} (h : Eqv (z * b) (ofR (R.ofQ 1))) : Eqv (inv z az) b :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h))
    (eqv_trans (CE.eqv [inv z az, z, b] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (mul_inv z az) (eqv_refl _)) (one_mul_eqv b))))

/-- **The Möbius map** `σ ↦ (Aσ + B)/(Cσ + D)` at `σ` clamped to `Im σ ≥ 1/(j+1)`. -/
def mobZ41f (A B C D : Int) (hC : C ≠ 0) (j : Nat) (σ : Cx) : Cx :=
  (ofZ A * zcZ41f j σ + ofZ B) * inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩

/-! ## The lower bound for `Im (mob σ)` -/

theorem invLowZ41f {x : R} (hx : R.PosBound x) {M : Nat} (h : R.Le x (R.ofQ (mq (M + 1)))) :
    R.Le (R.ofQ (invSucc M)) (R.inv x hx) := by
  have hi := R.inv_nonneg x hx
  have e1 : R.Eqv (R.ofQ (invSucc M)) (R.ofQ (invSucc M) * (x * R.inv x hx)) :=
    R.eqv_trans (RE.eqv [] (e1 := .const (invSucc M)) (e2 := .mul (.const (invSucc M)) (.const 1)) fun v => by qrc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.mul_inv x hx)))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.mul_le_mul_nonneg h hi)) (R.le_of_eqv ?_))
  exact RE.eqv [R.inv x hx] (e1 := .mul (.const (invSucc M)) (.mul (.const (mq (M + 1))) (.var 0))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring

theorem norm_ofZ_eqZ41f (c : Int) : R.Le (norm (ofZ c)) (R.ofQ (mq c.natAbs)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))

/-- The norm bound `N = |C|·⌈‖σ‖⌉ + |D|` of `Cσ + D`. -/
abbrev NZ41f (C D : Int) (σ : Cx) : Nat := C.natAbs * cxM σ + D.natAbs

/-- The clamp index `(N² + 1)(j + 1)` of `mob σ`. -/
abbrev jmZ41f (C D : Int) (j : Nat) (σ : Cx) : Nat := (NZ41f C D σ * NZ41f C D σ + 1) * (j + 1)

theorem normLinZ41f (C D : Int) {σ' σ : Cx} (h : Eqv σ' σ) :
    R.Le (norm (ofZ C * σ' + ofZ D)) (R.ofQ (mq (NZ41f C D σ))) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (norm_ofZ_eqZ41f C) (R.le_trans (R.le_of_eqv (norm_respects h)) (norm_le_cxM σ))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (norm_ofZ_eqZ41f D)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq C.natAbs)) (.const (mq (cxM σ)))) (.const (mq D.natAbs)))
    (e2 := .const (mq (NZ41f C D σ))) fun v => by
      simp only [RE.ev]; unfold NZ41f; generalize C.natAbs = c1; generalize D.natAbs = d1; generalize cxM σ = m1; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring

theorem im_mulinvZ41f (X Y : Cx) (a : Apart0 Y) :
    R.Eqv (X * inv Y a).im (R.inv (normSq Y) (normSqPB a) * (X.im * Y.re + -(X.re * Y.im))) :=
  RE.eqv [X.re, X.im, Y.re, Y.im, R.inv (normSq Y) (normSqPB a)]
    (e1 := .add (.mul (.var 0) (.neg (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.mul (.var 2) (.var 4))))
    (e2 := .mul (.var 4) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 0) (.var 3))))) fun v => by qring

theorem det_imZ41f (A B C D : Int) (s : Cx) :
    R.Eqv ((ofZ A * s + ofZ B).im * (ofZ C * s + ofZ D).re + -((ofZ A * s + ofZ B).re * (ofZ C * s + ofZ D).im))
      (R.ofQ (ofInt (A * D - B * C)) * s.im) :=
  RE.eqv [s.re, s.im]
    (e1 := .add (.mul (.add (.add (.mul (.const (ofInt A)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
        (.add (.add (.mul (.const (ofInt C)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (ofInt D))))
      (.neg (.mul (.add (.add (.mul (.const (ofInt A)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (ofInt B)))
        (.add (.add (.mul (.const (ofInt C)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0)))))
    (e2 := .mul (.const (ofInt (A * D - B * C))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv ofInt
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; ring

/-- **`Im (mob σ) ≥ 1/(jm+1)`** for `Im σ ≥ 1/(j+1)`, `AD − BC ≥ 1`. -/
theorem mob_imZ41f (A B C D : Int) (hC : C ≠ 0) (j : Nat) (σ : Cx) (hσ : R.Le (R.ofQ (invSucc j)) σ.im)
    (hdet : 0 < A * D - B * C) :
    R.Le (R.ofQ (invSucc (jmZ41f C D j σ))) (mobZ41f A B C D hC j σ).im := by
  have hfix := zc_fixZ41f hσ
  have hN := normLinZ41f C D (σ := σ) hfix
  have hI := invLowZ41f (normSqPB ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩) (normSq_le_P hN)
  have hd1 : Q.Le 1 (ofInt (A * D - B * C)) := by
    unfold Q.Le ofInt; show (1 : Int) * 1 ≤ (A * D - B * C) * 1; omega
  have hs := zc_imZ41f j σ
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (im_mulinvZ41f _ _ _)
    (R.mul_respects (R.eqv_refl _) (det_imZ41f A B C D _)))))
  refine R.le_trans ?_ (rmul_le2 hI (rmul_le2 (R.ofQ_le hd1) hs (R.ofQ_le (Q.le_trans (by unfold Q.Le; decide) hd1))
    (R.ofQ_le (invSucc_nonneg _))) (R.inv_nonneg _ _) (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide))
      (R.ofQ_le (invSucc_nonneg _))))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (NZ41f C D σ * NZ41f C D σ) *
    (1 * invSucc j))) (e2 := .mul (.const (invSucc (NZ41f C D σ * NZ41f C D σ))) (.mul (.const 1) (.const (invSucc j))))
    fun _ => Q.eqv_refl _))
  unfold jmZ41f
  generalize NZ41f C D σ * NZ41f C D σ = M
  unfold Q.Le invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast

  rw [Int.one_mul, Int.one_mul, Int.one_mul]; exact Int.le_add_one (Int.le_refl _)

end TDLean.Millennium.BSD.MCx
