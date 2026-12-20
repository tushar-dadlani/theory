/-
  TDLean.Constructive.CxHardyNearI -- **G6d (Hardy): `E(u′)` is tiny when `e^{u′}` is near `i`**.

  If `δ = e^{u′} − i` has `η/4 ≤ Re δ ≤ 2η`, `|Im δ| ≤ 3η²` (`η = 1/(K+1)`), then `u = log δ` has
  `−16(K+1)²·… ≤ Re u ≤ 0`, `|Im u| ≤ 12η`, and `Re(1/(4δ)) ≥ (K+1)/80`; `Cx.theta_nearI` gives
  `|E(u′)| ≤ 2e^{Re u′/4}·4(4K+4)²·8e^{−(K+1)/80}` (`Cx.ET_nearI`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDelta
import TDLean.Constructive.CxCosLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ipow_step (K : Int) (h : 2 ≤ K) (j : Nat) : 2 * K ^ j ≤ K ^ (j + 1) := by
  have h0 : 0 ≤ K ^ j := Int.pow_nonneg (by omega)
  rw [Int.pow_succ]
  have := Int.mul_le_mul_of_nonneg_left h h0
  calc 2 * K ^ j = K ^ j * 2 := by iring
    _ ≤ K ^ j * K := this

section Delta
variable {K : Nat} {δ : Cx} (hr1 : R.Le (R.ofQ (invSucc (4 * K + 3))) δ.re)
  (hr2 : R.Le δ.re (R.ofQ (mq 2 * invSucc K))) (hi : R.Le (R.abs δ.im) (R.ofQ (mq 3 * (invSucc K * invSucc K))))

include hr1 in
theorem dN_lo : R.Le (R.ofQ (invSucc (4 * K + 3) * invSucc (4 * K + 3))) (δ.re * δ.re + δ.im * δ.im) := by
  have h0 := R.ofQ_le (invSucc_nonneg (4 * K + 3))
  refine R.le_trans (R.le_of_eqv (fq_mul _ _ |> R.eqv_symm)) (R.le_trans (rmul_le2 hr1 hr1 (R.le_trans h0 hr1) h0)
    (R.le_trans (R.le_of_eqv (RE.eqv [δ.re * δ.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))))

include hr1 hr2 hi in
theorem dN_hi (hK : 2 ≤ K) : R.Le (δ.re * δ.re + δ.im * δ.im) (R.ofQ (mq 5 * (invSucc K * invSucc K))) := by
  have h0 := R.le_trans (R.ofQ_le (invSucc_nonneg (4 * K + 3))) hr1
  have hsq : R.Le (δ.im * δ.im) (R.abs δ.im * R.abs δ.im) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_mul_eqv _ _))
  refine R.le_trans (R.add_le_add (rmul_le2 hr2 hr2 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) h0)
    (R.le_trans hsq (rmul_le2 hi hi (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)))) (R.le_trans (R.le_of_eqv (R.add_respects (fq_mul _ _) (fq_mul _ _))) (R.le_trans (R.le_of_eqv R.ofQ_add)
        (R.ofQ_le ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf
  have k1 : (2 : Int) ≤ (K : Int) := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ k1 1; have s2 := ipow_step _ k1 2; have s3 := ipow_step _ k1 3
  have s4 := ipow_step _ k1 4; have s5 := ipow_step _ k1 5
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4 s5
  have s0 : (0 : Int) ≤ (K : Int) := by omega
  omega

end Delta

/-- `w ≤ B` from `xw = 1`, `x ≥ c`, `cB = 1`. -/
theorem inv_hiQ {x w : R} {c : Q} {B : Nat} (hxw : R.Eqv (x * w) (R.ofQ 1)) (hw : R.Le (R.ofQ 0) w)
    (hx : R.Le (R.ofQ c) x) (hcB : Q.Eqv (c * mq B) 1) : R.Le w (R.ofQ (mq B)) := by
  have e1 : R.Eqv w ((R.ofQ c * w) * R.ofQ (mq B)) :=
    R.eqv_trans (RE.eqv [w] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hcB)) (R.eqv_symm (fq_mul _ _))))
        (RE.eqv [w, R.ofQ c, R.ofQ (mq B)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qring))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg hx hw)
    (R.le_of_eqv hxw)) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq B)))
      (e2 := .const (mq B)) fun v => by qr2)))

theorem qinv1 (K : Nat) : Q.Eqv (invSucc (4 * K + 3) * mq (4 * K + 4)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem qnI12 (K : Nat) : Q.Le (mq 3 * (invSucc K * invSucc K) * mq (4 * K + 4)) (mq 12 * invSucc K) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

section LogD
variable {K : Nat} {δ : Cx} (hr1 : R.Le (R.ofQ (invSucc (4 * K + 3))) δ.re)
  (hr2 : R.Le δ.re (R.ofQ (mq 2 * invSucc K))) (hi : R.Le (R.abs δ.im) (R.ofQ (mq 3 * (invSucc K * invSucc K))))

/-- `u = log δ`. -/
abbrev uD : Cx := Cx.log δ (R.posBound_of_ge (4 * K + 3) hr1)

theorem uD_exp2 : R.Eqv (R.exp ((uD hr1).re + (uD hr1).re)) (δ.re * δ.re + δ.im * δ.im) :=
  R.eqv_trans (R.exp_add _ _) (R.exp_half_log_sq _)

include hr2 hi in
theorem uD_re_le (hK : 2 ≤ K) : R.Le (uD hr1).re (R.ofQ 0) := by
  have h := R.le_trans (R.le_of_eqv (uD_exp2 hr1)) (R.le_trans (dN_hi hr1 hr2 hi hK) (R.ofQ_le (show Q.Le (mq 5 * (invSucc K * invSucc K)) 1 by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring_nf
    have k1 : (2 : Int) ≤ (K : Int) := Int.ofNat_le.mpr hK
    have s1 := ipow_step _ k1 1; simp only [Nat.reduceAdd, Int.pow_one] at s1; omega)))
  have h2 := R.le_of_exp_le (R.le_trans h (R.le_of_eqv (R.eqv_symm R.exp_zero)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [(uD hr1).re] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))

theorem qinv_sq (K : Nat) : Q.Eqv (invSucc (4 * K + 3) * invSucc (4 * K + 3) * mq ((4 * K + 4) * (4 * K + 4))) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

/-- `e^{−2 Re u} = 1/|δ|² ≤ (4K+4)²`. -/
theorem uD_exp_neg : R.Le (R.exp (-((uD hr1).re + (uD hr1).re))) (R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) := by
  have hxw : R.Eqv ((δ.re * δ.re + δ.im * δ.im) * R.exp (-((uD hr1).re + (uD hr1).re))) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_symm (uD_exp2 hr1)) (R.eqv_refl _)) (R.eqv_trans (R.mul_comm _ _) (exp_neg_inv _))
  exact inv_hiQ hxw (R.exp_nonneg _) (dN_lo hr1) (qinv_sq K)

theorem uD_re_ge : R.Le (-R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) (uD hr1).re := by
  have e := uD_exp_neg hr1
  have h1 := R.le_exp_self (R.ofQ_le (ofInt_nonneg ((4 * K + 4) * (4 * K + 4))))
  have h2 : R.Le (-((uD hr1).re + (uD hr1).re)) (R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) := R.le_of_exp_le (R.le_trans e h1)
  have hA : R.Le (R.ofQ 0) (R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) := R.ofQ_le (ofInt_nonneg _)
  have h3 : R.Le (-(uD hr1).re) (R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(uD hr1).re] (e1 := .neg (.var 0))
      (e2 := .mul (.const (invSucc 1)) (.neg (.add (.var 0) (.var 0)))) fun v => by simp only [RE.ev]; qeq))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2) (R.le_trans (R.mul_le_mul_nonneg
        (R.ofQ_le (invSucc_le_one 1)) hA) (R.le_of_eqv (RE.eqv [R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))]
          (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))
  exact R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (RE.eqv [(uD hr1).re] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun v => by qring))

include hi in

/-- `|Im u| ≤ 12/(K+1)`. -/
theorem uD_im (hK : 11 ≤ K) : R.Le (R.abs (uD hr1).im) (R.ofQ (mq 12 * invSucc K)) := by
  have hinv : R.Le (R.inv δ.re (R.posBound_of_ge (4 * K + 3) hr1)) (R.ofQ (mq (4 * K + 4))) :=
    inv_hiQ (R.mul_inv _ (R.posBound_of_ge (4 * K + 3) hr1)) (R.inv_nonneg _ (R.posBound_of_ge (4 * K + 3) hr1)) hr1
      (qinv1 K)
  have hx : R.Le (R.abs (δ.im * R.inv δ.re (R.posBound_of_ge (4 * K + 3) hr1))) (R.ofQ (mq 12 * invSucc K)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.inv_nonneg _ (R.posBound_of_ge (4 * K + 3) hr1))))))
      (R.le_trans (rmul_le2 hi hinv (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
        (R.inv_nonneg _ (R.posBound_of_ge (4 * K + 3) hr1))) (R.le_trans (R.le_of_eqv (fq_mul _ _)) (R.ofQ_le (qnI12 K))))
  have h1 : R.Le (R.abs (δ.im * R.inv δ.re (R.posBound_of_ge (4 * K + 3) hr1))) (R.ofQ (mq 1)) :=
    R.le_trans hx (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))
  exact R.le_trans (R.abs_arctan_le (Nat.le_refl 1) h1) hx

end LogD

theorem quarter_of_four {x : R} (h : R.Eqv (x * R.ofQ (mq 4)) (R.ofQ 1)) : R.Eqv x (R.ofQ (invSucc 3)) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (mq 4))) (.const (invSucc 3))) fun v => by
    simp only [RE.ev]; qeq) (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (RE.eqv []
      (e1 := .mul (.const 1) (.const (invSucc 3))) (e2 := .const (invSucc 3)) fun v => by simp only [RE.ev]; decide))

theorem exp_negL4 : Eqv (exp (-ofR L4)) (ofR (R.ofQ (invSucc 3))) :=
  eqv_trans (exp_respects (neg_ofR' L4)) (eqv_trans (exp_ofR _) (ofR_respects' (quarter_of_four
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm exp_L4)) (exp_neg_inv _)))))

theorem zre_N {z d : Cx} (h : Eqv (z * d) (ofR (R.ofQ 1))) : R.Eqv (z.re * (d.re * d.re + d.im * d.im)) d.re := by
  have h1 : R.Eqv (z.re * d.re + -(z.im * d.im)) (R.ofQ 1) := h.1
  have h2 : R.Eqv (z.re * d.im + z.im * d.re) (R.ofQ 0) := h.2
  refine R.eqv_trans (RE.eqv [z.re, z.im, d.re, d.im] (e1 := .mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    (e2 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.mul (.var 3) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) fun v => by qring) ?_
  exact R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h1) (R.mul_respects (R.eqv_refl _) h2))
    (RE.eqv [d.re, d.im] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0) fun v => by qr2)

section WRe
variable {K : Nat} {δ : Cx} (hr1 : R.Le (R.ofQ (invSucc (4 * K + 3))) δ.re)
  (hr2 : R.Le δ.re (R.ofQ (mq 2 * invSucc K))) (hi : R.Le (R.abs δ.im) (R.ofQ (mq 3 * (invSucc K * invSucc K))))

theorem uD_inv : Eqv (exp (-(uD hr1)) * δ) (ofR (R.ofQ 1)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (Cx.exp_log δ (R.posBound_of_ge (4 * K + 3) hr1)))) ?_
  refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects ?_) (eqv_trans (exp_ofR _) (ofR_respects' R.exp_zero)))
  exact ⟨RE.eqv [(uD hr1).re] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(uD hr1).im] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩

theorem qwre (K : Nat) : Q.Le (mq (K + 1) * invSucc 79)
    (invSucc (4 * K + 3) * (mq ((K + 1) * (K + 1)) * invSucc 4) * invSucc 3) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem qcB (K : Nat) : Q.Eqv (mq ((K + 1) * (K + 1)) * invSucc 4 * (mq 5 * (invSucc K * invSucc K))) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

include hr2 hi in
/-- **`Re(1/(4δ)) ≥ (K+1)/80`.** -/
theorem uD_wre (hK : 2 ≤ K) : R.Le (R.ofQ (mq (K + 1) * invSucc 79)) (exp (-(uD hr1 + ofR L4))).re := by
  have pN := (R.posBound_of_ge (4 * K + 3) hr1).sumSq δ.im
  have hN := dN_hi hr1 hr2 hi hK
  have iN : R.Le (R.ofQ (mq ((K + 1) * (K + 1)) * invSucc 4)) (R.inv _ pN) :=
    inv_lo (R.mul_inv _ pN) (R.eqv_trans (fq_mul _ _) (R.ofQ_eqv (qcB K))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (R.inv_nonneg _ pN) hN
  have zN := zre_N (uD_inv hr1)
  have zre : R.Eqv (exp (-(uD hr1))).re (δ.re * R.inv _ pN) :=
    R.eqv_trans (RE.eqv [(exp (-(uD hr1))).re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.mul_inv _ pN))) (R.eqv_trans
        (RE.eqv [(exp (-(uD hr1))).re, δ.re * δ.re + δ.im * δ.im, R.inv _ pN] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring) (R.mul_respects zN (R.eqv_refl _))))
  have zlo : R.Le (R.ofQ (invSucc (4 * K + 3) * (mq ((K + 1) * (K + 1)) * invSucc 4))) (exp (-(uD hr1))).re :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (fq_mul _ _))) (R.le_trans (rmul_le2 hr1 iN (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hr1)
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.le_of_eqv (R.eqv_symm zre)))
  have ew : Eqv (exp (-(uD hr1 + ofR L4))) (exp (-(uD hr1)) * ofR (R.ofQ (invSucc 3))) :=
    eqv_trans (exp_respects (negadd_cx _ _)) (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) exp_negL4))
  have wre : R.Eqv (exp (-(uD hr1 + ofR L4))).re ((exp (-(uD hr1))).re * R.ofQ (invSucc 3)) :=
    R.eqv_trans ew.1 (RE.eqv [(exp (-(uD hr1))).re, (exp (-(uD hr1))).im]
      (e1 := .add (.mul (.var 0) (.const (invSucc 3))) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .mul (.var 0) (.const (invSucc 3))) fun v => by simp only [RE.ev]; qeq)
  exact R.le_trans (R.ofQ_le (qwre K)) (R.le_trans (R.le_of_eqv (R.eqv_symm (fq_mul _ _)))
    (R.le_trans (R.mul_le_mul_nonneg zlo (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (R.eqv_symm wre))))

end WRe

/-! ### The thin box -/

/-- `y₀ = qπ/2 − 1/2`. -/
abbrev y02 : Q := Cx.qpiL + -(mq 2 * invSucc 3)

theorem hcos2 : ∀ y : R, R.Le (R.ofQ (-y02)) y → R.Le y (R.ofQ y02) → R.Le (R.ofQ (invSucc 3)) (R.cos y) := fun y h1 h2 =>
  R.le_trans (R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv mq ofInt invSucc qhalf; decide)))
    (R.cos_low (a := mq 2 * invSucc 3) (by unfold Q.Le mq ofInt invSucc; decide) (by unfold Q.Le mq ofInt invSucc qhalf; decide) h1 h2)

theorem y02_nonneg : Q.Le 0 y02 := by unfold y02 Q.Le mq ofInt invSucc; decide
theorem y02_le2 : Q.Le y02 2 := by unfold y02 Q.Le mq ofInt invSucc; decide
theorem y12_ok : Q.Le (qhalf + mq 4 * rho 7) y02 := by unfold Q.Le qhalf rho mq ofInt invSucc; decide

theorem L4_bds : R.Le (R.ofQ 0) L4 ∧ R.Le L4 (R.ofQ 2) :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.lnat_nonneg 1) (R.lnat_nonneg 1)),
    R.le_trans (R.add_le_add (R.lnat_le_nat 1) (R.lnat_le_nat 1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq 1)))
      (e2 := .const 2) fun v => by simp only [RE.ev]; decide))⟩

/-! ### `E` near `i` -/

abbrev A2b (K : Nat) : Nat := (4 * K + 4) * (4 * K + 4) + 2

theorem eq4neg_sq {u : Cx} (hre : R.Le u.re (R.ofQ 0)) {B : Nat} (hB : R.Le (R.exp (-(u.re + u.re))) (R.ofQ (mq B))) :
    R.Le (norm (eq4 (-u) * eq4 (-u))) (R.ofQ (mq 4) * R.ofQ (mq B)) := by
  have h1 := eq4_norm_le (-u)
  have hx : R.Le (R.exp (R.ofQ (invSucc 3) * (-u).re) * R.exp (R.ofQ (invSucc 3) * (-u).re)) (R.exp (-(u.re + u.re))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [u.re] (e1 := .add (.mul (.const (invSucc 3)) (.neg (.var 0))) (.mul (.const (invSucc 3)) (.neg (.var 0))))
      (e2 := .add (.neg (.add (.var 0) (.var 0))) (.mul (.const (mq 3 * invSucc 1)) (.var 0))) fun v => by simp only [RE.ev]; qeq))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) hre))
        (R.le_of_eqv (RE.eqv [u.re] (e1 := .add (.neg (.add (.var 0) (.var 0))) (.mul (.const (mq 3 * invSucc 1)) (.const 0)))
          (e2 := .neg (.add (.var 0) (.var 0))) fun v => by simp only [RE.ev]; qeq)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h1 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
    (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hx hB))))
  exact RE.eqv [R.exp (R.ofQ (invSucc 3) * (-u).re)] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 0))) fun v => by simp only [RE.ev]; qeq

theorem sBox_of_abs {A : Nat} {y0 : Q} {u : Cx} (h1 : R.Le (R.abs u.re) (R.ofQ (mq A))) (h2 : R.Le (R.abs u.im) (R.ofQ y0)) :
    sBox A y0 u := ⟨abs_box h1, abs_box h2⟩

theorem q2A (K : Nat) : Q.Le 2 (mq (A2b K)) := by
  unfold A2b Q.Le mq ofInt; simp only [show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring_nf
  have := Int.natCast_nonneg (K ^ 2); push_cast at this; omega

section NearI
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`|E(u′)|` is tiny when `e^{u′}` is within `O(η)` of `i`.** -/
theorem ET_nearI {K : Nat} (hK : 79 ≤ K) {u' : Cx} (hu' : sBox A y0 u')
    (hr1 : R.Le (R.ofQ (invSucc (4 * K + 3))) (exp u' + -I).re) (hr2 : R.Le (exp u' + -I).re (R.ofQ (mq 2 * invSucc K)))
    (hi : R.Le (R.abs (exp u' + -I).im) (R.ofQ (mq 3 * (invSucc K * invSucc K)))) :
    R.Le (norm (ET A hy0 hcos u')) ((R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u'.re)) *
      ((R.ofQ (mq 4) * R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) *
        ((R.ofQ (mq 2) * R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) * R.ofQ (mq (0 + 2)) +
          (R.ofQ (mq 2) * R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) * R.ofQ (mq (0 + 2))))) := by
  have hK2 : 2 ≤ K := by omega
  have hK11 : 11 ≤ K := by omega
  have eu : Eqv (exp (uD hr1)) (exp u' + -I) := Cx.exp_log _ _
  have alg : Eqv (exp u') (I + (exp u' + -I)) :=
    ⟨RE.eqv [(exp u').re, (exp u').im, I.re, I.im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      fun v => by qring,
    RE.eqv [(exp u').re, (exp u').im, I.re, I.im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qring⟩
  have he : Eqv (exp u') (I + exp (uD hr1)) := eqv_trans alg (add_respects (eqv_refl _) (eqv_symm eu))
  have hlo := uD_re_ge hr1
  have hhi := uD_re_le hr1 hr2 hi hK2
  have hA0 : R.Le (R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) (R.ofQ (mq (A2b K))) := R.ofQ_le (rHk_q2' (by unfold A2b; omega))
  have hre : R.Le (R.abs (uD hr1).re) (R.ofQ (mq (A2b K))) :=
    R.abs_le_of_both (R.le_trans hhi (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_trans (R.neg_le_neg hlo) (R.le_of_eqv
      (RE.eqv [] (e1 := .neg (.neg (.const (mq ((4 * K + 4) * (4 * K + 4)))))) (e2 := .const (mq ((4 * K + 4) * (4 * K + 4))))
        fun v => by qr2))) hA0)
  have hre4 : R.Le (R.abs (uD hr1 + ofR L4).re) (R.ofQ (mq (A2b K))) := by
    obtain ⟨l0, l2⟩ := L4_bds
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hhi l2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 2))
      (e2 := .const 2) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (q2A K)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [(uD hr1).re, L4] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
      fun v => by qring)) (R.le_trans (R.add_le_add (R.le_trans (R.neg_le_neg hlo) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.neg (.const (mq ((4 * K + 4) * (4 * K + 4)))))) (e2 := .const (mq ((4 * K + 4) * (4 * K + 4)))) fun v => by qr2)))
        (R.neg_le_neg l0)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq ((4 * K + 4) * (4 * K + 4)))) (.neg (.const 0)))
          (e2 := .const (mq ((4 * K + 4) * (4 * K + 4)))) fun v => by qr2)) hA0))
  have him : R.Le (R.abs (uD hr1).im) (R.ofQ qhalf) :=
    R.le_trans (uD_im hr1 hi hK11) (R.ofQ_le (by unfold Q.Le qhalf mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))
  have him4 : R.Le (R.abs (uD hr1 + ofR L4).im) (R.ofQ qhalf) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [(uD hr1).im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2))) him
  have hy2 : R.Le (R.ofQ qhalf) (R.ofQ y02) := R.ofQ_le (by unfold y02 Q.Le qhalf mq ofInt invSucc; decide)
  have hAA : R.Le (R.ofQ (mq (A2b K))) (R.ofQ (mq (A2b K + 1))) := R.ofQ_le (rHk_q2' (Nat.le_succ _))
  have b1 : sBox (A2b K + 1) y02 (uD hr1) := sBox_of_abs (R.le_trans hre hAA) (R.le_trans him hy2)
  have b4 : sBox (A2b K + 1) y02 (uD hr1 + ofR L4) := sBox_of_abs (R.le_trans hre4 hAA) (R.le_trans him4 hy2)
  have h := tmC_dbound (sbox_hk (A2b K + 1) hcos2) b1
  have h4 := tmC_dbound (sbox_hk (A2b K + 1) hcos2) b4
  have hm := tmC_dbound (sbox_hk (A2b K + 1) hcos2) (sBox_neg _ b1)
  have hn := tmC_dbound (sbox_hk (A2b K + 1) hcos2) (sBox_neg _ b4)
  have h' := tmC_dbound (sbox_hk A hcos) hu'
  have hc1 : R.Le (R.ofQ 1) (R.ofQ (mq (K + 1) * invSucc 79)) :=
    R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega)
  have hc := uD_wre hr1 hr2 hi hK2
  have tn := theta_nearI (A2b K + 1) y02_nonneg hcos2 y02_le2 (A' := A2b K) (m := 7) (y1 := qhalf) (by decide) (Nat.le_refl _)
    y12_ok he hre hre4 him hc1 hc h h' h4 hm hn
  have sq := eq4neg_sq hhi (uD_exp_neg hr1)
  have hp : Eqv (psiT A hy0 hcos u') (dLim _ h') := eqv_trans (psiT_eq A hy0 hcos hu') (dLim_congr _ _ (fun _ => eqv_refl _))
  have hT : Eqv (Th (psiT A hy0 hcos u')) (Th (dLim _ h')) := add_respects (eqv_refl _) (add_respects hp hp)
  refine R.le_trans (norm_mul_le _ _) (rmul_le2 (eq4_norm_le u') (R.le_of_eqv_of_le (norm_respects hT) (R.le_trans tn
    (R.mul_le_mul_nonneg sq (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
      (R.ofQ_le (ofInt_nonneg _))) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))))))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))

end NearI

end Cx

end TDLean.Constructive
