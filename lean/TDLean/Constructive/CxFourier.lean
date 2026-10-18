/-
  TDLean.Constructive.CxFourier -- `e(s) e(t) = e(s+t)`, `e(n) = 1`, and
  `∫₀¹ e(−nt) dt = [n = 0]`.

  * **`e(s) e(t) = e(s + t)`** (`Cx.ee_add`), so `e(n) = 1` for integers `n` (`Cx.ee_nat`,
    `Cx.ee_negnat`).
  * **`t ↦ e(κt)` has derivative `2πiκ e(κt)`** along the reals, with an explicit modulus for
    `|κ| ≤ K` (`Cx.eeS_hasDerivR`).
  * **`∫₀¹ e(−nt) dt = 0`** for `n ≥ 1` (`Cx.int_eeS_zero`): `2πi(−n) ∫ e(−nt) = e(−n) − 1 = 0`,
    and `2πi(−n)` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyCore

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem cadd_alg (c s t : Cx) : Eqv (c * s + c * t) (c * (s + t)) :=
  ⟨RE.eqv [c.re, c.im, s.re, s.im, t.re, t.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var
      0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3)
      (.var 5))))))
    fun v => by qring,
  RE.eqv [c.re, c.im, s.re, s.im, t.re, t.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0)
      (.var 5)) (.mul (.var 1) (.var 4)))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var
      4)))))
    fun v => by qring⟩

theorem ofR_mul' (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) fun v => by qr2,
    RE.eqv [x, y] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun v => by qr2⟩

/-- **`e(s) e(t) = e(s + t)`.** -/
theorem ee_add (s t : R) : Eqv (ee s * ee t) (ee (s + t)) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (cadd_alg _ _ _)
    (mul_respects (eqv_refl _) (eqv_symm (ofR_add s t)))))

theorem ee_nat : ∀ n, Eqv (ee (R.ofQ (mq n))) (ofR (R.ofQ 1))
  | 0 => eqv_trans (ee_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))) ee_zero
  | n + 1 => eqv_trans (ee_respects (RE.eqv [] (e1 := .const (mq (n + 1)))
      (e2 := .add (.const (mq n)) (.const 1)) fun v => by qr2)) (eqv_trans
        (eqv_symm (ee_add _ _)) (eqv_trans (mul_respects (ee_nat n) ee_one) (one_mul_eqv _)))

theorem ee_negnat (n : Nat) : Eqv (ee (-R.ofQ (mq n))) (ofR (R.ofQ 1)) := by
  have h := ee_add (R.ofQ (mq n)) (-R.ofQ (mq n))
  have h0 : Eqv (ee (R.ofQ (mq n) + -R.ofQ (mq n))) (ofR (R.ofQ 1)) :=
    eqv_trans (ee_respects (R.sub_self_eqv _)) ee_zero
  exact eqv_trans (eqv_symm (one_mul_eqv _)) (eqv_trans (mul_respects (eqv_symm (ee_nat n))
    (eqv_refl _)) (eqv_trans h h0))

/-- The modulus of `e(κ ·)` for `|κ| ≤ K`. -/
abbrev eeSω (K : Nat) (k : Nat) : Nat := 128 * (K * K) * Cbd (8 * K + 2) * (k + 1)

/-- **`(e(κt))' = 2πiκ e(κt)`** along the reals, for `|κ| ≤ K`. -/
theorem eeS_hasDerivR {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (mq K))) :
    HasDerivR (fun t => ee (κ * t)) (fun t => (c2pi * ofR κ) * ee (κ * t)) (eeSω K) := by
  intro k x h _ hh hs
  have ha := R.abs_nonneg h
  have hadd : Eqv (ee (κ * (x + h))) (ee (κ * x) * exp ((c2pi * ofR κ) * ofR h)) := by
    refine eqv_trans (ee_respects (RE.eqv [κ, x, h] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring))
      (eqv_trans (eqv_symm (ee_add _ _)) (mul_respects (eqv_refl _) (exp_respects ?_)))
    exact eqv_trans (mul_respects (eqv_refl _) (ofR_mul' κ h)) (eqv_symm (mul_assoc _ _ _))
  have hw : R.Le (norm ((c2pi * ofR κ) * ofR h)) (R.ofQ (mq (8 * K)) * R.abs h) :=
    R.le_trans (norm_mul_le_of (R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ofR_le hκ)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 8)) (.const (mq K))) (e2 := .const (mq (8 * K)))
        fun v => by qr2))))) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR h)))
  have hh1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hw8 : R.Le (norm ((c2pi * ofR κ) * ofR h)) (R.ofQ (mq (8 * K))) :=
    R.le_trans hw (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) hh1) (RE.eqv []
      (e1 := .mul (.const (mq (8 * K))) (.const 1)) (e2 := .const (mq (8 * K))) fun v => by qr2))
  have hn0 := norm_nonneg ((c2pi * ofR κ) * ofR h)
  have hX : R.Le (R.exp (norm ((c2pi * ofR κ) * ofR h))) (R.ofQ (mq (Cbd (8 * K + 2)))) :=
    R.le_trans (R.le_abs_self' _) (R.exp_bounded (8 * K) _
      (R.le_of_eqv_of_le (R.abs_of_nonneg hn0) hw8))
  have hX0 := R.exp_nonneg (norm ((c2pi * ofR κ) * ofR h))
  have hrem := exp_rem_sharp ((c2pi * ofR κ) * ofR h)
  have hE := norm_ee_le (κ * x)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects hadd (eqv_refl _))
    (eqv_refl _)) (expd_alg _ _ _ _))) (R.le_trans (norm_mul_le_of hE) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hrem) ?_
  generalize norm ((c2pi * ofR κ) * ofR h) = n at hw hn0 hX hX0
  generalize R.exp n = X at hX hX0
  generalize R.abs h = a at ha hs hw ⊢
  have h1 : R.Le (n * n * X)
      ((R.ofQ (mq (8 * K)) * a) * (R.ofQ (mq (8 * K)) * a) * R.ofQ (mq (Cbd (8 * K + 2)))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.sq_le hn0 hw) hX0) (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) ha) (R.ofQ_mul_nonneg (ofInt_nonneg _) ha))
      hX)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.mul (.const (mq (8 * K))) (.var 0))
      (.mul (.const (mq (8 * K))) (.var 0))) (.const (mq (Cbd (8 * K + 2))))))
    (e2 := .mul (.mul (.const (mq (128 * (K * K) * Cbd (8 * K + 2)))) (.var 0)) (.var 0))
    fun v => by qr2) (R.mul_le_mul_nonneg (small_mul hs) ha))

/-- **`∫₀¹ e(−nt) dt = 0`** for `n ≥ 1`. -/
theorem int_eeS_zero (n : Nat) (hn : 1 ≤ n) {ω : Nat → Nat}
    (hg : UC01 (fun t => ee (-R.ofQ (mq n) * t)) ω) : Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hκ : R.Le (R.abs (-R.ofQ (mq n))) (R.ofQ (mq n)) :=
    R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  have hD := eeS_hasDerivR hκ
  have hκn : R.Le (norm (c2pi * ofR (-R.ofQ (mq n)))) (R.ofQ (mq (8 * n))) :=
    R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (norm_ofR_le hκ)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (mq n)))
        (e2 := .const (mq (8 * n))) fun v => by qr2)))
  have hg' := uc_mul (uc_const (c2pi * ofR (-R.ofQ (mq n)))) hg (fun _ _ => hκn)
    (fun t _ => norm_ee_le _)
  have e1 := int01_ftc hg' hD (fun x y hxy => ee_respects (R.mul_respects (R.eqv_refl _) hxy))
  have e2 : Eqv (ee (-R.ofQ (mq n) * R.ofQ 1) + -ee (-R.ofQ (mq n) * R.ofQ 0)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq n)]
      (e1 := .mul (.neg (.var 0)) (.const 1)) (e2 := .neg (.var 0)) fun v => by qr2))
      (ee_negnat n)) (neg_respects (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq n)]
        (e1 := .mul (.neg (.var 0)) (.const 0)) (e2 := .const 0) fun v => by qr2)) ee_zero)))
      (sub_self_zero _)
  have hcm := eqv_trans (eqv_symm (int01_cmul _ hg hg')) (eqv_trans e1 e2)
  -- `2πi(−n)` is apart from `0`: its norm is `2πn ≥ 1`
  have q1n : Q.Le 1 (mq n) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hk1 : R.Le (R.ofQ 1) (R.abs (-R.ofQ (mq n))) :=
    R.le_of_le_of_eqv (R.ofQ_le q1n) (R.eqv_symm (R.eqv_trans (R.abs_neg_eqv _)
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))))
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have h2pi : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans R.two_le_pi (R.le_of_eqv_of_le
      (RE.eqv [R.pi] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)
      (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hpi0)))
  have hc1 : R.Le (R.ofQ 1) (norm c2pi) := by
    change R.Le (R.ofQ 1) (R.abs (R.ofQ 0) + R.abs (R.ofQ 2 * R.pi))
    exact R.le_of_eqv_of_le (R.eqv_symm (R.zero_add0 _)) (R.add_le_add (R.abs_nonneg _)
      (R.le_trans h2pi (R.le_abs_self' _)))
  have hap : R.Le (R.ofQ (invSucc 0)) (norm (c2pi * ofR (-R.ofQ (mq n)))) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .mul (.const 1) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.le_trans (R.mul_le_mul_nonneg hk1
        (R.ofQ_le (by unfold Q.Le; decide))) (R.mul_le_mul_left' (R.abs_nonneg _) hc1)))
      (R.eqv_symm (R.eqv_trans (norm_respects (mul_comm _ _)) (norm_ofR_mul _ _)))
  have hi := mul_inv (c2pi * ofR (-R.ofQ (mq n))) ⟨0, hap⟩
  refine eqv_trans (eqv_symm (one_mul_eqv _)) (eqv_trans (mul_respects (eqv_trans
    (eqv_symm hi) (mul_comm _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (eqv_trans
      (mul_respects (eqv_refl _) hcm) (mul_zero_eqv _))))

end Cx

end TDLean.Constructive
