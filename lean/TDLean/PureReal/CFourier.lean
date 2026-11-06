/-
  TDLean.PureReal.CFourier -- **H19: `e(s) e(t) = e(s+t)`, `e(n) = 1` and `∫₀¹ e(−nt) dt = 0`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxFourier` the RH chain uses).

  * **`e(s) e(t) = e(s + t)`** (`C.ee_add`, from `C.cexp_add`), so `e(n) = 1` for integers `n` (`C.ee_nat`,
    `C.ee_negnat`).
  * **`t ↦ e(κt)` has derivative `2πiκ e(κt)`** along the reals, with an explicit modulus for `|κ| ≤ K`
    (`C.eeS_hasDerivR`, from `exp' = exp` on `n1 z ≤ 8K`).
  * **`∫₀¹ e(−nt) dt = 0`** for `n ≥ 1` (`C.int_eeS_zero`): `2πi(−n) ∫ e(−nt) = e(−n) − 1 = 0`, and `2πi(−n)` is
    apart from `0` (`n1 ≥ 1`, `C.Apart0`).

  Guards: `TDLean/Audit/PureRealWave57.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCauchyCore

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def cadd_algL : CE := (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
def cadd_algR : CE := (.mul (.var 0) (.add (.var 1) (.var 2)))

theorem cadd_alg (c s t : C) : Eqv ((c * s) + (c * t)) (c * (s + t)) := by
  have e : Eqv (cadd_algL.toC [c, s, t]) (cadd_algR.toC [c, s, t]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def eeS_algL : CE := (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
def eeS_algR : CE := (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3))))

theorem eeS_alg (a b c d : C) : Eqv (((a * b) * c) * d) (c * (a * (b * d))) := by
  have e : Eqv (eeS_algL.toC [a, b, c, d]) (eeS_algR.toC [a, b, c, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem ofR_mul' (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) := eqv_symm (ofR_mul x y)

/-- **`e(s) e(t) = e(s + t)`.** -/
theorem ee_add (s t : R) : Eqv (ee s * ee t) (ee (s + t)) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_trans (cadd_alg _ _ _)
    (mul_respects (eqv_refl _) (eqv_symm (ofR_add_c s t)))))

theorem ee_nat : ∀ n, Eqv (ee (R.ofQ (qn n))) (ofR (R.ofQ 1))
  | 0 => eqv_trans (ee_respects (R.ofQ_eqv (show Q.Eqv (qn 0) 0 by decide))) ee_zero
  | n + 1 => eqv_trans (ee_respects (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (qn (n + 1)) (qn n + 1) by pring)) (R.eqv_symm R.ofQ_add)))
      (eqv_trans (eqv_symm (ee_add _ _)) (eqv_trans (mul_respects (ee_nat n) ee_one) (one_mul' _)))

theorem ee_negnat (n : Nat) : Eqv (ee (-R.ofQ (qn n))) (ofR (R.ofQ 1)) := by
  have h := ee_add (R.ofQ (qn n)) (-R.ofQ (qn n))
  have h0 : Eqv (ee (R.ofQ (qn n) + -R.ofQ (qn n))) (ofR (R.ofQ 1)) :=
    eqv_trans (ee_respects (RE.eqv [R.ofQ (qn n)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 + -v 0) 0
      generalize v 0 = a; pring)) ee_zero
  exact eqv_trans (eqv_symm (one_mul' _)) (eqv_trans (mul_respects (eqv_symm (ee_nat n)) (eqv_refl _)) (eqv_trans h h0))

/-- The modulus of `e(κ ·)` for `|κ| ≤ K`. -/
def eeSω (K : Nat) (k : Nat) : Nat := 8 * K * (ωe (cxB (8 * K) * (8 * K * (k + 1) + 1)) + 1)

theorem abs_mul_le_qn {κ x : R} {K B : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (qn K))) (hx : R.Le (R.abs x) (R.ofQ (qn B))) :
    R.Le (R.abs (κ * x)) (R.ofQ (qn (K * B))) :=
  R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg K) hκ) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg K)) hx)
    (R.le_of_eqv (qn_mul_eqv _ _)))

/-- **`(e(κt))' = 2πiκ e(κt)`** along the reals, for `|κ| ≤ K`. -/
theorem eeS_hasDerivR {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (qn K))) :
    HasDerivR (fun t => ee (κ * t)) (fun t => (c2pi * ofR κ) * ee (κ * t)) (eeSω K) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hz : R.Le (n1 (c2pi * ofR (κ * x))) (R.ofQ (qn (8 * K))) :=
    R.le_trans n1_c2pi_mul (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 8)) (abs_mul_le_qn hκ hx))
      (R.le_of_eqv (R.eqv_trans (qn_mul_eqv _ _) (R.ofQ_eqv (by pring)))))
  have hH : R.Le (n1 (c2pi * ofR (κ * h))) (R.ofQ (qn (8 * K)) * R.abs h) :=
    R.le_trans n1_c2pi_mul (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 8)) (R.abs_mul_le_of (Q.ofNat_nonneg K) hκ))
      (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.const (qn 8)) (.mul (.const (qn K)) (.var 0)))
        (e2 := .mul (.const (qn (8 * K))) (.var 0)) fun v => by
          show Q.Eqv (qn 8 * (qn K * v 0)) (qn (8 * K) * v 0)
          generalize v 0 = a; pring)))
  have hH8 : R.Le (n1 (c2pi * ofR (κ * h))) (R.ofQ (qn (8 * K))) :=
    R.le_trans hH (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hh) (R.le_of_eqv (R.eqv_trans (qn_mul_eqv _ _)
      (R.ofQ_eqv (by pring)))))
  have hHs := R.le_trans hH (small_mul hs)
  have D := cexp_hasDeriv (8 * K) (8 * K * (k + 1)) (c2pi * ofR (κ * x)) (c2pi * ofR (κ * h)) hz hH8 hHs
  have e : Eqv (ee (κ * (x + h)) + -ee (κ * x) + -(((c2pi * ofR κ) * ee (κ * x)) * ofR h))
      (cexp (c2pi * ofR (κ * x) + c2pi * ofR (κ * h)) + -cexp (c2pi * ofR (κ * x)) +
        -(cexp (c2pi * ofR (κ * x)) * (c2pi * ofR (κ * h)))) := by
    refine add_respects (add_respects (cexp_respects ?_) (eqv_refl _)) (neg_respects ?_)
    · refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofR_respects (RE.eqv [κ, x, h]
        (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by
          show Q.Eqv (v 0 * (v 1 + v 2)) (v 0 * v 1 + v 0 * v 2)
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (ofR_add_c _ _))) (dist_alg _ _ _)
    · exact eqv_trans (eeS_alg _ _ _ _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (ofR_mul' κ h))))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans D (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hH) ?_))
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .mul (.const (invSucc (8 * K * (k + 1)))) (.mul (.const (qn (8 * K))) (.var 0)))
    (e2 := .mul (.const (qn (8 * K))) (.mul (.const (invSucc (8 * K * (k + 1)))) (.var 0))) fun v => by
      show Q.Eqv (invSucc (8 * K * (k + 1)) * (qn (8 * K) * v 0)) (qn (8 * K) * (invSucc (8 * K * (k + 1)) * v 0))
      generalize v 0 = y; generalize invSucc (8 * K * (k + 1)) = i; generalize qn (8 * K) = b; pring)) (scale_err ha)

theorem one_le_twoPi : R.Le (R.ofQ 1) R.twoPi := by
  have hz := PiT.z_lo
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add hz hz) (R.add_le_add hz hz))
  exact R.le_trans (R.ofQ_le (show Q.Le 1 (qpiL2 + qpiL2 + (qpiL2 + qpiL2)) by decide)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (qpiL2 + qpiL2 + (qpiL2 + qpiL2))) (e2 := .add (.add (.const qpiL2) (.const qpiL2)) (.add (.const qpiL2) (.const qpiL2)))
    fun _ => Q.eqv_refl' _))

theorem one_le_n1_c2pi : R.Le (R.ofQ 1) (n1 c2pi) := by
  show R.Le (R.ofQ 1) (R.abs (R.ofQ 0) + R.abs R.twoPi)
  exact R.le_of_eqv_of_le (R.eqv_symm (zero_add_r _)) (R.add_le_add (R.abs_nonneg _)
    (R.le_trans one_le_twoPi (R.le_abs_self' _)))

/-- **`∫₀¹ e(−nt) dt = 0`** for `n ≥ 1`. -/
theorem int_eeS_zero (n : Nat) (hn : 1 ≤ n) {ω : Nat → Nat} (hg : UC01 (fun t => ee (-R.ofQ (qn n) * t)) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hnn : R.Eqv (R.abs (-R.ofQ (qn n))) (R.ofQ (qn n)) :=
    R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg n)))
  have hκ : R.Le (R.abs (-R.ofQ (qn n))) (R.ofQ (qn n)) := R.le_of_eqv hnn
  have hD := eeS_hasDerivR hκ
  have hκn : R.Le (n1 (c2pi * ofR (-R.ofQ (qn n)))) (R.ofQ (qn (8 * n))) :=
    R.le_trans (n1_mul_le_ofQ n1_c2pi_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_ofR_le hκ))
      (R.le_of_eqv (qn_mul_eqv _ _)))
  have hg' := uc_mul (uc_const (c2pi * ofR (-R.ofQ (qn n)))) hg (fun _ _ => hκn) (fun t _ => n1_ee_le _)
  have e1 := int01_ftc hg' hD (fun hxy => ee_respects (R.mul_respects (R.eqv_refl _) hxy))
  have e2 : Eqv (ee (-R.ofQ (qn n) * R.ofQ 1) + -ee (-R.ofQ (qn n) * R.ofQ 0)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn n)] (e1 := .mul (.neg (.var 0)) (.const 1)) (e2 := .neg (.var 0))
      fun v => by
        show Q.Eqv (-v 0 * 1) (-v 0)
        generalize v 0 = a; pring)) (ee_negnat n))
      (neg_respects (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn n)] (e1 := .mul (.neg (.var 0)) (.const 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (-v 0 * 0) 0
        generalize v 0 = a; pring)) ee_zero))) (sub_self_zero _)
  have hcm := eqv_trans (eqv_symm (int01_cmul _ hg hg')) (eqv_trans e1 e2)
  have hk1 : R.Le (R.ofQ 1) (R.abs (-R.ofQ (qn n))) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hn))) (R.eqv_symm hnn)
  have hap : R.Le (R.ofQ (invSucc 0)) (n1 (c2pi * ofR (-R.ofQ (qn n)))) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1))
      fun _ => show Q.Eqv (invSucc 0) (1 * 1) by decide))
      (R.mul_le_mul_both (R.ofQ_le (by decide)) hk1 (R.ofQ_le (by decide)) one_le_n1_c2pi))
      (R.eqv_symm (R.eqv_trans (n1_respects (mul_comm _ _)) (n1_ofR_mul_eqv _ _)))
  have hi := mul_invA (c2pi * ofR (-R.ofQ (qn n))) ⟨0, hap⟩
  generalize int01 _ hg = I at hcm ⊢
  exact eqv_trans (eqv_symm (one_mul' _)) (eqv_trans (mul_respects (eqv_trans (eqv_symm hi) (mul_comm _ _)) (eqv_refl _))
    (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) hcm) (mul_zero_c _))))

end C

end TDLean.PureReal
