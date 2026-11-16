/-
  TDLean.PureReal.CIdentThm308 -- **H253: the identity theorem on a disc, with no axioms at all** (the parts of `TDLean.Constructive.CxIdentThm` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave300.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSRot308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Rational powers -/

theorem rsQpw_nonneg {q : Q} (h : Q.Le 0 q) : ∀ k, Q.Le 0 (qpw q k) := qpw_nonneg' h

theorem rsQpw_mul (a b : Q) : ∀ k, Q.Eqv (qpw (a * b) k) (qpw a k * qpw b k) := qpw_mul a b

/-- `qpw (qn a) k = qn (a^k)`. -/
theorem rsQpw_mq (a : Nat) : ∀ k, Q.Eqv (qpw (qn a) k) (qn (a ^ k)) := qpw_mq a

/-- `(j+1)^k · (1/(j+1))^k = 1`. -/
theorem rsQpw_inv_cancel (j : Nat) (k : Nat) : Q.Eqv (qn ((j + 1) ^ k) * qpw (invSucc j) k) 1 :=
  Q.eqv_trans' (show Q.Eqv (qn ((j + 1) ^ k) * qpw (invSucc j) k) (qpw (invSucc j) k * qn ((j + 1) ^ k)) by
    generalize qn ((j + 1) ^ k) = A; generalize qpw (invSucc j) k = B; pring) (qpw_inv_pow j k)

/-- `2^{−N} ≤ 1/(N+1)`. -/
theorem rsQpw_half_leN (N : Nat) : Q.Le (qpw (invSucc 1) N) (invSucc N) := qpw_half_le N

theorem id_normWq {q : Q} (hq : Q.Le 0 q) : R.Le (n1 (ofR (R.ofQ q))) (R.ofQ q) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le hq))) (R.le_refl _)

theorem id_se_re1 (v0 v1 v2 v3 q m : Q) :
    Q.Eqv (((((v0) * (q)) + (-((v1) * (0)))) * (((v2) * (m)) + (-((v3) * (0))))) + (-((((v0) * (0)) + ((v1) * (q))) * (((v2) * (0)) + ((v3) * (m)))))) (((((v0) * (v2)) + (-((v1) * (v3)))) * (q * m)) + (-((((v0) * (v3)) + ((v1) * (v2))) * (0)))) := by pring

theorem id_se_re2 (v0 v1 v2 v3 q m : Q) :
    Q.Eqv (((((v0) * (q)) + (-((v1) * (0)))) * (((v2) * (0)) + ((v3) * (m)))) + ((((v0) * (0)) + ((v1) * (q))) * (((v2) * (m)) + (-((v3) * (0)))))) (((((v0) * (v2)) + (-((v1) * (v3)))) * (0)) + ((((v0) * (v3)) + ((v1) * (v2))) * (q * m))) := by pring

theorem id_pow_step_algT (P h : C) (q m : Q) :
    Eqv ((P * ofR (R.ofQ q)) * (h * ofR (R.ofQ m))) ((P * h) * ofR (R.ofQ (q * m))) :=
  ⟨RE.eqv [(P).re, (P).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.const q)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 2) (.const m)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const q))) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const m)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.const (q * m))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.const 0)))))
      fun v => id_se_re1 (v 0) (v 1) (v 2) (v 3) q m,
    RE.eqv [(P).re, (P).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.const q)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const m)))) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const q))) (.add (.mul (.var 2) (.const m)) (.neg (.mul (.var 3) (.const 0)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.const 0)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.const (q * m)))))
      fun v => id_se_re2 (v 0) (v 1) (v 2) (v 3) q m⟩

/-- `‖hᵏ‖ ≤ ρᵏ`. -/
theorem id_norm_pow_le {h : C} {ρ : Q} (hρ : R.Le (n1 h) (R.ofQ ρ)) : ∀ k, R.Le (n1 (pow h k)) (R.ofQ (qpw ρ k))
  | 0 => id_normWq (by decide)
  | k + 1 => normMulB (id_norm_pow_le hρ k) hρ

theorem id_pow_ofRT (h : C) (m : Q) : ∀ k, Eqv (pow (h * ofR (R.ofQ m)) k) (pow h k * ofR (R.ofQ (qpw m k)))
  | 0 => eqv_symm (mul_one_eqv _)
  | k + 1 => eqv_trans (mul_respects (id_pow_ofRT h m k) (eqv_refl _)) (id_pow_step_algT _ _ _ _)

/-- `2 (y x) ≤ y` for `0 ≤ y`, `x ≤ 1/2`. -/
theorem id_two_mul_half {y x : Q} (hy : Q.Le 0 y) (hx : Q.Le x (invSucc 1)) : Q.Le (qn 2 * (y * x)) y :=
  Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg 2) (Q.mul_le_mul_left' hy hx)) (Q.le_of_eqv' (by pring))

/-- The geometric tail `Σ_{t<r} x^{c+t} + 2 x^{c+r} ≤ 2 x^c` for `0 ≤ x ≤ 1/2`. -/
theorem geom_tail {x : Q} (h0 : Q.Le 0 x) (h1 : Q.Le x (invSucc 1)) (c : Nat) : ∀ r,
    R.Le (R.fsum (fun t => R.ofQ (qpw x (c + t))) r + R.ofQ (qn 2 * qpw x (c + r))) (R.ofQ (qn 2 * qpw x c))
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (qn 2 * qpw x c))) (e2 := .const (qn 2 * qpw x c))
      fun _ => show Q.Eqv (0 + qn 2 * qpw x c) (qn 2 * qpw x c) by generalize qpw x c = y; pring)
  | r + 1 => by
    have ih := geom_tail h0 h1 c r
    have hy := qpw_nonneg' h0 (c + r)
    have hs : Q.Le (qn 2 * (qpw x (c + r) * x)) (qpw x (c + r)) := id_two_mul_half hy h1
    refine R.le_trans ?_ ih
    show R.Le (R.fsum (fun t => R.ofQ (qpw x (c + t))) r + R.ofQ (qpw x (c + r)) +
      R.ofQ (qn 2 * (qpw x (c + r) * x))) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hs)) (R.le_of_eqv ?_)
    exact RE.eqv [R.fsum (fun t => R.ofQ (qpw x (c + t))) r] (e1 := .add (.add (.var 0) (.const (qpw x (c + r))))
      (.const (qpw x (c + r)))) (e2 := .add (.var 0) (.const (qn 2 * qpw x (c + r)))) fun v => by
        show Q.Eqv (v 0 + qpw x (c + r) + qpw x (c + r)) (v 0 + qn 2 * qpw x (c + r))
        generalize qpw x (c + r) = y; generalize v 0 = z; pring

/-! ## Algebra -/

theorem one_mulR' (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqvQ [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)

theorem mul_assocR (p q : Q) (x : R) : R.Eqv (R.ofQ p * (R.ofQ q * x)) ((R.ofQ p * R.ofQ q) * x) :=
  RE.eqvQ [x, R.ofQ p, R.ofQ q]
      (e1 := .mul (.var 1) (.mul (.var 2) (.var 0)))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.var 0))
      (by decide +kernel)

theorem mul_assoc3 (x y z : C) : Eqv (x * y * z) (x * (y * z)) := mul_assoc x y z

theorem norm_abs_cI_mul (a : C) : R.Eqv (n1 (I * a)) (n1 a) := by
  show R.Eqv (R.abs (R.ofQ 0 * a.re + -(R.ofQ 1 * a.im)) + R.abs (R.ofQ 0 * a.im + R.ofQ 1 * a.re)) (R.abs a.re + R.abs a.im)
  refine R.eqv_trans (R.add_respects (R.abs_respects (RE.eqvQ [a.re, a.im] (e1 := .add (.mul (.const 0) (.var 0))
    (.neg (.mul (.const 1) (.var 1)))) (e2 := .neg (.var 1)) (by decide +kernel)))
    (R.abs_respects (RE.eqvQ [a.re, a.im] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
    (e2 := .var 0) (by decide +kernel)))) ?_
  exact R.eqv_trans (R.add_respects (R.abs_neg_eqv _) (R.eqv_refl _))
    (RE.eqvQ [R.abs a.im, R.abs a.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) (by decide +kernel))

/-- `‖iⁿ a‖ = ‖a‖`. -/
theorem norm_cI_pow_mul (a : C) : ∀ n, R.Eqv (n1 (pow I n * a)) (n1 a)
  | 0 => n1_respects (one_mul_eqv' a)
  | n + 1 => R.eqv_trans (n1_respects (mul_assoc3 _ _ _))
      (R.eqv_trans (norm_cI_pow_mul (I * a) n) (norm_abs_cI_mul a))

/-- `‖1ⁿ a‖ = ‖a‖`. -/
theorem norm_one_pow_mul (a : C) : ∀ n, R.Eqv (n1 (pow (ofR (R.ofQ 1)) n * a)) (n1 a)
  | 0 => n1_respects (one_mul_eqv' a)
  | n + 1 => R.eqv_trans (n1_respects (mul_assoc3 _ _ _))
      (R.eqv_trans (norm_one_pow_mul (ofR (R.ofQ 1) * a) n) (n1_respects (one_mul_eqv' a)))

/-! ## The segment points and the terms -/

/-- The point `z0 + d h` of the segment, `h = 1/(j+1)`. -/
abbrev segPt (z0 d : C) (j : Nat) : C := z0 + d * ofR (R.ofQ (invSucc j))

theorem segPt_sub (z0 d : C) (j : Nat) : Eqv (segPt z0 d j + -z0) (d * ofR (R.ofQ (invSucc j))) :=
  ⟨RE.eqvQ [z0.re, (d * ofR (R.ofQ (invSucc j))).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (by decide +kernel),
   RE.eqvQ [z0.im, (d * ofR (R.ofQ (invSucc j))).im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (by decide +kernel)⟩

theorem cident_re1  (j : Nat) :
    Q.Eqv ((1) * (invSucc j)) (invSucc j) := by pring

theorem segPt_norm {d : C} (hd1 : R.Le (n1 d) (R.ofQ 1)) (z0 : C) (j : Nat) :
    R.Le (n1 (segPt z0 d j + -z0)) (R.ofQ (invSucc j)) := by
  refine R.le_of_eqv_of_le (n1_respects (segPt_sub z0 d j)) (R.le_trans (n1_mul_le _ _) ?_)
  have e : R.Eqv (n1 (ofR (R.ofQ (invSucc j)))) (R.ofQ (invSucc j)) :=
    R.eqv_trans (n1_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg (Q.invSucc_nonneg _))))
  refine R.le_trans (rmul_le2 hd1 (R.le_of_eqv e) (R.ofQ_le (by decide)) (n1_nonneg _)) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc j))) (e2 := .const (invSucc j))
    fun v => cident_re1 j)

/-- The `n`-th term at the segment point has n1 `(1/(j+1))ⁿ ‖aₙ‖`. -/
theorem term_norm {d : C} (hd : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow d n * a)) (n1 a)) (z0 : C) (j n : Nat)
    (a : C) : R.Eqv (n1 (pow (segPt z0 d j + -z0) n * a)) (R.ofQ (qpw (invSucc j) n) * n1 a) := by
  have e1 : Eqv (pow (segPt z0 d j + -z0) n * a) (pow d n * (ofR (R.ofQ (qpw (invSucc j) n)) * a)) :=
    eqv_trans (mul_respects (eqv_trans (pow_respects (segPt_sub z0 d j) n) (id_pow_ofRT d _ n)) (eqv_refl _)) (mul_assoc3 _ _ _)
  refine R.eqv_trans (n1_respects e1) (R.eqv_trans (hd _ n) (R.eqv_trans (n1_ofR_mul_eqv _ _) ?_))
  exact R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg
    (rsQpw_nonneg (Q.invSucc_nonneg _) n)))) (R.eqv_refl _)

/-! ## Taylor coefficients -/

section Ident
variable {F : C → C} {z0 : C} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hFuc hFB in
/-- **`‖aₙ‖ ≤ 4 BS (m+1)ⁿ`.** -/
theorem tcoef_bd (n : Nat) :
    R.Le (n1 (tcoef hFuc hFB n)) (R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1)) n)) := by
  have hq0 : Q.Le 0 (qpw (qn (m + 1)) n) := rsQpw_nonneg (Q.ofNat_nonneg _) n
  have h1 : R.Le (n1 (ofR (R.ofQ (qpw (qn (m + 1)) n)))) (R.ofQ (qpw (qn (m + 1)) n)) :=
    R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg hq0))))
  have h2 := int01_bound (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
    (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => n1_ee_le _)) (B := BS * 2) fun y _ =>
      R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (hFB _ (circ_mem z0 m y)) (n1_ee_le _)
        (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (show Q.Eqv (qn BS * qn 2) (qn (BS * 2)) by pring)))))
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le hq0) (n1_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (qpw (qn (m + 1)) n)) (.const (qn (2 * (BS * 2)))))
    (e2 := .mul (.const (qn (4 * BS))) (.const (qpw (qn (m + 1)) n))) fun vv => by show Q.Eqv ((qpw (qn (m + 1)) n) * (qn (2 * (BS * 2)))) ((qn (4 * BS)) * (qpw (qn (m + 1)) n)); generalize qpw (qn (m + 1)) n = A; pring

include hFuc hFB in
/-- The tail `Σ_{t<M} a_{n+1+t} (dh)^{n+1+t}` is `≤ 8 BS q^{n+1}`, `q = (m+1)/(j+1) ≤ 1/2`. -/
theorem rs_tail_bd {d : C} (hd1 : R.Le (n1 d) (R.ofQ 1)) {j : Nat} (hj : 2 * m + 1 ≤ j) (n M : Nat) :
    R.Le (n1 (esum (fun t => pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)) M))
      (R.ofQ (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1)))) := by
  have hq0 : Q.Le 0 (qn (m + 1) * invSucc j) := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)
  have hqh : Q.Le (qn (m + 1) * invSucc j) (invSucc 1) := by
    have e : (m + 1) * (1 + 1) = 2 * m + 1 + 1 := by nring
    exact frac_leN (e ▸ Nat.succ_le_succ hj)
  have hterm : ∀ t, R.Le (n1 (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)))
      (R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) := fun t => by
    have hp := id_norm_pow_le (segPt_norm hd1 z0 j) (n + 1 + t)
    refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hp
      (tcoef_bd hFuc hFB (n + 1 + t)) (R.ofQ_le (rsQpw_nonneg (Q.invSucc_nonneg _) _)) (n1_nonneg _)) ?_)
    have hq : Q.Eqv (qpw (invSucc j) (n + 1 + t) * (qn (4 * BS) * qpw (qn (m + 1)) (n + 1 + t)))
        (qn (4 * BS) * qpw (qn (m + 1) * invSucc j) (n + 1 + t)) := by
      refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' (rsQpw_mul _ _ _)))
      generalize qpw (invSucc j) (n + 1 + t) = A; generalize qpw (qn (m + 1)) (n + 1 + t) = B
      pring
    have e2 : R.Eqv (R.ofQ (qpw (invSucc j) (n + 1 + t)) *
        (R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1)) (n + 1 + t))))
        (R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) :=
      R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mul2 _ _))) (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
        (R.eqv_trans (R.ofQ_eqv hq) (ofQ_mul2 _ _)))
    exact R.le_of_eqv e2
  have h1 : R.Le (n1 (esum (fun t => pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)) M))
      (R.fsum (fun t => n1 (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t))) M) := esum_n1_le _ M
  have h2 : R.Le (R.fsum (fun t => n1 (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t))) M)
      (R.fsum (fun t => R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) M) :=
    R.fsum_le (fun t => hterm t) M
  have h3 : R.Eqv (R.fsum (fun t => R.ofQ (qn (4 * BS)) * R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (qn (4 * BS)) * R.fsum (fun t => R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) M) :=
    R.eqv_symm (R.fsum_smul _ _ M)
  have h4 : R.Le (R.fsum (fun t => R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1))) := by
    have g := geom_tail hq0 hqh (n + 1) M
    have hz : R.Le (R.ofQ 0) (R.ofQ (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1 + M))) :=
      R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg 2) (rsQpw_nonneg hq0 _))
    exact R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) hz)) g
  have h5 : R.Le (R.ofQ (qn (4 * BS)) * R.fsum (fun t => R.ofQ (qpw (qn (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (qn (4 * BS)) * R.ofQ (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1))) :=
    R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h4
  exact R.le_trans h1 (R.le_trans h2 (R.le_of_eqv_of_le h3 (R.le_of_le_of_eqv h5 (R.eqv_symm (ofQ_mul2 _ _)))))

end Ident

/-! ## The coefficients vanish -/

/-- `2 c_R(m, BS, N) ≤ 128 BS (m+1)/(N+1)`. -/
theorem cR2_le (m BS N : Nat) :
    Q.Le (cR m BS N + cR m BS N) (qn (128 * (BS * (m + 1))) * invSucc N) := by
  have h := rsQpw_half_leN N
  have h0 : Q.Le 0 (qn BS * (qn (2 * (2 * m + 1 + 1)) * qn (16 * 1)) * qn 2) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))) (Q.ofNat_nonneg _)
  have e : Q.Eqv (cR m BS N + cR m BS N)
      ((qn BS * (qn (2 * (2 * m + 1 + 1)) * qn (16 * 1)) * qn 2) * qpw (invSucc 1) N) := by
    unfold cR; generalize qpw (invSucc 1) N = A; pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.le_trans (Q.mul_le_mul h0 (Q.le_refl _) (rsQpw_nonneg (by decide) N) h) ?_)
  refine Q.le_of_eqv ?_
  generalize invSucc N = I
  pring

section Coef
variable {F F' : C → C} {z0 : C} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- The Taylor sum at a point where `F = 0` is small: `‖Σ_{i<N} aᵢ (z−z0)ⁱ‖ ≤ 2 c_R(N)`. -/
theorem esum_small {z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (hz0 : Eqv (F z) (ofR (R.ofQ 0)))
    (N : Nat) : R.Le (n1 (esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N)) (R.ofQ (cR m BS N + cR m BS N)) := by
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  refine R.le_of_eqv_of_le ?_ t
  refine R.eqv_trans (R.eqv_symm (n1_neg _)) (n1_respects ?_)
  refine eqv_trans ?_ (add_respects (eqv_symm hz0) (eqv_refl _))
  exact ⟨RE.eqvQ [(esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N).re] (e1 := .neg (.var 0))
      (e2 := .add (.const 0) (.neg (.var 0))) (by decide +kernel),
    RE.eqvQ [(esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N).im] (e1 := .neg (.var 0))
      (e2 := .add (.const 0) (.neg (.var 0))) (by decide +kernel)⟩

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **For fixed `j`: `‖aₙ‖ ≤ 8 BS (m+1)^{n+1}/(j+1)`**, given `a_i = 0` for `i < n`. -/
theorem rs_coef_small {d : C} (hd : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow d n * a)) (n1 a)) (hd1 : R.Le (n1 d) (R.ofQ 1))
    (n : Nat) (ih : ∀ i, i < n → Eqv (tcoef hFuc hFB i) (ofR (R.ofQ 0))) {j : Nat} (hj : 4 * m + 3 ≤ j)
    (h0 : Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0))) :
    R.Le (n1 (tcoef hFuc hFB n)) (R.ofQ (qn (8 * BS) * qpw (qn (m + 1)) (n + 1) * invSucc j)) := by
  have hz4 : R.Le (n1 (segPt z0 d j + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (segPt_norm hd1 z0 j) (R.ofQ_le (Q.invSucc_anti hj))
  have e43 : 4 * m + 3 = 2 * m + 1 + (2 * m + 2) := by nring
  have hj2 : 2 * m + 1 ≤ j := Nat.le_trans (e43 ▸ Nat.le_add_right (2 * m + 1) (2 * m + 2)) hj
  let f : Nat → C := fun i => pow (segPt z0 d j + -z0) i * tcoef hFuc hFB i
  -- `esum f (n+1+M) = f n + tail`
  have hsplit : ∀ M, Eqv (f n) (esum f (n + 1 + M) + -esum (fun t => f (n + 1 + t)) M) := fun M => by
    have e1 := esum_add f (n + 1) M
    have e2 : Eqv (esum f (n + 1)) (f n) := eqv_trans (add_respects (esum_zero (n := n)
      (fun i hi => eqv_trans (mul_respects (eqv_refl _) (ih i hi)) (mul_zero_eqv _)) n (Nat.le_refl _)) (eqv_refl _))
      (zero_add' _)
    refine eqv_symm (eqv_trans (add_respects e1 (eqv_refl _)) ?_)
    refine eqv_trans (add_respects (add_respects e2 (eqv_refl _)) (eqv_refl _)) ?_
    exact ⟨RE.eqvQ [(f n).re, (esum (fun t => f (n + 1 + t)) M).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) (by decide +kernel),
      RE.eqvQ [(f n).im, (esum (fun t => f (n + 1 + t)) M).im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) (by decide +kernel)⟩
  -- `(1/(j+1))ⁿ ‖aₙ‖ ≤ 8 BS q^{n+1}`
  have hmain : R.Le (R.ofQ (qpw (invSucc j) n) * n1 (tcoef hFuc hFB n))
      (R.ofQ (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1)))) := by
    refine R.le_of_le_add_small (c := 128 * (BS * (m + 1))) fun k => ?_
    have hs : R.Le (n1 (esum f (n + 1 + k))) (R.ofQ (cR m BS (n + 1 + k) + cR m BS (n + 1 + k))) :=
      esum_small hF hFe hF'e hBF hBF' hFuc hFB hz4 h0 (n + 1 + k)
    have ht : R.Le (n1 (esum (fun t => f (n + 1 + t)) k))
        (R.ofQ (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1)))) := rs_tail_bd hFuc hFB hd1 hj2 n k
    have hT : R.Eqv (n1 (f n)) (R.ofQ (qpw (invSucc j) n) * n1 (tcoef hFuc hFB n)) := term_norm hd z0 j n _
    have hb : R.Le (n1 (f n)) (n1 (esum f (n + 1 + k)) + n1 (esum (fun t => f (n + 1 + t)) k)) :=
      R.le_of_eqv_of_le (n1_respects (hsplit k)) (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (n1_neg _))))
    have hc1 : R.Le (R.ofQ (cR m BS (n + 1 + k) + cR m BS (n + 1 + k))) (R.ofQ (qn (128 * (BS * (m + 1))) * invSucc k)) :=
      R.ofQ_le (Q.le_trans (cR2_le m BS (n + 1 + k)) (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.invSucc_nonneg _)
        (Q.invSucc_anti (Nat.le_add_left k (n + 1)))))
    refine R.le_of_eqv_of_le (R.eqv_symm hT) (R.le_trans hb (R.le_trans (R.add_le_add (R.le_trans hs hc1) ht) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (qn (128 * (BS * (m + 1))) * invSucc k))
      (.const (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1)))))
      (e2 := .add (.const (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1))))
      (.const (qn (128 * (BS * (m + 1))) * invSucc k))) fun vv => by show Q.Eqv ((qn (128 * (BS * (m + 1))) * invSucc k) + (qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1)))) ((qn (4 * BS) * (qn 2 * qpw (qn (m + 1) * invSucc j) (n + 1))) + (qn (128 * (BS * (m + 1))) * invSucc k)); generalize qpw (qn (m + 1) * invSucc j) (n + 1) = A; pring
  -- multiply by `(j+1)ⁿ`
  have hc := rsQpw_inv_cancel j n
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (mul_assocR _ _ _) (R.eqv_trans
    (R.mul_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hc)) (R.eqv_refl _)) (one_mulR' _)))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hmain) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_)))
  -- `(j+1)ⁿ · 4BS · 2 · ((m+1)/(j+1))^{n+1} = 8BS (m+1)^{n+1}/(j+1)`
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _)
    (rsQpw_mul (qn (m + 1)) (invSucc j) (n + 1))))) ?_
  have hc' := rsQpw_inv_cancel j n
  show Q.Eqv (qn ((j + 1) ^ n) * (qn (4 * BS) * (qn 2 * (qpw (qn (m + 1)) (n + 1) * (qpw (invSucc j) n * invSucc j)))))
    (qn (8 * BS) * qpw (qn (m + 1)) (n + 1) * invSucc j)
  generalize qpw (qn (m + 1)) (n + 1) = A at *
  generalize hB : qpw (invSucc j) n = B at *
  have e : Q.Eqv (qn ((j + 1) ^ n) * (qn (4 * BS) * (qn 2 * (A * (B * invSucc j)))))
      ((qn ((j + 1) ^ n) * B) * (qn (4 * BS) * (qn 2 * (A * invSucc j)))) := by
    pring
  refine Q.eqv_trans' e (Q.eqv_trans' (Q.mul_respects hc' (Q.eqv_refl' _)) ?_)
  pring

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **All Taylor coefficients vanish** when `F` vanishes on the segment. -/
theorem rs_coef_zero {d : C} (hd : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow d n * a)) (n1 a)) (hd1 : R.Le (n1 d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0))) :
    ∀ n i, i < n → Eqv (tcoef hFuc hFB i) (ofR (R.ofQ 0)) := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ihn =>
    intro i hi
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact ihn i hlt
    have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
    subst hin
    have ih : ∀ i', i' < i → Eqv (tcoef hFuc hFB i') (ofR (R.ofQ 0)) := ihn
    refine eqv_of_n1_sub (R.le_of_le_add_small (c := 8 * BS * (m + 1) ^ (i + 1)) fun k => ?_)
    have hs := rs_coef_small hF hFe hF'e hBF hBF' hFuc hFB hd hd1 i ih (j := k + (4 * m + 3)) (Nat.le_add_left _ _)
      (h0 _ (Nat.le_add_left _ _))
    have e0 : Eqv (tcoef hFuc hFB i + -(ofR (R.ofQ 0))) (tcoef hFuc hFB i) :=
      ⟨RE.eqvQ [(tcoef hFuc hFB i).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel),
       RE.eqvQ [(tcoef hFuc hFB i).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)⟩
    have hq : Q.Le (qn (8 * BS) * qpw (qn (m + 1)) (i + 1) * invSucc (k + (4 * m + 3)))
        (0 + qn (8 * BS * (m + 1) ^ (i + 1)) * invSucc k) := by
      refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (rsQpw_nonneg (Q.ofNat_nonneg _) _)) (Q.le_refl _)
        (Q.invSucc_nonneg _) (Q.invSucc_anti (Nat.le_add_right k _))) (Q.le_of_eqv ?_)
      refine Q.eqv_trans' (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) (rsQpw_mq (m + 1) (i + 1))) (Q.eqv_refl' _)) ?_
      generalize (m + 1) ^ (i + 1) = P; pring
    exact R.le_of_eqv_of_le (n1_respects e0) (R.le_trans hs (R.le_of_le_of_eqv (R.ofQ_le hq) (R.eqv_symm R.ofQ_add)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The identity theorem on a disc**: if `F` vanishes at the points `z0 + d/(j+1)`, `j ≥ 4m+3`, with
  `d ∈ {1, i}`, then `F = 0` on `‖z − z0‖ ≤ 1/(4m+4)`. -/
theorem ident_disc {d : C} (hd : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow d n * a)) (n1 a)) (hd1 : R.Le (n1 d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0)))
    {z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (F z) (ofR (R.ofQ 0)) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 128 * (BS * (m + 1))) fun k => ?_)
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB k
  have hz : Eqv (esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) k) (ofR (R.ofQ 0)) :=
    esum_zero (fun i hi => eqv_trans (mul_respects (eqv_refl _) (rs_coef_zero hF hFe hF'e hBF hBF' hFuc hFB hd hd1 h0 k i hi))
      (mul_zero_eqv _)) k (Nat.le_refl _)
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hz)))) ?_
  refine R.le_trans t (R.le_trans (R.ofQ_le (cR2_le m BS k)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (qn (128 * (BS * (m + 1))) * invSucc k))
    (e2 := .add (.const 0) (.const (qn (128 * (BS * (m + 1))) * invSucc k))) fun vv => by show Q.Eqv (qn (128 * (BS * (m + 1))) * invSucc k) ((0) + (qn (128 * (BS * (m + 1))) * invSucc k)); pring

end Coef

/-- The two admissible directions. -/
theorem dir_one : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow (ofR (R.ofQ 1)) n * a)) (n1 a) := fun a n => norm_one_pow_mul a n
theorem dir_cI : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow I n * a)) (n1 a) := fun a n => norm_cI_pow_mul a n

theorem rs_norm_one_le : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))

end C

end TDLean.PureReal
