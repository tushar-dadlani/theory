/-
  TDLean.Constructive.CxZetaApart -- **`ζ` is apart from `0` on `Re s > 1`**, with an explicit rate,
  and the zero-free region of Newman's function widened to the right.

  * `‖Π_{p ≤ P}(1 − p^{−s})‖ ≤ 3^P` (`Cx.eulerP_bd`), and for `P = (4j+4)^{j+1} + 1` the Euler
    product gives `‖E_P ζ − 1‖ ≤ 1/2`; so **`‖ζ(s)‖ ≥ 1/(2·3^P + 2)`** on `Re s ≥ 1 + 1/(j+1)`
    (`Cx.zeta_lower_euler`; the library's rate `Cx.zK` is the Möbius one of `CxZetaLowMu`, W656).
  * Hence `‖1 + (s−1)η(s)‖ = ‖(s−1)ζ(s)‖` is bounded below there too (`Cx.den_right`), and with
    the rectangle `Cx.nden_apart` (split on `σ` by cotransitivity) on the **wide rectangle**
    `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T` (`Cx.WRect`, `Cx.wden_apart`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRectCIF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖Π_{p ≤ P}(1 − p^{−s})‖ ≤ 3^P`** on `Re s > 1`. -/
theorem eulerP_bd {j : Nat} {s : Cx} (hs : ZHalf j s) :
    ∀ P, R.Le (norm (eulerP s P)) (R.ofQ (mq (3 ^ P)))
  | 0 => one_le_mq1
  | P + 1 => by
    have ih := eulerP_bd hs P
    change R.Le (norm (cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npow s P))
      (eulerP s P))) _
    cases isPrimeB (P + 1) with
    | false =>
      simp only [cond_false]
      exact R.le_trans ih (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.pow_le_pow_right
        (by decide) (Nat.le_succ P)))))
    | true =>
      simp only [cond_true]
      rw [show 3 ^ (P + 1) = 3 ^ P * (1 + 2) by rw [Nat.pow_succ]]
      exact bd_mul ih (bd_add one_le_mq1 (bd_neg (norm_npow_le_two hs P)))

/-- The Euler-product length `(4j+4)^{j+1}`. -/
abbrev zP (j : Nat) : Nat := (4 * j + 4) ^ (j + 1)

/-- **The rate of `ζ` on `Re s ≥ 1 + 1/(j+1)`**: `2·3^{P+1} + 1`. -/
abbrev zKe (j : Nat) : Nat := 2 * 3 ^ (zP j + 1) + 1

/-- From `c ≤ (A+1) Y` and `(A+1)/(K+1) ≤ c`: `1/(K+1) ≤ Y`. -/
theorem div_out1 {Y : R} {c : Q} {A K : Nat} (h : R.Le (R.ofQ c) (R.ofQ (mq (A + 1)) * Y))
    (hc : Q.Le (invSucc K * mq (A + 1)) c) : R.Le (R.ofQ (invSucc K)) Y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc K))
    (e2 := .mul (.const (invSucc K * mq (A + 1))) (.const (invSucc A)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.ofQ_le hc) h)
      (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (RE.eqv [Y]
        (e1 := .mul (.mul (.const (mq (A + 1))) (.var 0)) (.const (invSucc A)))
        (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem back1_alg (b : Cx) : Eqv (ofR (R.ofQ 1)) (b + -(b + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [b.re] (e1 := .const 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const 1)))))
    fun v => by qring,
   RE.eqv [b.im] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`‖ζ(s)‖ ≥ 1/(2·3^{P+1} + 2)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower_euler {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc (zKe j))) (norm (zeta j s hs)) := by
  have hε := R.le_trans (euler_product hs (zP j)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.rpow_small j (4 * j + 3) (zP j) (Nat.le_succ _)))
  have hE := eulerP_bd hs (zP j + 1)
  have h1 : R.Le (R.ofQ 1) (norm (eulerP s (zP j + 1) * zeta j s hs) +
      R.ofQ (mq (2 * (j + 1))) * R.ofQ (invSucc (4 * j + 3))) :=
    R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects (back1_alg _))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv_of_le (norm_neg _) hε))))
  have h2 : R.Le (R.ofQ (invSucc 1)) (norm (eulerP s (zP j + 1) * zeta j s hs)) := by
    generalize norm (eulerP s (zP j + 1) * zeta j s hs) = Y at h1 ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.mul (.const (mq (2 * (j + 1)))) (.const (invSucc (4 * j +
        3))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) ?_
    refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [Y] (e1 := .add (.add (.var 0) (.mul (.const (mq (2 * (j + 1))))
      (.const (invSucc (4 * j + 3))))) (.neg (.mul (.const (mq (2 * (j + 1))))
      (.const (invSucc (4 * j + 3)))))) (e2 := .var 0) fun v => by qring
  have h3 := R.le_trans h2 (R.le_trans (norm_mul_le_of (R.le_trans hE (R.ofQ_le (ofInt_le
    (Int.ofNat_le.2 (Nat.le_succ (3 ^ (zP j + 1)))))))) (R.le_refl _))
  refine div_out1 h3 (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- The rate of `1 + (s−1)η` on `Re s ≥ 1 + 1/(j+1)`. -/
abbrev dK (j : Nat) : Nat := 2 * (j + 1) * (zKe j + 1)

/-- **`‖1 + (s−1)η(s)‖ ≥ 1/(dK j + 1)`** on `Re s ≥ 1 + 1/(j+1)` (any strip and disk data). -/
theorem den_right {j S : Nat} {s : Cx} (hs : ZHalf j s) (hE : EDom 1 S s) :
    R.Le (R.ofQ (invSucc (dK j)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2)) := by
  have hz := zeta_eqv_zetaC hs hE.1 hE.2 ⟨j, pdom_of_zhalf hs⟩
  have e : Eqv ((ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2) *
      inv (s + -ofR (R.ofQ 1)) ⟨j, pdom_of_zhalf hs⟩) (zeta j s hs) :=
    eqv_trans (nsplit_alg _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
      (mul_respects (mul_inv _ _) (eqv_refl _)) (one_mul_eqv _))) (eqv_symm hz))
  have up : R.Le (norm (zeta j s hs))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2) *
        R.ofQ (mq (2 * (j + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_left' (norm_nonneg _) (norm_inv_le _ _)))
  exact div_out (R.le_trans (zeta_lower_euler hs) up) (Q.le_of_eqv_of_le (Q.mul_comm _ _)
    (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-! ## The wide rectangle -/

/-- **The wide rectangle** `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T`. -/
abbrev WRect (T X : Nat) (s : Cx) : Prop :=
  (R.Le (R.ofQ (-nδ T)) (s.re + -R.ofQ 1) ∧ R.Le s.re (R.ofQ (mq (X + 1)))) ∧
    R.Le (R.abs s.im) (R.ofQ (mq T))

/-- The disk parameter for `η` on the wide rectangle. -/
abbrev wS (T X : Nat) : Nat := X + 1 + T

theorem nδ_le_eighth (T : Nat) : Q.Le (nδ T) (invSucc 7) :=
  Q.le_trans (nδ_le_rho T) (nearRho_le _ _)

theorem wrect_lo {T X : Nat} {s : Cx} (h : WRect T X s) :
    R.Le (R.ofQ (1 + -invSucc 7)) s.re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -invSucc 7))
    (e2 := .add (.const 1) (.neg (.const (invSucc 7)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (nδ_le_eighth T))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (nδ T))))
        (e2 := .add (.const 1) (.const (-nδ T))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.add_le_add (R.le_refl _) h.1.1) (R.le_of_eqv (RE.eqv [s.re]
          (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
          fun v => by qring)))))

theorem wrect_edom {T X : Nat} {s : Cx} (h : WRect T X s) : EDom 1 (wS T X) s := by
  have hlo := wrect_lo h
  have h0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hlo
  refine ⟨R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hlo, ?_⟩
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg h0)) h.1.2) h.2)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (X + 1))) (.const (mq T)))
      (e2 := .const (mq (X + 1 + T))) fun v => by qr2))

theorem wrect_rhalf {T X : Nat} {s : Cx} (h : WRect T X s) : RHalf 3 s :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 3)))
    (e2 := .const (invSucc 1 + invSucc 3)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) (wrect_lo h))

theorem wrect_half {T X : Nat} {s : Cx} (h : WRect T X s) : R.Le (R.ofQ (invSucc 1)) (norm s) :=
  R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) (wrect_lo h))
    (R.le_trans (R.le_abs_self' _) (abs_re_le s))

/-- `1/(den q + 1) ≤ q` for `q` with numerator `≥ 1`. -/
theorem invSucc_den_le {q : Q} (h : 1 ≤ q.num) : Q.Le (invSucc q.den) q := by
  have h2 := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg (q.den + 1))
  unfold Q.Le; simp only [invSucc]; push_cast at h2 ⊢
  iring_nf at h2 ⊢
  have := den_pos_int q
  omega

/-- The rate on the wide rectangle. -/
abbrev wKr (T : Nat) : Nat := nK T + dK (4 * (nδ T).den + 3)

/-- **The wide zero-free rectangle**: `‖1 + (s−1)η(s)‖ ≥ 1/(wKr T + 1)` on
  `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T`. -/
theorem wden_apart (T X : Nat) (s : Cx) (h : WRect T X s) :
    R.Le (R.ofQ (invSucc (wKr T)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
        eta 1 (wS T X) s (wrect_edom h).1 (wrect_edom h).2)) := by
  have hnum := nδ_num T
  cases (R.gapLt (nδ T).den).cotrans (s.re + -R.ofQ 1) with
  | inl h1 =>
    have hz : ZHalf (4 * (nδ T).den + 3) s :=
      R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) (R.le_of_lt h1)) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
        fun v => by qring))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (den_right hz (wrect_edom h))
  | inr h2 =>
    have hσ : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nδ T)) :=
      R.abs_le_of_both (R.le_trans (R.le_of_lt h2) (R.ofQ_le (invSucc_den_le hnum)))
        (R.le_trans (R.neg_le_neg h.1.1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-nδ T)))
          (e2 := .const (nδ T)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
    have a := nden_apart T s ⟨hσ, h.2⟩
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_of_le_of_eqv a
      (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eta_eqv _ _ _ _ (eqv_refl _))))))

end Cx

end TDLean.Constructive
