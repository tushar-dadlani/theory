/-
  TDLean.PureReal.CZetaApart308 -- **H387: `ζ` is apart from `0` on `Re s > 1`, with no axioms at all** (the parts of `TDLean.Constructive.CxZetaApart` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW487.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CNewmanApart308
import TDLean.PureReal.CHoloCalc

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- **`‖Π_{p ≤ P}(1 − p^{−s})‖ ≤ 3^P`** on `Re s > 1`. -/
theorem eulerP_bd {j : Nat} {s : C} (hs : ZHalf j s) :
    ∀ P, R.Le (n1 (eulerP s P)) (R.ofQ (qn (3 ^ P)))
  | 0 => one_le_mq1
  | P + 1 => by
    have ih := eulerP_bd hs P
    change R.Le (n1 (cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npowN s P))
      (eulerP s P))) _
    cases isPrimeB (P + 1) with
    | false =>
      exact R.le_trans ih (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.pow_le_pow_right
        (Nat.succ_pos 2) (Nat.le_succ P)))))
    | true =>
      show R.Le _ (R.ofQ (qn (3 ^ P * (1 + 2))))
      exact bd_mul ih (bd_add one_le_mq1 (bd_neg (norm_npow_le_two hs P)))

/-- The Euler-product length `(4j+4)^{j+1}`. -/
abbrev zP (j : Nat) : Nat := (4 * j + 4) ^ (j + 1)

/-- **The rate of `ζ` on `Re s ≥ 1 + 1/(j+1)`**: `2·3^{P+1} + 1`. -/
abbrev zKe (j : Nat) : Nat := 2 * 3 ^ (zP j + 1) + 1

theorem pdom_of_zhalf {j : Nat} {s : C} (hs : ZHalf j s) : PDom j s := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le (s + -ofR (R.ofQ 1))))
  change R.Le (R.ofQ (invSucc j)) (s.re + -R.ofQ 1)
  refine R.le_trans ?_ (R.add_le_add hs (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 1) (.const (invSucc j))) (.neg (.const 1))) fun _ => by
      show Q.Eqv (invSucc j) ((1 + invSucc j) + -1); generalize invSucc j = i; pring)

theorem back1_alg (b : C) : Eqv (ofR (R.ofQ 1)) (b + -(b + -ofR (R.ofQ 1))) :=
  ⟨RE.eqvQ [b.re] (e1 := .const 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const 1)))))
    (by decide +kernel),
   RE.eqvQ [b.im] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const 0)))))
    (by decide +kernel)⟩

/-- **`‖ζ(s)‖ ≥ 1/(2·3^{P+1} + 2)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem czetaa_re3  (j : Nat) :
    Q.Eqv (invSucc 1) ((1) + (-((qn (2 * (j + 1))) * (invSucc (4 * j + 3))))) := by pring

theorem czetaa_re4 (v0 : Q) (j : Nat) :
    Q.Eqv (((v0) + ((qn (2 * (j + 1))) * (invSucc (4 * j + 3)))) + (-((qn (2 * (j + 1))) * (invSucc (4 * j + 3))))) (v0) := by pring

theorem zeta_lower_euler {j : Nat} {s : C} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc (zKe j))) (n1 (zeta j s hs)) := by
  have hε := R.le_trans (euler_product hs (zP j)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (R.rpow_small j (4 * j + 3) (zP j) (Nat.le_succ _)))
  have hE := eulerP_bd hs (zP j + 1)
  have h1 : R.Le (R.ofQ 1) (n1 (eulerP s (zP j + 1) * zeta j s hs) +
      R.ofQ (qn (2 * (j + 1))) * R.ofQ (invSucc (4 * j + 3))) :=
    R.le_of_eqv_of_le (R.eqv_symm n1_ofR_one) (R.le_of_eqv_of_le (n1_respects (back1_alg _))
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv_of_le (n1_neg _) hε))))
  have h2 : R.Le (R.ofQ (invSucc 1)) (n1 (eulerP s (zP j + 1) * zeta j s hs)) := by
    generalize n1 (eulerP s (zP j + 1) * zeta j s hs) = Y at h1 ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.mul (.const (qn (2 * (j + 1)))) (.const (invSucc (4 * j +
        3))))))
      fun v => czetaa_re3 j)) ?_
    refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [Y] (e1 := .add (.add (.var 0) (.mul (.const (qn (2 * (j + 1))))
      (.const (invSucc (4 * j + 3))))) (.neg (.mul (.const (qn (2 * (j + 1))))
      (.const (invSucc (4 * j + 3)))))) (e2 := .var 0) fun v => czetaa_re4 (v 0) j
  have h3 := R.le_trans h2 (R.le_trans (n1_mul_le_ofQ (R.le_trans hE (R.ofQ_le (Q.ofZ_le
    (Z.ofNat_le (Nat.le_succ (3 ^ (zP j + 1)))))))) (R.le_refl _))
  refine div_out1 h3 (Q.le_of_eqv ?_)
  show Q.Eqv (invSucc (2 * 3 ^ (zP j + 1) + 1) * qn (3 ^ (zP j + 1) + 1)) (invSucc 1)
  generalize 3 ^ (zP j + 1) = a; pring

/-- The rate of `1 + (s−1)η` on `Re s ≥ 1 + 1/(j+1)`. -/
abbrev dK (j : Nat) : Nat := 2 * (j + 1) * (zKe j + 1)

/-- **`‖1 + (s−1)η(s)‖ ≥ 1/(dK j + 1)`** on `Re s ≥ 1 + 1/(j+1)` (any strip and disk data). -/
theorem den_right {j S : Nat} {s : C} (hs : ZHalf j s) (hE : EDom 1 S s) :
    R.Le (R.ofQ (invSucc (dK j)))
      (n1 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2)) := by
  have hz := zeta_eqv_zetaC hs hE.1 hE.2 ⟨j, pdom_of_zhalf hs⟩
  have e : Eqv ((ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2) *
      invA (s + -ofR (R.ofQ 1)) ⟨j, pdom_of_zhalf hs⟩) (zeta j s hs) :=
    eqv_trans (nsplit_alg _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
      (mul_respects (mul_invA _ _) (eqv_refl _)) (one_mul_eqv _))) (eqv_symm hz))
  have up : R.Le (n1 (zeta j s hs))
      (n1 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hE.1 hE.2) *
        R.ofQ (qn (2 * (j + 1)))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_symm e)) (R.le_trans (n1_mul_le _ _)
      (R.mul_le_mul_left (n1_nonneg _) (n1_invA_le _ _)))
  exact div_out (R.le_trans (zeta_lower_euler hs) up) (Q.le_of_eqv_of_le (Q.mul_comm _ _)
    (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

/-! ## The wide rectangle -/

/-- **The wide rectangle** `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T`. -/
abbrev WRect (T X : Nat) (s : C) : Prop :=
  (R.Le (R.ofQ (-nδ T)) (s.re + -R.ofQ 1) ∧ R.Le s.re (R.ofQ (qn (X + 1)))) ∧
    R.Le (R.abs s.im) (R.ofQ (qn T))

/-- The disk parameter for `η` on the wide rectangle. -/
abbrev wS (T X : Nat) : Nat := X + 1 + T

theorem nδ_le_eighth (T : Nat) : Q.Le (nδ T) (invSucc 7) :=
  Q.le_trans (nδ_le_rho T) (nearRho_le _ _)

theorem czetaa_re5  :
    Q.Eqv (1 + -invSucc 7) ((1) + (-(invSucc 7))) := by pring

theorem czetaa_re6 (T : Nat) :
    Q.Eqv ((1) + (-(nδ T))) ((1) + (-nδ T)) := Q.eqv_refl' _

theorem wrect_lo {T X : Nat} {s : C} (h : WRect T X s) :
    R.Le (R.ofQ (1 + -invSucc 7)) s.re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -invSucc 7))
    (e2 := .add (.const 1) (.neg (.const (invSucc 7)))) fun v => czetaa_re5 ))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (nδ_le_eighth T))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (nδ T))))
        (e2 := .add (.const 1) (.const (-nδ T))) fun v => czetaa_re6 T))
        (R.le_trans (R.add_le_add (R.le_refl _) h.1.1) (R.le_of_eqv (RE.eqvQ [s.re]
          (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
          (by decide +kernel))))))

theorem czetaa_re7  (X T : Nat) :
    Q.Eqv ((qn (X + 1)) + (qn T)) (qn (X + 1 + T)) := by pring

theorem wrect_edom {T X : Nat} {s : C} (h : WRect T X s) : EDom 1 (wS T X) s := by
  have hlo := wrect_lo h
  have h0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (by decide)) hlo
  refine ⟨R.le_trans (R.ofQ_le (by decide)) hlo, ?_⟩
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' h0)) h.1.2) h.2)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn (X + 1))) (.const (qn T)))
      (e2 := .const (qn (X + 1 + T))) fun v => czetaa_re7 X T))

theorem czetaa_re8  :
    Q.Eqv ((invSucc 1) + (invSucc 3)) (invSucc 1 + invSucc 3) := by pring

theorem wrect_half {T X : Nat} {s : C} (h : WRect T X s) : R.Le (R.ofQ (invSucc 1)) (n1 s) :=
  R.le_trans (R.le_trans (R.ofQ_le (by decide)) (wrect_lo h))
    (R.le_trans (R.le_abs_self' _) (abs_re_le s))

/-- An explicit lower bound for `δ(T)` (instead of its denominator): `1/(N+1) ≤ δ(T)`. -/
abbrev nδN (T : Nat) : Nat := nB + lineX nm T * (nB + 1) + 2 * nearL nm T * (nB + 1) * (lineX nm T + 1)

theorem nδ_lb_gen (B X n L : Nat) (hL : 1 ≤ L) :
    Q.Le (invSucc (B + X * (B + 1) + 2 * n * (B + 1) * (X + 1))) (invSucc B * (qn L * invSucc X * invSucc (2 * n))) := by
  have e : Q.Eqv (invSucc B * (qn 1 * invSucc X * invSucc (2 * n))) (invSucc (B + X * (B + 1) + 2 * n * (B + 1) * (X + 1))) := by
    pring
  refine Q.le_of_eqv_of_le e (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.le_refl _)
    (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 1) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg _))
    (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg 1) (Q.invSucc_nonneg _)) ?_ (Q.invSucc_nonneg _) (Q.le_refl _)))
  exact Q.mul_le_mul (Q.ofNat_nonneg 1) (Q.ofZ_le (Z.ofNat_le hL)) (Q.invSucc_nonneg _) (Q.le_refl _)

theorem nδN_le (T : Nat) : Q.Le (invSucc (nδN T)) (nδ T) := by
  unfold nδ nearRho lineC
  exact nδ_lb_gen nB (lineX nm T) (nearL nm T) (lineLL nm T) (lineLL_pos nm T)

/-- The rate on the wide rectangle. -/
abbrev wKr (T : Nat) : Nat := nK T + dK (4 * nδN T + 3)

/-- **The wide zero-free rectangle**: `‖1 + (s−1)η(s)‖ ≥ 1/(wKr T + 1)` on
  `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T`. -/
theorem czetaa_re9 (T : Nat) :
    Q.Eqv (-(-nδ T)) (nδ T) := by generalize nδ T = d; pring

theorem wden_apart (T X : Nat) (s : C) (h : WRect T X s) :
    R.Le (R.ofQ (invSucc (wKr T)))
      (n1 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
        eta 1 (wS T X) s (wrect_edom h).1 (wrect_edom h).2)) := by
  cases (R.gapLt (nδN T)).cotrans (s.re + -R.ofQ 1) with
  | inl h1 =>
    have hz : ZHalf (4 * nδN T + 3) s :=
      R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) (R.le_of_lt h1)) (R.le_of_eqv (RE.eqvQ [s.re]
        (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
        (by decide +kernel)))
    exact R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))) (den_right hz (wrect_edom h))
  | inr h2 =>
    have hσ : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nδ T)) :=
      R.abs_le_of_both' (R.le_trans (R.le_of_lt h2) (R.ofQ_le (nδN_le T)))
        (R.le_trans (R.neg_le_neg h.1.1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-nδ T)))
          (e2 := .const (nδ T)) fun v => czetaa_re9 T)))
    have a := nden_apart T s ⟨hσ, h.2⟩
    exact R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))) (R.le_of_le_of_eqv a
      (n1_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eta_eqv _ _ _ _ (eqv_refl _))))))

end C

end TDLean.PureReal
