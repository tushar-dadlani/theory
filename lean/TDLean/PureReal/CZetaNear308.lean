/-
  TDLean.PureReal.CZetaNear308 -- **H385: Near the line, with no axioms at all** (the parts of `TDLean.Constructive.CxZetaNear` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW485.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaLineEP308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## `1/z` and the strip parameter -/

/-- **The strip and disk parameters do not change `ζ`.** -/
theorem zetaC_strip {j j' S S' : Nat} {s s' : C} (hs : ZStrip j s)
    (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S')))
    (a : Apart s (ofR (R.ofQ 1))) (a' : Apart s' (ofR (R.ofQ 1))) (h : Eqv s s') :
    Eqv (zetaC j S s hs hS a) (zetaC j' S' s' hs' hS' a') :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) a a') (eta_eqv hs hS hs' hS' h)

/-! ## Near the line -/

/-- The Lipschitz constant on the strip `Re s ≥ 1/2`. -/
def nearL (m T : Nat) : Nat := zLip 1 (lineS T) m

/-- **The radius** `ρ(m, T) = c/(2L₁+1)`. -/
def nearRho (m T : Nat) : Q := lineC m T * invSucc (2 * nearL m T)

theorem lineC_le_one (m T : Nat) : Q.Le (lineC m T) 1 := by
  have hm : 0 < 2 * (m + 1) := Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos m)
  have hL : 1 ≤ lineLL m T := by
    show 1 ≤ 2 * (m + 1) * (2 * (m + 1)) + etaDB 0 (lineS T) + zpC 0 (lineS T) m
    exact Nat.le_trans (Nat.mul_pos hm hm) (Nat.le_trans (Nat.le_add_right (2 * (m + 1) * (2 * (m + 1))) (etaDB 0 (lineS T)))
      (Nat.le_add_right _ (zpC 0 (lineS T) m)))
  have hD : 1 ≤ lineD m T := by
    show 1 ≤ 2 * (m + 1) + lineB T
    exact Nat.le_trans hm (Nat.le_add_right (2 * (m + 1)) (lineB T))
  have h : lineLL m T * 1 ≤ lineX m T + 1 := by
    show lineLL m T * 1 ≤ 16 * lineLL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T + 1
    have hb : 1 ≤ lineB T + 2 := Nat.succ_pos (lineB T + 1)
    generalize lineLL m T = L at hL
    generalize lineB T + 2 = b at hb
    generalize lineD m T = d at hD
    have e : 16 * L ^ 4 * b ^ 3 * d = L * (16 * (L ^ 3 * b ^ 3 * d)) := by nring
    rw [e, Nat.mul_one]
    exact Nat.le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos (by decide : 0 < 16)
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) (Nat.pow_pos hb)) hD))) (Nat.le_succ _)
  unfold lineC
  exact Q.le_of_le_of_eqv (Q.ofNat_mul_invSucc_le (S := lineLL m T) (m := 0) h) (by decide)

theorem lineC_nonneg (m T : Nat) : Q.Le 0 (lineC m T) :=
  Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)

theorem nearRho_le (m T : Nat) : Q.Le (nearRho m T) (invSucc 7) := by
  have h2 : 2 ≤ 2 * (m + 1) := Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le m))
  have hL : 4 ≤ nearL m T := by
    show 4 ≤ 2 * (m + 1) * (2 * (m + 1)) + etaDB 1 (lineS T) + zpC 1 (lineS T) m
    exact Nat.le_trans (Nat.mul_le_mul h2 h2) (Nat.le_trans (Nat.le_add_right _ (etaDB 1 (lineS T)))
      (Nat.le_add_right _ (zpC 1 (lineS T) m)))
  exact Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul (lineC_nonneg m T) (lineC_le_one m T)
    (Q.invSucc_nonneg _) (Q.le_refl _)) (show Q.Eqv (1 * invSucc (2 * nearL m T)) (invSucc (2 * nearL m T)) by
      generalize invSucc (2 * nearL m T) = x; pring))
    (Q.invSucc_anti (Nat.le_trans (by decide : 7 ≤ 2 * 4) (Nat.mul_le_mul_left 2 hL)))

theorem nearRho_lip (m T : Nat) :
    Q.Le (qn (nearL m T) * nearRho m T) (invSucc 1 * lineC m T) := by
  unfold nearRho
  generalize nearL m T = L
  have hc := lineC_nonneg m T
  generalize lineC m T = c at hc ⊢
  have h1 : Q.Le (qn L * invSucc (2 * L)) (invSucc 1) :=
    Q.ofNat_mul_invSucc_le (S := L) (m := 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm L 2)) (Nat.le_succ _))
  refine Q.le_of_eqv_of_le (show Q.Eqv ((qn L * invSucc (2 * L)) * c) (qn L * (c * invSucc (2 * L))) by
    generalize invSucc (2 * L) = i; pring) ?_
  exact Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)) h1 hc (Q.le_refl c)

theorem czetan_re1  :
    Q.Eqv ((invSucc 1) + (invSucc 1 + -invSucc 7)) ((1) + (-(invSucc 7))) := by pring

theorem near_lower_re {x : R} (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    R.Le (R.ofQ (invSucc 1)) x := by
  have hnx : R.Le (-R.abs (x + -R.ofQ 1)) (x + -R.ofQ 1) :=
    R.le_of_le_of_eqv (R.neg_le_neg (R.le_of_le_of_eqv (R.le_abs_self' (-(x + -R.ofQ 1)))
      (R.abs_neg_eqv _))) (RE.eqvQ [x + -R.ofQ 1] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        (by decide +kernel))
  refine R.le_trans ?_ (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1))
    (R.le_trans (R.neg_le_neg hx) hnx)) (RE.eqvQ [x] (e1 := .add (.const 1) (.add (.var 0)
      (.neg (.const 1)))) (e2 := .var 0) (by decide +kernel)))
  exact R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const (invSucc 1))
    (e2 := .add (.const (invSucc 1)) (.const 0)) (by decide +kernel))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le 0 (invSucc 1 + -invSucc 7) by decide)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 1 + -invSucc 7)))
        (e2 := .add (.const 1) (.neg (.const (invSucc 7)))) fun v => czetan_re1 )))

theorem czetan_re2  :
    Q.Eqv ((qn 1) + (qn 1)) (qn 2) := by pring

theorem near_abs_le {x : R} (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    R.Le (R.abs x) (R.ofQ (qn 2)) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [x] (e1 := .var 0) (e2 := .add (.const 1)
    (.add (.var 0) (.neg (.const 1)))) (by decide +kernel))) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add abs_one_le (R.le_trans hx (R.ofQ_le (Q.le_of_le_of_eqv
        (Q.invSucc_le_one 7) (show Q.Eqv 1 (qn 1) by decide))))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (qn 1)) (.const (qn 1))) (e2 := .const (qn 2)) fun v => czetan_re2 ))))

theorem ls2 (T : Nat) : 2 + T ≤ lineS T :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_comm 2 T)) (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left T T)
    (Nat.le_of_eq (Nat.two_mul T).symm)) 2)

/-- Points `x + it` with `|x − 1| ≤ 1/8`, `1/(m+1) ≤ |t| ≤ T` lie in the domain. -/
theorem near_dom' {m T : Nat} {t x : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T))) (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    CDom 1 (lineS T) m ⟨x, t⟩ :=
  ⟨⟨near_lower_re hx, R.le_mq_upB (norm_mk_le (near_abs_le hx) hT) (ls2 T)⟩,
    pdom_of_im hm⟩

theorem near_dom {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : CDom 1 (lineS T) m ⟨σ, t⟩ :=
  near_dom' hm hT (R.le_trans hσ (R.ofQ_le (nearRho_le m T)))

/-- **`ζ(σ+it)`** for `|σ − 1| ≤ ρ(m, T)`, `1/(m+1) ≤ |t| ≤ T`. -/
def zetaNear {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : C :=
  zetaC 1 (lineS T) ⟨σ, t⟩ (near_dom hm hT hσ).1.1 (near_dom hm hT hσ).1.2
    ⟨m, (near_dom hm hT hσ).2⟩

theorem czetan_re3  :
    Q.Eqv ((1) + (-(1))) (1 + -1) := by pring

theorem abs_one_sub_one : R.Le (R.abs (R.ofQ 1 + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.abs_ofQ_le (by decide) |> fun h => R.le_of_eqv_of_le (R.abs_respects (RE.eqv []
    (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const (1 + -1)) fun v => czetan_re3 )) h

/-- **Near the line**: `|ζ(σ+it)| ≥ c(m, T)/2` for `|σ − 1| ≤ ρ(m, T)`, `1/(m+1) ≤ |t| ≤ T`
  (both `σ < 1` and `σ > 1`). -/
theorem czetan_re4  (T m : Nat) :
    Q.Eqv ((qn (zLip 1 (lineS T) m)) * (nearRho m T)) (qn (nearL m T) * nearRho m T) := Q.eqv_refl' _

theorem czetan_re5 (m T : Nat) :
    Q.Eqv (invSucc 1 * lineC m T) ((lineC m T) + (-(invSucc 1 * lineC m T))) := by
  generalize lineC m T = c; pring

theorem czetan_re6 (v0 : Q) (m T : Nat) :
    Q.Eqv (((v0) + (invSucc 1 * lineC m T)) + (-(invSucc 1 * lineC m T))) (v0) := by
  generalize lineC m T = c; pring

theorem zeta_near_lower {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (qn T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) :
    R.Le (R.ofQ (invSucc 1 * lineC m T)) (n1 (zetaNear hm hT hσ)) := by
  have W0 : CDom 1 (lineS T) m (⟨R.ofQ 1, t⟩ : C) := near_dom' hm hT abs_one_sub_one
  have hσ7 := R.le_trans hσ (R.ofQ_le (nearRho_le m T))
  have Wh : CDom 1 (lineS T) m ((⟨R.ofQ 1, t⟩ : C) + ofR (σ + -R.ofQ 1)) :=
    near_dom' (t := t + R.ofQ 0) (R.le_of_le_of_eqv hm (R.abs_respects (t_add_zero t)))
      (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (t_add_zero t))) hT)
      (R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [σ] (e1 := .add (.add (.const 1) (.add (.var 0)
        (.neg (.const 1)))) (.neg (.const 1))) (e2 := .add (.var 0) (.neg (.const 1)))
        (by decide +kernel))) hσ7)
  have hh : R.Le (n1 (ofR (σ + -R.ofQ 1))) (R.ofQ (nearRho m T)) :=
    R.le_of_eqv_of_le (n1_ofR _) hσ
  have lip := R.le_trans (zetaC_lip W0 Wh (R.le_trans hh (R.ofQ_le (nearRho_le m T))))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hh) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn (zLip 1 (lineS T) m))) (.const (nearRho m T)))
      (e2 := .const (qn (nearL m T) * nearRho m T)) fun v => czetan_re4 T m))
      (R.ofQ_le (nearRho_lip m T))))
  have e0 : Eqv (zetaC 1 (lineS T) (⟨R.ofQ 1, t⟩ : C) W0.1.1 W0.1.2 ⟨m, W0.2⟩)
      (zetaLine hm hT) :=
    zetaC_strip W0.1.1 W0.1.2 (line_s hm hT).1.1 (line_s hm hT).1.2 ⟨m, W0.2⟩
      ⟨m, (line_s hm hT).2⟩ (eqv_refl _)
  have hc0 := R.le_of_le_of_eqv (zeta_line_lower hm hT) (n1_respects (eqv_symm e0))
  have e1 : Eqv (zetaC 1 (lineS T) ((⟨R.ofQ 1, t⟩ : C) + ofR (σ + -R.ofQ 1)) Wh.1.1 Wh.1.2
      ⟨m, Wh.2⟩) (zetaNear hm hT hσ) :=
    zetaC_strip Wh.1.1 Wh.1.2 (near_dom hm hT hσ).1.1 (near_dom hm hT hσ).1.2 ⟨m, Wh.2⟩
      ⟨m, (near_dom hm hT hσ).2⟩ (show Eqv ((⟨R.ofQ 1, t⟩ : C) + ofR (σ + -R.ofQ 1))
        (⟨σ, t⟩ : C) from ⟨RE.eqvQ [σ] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1))))
          (e2 := .var 0) (by decide +kernel), R.eqv_symm (t_add_zero t)⟩)
  generalize zetaC 1 (lineS T) (⟨R.ofQ 1, t⟩ : C) W0.1.1 W0.1.2 ⟨m, W0.2⟩ = F0 at lip hc0
  generalize zetaC 1 (lineS T) ((⟨R.ofQ 1, t⟩ : C) + ofR (σ + -R.ofQ 1)) Wh.1.1 Wh.1.2
    ⟨m, Wh.2⟩ = F1 at lip e1
  refine R.le_of_le_of_eqv ?_ (n1_respects e1)
  have h2 : R.Le (R.ofQ (lineC m T)) (n1 F1 + R.ofQ (invSucc 1 * lineC m T)) :=
    R.le_trans hc0 (R.le_of_eqv_of_le (n1_respects (sub_back F1 F0)) (R.le_trans
      (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) lip))))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1 * lineC m T))
    (e2 := .add (.const (lineC m T)) (.neg (.const (invSucc 1 * lineC m T)))) fun v => czetan_re5 m T) (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _))
          (RE.eqv [n1 F1] (e1 := .add (.add (.var 0) (.const (invSucc 1 * lineC m T)))
            (.neg (.const (invSucc 1 * lineC m T)))) (e2 := .var 0) fun v => czetan_re6 (v 0) m T))

end C

end TDLean.PureReal
