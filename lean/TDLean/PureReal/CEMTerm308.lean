/-
  TDLean.PureReal.CEMTerm308 -- **H213: the sharp Euler-Maclaurin term, with no axioms at all** (the parts of
  `TDLean.Constructive.CxEMTerm` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave253.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMTermAlg308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace C

/-- **The second-order Euler–Maclaurin term.** -/
abbrev emtermK (s : C) (n : Nat) : C :=
  cterm s n + -(ofR (R.ofQ (invSucc 1)) * (npowN s n + -npowN s (n + 1))) +
    -((s * ofR (R.ofQ (invSucc 11))) * (npowN (s + ofR (R.ofQ 1)) n + -npowN (s + ofR (R.ofQ 1)) (n + 1)))

theorem exp_lgap (n : Nat) : R.Eqv (R.exp (lgap n)) (R.ofQ (qn (n + 2) * invSucc n)) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat (n + 1)) (R.exp_neg_lnat n))
    (RE.eqv [] (e1 := .mul (.const (qn (n + 1 + 1))) (.const (invSucc n))) (e2 := .const (qn (n + 2) * invSucc n))
      fun _ => Q.eqv_refl' _))

theorem exp_neg_lgap (n : Nat) : R.Eqv (R.exp (-lgap n)) (R.ofQ (qn (n + 1) * invSucc (n + 1))) :=
  R.eqv_trans (R.exp_respects (RE.eqvQ [R.lnat n, R.lnat (n + 1)] (e1 := .neg (.add (.var 1) (.neg (.var 0))))
    (e2 := .add (.var 0) (.neg (.var 1))) (by decide +kernel))) (R.eqv_trans (R.exp_add _ _)
      (R.eqv_trans (R.mul_respects (R.exp_lnat n) (R.exp_neg_lnat (n + 1)))
        (RE.eqv [] (e1 := .mul (.const (qn (n + 1))) (.const (invSucc (n + 1)))) (e2 := .const (qn (n + 1) * invSucc (n + 1)))
          fun _ => Q.eqv_refl' _)))

theorem cexp_lgap (n : Nat) : Eqv (cexp (ofR (lgap n))) (ofR (R.ofQ (qn (n + 2) * invSucc n))) :=
  eqv_trans (cexp_ofR _) (ofR_respects' (exp_lgap n))

theorem cexp_neg_lgap (n : Nat) : Eqv (cexp (-ofR (lgap n))) (ofR (R.ofQ (qn (n + 1) * invSucc (n + 1)))) :=
  eqv_trans (cexp_respects ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩)
    (eqv_trans (cexp_ofR _) (ofR_respects' (exp_neg_lgap n)))

/-- `(n+1)^{−s−1} = (n+1)^{−s}/(n+1)`. -/
theorem npow_succ_s (s : C) (n : Nat) :
    Eqv (npowN (s + ofR (R.ofQ 1)) n) (npowN s n * ofR (R.ofQ (invSucc n))) :=
  eqv_trans (emt_hn n _) (mul_respects (eqv_trans (npowN_mul_succ _ n) (npowN_respects (emt_s11 s) n)) (eqv_refl _))

/-- **`(s − 1) eₙ(s) = (n+1)^{−s} F(s, L) (n+1)`.** -/
theorem emterm_idK (s : C) (n : Nat) :
    Eqv ((s + -ofR (R.ofQ 1)) * emtermK s n) (npowN s n * (emF s (lgap n) * ofR (R.ofQ (qn (n + 1))))) := by
  have hEp := cexp_lgap n
  have hU : Eqv (npowN s (n + 1)) (npowN s n * cexp (-wgapU s n)) := eqv_symm (npowN_step s n)
  have hb := npow_succ_s s n
  have hb1 : Eqv (npowN (s + ofR (R.ofQ 1)) (n + 1)) ((npowN s n * ofR (R.ofQ (invSucc n))) *
      (cexp (-wgapU s n) * ofR (R.ofQ (qn (n + 1) * invSucc (n + 1))))) :=
    eqv_trans (eqv_symm (npowN_step _ n)) (mul_respects hb (eqv_trans (cexp_respects (emt_w1 _ _))
      (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) (cexp_neg_lgap n)))))
  have hW : Eqv (cexp (-wgap s n)) (cexp (-wgapU s n) * ofR (R.ofQ (qn (n + 2) * invSucc n))) :=
    eqv_trans (cexp_respects (emt_w _ _)) (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) hEp))
  have hct : Eqv ((s + -ofR (R.ofQ 1)) * cterm s n) ((s + -ofR (R.ofQ 1)) * npowN s n +
      -(npowN s n * (ofR (R.ofQ (qn (n + 1))) * (ofR (R.ofQ 1) + -(cexp (-wgapU s n) * ofR (R.ofQ (qn (n + 2) * invSucc n))))))) := by
    change Eqv ((s + -ofR (R.ofQ 1)) * (npowN s n * (ofR (R.ofQ 1) + -(ofR (R.ofQ (qn (n + 1)) * lgap n) * phi (wgap s n))))) _
    refine eqv_trans (emt_ct _ _ _ _) (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) ?_)))
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (ofR_mul_real _ _) (eqv_refl _))) (eqv_trans (emt_xp _ _ _ _) ?_)
    exact mul_respects (eqv_refl _) (eqv_trans (phi_identity _) (add_respects (eqv_refl _) (neg_respects hW)))
  refine eqv_trans (emt_dist _ _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects hct
    (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hU))))))
    (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects hb (neg_respects hb1))))))
    (eqv_trans (emt_lhs _ _ s _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (add_respects (emt_p0 n s)
      (mul_respects (eqv_refl _) (emt_p1 n s)))) (eqv_trans (eqv_symm (emt_rhs _ _ _ _ _ _ _ _ _ _ _)) ?_))))
  refine mul_respects (eqv_refl _) (mul_respects ?_ (eqv_refl _))
  refine add_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (cexp_respects (emt_b1 _)) hEp))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (cexp_respects (emt_b2 _)) (eqv_trans (cexp_add _ _) (mul_respects hEp hEp))))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (cexp_respects (emt_b3 _ _)) (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) hEp))))))
    (mul_respects (eqv_refl _) (eqv_symm (cexp_respects (emt_b4 _ _)))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (cexp_respects (emt_b5 _ _)) (eqv_trans (cexp_respects (emt_w1 _ _))
      (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) (cexp_neg_lgap n)))))))

end C

end TDLean.PureReal
