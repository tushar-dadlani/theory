/-
  TDLean.Constructive.CxEMTerm -- **the second-order Euler–Maclaurin term of `ζ`**.

  `eₙ(s) = cₙ(s) − ½((n+1)^{−s} − (n+2)^{−s}) − (s/12)((n+1)^{−s−1} − (n+2)^{−s−1})` (`Cx.emterm`), with
  `cₙ` the first-order term of `Cx.eta`. With `L = log((n+2)/(n+1))`:
  **`(s − 1) eₙ(s) = (n+1)^{−s} F(s, L) (n+1)`** (`Cx.emterm_id`), `F` the remainder function of `Cx.emF`, so
  by `Cx.emF_bd` the terms are `O((n+1)^{−Re s − 4})` and `Σ eₙ` converges on `Re s > −3`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMTermAlg

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Cx

/-- **The second-order Euler–Maclaurin term.** -/
abbrev emterm (s : Cx) (n : Nat) : Cx :=
  cterm s n + -(ofR (R.ofQ (invSucc 1)) * (npow s n + -npow s (n + 1))) +
    -((s * ofR (R.ofQ (invSucc 11))) * (npow (s + ofR (R.ofQ 1)) n + -npow (s + ofR (R.ofQ 1)) (n + 1)))

theorem exp_lgap (n : Nat) : R.Eqv (R.exp (lgap n)) (R.ofQ (mq (n + 2) * invSucc n)) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat (n + 1)) (R.exp_neg_lnat n))
    (RE.eqv [] (e1 := .mul (.const (mq (n + 1 + 1))) (.const (invSucc n))) (e2 := .const (mq (n + 2) * invSucc n))
      fun _ => Q.eqv_refl _))

theorem exp_neg_lgap (n : Nat) : R.Eqv (R.exp (-lgap n)) (R.ofQ (mq (n + 1) * invSucc (n + 1))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n, R.lnat (n + 1)] (e1 := .neg (.add (.var 1) (.neg (.var 0))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc)) (R.eqv_trans (R.exp_add _ _)
      (R.eqv_trans (R.mul_respects (R.exp_lnat n) (R.exp_neg_lnat (n + 1)))
        (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (invSucc (n + 1)))) (e2 := .const (mq (n + 1) * invSucc (n + 1)))
          fun _ => Q.eqv_refl _)))

theorem cexp_lgap (n : Nat) : Eqv (exp (ofR (lgap n))) (ofR (R.ofQ (mq (n + 2) * invSucc n))) :=
  eqv_trans (exp_ofR _) (ofR_respects' (exp_lgap n))

theorem cexp_neg_lgap (n : Nat) : Eqv (exp (-ofR (lgap n))) (ofR (R.ofQ (mq (n + 1) * invSucc (n + 1)))) :=
  eqv_trans (exp_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc⟩)
    (eqv_trans (exp_ofR _) (ofR_respects' (exp_neg_lgap n)))

/-- `(n+1)^{−s−1} = (n+1)^{−s}/(n+1)`. -/
theorem npow_succ_s (s : Cx) (n : Nat) :
    Eqv (npow (s + ofR (R.ofQ 1)) n) (npow s n * ofR (R.ofQ (invSucc n))) :=
  eqv_trans (emt_hn n _) (mul_respects (eqv_trans (npow_mul_succ _ n) (npow_respects (emt_s11 s) n)) (eqv_refl _))

/-- **`(s − 1) eₙ(s) = (n+1)^{−s} F(s, L) (n+1)`.** -/
theorem emterm_id (s : Cx) (n : Nat) :
    Eqv ((s + -ofR (R.ofQ 1)) * emterm s n) (npow s n * (emF s (lgap n) * ofR (R.ofQ (mq (n + 1))))) := by
  have hEp := cexp_lgap n
  have hU : Eqv (npow s (n + 1)) (npow s n * exp (-wgapU s n)) := eqv_symm (npow_step s n)
  have hb := npow_succ_s s n
  have hb1 : Eqv (npow (s + ofR (R.ofQ 1)) (n + 1)) ((npow s n * ofR (R.ofQ (invSucc n))) *
      (exp (-wgapU s n) * ofR (R.ofQ (mq (n + 1) * invSucc (n + 1))))) :=
    eqv_trans (eqv_symm (npow_step _ n)) (mul_respects hb (eqv_trans (exp_respects (emt_w1 _ _))
      (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (cexp_neg_lgap n)))))
  have hW : Eqv (exp (-wgap s n)) (exp (-wgapU s n) * ofR (R.ofQ (mq (n + 2) * invSucc n))) :=
    eqv_trans (exp_respects (emt_w _ _)) (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) hEp))
  have hct : Eqv ((s + -ofR (R.ofQ 1)) * cterm s n) ((s + -ofR (R.ofQ 1)) * npow s n +
      -(npow s n * (ofR (R.ofQ (mq (n + 1))) * (ofR (R.ofQ 1) + -(exp (-wgapU s n) * ofR (R.ofQ (mq (n + 2) * invSucc n))))))) := by
    change Eqv ((s + -ofR (R.ofQ 1)) * (npow s n * (ofR (R.ofQ 1) + -(ofR (R.ofQ (mq (n + 1)) * lgap n) * phi (wgap s n))))) _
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
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (exp_respects (emt_b1 _)) hEp))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (exp_respects (emt_b2 _)) (eqv_trans (exp_add _ _) (mul_respects hEp hEp))))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (exp_respects (emt_b3 _ _)) (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) hEp))))))
    (mul_respects (eqv_refl _) (eqv_symm (exp_respects (emt_b4 _ _)))))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (exp_respects (emt_b5 _ _)) (eqv_trans (exp_respects (emt_w1 _ _))
      (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (cexp_neg_lgap n)))))))

end Cx

end TDLean.Constructive
