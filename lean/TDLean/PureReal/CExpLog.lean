/-
  TDLean.PureReal.CExpLog -- **H54: integrals of constants and clamped integrands, with no axioms at all** (the parts
  of `TDLean.Constructive.CxExpLog` the RH chain uses that do not need `arctan`).

  * Constants are uniformly continuous (`C.uciC`), `s ↦ c s` has the derivative `c` (`C.lin_hasDerivRM`), hence
    **`∫ₐᵇ c = c (b − a)`** (`C.intI_const`).
  * Clamping into `[t, t'] ⊂ [−M, M]` keeps uniform continuity (`C.uci_clamp`, `C.clamp_abs_le`).

  Guards: `TDLean/Audit/PureRealWave94.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirPrep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem uciC (c : C) (M : Nat) : UCI (fun _ => c) M (fun _ => 0) :=
  fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero c))) (R.ofQ_le (Q.invSucc_nonneg k))

theorem elin_alg (c : C) (x h : R) : Eqv (c * ofR (x + h) + -(c * ofR x) + -(c * ofR h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1) (.const 0))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
        (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * (v 2 + v 3) + -(v 1 * 0) + -(v 0 * v 2 + -(v 1 * 0)) + -(v 0 * v 3 + -(v 1 * 0))) 0
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring,
   RE.eqv [c.re, c.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.var 3))))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * 0 + v 1 * (v 2 + v 3) + -(v 0 * 0 + v 1 * v 2) + -(v 0 * 0 + v 1 * v 3)) 0
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring⟩

theorem abs_ofQ_le {t : Q} {M : Nat} (ht : Q.Le (Q.abs t) (qn M)) : R.Le (R.abs (R.ofQ t)) (R.ofQ (qn M)) := R.abs_ofQ_le ht

theorem clamp_abs_le {t t' : Q} {M : Nat} (ht : Q.Le (Q.abs t) (qn M)) (ht' : Q.Le (Q.abs t') (qn M)) (htt : Q.Le t t') (s : R) :
    R.Le (R.abs (R.clampQ t t' s)) (R.ofQ (qn M)) :=
  R.abs_le_of_two (R.le_trans (neg_le_of_abs (R.abs_ofQ_le ht)) (R.clampQ_lo t t' s))
    (R.le_trans (R.clampQ_hi htt s) (R.ofQ_le (Q.le_trans (Q.le_abs_self t') ht')))

theorem uci_clamp {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {t t' : Q}
    (ht : Q.Le (Q.abs t) (qn M)) (ht' : Q.Le (Q.abs t') (qn M)) (htt : Q.Le t t') :
    UCI (fun s => g (R.clampQ t t' s)) M ω := fun k x y _ _ h =>
  hg k _ _ (clamp_abs_le ht ht' htt x) (clamp_abs_le ht ht' htt y) (R.le_trans (R.clampQ_lip _ _ x y) h)

theorem lin_hasDerivRM (c : C) (M : Nat) : HasDerivRM (fun s => c * ofR s) (fun _ => c) M (fun _ => 0) := fun k x h _ _ _ =>
  R.le_trans (R.le_of_eqv (n1_zero_eqv (elin_alg c x h))) (R.ofQ_mul_nonneg (Q.invSucc_nonneg k) (R.abs_nonneg _))

theorem csub_alg2 (c : C) (a b : R) : Eqv (c * ofR b + -(c * ofR a)) (c * ofR (b + -a)) := ga_dif_alg c b a

/-- **`∫ₐᵇ c = c (b − a)`.** -/
theorem intI_const (c : C) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun _ => c) (uciC c M) ha hb) (c * ofR (R.ofQ b + -R.ofQ a)) :=
  eqv_trans (intI_ftc (G := fun s => c * ofR s) (uciC c M) (lin_hasDerivRM c M) (fun h => mul_respects (eqv_refl _) (ofR_respects' h)) hM ha hb)
    (csub_alg2 c _ _)

end C

end TDLean.PureReal
