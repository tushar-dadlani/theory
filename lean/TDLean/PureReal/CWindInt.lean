/-
  TDLean.PureReal.CWindInt -- **H55: `e^w = 1` on the real side, with no axioms at all** (the parts of
  `TDLean.Constructive.CxWindInt` the RH chain uses that do not need the Fejér/sine lower bounds).

  * `s² ≤ 0 ⇒ s = 0` (`C.R.eqv_zero_of_sq`), `e^x = 1 ⇒ x = 0` (`C.R.exp_eq_one`), `E ≥ 0, E² = 1 ⇒ E = 1`
    (`C.R.eq_one_of_sq`), hence **`e^w = 1` gives `Re w = 0`, `cos (Im w) = 1`, `sin (Im w) = 0`**
    (`C.exp_one_parts`, with Pythagoras `R.cos_sq_add_sin_sq`).

  Guards: `TDLean/Audit/PureRealWave95.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExpLog

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem R.eqv_zero_of_sq {s : R} (h : R.Le (s * s) (R.ofQ 0)) : R.Eqv s (R.ofQ 0) := by
  have hss : R.Eqv (R.abs s * R.abs s) (s * s) := R.eqv_trans (R.eqv_symm (R.abs_mul_eqv s s))
    (R.abs_of_nonneg' (R.sq_nonneg s))
  have hk : ∀ k, R.Le (R.abs s) (R.ofQ (invSucc k)) := fun k => R.le_of_not_lt fun hlt => by
    have hle := R.le_of_lt hlt
    have h2 := R.le_trans (rmul_le2 hle hle (R.abs_nonneg _) (R.ofQ_le (Q.invSucc_nonneg k)))
      (R.le_trans (R.le_of_eqv hss) h)
    have h3 : Q.Le (invSucc k * invSucc k) 0 := R.le_of_ofQ_le (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .const (invSucc k * invSucc k)) (e2 := .mul (.const (invSucc k)) (.const (invSucc k))) fun _ => by
          show Q.Eqv ((invSucc k * invSucc k)) ((invSucc k) * (invSucc k))
          pring)) h2)
    exact Q.not_lt_of_le h3 (Q.mul_pos (Q.invSucc_pos k) (Q.invSucc_pos k))
  exact R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun k => R.le_trans (hk k) (R.le_of_eqv
    (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (qn 1 * invSucc k))) fun _ => by
          show Q.Eqv (invSucc k) (0 + qn 1 * invSucc k)
          generalize invSucc k = i; pring)))

theorem R.le_zero_of_one_add {y : R} (h : R.Le (R.ofQ 1 + y) (R.ofQ 1)) : R.Le y (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by
          show Q.Eqv ((v 0)) (1 + (v 0) + -1)
          generalize v 0 = x0; pring)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun _ => by
          show Q.Eqv (1 + -1) (0)
          pring)))

theorem R.exp_eq_one {x : R} (h : R.Eqv (R.exp x) (R.ofQ 1)) : R.Eqv x (R.ofQ 0) := by
  have z0 : R.Eqv (R.ofQ 0) (-R.ofQ 0) := RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide
  have hA : R.Le x (R.ofQ 0) := R.le_by_cases x (fun hx => hx) fun hx =>
    R.le_zero_of_one_add (R.le_trans (R.one_add_le_exp hx) (R.le_of_eqv h))
  have e1 : R.Eqv (R.exp (-x)) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (R.eqv_trans (R.mul_respects h (R.eqv_refl _))
    (RE.eqv [R.exp (-x)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (1 * v 0) (v 0)
      generalize v 0 = a; pring))) (R.exp_mul_exp_neg x)
  have hB : R.Le (R.ofQ 0) x := R.le_by_cases x (fun hx => by
      have hn : R.Le (R.ofQ 0) (-x) := R.le_trans (R.le_of_eqv z0) (R.neg_le_neg hx)
      have h' := R.le_zero_of_one_add (R.le_trans (R.one_add_le_exp hn) (R.le_of_eqv e1))
      exact R.le_trans (R.le_of_eqv z0) (R.le_trans (R.neg_le_neg h') (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0)))
        (e2 := .var 0) fun v => by
          show Q.Eqv (-(-v 0)) (v 0)
          generalize v 0 = a; pring)))) fun hx => hx
  exact R.le_antisymm hA hB

theorem R.eq_one_of_sq {E : R} (h0 : R.Le (R.ofQ 0) E) (h : R.Eqv (E * E) (R.ofQ 1)) : R.Eqv E (R.ofQ 1) := by
  have hp : R.Le (R.ofQ 1) (E + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 0) (.const 1)) fun _ => show Q.Eqv 1 (0 + 1) by decide)) (R.add_le_add h0 (R.le_refl _))
  have hp0 : R.Le (R.ofQ 0) (E + R.ofQ 1) := R.le_trans (R.ofQ_le (by decide)) hp
  have hz : R.Eqv ((E + -R.ofQ 1) * (E + R.ofQ 1)) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [E] (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.const 1)))
      (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.const 1))) fun v => by
        show Q.Eqv ((v 0 + -1) * (v 0 + 1)) (v 0 * v 0 + -1)
        generalize v 0 = a; pring)
      (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
        (e2 := .const 0) fun _ => show Q.Eqv (1 + -1) 0 by decide))
  have hle : R.Le (R.abs (E + -R.ofQ 1)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.abs (E + -R.ofQ 1)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = a; pring)) (R.le_trans (R.mul_le_mul_left (R.abs_nonneg _) hp) (R.le_of_eqv
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.abs_of_nonneg' hp0)))
          (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects hz) R.abs_zero_eqv)))))
  have h1 := R.eqv_zero_of_abs_le hle
  exact R.eqv_trans (RE.eqv [E] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -1 + 1)
      generalize v 0 = a; pring)
    (R.eqv_trans (R.add_respects h1 (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun _ =>
      show Q.Eqv (0 + 1) 1 by decide))

/-- **`e^w = 1` gives `Re w = 0`, `cos(Im w) = 1`, `sin(Im w) = 0`.** -/
theorem exp_one_parts {w : C} (h : Eqv (cexp w) (ofR (R.ofQ 1))) :
    R.Eqv w.re (R.ofQ 0) ∧ R.Eqv (R.cos w.im) (R.ofQ 1) ∧ R.Eqv (R.sin w.im) (R.ofQ 0) := by
  have h1 : R.Eqv (R.exp w.re * R.cos w.im) (R.ofQ 1) := R.eqv_trans (RE.eqv [R.exp w.re, R.cos w.im, R.sin w.im]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by
      show Q.Eqv (v 0 * v 1) (v 0 * v 1 + -(0 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) h.1
  have h2 : R.Eqv (R.exp w.re * R.sin w.im) (R.ofQ 0) := R.eqv_trans (RE.eqv [R.exp w.re, R.cos w.im, R.sin w.im]
    (e1 := .mul (.var 0) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) fun v => by
      show Q.Eqv (v 0 * v 2) (v 0 * v 2 + 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) h.2
  have py := R.cos_sq_add_sin_sq w.im
  have hE0 := R.exp_nonneg w.re
  have hEE : R.Eqv (R.exp w.re * R.exp w.re) (R.ofQ 1) := by
    refine R.eqv_trans (RE.eqv [R.exp w.re] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0)) (.const 1)) fun v => by
      show Q.Eqv (v 0 * v 0) (v 0 * v 0 * 1)
      generalize v 0 = a; pring) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm py)) ?_
    refine R.eqv_trans (RE.eqv [R.exp w.re, R.sin w.im, R.cos w.im]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 1) (.var 1))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) fun v => by
        show Q.Eqv (v 0 * v 0 * (v 2 * v 2 + v 1 * v 1)) (v 0 * v 1 * (v 0 * v 1) + v 0 * v 2 * (v 0 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects h2 h2) (R.mul_respects h1 h1)) ?_
    exact RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1))) (e2 := .const 1) fun _ =>
      show Q.Eqv (0 * 0 + 1 * 1) 1 by decide
  have hE1 := R.eq_one_of_sq hE0 hEE
  refine ⟨R.exp_eq_one hE1, ?_, ?_⟩
  · exact R.eqv_trans (RE.eqv [R.cos w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
      show Q.Eqv (v 0) (1 * v 0)
      generalize v 0 = a; pring) (R.eqv_trans (R.mul_respects (R.eqv_symm hE1) (R.eqv_refl _)) h1)
  · exact R.eqv_trans (RE.eqv [R.sin w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
      show Q.Eqv (v 0) (1 * v 0)
      generalize v 0 = a; pring) (R.eqv_trans (R.mul_respects (R.eqv_symm hE1) (R.eqv_refl _)) h2)

end C

end TDLean.PureReal
