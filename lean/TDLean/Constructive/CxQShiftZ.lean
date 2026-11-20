/-
  TDLean.Constructive.CxQShiftZ -- **W1101: congruence of `gWArith` in the weight, and `qSh 0 = gZ0`**
  (move 16, option B).

  * **`Cx.gWArith_congr`**: admissible weights that agree at every point have the same arithmetic side
    (`Cx.gedgeF_int` and `Cx.LInt_congr`).
  * `Cx.qsCos_zero`: `cos(0·z) = 1` for every complex `z`.
  * **`Cx.qSh_zero : qSh 0 = gZ0`**: the continuous-shift function at `u = 0` is the hat value `Re gWArith S0.adm`
    (W924–W925, certified `≈ 1.0615e-3`).

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShift

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The arithmetic side depends only on the values of the weight.** -/
theorem gWArith_congr (A B : AdmW) (h : ∀ z, Eqv (A.H z) (B.H z)) : Eqv (gWArith A) (gWArith B) :=
  eqv_trans (eqv_symm (gedgeF_int A)) (eqv_trans (LInt_congr (gedgeF_loc A).2 (gedgeF_dec A).2
    (gedgeF_loc B).2 (gedgeF_dec B).2 (fun t => mul_respects (h _) (eqv_refl _))) (gedgeF_int B))

theorem qs_paE0 (s : Cx) (z : Cx) (hs : Eqv s (cIm (R.ofQ 0)) ∨ Eqv s (-cIm (R.ofQ 0))) :
    Eqv (paE s z) (ofR (R.ofQ 1)) := by
  have h0 : Eqv (s * z + ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := by
    rcases hs with h | h
    · exact eqv_trans (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))
        (CE.eqv [cI, z] (e1 := .add (.mul (.mul (.var 0) (.const 0)) (.var 1)) (.const 0)) (e2 := .const 0)
          (fun v => by cering) (fun v => by cering))
    · exact eqv_trans (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))
        (CE.eqv [cI, z] (e1 := .add (.mul (.neg (.mul (.var 0) (.const 0))) (.var 1)) (.const 0)) (e2 := .const 0)
          (fun v => by cering) (fun v => by cering))
  exact eqv_trans (expS_respects h0) expS_zero

/-- `cos(0·z) = 1`. -/
theorem qsCos_zero (z : Cx) : Eqv (qsCos (R.ofQ 0) z) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (qs_paE0 _ z (Or.inl (eqv_refl _)))
    (qs_paE0 _ z (Or.inr (eqv_refl _)))))
    ⟨RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.add (.const 1) (.const 1)))
        (.neg (.mul (.const 0) (.add (.const 0) (.const 0))))) (e2 := .const 1) fun _ => by simp only [RE.ev]; decide,
     RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0)))
        (.mul (.const 0) (.add (.const 1) (.const 1)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide⟩

/-- **`qSh 0 = gZ0`**: the shift function at `0` is the certified hat value. -/
theorem qSh_zero : R.Eqv (qSh (R.ofQ 0)) gZ0 :=
  (gWArith_congr (qAdm (R.ofQ 0)) S0.adm (fun z => eqv_trans (mul_respects (qsCos_zero z) (eqv_refl _))
    (CE.eqv [S0.adm.H z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering)
      (fun v => by cering)))).1

end Cx

end TDLean.Constructive
