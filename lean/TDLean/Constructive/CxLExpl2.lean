/-
  TDLean.Constructive.CxLExpl2 -- **W1365: the functional equation of `Λ′/Λ` for real characters** (move 21,
  explicit formula, step E2).

  UNCONDITIONAL. For a fold `Λ(w) = F(w) + ε F(a − w)` with `ε² = 1` (`Cx.Ent.fold`, W1364):
  * `Cx.fold_fe`: `Λ(w) = ε Λ(a − w)`; `Cx.fold_fe_der`: `Λ′(w) = −ε Λ′(a − w)`, straight from the data;
  * `Cx.quot_fe`: from those two, **`Λ′/Λ(w) = −Λ′/Λ(a − w)`** wherever both values are apart from `0`;
  * instances: **`Cx.lamE_logd_fe`** (even real `χ`, `a = 1/2`) and **`Cx.lamOE_logd_fe`** (odd real `χ`,
    `a = 3/2`) under `ε² = 1`; unconditionally for `χ` mod 5, 8 (`ε² = 1`, W1348) and mod 3, 4 (`ε = 1`, W1362).
  In `s` this is `Λ′/Λ(s, χ) = −Λ′/Λ(1 − s, χ)`: on a contour symmetric under `w ↦ a − w`, the left edge is the
  right edge reflected, which is how the explicit formula trades the left edge for the Dirichlet series side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl1
import TDLean.Constructive.CxLMellin7

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem refl2 (a w : Cx) : Eqv (a + -(a + -w)) w :=
  CE.eqv [a, w] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)

theorem sq_one_of {ε : Cx} (h : Eqv ε (ofR (R.ofQ 1))) : Eqv (ε * ε) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects h h) (mul_one_eqv _)

theorem fold_fe_alg (x y ε : Cx) : Eqv (ε * (y + ε * x)) (ε * y + (ε * ε) * x) :=
  CE.eqv [x, y, ε] (e1 := .mul (.var 2) (.add (.var 1) (.mul (.var 2) (.var 0))))
    (e2 := .add (.mul (.var 2) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem fold_fe_der_alg (x y ε : Cx) :
    Eqv (-(ε * (y + ε * (x * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))))))
      (ε * (y * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) + (ε * ε) * x) :=
  CE.eqv [x, y, ε] (e1 := .neg (.mul (.var 2) (.add (.var 1) (.mul (.var 2) (.mul (.var 0) (.neg (.mul (.const 1)
      (.const 1))))))))
    (e2 := .add (.mul (.var 2) (.mul (.var 1) (.neg (.mul (.const 1) (.const 1))))) (.mul (.mul (.var 2) (.var 2))
      (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem add_comm_eqv' (x y : Cx) : Eqv (x + y) (y + x) :=
  CE.eqv [x, y] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) (fun v => by cering)
    (fun v => by cering)

section
variable {F F' : Cx → Cx}

/-- **`Λ(w) = ε Λ(a − w)`** for a fold with `ε² = 1`. -/
theorem fold_fe (E : Ent F F') (a ε w : Cx) (hε : Eqv (ε * ε) (ofR (R.ofQ 1))) :
    Eqv (F w + ε * F (a + -w)) (ε * (F (a + -w) + ε * F (a + -(a + -w)))) := by
  refine eqv_symm (eqv_trans (fold_fe_alg _ _ ε) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects hε (E.eF (refl2 a w)))) ?_
  exact eqv_trans (add_respects (eqv_refl _) (one_mul_eqv' _)) (add_comm_eqv' _ _)

/-- **`Λ′(w) = −ε Λ′(a − w)`** for a fold with `ε² = 1`. -/
theorem fold_fe_der (E : Ent F F') (a ε w : Cx) (hε : Eqv (ε * ε) (ofR (R.ofQ 1))) :
    Eqv (F' w + ε * (F' (a + -w) * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))))
      (-(ε * (F' (a + -w) + ε * (F' (a + -(a + -w)) * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))))) := by
  refine eqv_symm (eqv_trans (fold_fe_der_alg _ _ ε) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects hε (E.eF' (refl2 a w)))) ?_
  exact eqv_trans (add_respects (eqv_refl _) (one_mul_eqv' _)) (add_comm_eqv' _ _)

end

theorem quot_fe_alg (A' i ε : Cx) : Eqv (-(ε * A') * (ε * i)) (-((ε * ε) * (A' * i))) :=
  CE.eqv [A', i, ε] (e1 := .mul (.neg (.mul (.var 2) (.var 0))) (.mul (.var 2) (.var 1)))
    (e2 := .neg (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem inv_fe_alg (B' i ε : Cx) : Eqv ((ε * B') * (ε * i)) ((ε * ε) * (B' * i)) :=
  CE.eqv [B', i, ε] (e1 := .mul (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
    (e2 := .mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **The quotient rule for the reflection**: `B = εB′`, `A = −εA′`, `ε² = 1` give `A/B = −A′/B′`. -/
theorem quot_fe {A B A' B' ε : Cx} (hB : Eqv B (ε * B')) (hA : Eqv A (-(ε * A')))
    (hε : Eqv (ε * ε) (ofR (R.ofQ 1))) (aB : Apart0 B) (aB' : Apart0 B') :
    Eqv (A * inv B aB) (-(A' * inv B' aB')) := by
  have hi : Eqv (inv B aB) (ε * inv B' aB') :=
    inv_unique (mul_inv B aB) (eqv_trans (mul_respects hB (eqv_refl _)) (eqv_trans (inv_fe_alg _ _ ε)
      (eqv_trans (mul_respects hε (mul_inv B' aB')) (mul_one_eqv _))))
  refine eqv_trans (mul_respects hA hi) (eqv_trans (quot_fe_alg _ _ ε) (neg_respects ?_))
  exact eqv_trans (mul_respects hε (eqv_refl _)) (one_mul_eqv' _)

/-! ## Instances -/

section Lam

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- **`Λ′/Λ(w) = −Λ′/Λ(1/2 − w)`** for an even real character with `ε² = 1`. -/
theorem lamE_logd_fe (hε : Eqv (epsT P v * epsT P v) (ofR (R.ofQ 1))) (w : Cx)
    (a : Apart0 (LamE P v hb w)) (a' : Apart0 (LamE P v hb (hf + -w))) :
    Eqv (LamE' P v hb w * inv _ a) (-(LamE' P v hb (hf + -w) * inv _ a')) :=
  quot_fe (fold_fe (ivEnt (vN P v) (vN_bd' P v hb) P) hf _ w hε)
    (fold_fe_der (ivEnt (vN P v) (vN_bd' P v hb) P) hf _ w hε) hε a a'

/-- **`Λ′/Λ(w) = −Λ′/Λ(3/2 − w)`** for an odd real character with `ε² = 1`. -/
theorem lamOE_logd_fe (hε : Eqv (epsO P v * epsO P v) (ofR (R.ofQ 1))) (w : Cx)
    (a : Apart0 (LamOE P v hb w)) (a' : Apart0 (LamOE P v hb (hf3 + -w))) :
    Eqv (LamOE' P v hb w * inv _ a) (-(LamOE' P v hb (hf3 + -w) * inv _ a')) :=
  quot_fe (fold_fe (ivoEnt (vN P v) (vN_bd' P v hb) P) hf3 _ w hε)
    (fold_fe_der (ivoEnt (vN P v) (vN_bd' P v hb) P) hf3 _ w hε) hε a a'

end Lam

theorem logd_fe_chi5 (w : Cx) (a : Apart0 (LamE 4 chi5v chi5_bd w))
    (a' : Apart0 (LamE 4 chi5v chi5_bd (hf + -w))) :
    Eqv (LamE' 4 chi5v chi5_bd w * inv _ a) (-(LamE' 4 chi5v chi5_bd (hf + -w) * inv _ a')) :=
  lamE_logd_fe 4 chi5v chi5_bd eps_one_chi5 w a a'

theorem logd_fe_chi8 (w : Cx) (a : Apart0 (LamE 7 chi8av chi8a_bd w))
    (a' : Apart0 (LamE 7 chi8av chi8a_bd (hf + -w))) :
    Eqv (LamE' 7 chi8av chi8a_bd w * inv _ a) (-(LamE' 7 chi8av chi8a_bd (hf + -w) * inv _ a')) :=
  lamE_logd_fe 7 chi8av chi8a_bd eps_one_chi8a w a a'

theorem logd_fe_chi3 (w : Cx) (a : Apart0 (LamOE 2 chi3v chi3_bd w))
    (a' : Apart0 (LamOE 2 chi3v chi3_bd (hf3 + -w))) :
    Eqv (LamOE' 2 chi3v chi3_bd w * inv _ a) (-(LamOE' 2 chi3v chi3_bd (hf3 + -w) * inv _ a')) :=
  lamOE_logd_fe 2 chi3v chi3_bd (sq_one_of epsO_one_chi3) w a a'

theorem logd_fe_chi4 (w : Cx) (a : Apart0 (LamOE 3 chi4v chi4_bd w))
    (a' : Apart0 (LamOE 3 chi4v chi4_bd (hf3 + -w))) :
    Eqv (LamOE' 3 chi4v chi4_bd w * inv _ a) (-(LamOE' 3 chi4v chi4_bd (hf3 + -w) * inv _ a')) :=
  lamOE_logd_fe 3 chi4v chi4_bd (sq_one_of epsO_one_chi4) w a a'

end Cx

end TDLean.Constructive
