/-
  TDLean.Constructive.CxZFModelG -- **W294b: the model of `G = 1 + (s − 1)η` at height `T`**.

  `Cx.zm_G`: for a point `a` within `4` of the centre `9/8 + iT` (and in the strip),
  `‖1 + (a − 1)η(a) − κ p(a − c)‖ ≤ 1/A` -- `Cx.zmodel` read through `(s−1)ζ_E = 1 + (s−1)η`
  (`Cx.G_eq_E`), at any point (not only at `c + u`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFParts

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ca_alg (c a : Cx) : Eqv (c + (a + -c)) a :=
  ⟨RE.eqv [(c).re, (c).im, (a).re, (a).im]
      (e1 := (.add (.var 0) (.add (.var 2) (.neg (.var 0)))))
      (e2 := (.var 2))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (a).re, (a).im]
      (e1 := (.add (.var 1) (.add (.var 3) (.neg (.var 1)))))
      (e2 := (.var 3))
      fun v => by qrc⟩

/-- **The model of `G` at a point.** -/
theorem zm_G (z T : Nat) {j S : Nat} {a : Cx} (hau : R.Le (norm (a + -zcT T)) (R.ofQ (mq 4)))
    (haS : R.Le (norm a) (R.ofQ (mq (T + 6)))) (hak : R.Le (R.ofQ (invSucc 0)) (norm (a + -ofR (R.ofQ 1))))
    (haσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) (a.re + R.ofQ (mq 4)))
    (hs : ZStrip j a) (hS : R.Le (norm a) (R.ofQ (mq S))) :
    R.Le (norm ((ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta j S a hs hS) +
      -(ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) (a + -zcT T))))
      (R.ofQ (invSucc (bpA z (T + 6) - 1))) := by
  have e := ca_alg (zcT T) a
  have hS' : R.Le (norm (zcT T + (a + -zcT T))) (R.ofQ (mq (T + 6))) := R.le_of_eqv_of_le (norm_respects e) haS
  have hk' : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + (a + -zcT T) + -ofR (R.ofQ 1))) :=
    R.le_of_le_of_eqv hak (norm_respects (add_respects (eqv_symm e) (eqv_refl _)))
  have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + (a + -zcT T)).re + R.ofQ (mq 4)) :=
    R.le_of_le_of_eqv haσ (R.add_respects (eqv_symm e).1 (R.eqv_refl _))
  have hs' : ZStrip j (zcT T + (a + -zcT T)) := R.le_of_le_of_eqv hs (eqv_symm e).1
  have hSS : R.Le (norm (zcT T + (a + -zcT T))) (R.ofQ (mq S)) := R.le_of_eqv_of_le (norm_respects e) hS
  have m := zmodel z T hau hS' hk' hσ'
  have g := G_eq_E (S := S) hs' hSS ⟨0, hk'⟩ (emtail_dbound hS' hk' (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2)
    (R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ'))
  have ge : Eqv (ofR (R.ofQ 1) + (zcT T + (a + -zcT T) + -ofR (R.ofQ 1)) * eta j S (zcT T + (a + -zcT T)) hs' hSS)
      (ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta j S a hs hS) :=
    add_respects (eqv_refl _) (mul_respects (add_respects e (eqv_refl _)) (eta_eqv _ _ _ _ e))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (eqv_symm ge) (eqv_symm g)) (eqv_refl _))) m

end Cx

end TDLean.Constructive
