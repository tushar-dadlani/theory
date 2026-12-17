/-
  TDLean.Constructive.CxZetaRegionB -- **W369b: the root classification for the lower bound**.

  For the shifted point `x₁ = s₁ − c` (`|Im x₁| ≤ 1/4`, `‖x₁‖ ≤ 3/8`) and a root `a` of the model with
  `K = 1/(x₁ − a)`: by rational readings of `Im a` and `‖a‖`, either the root is in the zone (`‖a‖ ≤ 4`,
  `|Im a| ≤ 11/20`, where the zero-free region for the model's roots gives `Re(x₁ − a) ≥ q`) or `‖x₁ − a‖ ≥ 1/4`.
  * **`Cx.root_K_bounds`**: `Re K ≥ −8` and `2h Re K ≤ θ` whenever `2h/q ≤ θ` and `16h ≤ θ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRegionA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

abbrev rZ : Q := ⟨27, 50, by decide⟩
abbrev q4m : Q := ⟨199, 50, by decide⟩
abbrev q14 : Q := ⟨1, 4, by decide⟩
abbrev q38 : Q := ⟨3, 8, by decide⟩

theorem not_le_q {a b : Q} (h : ¬ Q.Le a b) : Q.Le b a := Int.le_of_lt (Int.not_le.mp h)

/-- `‖x₁ − a‖ ≥ |Im(x₁ − a)|`, with `Im(x₁ − a) = Im x₁ − Im a`. -/
theorem norm_ge_im (u : Cx) : R.Le (R.abs u.im) (norm u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
    (R.add_le_add (R.abs_nonneg _) (R.le_refl _))

theorem quarter_of_im_hi {x1 a : Cx} (hx : R.Le (R.abs x1.im) (R.ofQ q14)) (ha : R.Le (R.ofQ (rZ + -invSucc 999)) a.im) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le x1.im (R.ofQ q14) := R.le_trans (R.le_abs_self' _) hx
  have h2 : R.Le (R.ofQ q14) (-(x1 + -a).im) := by
    change R.Le _ (-(x1.im + -a.im))
    refine R.le_trans (R.ofQ_le (show Q.Le q14 (rZ + -invSucc 999 + -q14) by unfold q14 rZ invSucc Q.Le; decide)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (rZ + -invSucc 999 + -q14))
      (e2 := .add (.const (rZ + -invSucc 999)) (.neg (.const q14))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add ha (R.neg_le_neg h1)) (R.le_of_eqv ?_))
    exact RE.eqv [x1.im, a.im] (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      fun v => by qr2
  exact R.le_trans h2 (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (norm_ge_im _))

theorem quarter_of_im_lo {x1 a : Cx} (hx : R.Le (R.abs x1.im) (R.ofQ q14)) (ha : R.Le a.im (R.ofQ (-rZ + invSucc 999))) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le (-R.ofQ q14) x1.im := R.le_trans (R.neg_le_neg hx) (R.neg_abs_le_self' _)
  have h2 : R.Le (R.ofQ q14) (x1 + -a).im := by
    change R.Le _ (x1.im + -a.im)
    refine R.le_trans (R.ofQ_le (show Q.Le q14 (-q14 + -(-rZ + invSucc 999)) by unfold q14 rZ invSucc Q.Le; decide)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-q14 + -(-rZ + invSucc 999)))
      (e2 := .add (.neg (.const q14)) (.neg (.const (-rZ + invSucc 999)))) fun _ => Q.eqv_refl _))
      (R.add_le_add h1 (R.neg_le_neg ha))
  exact R.le_trans h2 (R.le_trans (R.le_abs_self' _) (norm_ge_im _))

theorem ghL_alg' (x1 a : Cx) : Eqv (a) (-(x1 + -a) + x1) :=
  ⟨RE.eqv [(a).re, (a).im, (x1).re, (x1).im]
      (e1 := (.var 0))
      (e2 := (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.var 2)))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (x1).re, (x1).im]
      (e1 := (.var 1))
      (e2 := (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.var 3)))
      fun v => by qr2⟩


theorem quarter_of_norm {x1 a : Cx} (hx : R.Le (norm x1) (R.ofQ q38)) (ha : R.Le (R.ofQ (q4m + -invSucc 999)) (norm a)) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le (norm a) (norm (x1 + -a) + norm x1) :=
    R.le_trans (R.le_of_eqv (norm_respects (show Eqv a (-(x1 + -a) + x1) from ghL_alg' x1 a)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_neg _)) (R.le_refl _)))
  have h2 : R.Le (R.ofQ (q4m + -invSucc 999)) (norm (x1 + -a) + R.ofQ q38) := R.le_trans ha (R.le_trans h1
    (R.add_le_add (R.le_refl _) hx))
  refine R.le_trans (R.ofQ_le (show Q.Le q14 (q4m + -invSucc 999 + -q38) by unfold q14 q4m q38 invSucc Q.Le; decide)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q4m + -invSucc 999 + -q38))
    (e2 := .add (.const (q4m + -invSucc 999)) (.neg (.const q38))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm (x1 + -a)] (e1 := .add (.add (.var 0) (.const q38)) (.neg (.const q38))) (e2 := .var 0) fun v => by qr2

theorem q14_inv8 : Q.Le (mq 2 * Q.inv q14 (by decide)) (mq 8) := by unfold q14 Q.inv mq ofInt Q.Le; decide
theorem q52_inv8 : Q.Le (mq 2 * Q.inv qR52 (by decide)) (mq 8) := by unfold qR52 Q.inv mq ofInt Q.Le; decide

theorem abs_le_bothQ {x : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) x) (h2 : R.Le x (R.ofQ c)) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-c))) (e2 := .const c)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

/-- **The root classification**: `Re K ≥ −8` and `2h Re K ≤ θ`. -/
theorem root_K_bounds {x1 a K : Cx} {h : R} {q θ : Q} (hq : 0 < q.num)
    (hK : Eqv ((x1 + -a) * K) (ofR (R.ofQ 1)))
    (hcase : R.Le (R.ofQ 0) (x1 + -a).re ∨ R.Le (R.ofQ qR52) (norm (x1 + -a)))
    (hzone : R.Le (norm a) (R.ofQ (mq 4)) → R.Le (R.abs a.im) (R.ofQ qH) → R.Le (R.ofQ q) (x1 + -a).re)
    (hx1im : R.Le (R.abs x1.im) (R.ofQ q14)) (hx1n : R.Le (norm x1) (R.ofQ q38)) (hh0 : R.Le (R.ofQ 0) h)
    (hhq : R.Le (R.ofQ 2 * h * R.ofQ (Q.inv q hq)) (R.ofQ θ)) (hh8 : R.Le (R.ofQ 2 * h * R.ofQ (mq 8)) (R.ofQ θ)) :
    R.Le (-R.ofQ (mq 8)) K.re ∧ R.Le (R.ofQ 2 * h * K.re) (R.ofQ θ) := by
  have h2h : R.Le (R.ofQ 0) (R.ofQ 2 * h) := R.mul_nonneg (R.ofQ_le (by decide)) hh0
  -- `‖x₁ − a‖ ≥ r` ⇒ `|Re K| ≤ 2/r ≤ 8`
  have of_far : ∀ {r : Q} (hr : 0 < r.num), Q.Le (mq 2 * Q.inv r hr) (mq 8) → R.Le (R.ofQ r) (norm (x1 + -a)) →
      R.Le (-R.ofQ (mq 8)) K.re ∧ R.Le (R.ofQ 2 * h * K.re) (R.ofQ θ) := by
    intro r hr hr8 hd
    have hn := R.le_trans (K_far hK hr hd) (R.ofQ_le hr8)
    have ha := R.le_trans (abs_re_le K) hn
    exact ⟨R.le_trans (R.neg_le_neg ha) (R.neg_abs_le_self' _),
      R.le_trans (R.mul_le_mul_left' h2h (R.le_trans (R.le_abs_self' _) ha)) hh8⟩
  rcases hcase with hl | hf
  · have k0 := K_left hK hl
    have lo : R.Le (-R.ofQ (mq 8)) K.re := R.le_trans (R.ofQ_le (by unfold mq ofInt Q.Le; decide : Q.Le (-(mq 8)) 0)) k0
    cases (inferInstance : Decidable (Q.Le (a.im.seq 999) rZ)) with
    | isFalse n1 =>
      have := R.le_trans (R.ofQ_le (Q.add_le_add (not_le_q n1) (Q.le_refl (-invSucc 999)))) (rlo a.im)
      exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_im_hi hx1im this)
    | isTrue y1 =>
      cases (inferInstance : Decidable (Q.Le (-rZ) (a.im.seq 999))) with
      | isFalse n2 =>
        have := R.le_trans (rhi a.im) (R.ofQ_le (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le n2)) (Q.le_refl (invSucc 999))))
        exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_im_lo hx1im this)
      | isTrue y2 =>
        cases (inferInstance : Decidable (Q.Le ((norm a).seq 999) q4m)) with
        | isFalse n3 =>
          have := R.le_trans (R.ofQ_le (Q.add_le_add (not_le_q n3) (Q.le_refl (-invSucc 999)))) (rlo (norm a))
          exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_norm hx1n this)
        | isTrue y3 =>
          have hn4 : R.Le (norm a) (R.ofQ (mq 4)) := R.le_trans (rhi (norm a))
            (R.ofQ_le (Q.le_trans (Q.add_le_add y3 (Q.le_refl _)) (by unfold q4m mq ofInt invSucc Q.Le; decide)))
          have hlo : R.Le (R.ofQ (-qH)) a.im := R.le_trans (R.ofQ_le (Q.le_trans
            (by unfold qH rZ invSucc Q.Le; decide : Q.Le (-qH) (-rZ + -invSucc 999)) (Q.add_le_add y2 (Q.le_refl _)))) (rlo a.im)
          have hhi : R.Le a.im (R.ofQ qH) := R.le_trans (rhi a.im) (R.ofQ_le (Q.le_trans (Q.add_le_add y1 (Q.le_refl _))
            (by unfold qH rZ invSucc Q.Le; decide)))
          have hz := hzone hn4 (abs_le_bothQ hlo hhi)
          have hk := K_zone hK hq hz
          exact ⟨lo, R.le_trans (R.mul_le_mul_left' h2h hk) hhq⟩
  · exact of_far (r := qR52) (by decide) q52_inv8 hf

end Cx

end TDLean.Constructive
