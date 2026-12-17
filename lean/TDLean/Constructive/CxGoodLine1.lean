/-
  TDLean.Constructive.CxGoodLine1 -- **W1374: a lower bound along a whole line for any holomorphic function**
  (move 21, explicit formula, step E6a: good heights, generic).

  UNCONDITIONAL. For `F` holomorphic on the Taylor disc of index `m'` around `z₀` (the hypotheses of `Cx.hm_good`,
  W440), with `‖F(z₀)‖ ≥ 1/(z+1)` and `‖F‖ ≤ X` on the disc: in the coordinate `v = (z − z₀)(16m'+16)`
  (`Cx.hGv`), the near roots of the model `Cx.hmP` number at most `B = hbB z X` (`Cx.hm_good`), so among the
  `B + 1` heights `y₀ + i/(S+1)` one is `1/(4S+4)` away from all of them (`Cx.height_pigeon`, `Cx.dgap`). On that
  line the model is at least `2/A` and the model error at most `1/A` (`Cx.hm_mod`), hence
  * **`Cx.holo_line_low`**: `∃ i ≤ B` such that every `x` with `Im x = y₀ + i/(S+1)`, `‖x‖ ≤ 9/10` (and
    `2‖x‖² ≤ (9/10)²·5/2`) has **`‖F(z₀ + x/(16m'+16))‖ ≥ 1/A`**, `A = hbA (4S+3) z X m'`;
  * `Cx.line_sep`: the same `x` are `1/(4S+4)` away from every near root of the model.
  This is the generic form of the pigeonhole line of `Cx.zeta_lowL` (which is stated for `ζ` only): the lower
  bound half of a good height for any entire function with a lower bound at one point, in particular for `L(s, χ)`.
  The bound for `F′/F` on the line (Landau's lemma for the model plus the transfer `Cx.logd_line_bd`) is the
  next step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHurHolo
import TDLean.Constructive.CxPigeon
import TDLean.Constructive.CxMinModPoly
import TDLean.Constructive.CxLamRe
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q910_le4 : R.Le (R.ofQ q910 * R.ofQ 1) (R.ofQ (mq 4)) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const q910) (.const 1)) (e2 := .const q910) fun v => by
    simp only [RE.ev]; unfold q910 Q.Eqv; decide) (R.ofQ_le (by unfold q910 Q.Le mq ofInt; decide))

theorem im_sub_abs (x a : Cx) {y : R} (hx : R.Eqv x.im y) :
    R.Eqv (R.abs (x + -a).im) (R.abs (a.im + -y)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [x.im, a.im, y] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qr2))
    (R.eqv_trans (R.abs_neg_eqv _) (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hx))))

theorem two_minus_one (i : Q) : R.Eqv (R.ofQ (mq 2 * i) + -R.ofQ i) (R.ofQ i) :=
  RE.eqv [] (e1 := .add (.const (mq 2 * i)) (.neg (.const i))) (e2 := .const i) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt];
    push_cast; iring

section HL
variable {F F' : Cx → Cx} {z0 : Cx} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (norm (F w)) (R.ofQ (mq X)))

/-- The near roots of the model at gap index `4S+3`. -/
abbrev hmNear (z S : Nat) : List Cx :=
  (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3)) (hm_len hFuc hFB z (4 * S + 3))
    (hm_lead hFuc hFB z (4 * S + 3))).1.filter (nearB 15 τc)

/-- Points on the pigeonhole line are separated from the near roots. -/
theorem line_sep {L : List Cx} {S : Nat} {y0 : Q} {i : Nat}
    (hsep : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc (4 * S + 3)))
      (R.abs (a.im + -R.ofQ (y0 + mq i * invSucc S))))
    {x : Cx} (hx : R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S))) :
    ∀ a, a ∈ L → R.Le (R.ofQ (invSucc (4 * S + 3)) * R.ofQ (invSucc (4 * S + 3))) (normSq (x + -a)) := by
  intro a ha
  have h1 : R.Le (R.ofQ (invSucc (4 * S + 3))) (R.abs (x + -a).im) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (dgap S))) (R.le_of_le_of_eqv (hsep a ha) (R.eqv_symm (im_sub_abs x a hx)))
  exact R.le_of_eqv_of_le (ofQ_mulE _ _) (nsq_of_im (invSucc_nonneg _) h1)

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **A lower bound along a whole line**: for any holomorphic `F` with `‖F(z₀)‖ ≥ 1/(z+1)`, one of the heights
`y₀ + i/(S+1)`, `i ≤ hbB z X`, carries `‖F‖ ≥ 1/A` on the window `‖x‖ ≤ 9/10`. -/
theorem holo_line_low (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (S : Nat) (y0 : Q) :
    ∃ i, i ≤ hbB z X ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) →
      R.Le (norm x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) (norm (hGv F z0 m' x)) := by
  obtain ⟨hcount, hlow⟩ := hm_good hF hFe hF'e hBF hBF' hFuc hFB hX hg (4 * S + 3)
  obtain ⟨i, hi, hsep⟩ := height_pigeon (B := hbB z X) (S := S) (N := 4 * S + 3) y0 _ hcount
  refine ⟨i, hi, fun x hxim hxn hxs => ?_⟩
  have hK := hlow x hxn hxs (line_sep hsep hxim)
  have hM := hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z (4 * S + 3) (R.le_trans hxn q910_le4)
  have hM' : R.Le (norm (ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) x +
      -hGv F z0 m' x)) (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (CE.eqv [hGv F z0 m' x,
        ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) x]
      (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      (fun v => by cering) (fun v => by cering))) (norm_neg _)) hM
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (two_minus_one _))) (norm_lower_of_close hK hM')

end HL

end Cx

end TDLean.Constructive
