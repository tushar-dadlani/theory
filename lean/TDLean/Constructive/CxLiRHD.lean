/-
  TDLean.Constructive.CxLiRHD -- **W1067: from small negative parts to `λ_n ≥ 0`, and the equivalence shape**
  (move 14, L4).

  * **`Cx.li_nonneg_of_small`**: if `Im(2πi·x) ≥ −1/(N+1)` for every `N`, then `x ≥ 0` (a case split on the sign of
    `x`, `2π ≥ 1`; no division);
  * **`Cx.rh_li_nonneg_of`**: a family of such bounds under RH (one for each `n ≥ 1`) gives `λ_n ≥ 0`;
  * **`Cx.rh_iff_li_of`**: with the converse `Cx.li_rh` (W1050, passed as `hli`: CxLiRH cannot be imported
    next to this chain — `psumN_scale.match_1_1` clash CxZetaTile/CxTestDecay) this is `RH ⇔ ∀ n ≥ 1, λ_n ≥ 0` — Li's criterion, a reformulation;
    RH stays open. The hypothesis `hsmall` is what `Cx.li_contour` (W1066) gives once its error terms are made small
    (the remaining parameter choice).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRHC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`x ≥ 0` from `Im(2πi x) ≥ −1/(N+1)` for every `N`.** -/
theorem li_nonneg_of_small {x : R} (h : ∀ N, R.Le (-(R.ofQ (invSucc N))) (c2pi * ofR x).im) : R.Le (R.ofQ 0) x := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  have hn : R.Le (-(R.ofQ (invSucc n))) (R.ofQ 2 * R.pi * x) := R.le_trans (h n) (R.le_of_eqv (im_c2pi_eqv _))
  have hι : R.Le (R.ofQ 0) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n)) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg n))
  have eι : R.Eqv (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n)) (R.ofQ (invSucc n)) :=
    R.ofQ_eqv (by unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)
  refine R.le_cases x (fun hx => ?_) (fun hx => R.le_trans hx (le_addR' hι))
  -- `x ≤ 0`: `2πx ≤ x`
  have hp1 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi + -R.ofQ 1) :=
    R.sub_nonneg (R.le_trans (R.ofQ_le (by decide : Q.Le 1 2)) (R.le_trans R.two_le_pi
      (R.le_of_eqv (RE.eqv [R.pi] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)) |>
        fun h' => R.le_trans h' (R.mul_le_mul_nonneg (R.ofQ_le (by decide : Q.Le 1 2)) (R.le_trans (R.ofQ_le (by decide))
          R.two_le_pi))))
  have h2 : R.Le ((R.ofQ 2 * R.pi + -R.ofQ 1) * x) ((R.ofQ 2 * R.pi + -R.ofQ 1) * R.ofQ 0) := R.mul_le_mul_left' hp1 hx
  have h3 : R.Le (R.ofQ 2 * R.pi * x) x := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi, x] (e1 := .mul (.mul (.const 2) (.var 0)) (.var 1))
      (e2 := .add (.var 1) (.mul (.add (.mul (.const 2) (.var 0)) (.neg (.const 1))) (.var 1))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.le_refl x) h2) (R.le_of_eqv ?_))
    exact RE.eqv [R.pi, x] (e1 := .add (.var 1) (.mul (.add (.mul (.const 2) (.var 0)) (.neg (.const 1))) (.const 0)))
      (e2 := .var 1) fun v => by qrc
  have h4 := R.le_trans hn h3
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.neg (.const (invSucc n))) (.const (invSucc n)))
    fun v => by qrc)) (R.le_trans (R.add_le_add h4 (R.le_refl _)) (R.add_le_add (R.le_refl x) (R.le_of_eqv (R.eqv_symm eι))))

/-- **`λ_n ≥ 0` from small negative parts of `2πi λ_n`** (the form `Cx.li_contour` delivers under RH). -/
theorem rh_li_nonneg_of
    (hsmall : RiemannHypothesis → ∀ m N, R.Le (-(R.ofQ (invSucc N))) (c2pi * ofR (liL (m + 1))).im) :
    RiemannHypothesis → ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n) := fun hRH n hn =>
  match n, hn with
  | m + 1, _ => li_nonneg_of_small (hsmall hRH m)

/-- **Li's criterion, given the small-error bounds**: `RH ⇔ ∀ n ≥ 1, λ_n ≥ 0` (with `Cx.li_rh`). A reformulation;
  RH stays open. -/
theorem rh_iff_li_of
    (hsmall : RiemannHypothesis → ∀ m N, R.Le (-(R.ofQ (invSucc N))) (c2pi * ofR (liL (m + 1))).im)
    (hli : (∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n)) → RiemannHypothesis) :
    RiemannHypothesis ↔ ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n) :=
  ⟨rh_li_nonneg_of hsmall, hli⟩

end Cx

end TDLean.Constructive
