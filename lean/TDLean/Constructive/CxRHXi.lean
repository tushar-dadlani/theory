/-
  TDLean.Constructive.CxRHXi -- **the Riemann hypothesis in terms of the zeros of ξ** (a reformulation; RH stays
  open).

  `Cx.RiemannHypothesis` (`CxRH.lean`) is stated with lower bounds for `(s − 1)ζ(s)` off the critical line. The
  form a reader expects is about the zeros of `ξ`. Until now the link between the two lived only inside proofs
  (`Cx.xi_zero_of_zeta1`, `Cx.rh_of_nozero`); the audit of November 2026 recorded this as a gap. Here it is one
  statement.

  * **`Cx.XiOnLine`**: every zero of `ξ` has `Re w = 1/4` (coordinate `w = s/2`: every zero of Riemann's ξ has
    `Re s = 1/2`). No region is assumed: `ξ` has no zero outside the critical strip.
  * **`Cx.rh_xi_online`**: `RiemannHypothesis → XiOnLine`. A zero right of the line contradicts the lower bound
    for `ξ` under RH (`Cx.xi_low_RHE`, W791); a zero left of the line has a mirror image on the right
    (`Cx.sw_refl`). The equality follows from two negative statements (`R.le_of_not_lt`).
  * **`Cx.xi_online_rh`**: `XiOnLine → RiemannHypothesis`. An exact zero of `(s − 1)ζ(s)` with
    `Re s ≥ 1/2 + 1/(m+1)` is a zero of `ξ` at `w = s/2` (`Cx.xi_zero_of_zeta1`) with `Re w > 1/4`, and that is
    excluded; `Cx.rh_of_nozero` gives RH.
  * **`Cx.rh_iff_xi_online`**: `RiemannHypothesis ↔ XiOnLine`.

  This is a reformulation: neither side is proved. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignWindow
import TDLean.Constructive.CxXiGrowRH
import TDLean.Constructive.CxMonoConv

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **The Riemann hypothesis for ξ**: every zero of `ξ` has `Re w = 1/4`, in the coordinate `w = s/2` (in `s`:
  every zero of Riemann's ξ has `Re s = 1/2`). -/
def XiOnLine : Prop :=
  ∀ w : Cx, Eqv (Xi w) (ofR (R.ofQ 0)) → R.Eqv w.re (R.ofQ (invSucc 3))

/-- Under RH, `ξ` has no zero with `Re w ≥ 1/4 + 1/(2d+2)`. -/
theorem rh_xi_nozero (hRH : RiemannHypothesis) (d : Nat) {w : Cx}
    (hl : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  have h1 := xi_low_RHE hRH d hl (le_bound_mq w.re) (le_bound_mq (R.abs w.im))
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have e1 : R.Eqv (R.exp (R.ofQ (mq (xiBandA * R.bound (R.abs w.im) + xiGlueB hRH d (R.bound w.re)))) * normSq (Xi w))
      (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) e0)
      (RE.eqv [R.exp (R.ofQ (mq (xiBandA * R.bound (R.abs w.im) + xiGlueB hRH d (R.bound w.re))))]
        (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; qeq)
  have h2 : Q.Le 1 0 := R.ofQ_le_reflect (R.le_trans h1 (R.le_of_eqv e1))
  exact absurd h2 (by decide)

/-- **RH ⇒ every zero of `ξ` is on the critical line.** -/
theorem rh_xi_online (hRH : RiemannHypothesis) : XiOnLine := by
  intro w h0
  refine R.le_antisymm (R.le_of_not_lt fun h => ?_) (R.le_of_not_lt fun h => ?_)
  · have hg := gd_gap h
    have hq : Q.Le (invSucc 3 + invSucc (2 * (2 * h.n + 1) + 1)) (invSucc 3 + invSucc (4 * h.n + 3)) :=
      qadd_l _ (invSucc_anti (by omega))
    exact rh_xi_nozero hRH (2 * h.n + 1) (R.le_trans (R.ofQ_le hq) hg) h0
  · have h2 := gd_gap2 h
    have hre : R.Le (R.ofQ (invSucc 3 + invSucc h.n)) (R.ofQ (invSucc 1) + -w.re) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc h.n))
        (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc h.n)))) fun v => by
          simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
    have hq : Q.Le (invSucc 3 + invSucc (2 * h.n + 1)) (invSucc 3 + invSucc h.n) :=
      qadd_l _ (invSucc_anti (by omega))
    exact rh_xi_nozero hRH h.n (w := ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩) (R.le_trans (R.ofQ_le hq) hre)
      (sw_refl h0)

/-- **Every zero of `ξ` on the critical line ⇒ RH.** -/
theorem xi_online_rh (hX : XiOnLine) : RiemannHypothesis := by
  refine rh_of_nozero fun j S s hs hS m hre h0 => ?_
  have hq : Q.Le (invSucc 1) (invSucc 1 + invSucc m) :=
    Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (invSucc 1) (invSucc 1 + 0))) (qadd_l _ (invSucc_nonneg m))
  have hre1 : R.Le (R.ofQ (invSucc 1)) s.re := R.le_trans (R.ofQ_le hq) hre
  have hz := xi_zero_of_zeta1 hs hS hre1 h0
  have hon := hX _ hz
  have hlow := mcv_re_low hre
  have h3 : Q.Le (invSucc 3 + invSucc (2 * m + 1)) (invSucc 3) :=
    R.ofQ_le_reflect (R.le_trans hlow (R.le_of_eqv hon))
  have hpos : Q.Lt (invSucc 3) (invSucc 3 + invSucc (2 * m + 1)) := by
    unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast; omega
  exact absurd hpos (Q.not_lt_of_le h3)

/-- **The Riemann hypothesis, in terms of the zeros of ξ**: `RiemannHypothesis ↔ XiOnLine`. A reformulation; RH
  stays open. -/
theorem rh_iff_xi_online : RiemannHypothesis ↔ XiOnLine :=
  ⟨rh_xi_online, xi_online_rh⟩

end Cx

end TDLean.Constructive
