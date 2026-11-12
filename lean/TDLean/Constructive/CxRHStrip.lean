/-
  TDLean.Constructive.CxRHStrip -- **Strip bounds from tile covers** (W763).

  A checked cover with shared expansions (`Cx.bt_chk4`, W760) of the rectangle `[σ₁, σ₂] × [0, τ₂]`, `σ₂ ≥ 5/4`, bounds
  `‖(s − 1) ζ(s)‖` on the rectangle and, by conjugation, on its mirror image. `Cx.band_of_tiles4` states this only
  for the boxes of the target that fit inside; here it is stated for the rectangle itself, so that a cover of a
  strip closer to the line than any box below its top can still be stated and audited.

  * `Cx.StripBound σ₁ τ₂ KB`: `‖(s − 1) ζ(s)‖ ≥ 1/(KB+1)` for `σ₁ ≤ Re s ≤ 5/4`, `|Im s| ≤ τ₂` (any strip data).
  * `Cx.strip_of_tiles4`: a checked full cover gives the strip bound.
  * `Cx.band_of_strip`: the strip bound gives the band bound of every box inside the strip.

  A strip bound is a statement about a bounded rectangle at a fixed positive distance from the line `Re s = 1/2`;
  it is not the Riemann hypothesis. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHTile4

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The shape of a strip bound**: `‖(s − 1) ζ(s)‖ ≥ 1/(KB+1)` at every `s` with `σ₁ ≤ Re s ≤ 5/4` and
`|Im s| ≤ τ₂` (the function is `Cx.zeta1`, for any strip data). -/
def StripBound (σ1 τ2 : Q) (KB : Nat) : Prop :=
  ∀ s : Cx, R.Le (R.ofQ σ1) s.re → R.Le s.re (R.ofQ ⟨5, 4, by decide⟩) → R.Le (R.abs s.im) (R.ofQ τ2) →
    bt_GLow (invSucc KB) s

/-- **The strip bound from a cover with shared expansions**: the upper half is the cover, the lower half its
mirror image. -/
theorem strip_of_tiles4 {KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h2 : Q.Le ⟨5, 4, by decide⟩ σ2) : StripBound σ1 τ2 KB := by
  intro s hx1 hre2 him
  have hx2 : R.Le s.re (R.ofQ σ2) := R.le_trans hre2 (R.ofQ_le h2)
  have up : ∀ z : Cx, R.Le (R.ofQ σ1) z.re → R.Le z.re (R.ofQ σ2) → R.Le (R.ofQ 0) z.im →
      R.Le z.im (R.ofQ τ2) → bt_GLow (invSucc KB) z := fun z a b c d =>
    bt_cover4 t hc ⟨a, b, c, d⟩ (bt_full_avoid z t σ1 σ2 0 τ2 hf)
  refine bt_GLow_stable _ _ fun hn => hn ?_
  have hneg : R.Le s.im (R.ofQ 0) := bt_le_total fun hpos =>
    hn (up s hx1 hx2 hpos (R.le_trans (R.le_abs_self' _) him))
  have hc0 : R.Le (R.ofQ 0) (-s.im) := R.le_trans (R.le_trans (R.ofQ_le (by decide))
    (R.le_of_eqv (R.eqv_symm (ofQ_negc 0)))) (R.neg_le_neg hneg)
  exact bt_GLow_conj (s := s) (up (conj s) hx1 hx2 hc0 (R.le_trans (bt_neg_le_abs _) him))

/-- **A strip bound gives the band bound of every box inside the strip**: box `(m, S)` needs
`σ₁ ≤ 1/2 + 1/(2m+2)` and `S + 4 − σ₁ ≤ τ₂`. -/
theorem band_of_strip {m S KB : Nat} {σ1 τ2 : Q} (h : StripBound σ1 τ2 KB)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * m + 1))) (h3 : Q.Le (mq (S + 4) + -σ1) τ2) : BandBound m S KB := by
  intro s hs hS hre1 hre2 hap
  have hx1 : R.Le (R.ofQ σ1) s.re := R.le_trans (R.ofQ_le h1) (R.le_of_eqv_of_le (ofQ_add' _ _) hre1)
  have hS0 : R.Le (R.abs s.re + R.abs s.im) (R.ofQ (mq (S + 4))) := hS
  have him : R.Le (R.abs s.im) (R.ofQ τ2) := R.le_trans
    (R.le_of_eqv_of_le (RE.eqv [R.abs s.re, R.abs s.im] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by zq)
      (zx_sub_hi hS0 (R.le_trans hx1 (R.le_abs_self' _)))) (R.ofQ_le h3)
  exact h s hx1 hre2 him 2 (S + 4) hs hS ⟨_, hap⟩

/-- A strip bound for a larger rectangle gives one for a smaller rectangle. -/
theorem StripBound.mono {σ1 σ1' τ2 τ2' : Q} {KB : Nat} (h : StripBound σ1 τ2 KB) (hσ : Q.Le σ1 σ1')
    (hτ : Q.Le τ2' τ2) : StripBound σ1' τ2' KB := fun s a b c =>
  h s (R.le_trans (R.ofQ_le hσ) a) b (R.le_trans c (R.ofQ_le hτ))

end Cx

end TDLean.Constructive
