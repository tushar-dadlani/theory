/-
Constructive analysis, wave 799: **the Riemann hypothesis in three equivalent forms for `|ξ|` right of the
critical line, and its consequences for the zeros of `ξ′` and `ζ′`** (reformulations and consequences of RH; RH
stays open).

`w` is the variable of `Cx.Xi` (`s = 2w`, critical line `Re w = 1/4`). The statements, all defined earlier:

* `RiemannHypothesis` (`CxRH`): every zero of `ξ` is on the critical line, in the apartness form with rates.
* `Cx.XiMono` (`CxMonoDef`): `|ξ(w − γ)| ≤ |ξ(w)|` for rational `γ > 0` and `Re w ≥ 1/4 + γ/2`.
* `Cx.XiMonoS` (`CxMonoSDef`): the same with an exponential rate on bounded strips.
* `Cx.XiSign` (`CxMonoSDef`): `Re (ξ′(w)·conj ξ(w)) ≥ 0` for `Re w ≥ 1/4` (where `ξ(w) ≠ 0` this says
  `Re ξ′/ξ ≥ 0`).

Proved before this module: `mono_rh : XiMono → RiemannHypothesis` (W793), `rh_mono`, `rh_monoS` (W796),
`mono_sign : XiMono → XiSign`, `monoS_mono : XiMonoS → XiMono` (W797). New here:

* `Cx.sg_line`, `Cx.sg_refl`, **`Cx.sign_mono : XiSign → XiMono`** — under `XiSign` the function
  `t ↦ |ξ(t + iy)|²` has a nonnegative derivative on `t ≥ 1/4`, so it is nondecreasing there; the functional
  equation mirrors a point left of the line to the right of it. The case distinction "left or right of the line"
  is not decidable, and is not needed: the goal is an inequality between reals, which is stable under double
  negation (`R.le_of_not_lt`).
* **`Cx.rh_iff_sign : RiemannHypothesis ↔ XiSign`**, **`Cx.rh_iff_monoS : RiemannHypothesis ↔ XiMonoS`** — with
  `rh_iff_mono` (W796), four statements proved equivalent. These are reformulations: none of the four is proved.
* `Cx.rh_sign`, `Cx.rh_sign_bd`, `Cx.rh_sign_gap` — under RH, `Re (ξ′·conj ξ) ≥ 0` for `Re w ≥ 1/4`, with the
  explicit rate `c(w)·(Re w − 1/4)·|ξ(w)|²`, `c(w) = 2/(20·bound(Re w) + 95)`.
* `Cx.rh_xid_nozero`, `Cx.rh_xid_nozero_left`, **`Cx.rh_xid_online`** — under RH, `ξ′(w) = 0` forces
  `Re w = 1/4`: every zero of `ξ′` is on the critical line.
* **`Cx.rh_speiser12`**, `Cx.rh_speiser12_apart` — under RH, `ζ′(s) ≠ 0` for `0 < Re s < 1/2`, `|Im s| ≥ 12`
  (in the form `2/(j+1) ≤ Re s ≤ 1/2 − 1/(d+1)`), also with apartness. This is one direction of Speiser's
  theorem, at height at least 12 only; the converse is not proved.

Scope: every theorem here has RH, or a statement equivalent to RH, as a hypothesis or as one side of an
equivalence. Nothing here proves any case of RH; the Riemann hypothesis is open.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoRH
import TDLean.Constructive.CxMonoXid
import TDLean.Constructive.CxSpeiser12

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-! ## `XiSign` gives the monotonicity form -/

/-- Under `XiSign`, `|Xi|` is nondecreasing to the right on the closed half-plane `Re w ≥ 1/4`:
  `|Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for `1/4 ≤ x₁ ≤ x₂`, at every height `y`. -/
theorem sg_line (hSg : XiSign) {x₁ x₂ y : R} (h0 : R.Le (R.ofQ (invSucc 3)) x₁) (h : R.Le x₁ x₂) :
    R.Le (normSq (Xi ⟨x₁, y⟩)) (normSq (Xi ⟨x₂, y⟩)) := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) y (M := R.dom2 x₁ x₂) (Nat.le_refl _)
  exact R.far_mono_of_deriv hN (fun e => far_normSq_line_resp (fun e => Xi_respects e) y e)
    (by unfold R.dom2; omega) (R.dom2_left x₁ x₂) (R.dom2_right x₁ x₂) h
    (fun t _ hxt _ => R.mul_nonneg (R.ofQ_le (by decide)) (hSg ⟨t, y⟩ (R.le_trans h0 hxt)))

/-- The mirror image in the critical line (unconditional): `|Xi ((1/2 − x) + iy)| = |Xi (x + iy)|`, from the
  functional equation `Xi (1/2 − w) = Xi w` and `Xi (conj w) = conj (Xi w)`. -/
theorem sg_refl (x y : R) : R.Eqv (normSq (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩)) (normSq (Xi ⟨x, y⟩)) := by
  have eim : R.Eqv y (R.ofQ 0 + -(-y)) :=
    RE.eqv [y] (e1 := .var 0) (e2 := .add (.const 0) (.neg (.neg (.var 0)))) fun v => by qr2
  have e0 : Eqv (⟨R.ofQ (invSucc 1) + -x, y⟩ : Cx) (hf + -conj ⟨x, y⟩) := ⟨R.eqv_refl _, eim⟩
  have e3 : Eqv (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩) (conj (Xi ⟨x, y⟩)) :=
    eqv_trans (Xi_respects e0) (eqv_trans (Xi_symm (conj ⟨x, y⟩)) (eqv_symm (cj_Xi ⟨x, y⟩)))
  exact R.eqv_trans (normSq_respects e3) (normSq_conj _)

/-- **`XiSign` implies the monotonicity form `XiMono`.** For `Re w ≥ 1/4 + γ/2` the point `w − γ` is either right
  of the critical line, where `sg_line` applies directly, or left of it, where its mirror image `1/2 − (w − γ)`
  (same modulus, `sg_refl`) lies between the line and `w`. The two cases are combined through the stability of
  `≤` under double negation. An implication between two statements equivalent to RH; neither is proved. -/
theorem sign_mono (hSg : XiSign) : XiMono := by
  intro γ hγ w hre
  have e1 : R.Eqv (normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi ⟨w.re + -R.ofQ γ, w.im⟩)) :=
    normSq_respects (Xi_respects (rm_shift_pt w.re w.im γ))
  refine R.le_of_eqv_of_le e1 (R.le_of_not_lt fun hlt => ?_)
  have hc1 : R.Lt (R.ofQ (invSucc 3)) (w.re + -R.ofQ γ) → False := fun h =>
    R.not_lt_of_le (sg_line hSg (y := w.im) (R.le_of_lt h) (rm_farle (Q.le_of_lt hγ) w.re)) hlt
  have h2 : R.Le (w.re + -R.ofQ γ) (R.ofQ (invSucc 3)) := R.le_of_not_lt hc1
  have ha : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -(w.re + -R.ofQ γ)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
  have hb : R.Le (R.ofQ (invSucc 1) + -(w.re + -R.ofQ γ)) w.re :=
    R.le_trans (R.le_of_eqv_of_le
      (RE.eqv [w.re] (e1 := .add (.const (invSucc 1)) (.neg (.add (.var 0) (.neg (.const γ)))))
        (e2 := .add (.const (invSucc 1 + γ)) (.neg (.var 0))) fun v => by qrh2)
      (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ (invSucc 1 + γ))) (R.neg_le_neg hre))
        (RE.eqv [] (e1 := .add (.const (invSucc 1 + γ)) (.neg (.const (invSucc 3 + γ * invSucc 1))))
          (e2 := .const (invSucc 3 + γ * invSucc 1)) fun v => by qrh2))) hre
  exact R.not_lt_of_le
    (R.le_of_eqv_of_le (R.eqv_symm (sg_refl (w.re + -R.ofQ γ) w.im)) (sg_line hSg ha hb)) hlt

/-! ## The equivalences -/

/-- **RH implies `XiSign`**: under RH, `Re (ξ′(w)·conj ξ(w)) ≥ 0` for `Re w ≥ 1/4`. A consequence of RH. -/
theorem rh_sign (hRH : RiemannHypothesis) : XiSign := mono_sign (rh_mono hRH)

/-- **RH ⇔ `XiSign`**: the Riemann hypothesis holds exactly when `Re (ξ′·conj ξ) ≥ 0` on the closed half-plane
  right of the critical line. A reformulation; neither side is proved. -/
theorem rh_iff_sign : RiemannHypothesis ↔ XiSign := ⟨rh_sign, fun h => mono_rh (sign_mono h)⟩

/-- **RH ⇔ `XiMonoS`**: the Riemann hypothesis holds exactly when `|ξ|` is nondecreasing to the right with the
  rate of `XiMonoS`. A reformulation; neither side is proved. -/
theorem rh_iff_monoS : RiemannHypothesis ↔ XiMonoS := ⟨rh_monoS, fun h => mono_rh (monoS_mono h)⟩

/-! ## Under RH: the sign of `Re (ξ′·conj ξ)` with a rate -/

/-- Under RH, `c·(Re w − 1/4)·|ξ(w)|² ≤ Re (ξ′(w)·conj ξ(w))` for `Re w ≥ 1/4`, with
  `c = 2/(20·bound(Re w) + 95)`. A consequence of RH. -/
theorem rh_sign_bd (hRH : RiemannHypothesis) (w : Cx) (hre : R.Le (R.ofQ (invSucc 3)) w.re) :
    R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi w))
      (Xid w * conj (Xi w)).re :=
  monoS_sign_bd (rh_monoS hRH) w hre

/-- Under RH, `c·(1/(m+1))·|ξ(w)|² ≤ Re (ξ′(w)·conj ξ(w))` for `Re w ≥ 1/4 + 1/(m+1)`, with
  `c = 2/(20·bound(Re w) + 95)`. A consequence of RH. -/
theorem rh_sign_gap (hRH : RiemannHypothesis) (w : Cx) (m : Nat)
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) :
    R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * R.ofQ (invSucc m) * normSq (Xi w))
      (Xid w * conj (Xi w)).re :=
  monoS_sign_gap (rh_monoS hRH) w m hre

/-! ## Under RH: the zeros of `ξ′` are on the critical line -/

/-- Under RH, `ξ′` has no zero with `Re w ≥ 1/4 + 1/(m+1)`. A consequence of RH. -/
theorem rh_xid_nozero (hRH : RiemannHypothesis) (w : Cx) (m : Nat)
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) : Eqv (Xid w) (ofR (R.ofQ 0)) → False :=
  monoS_xid_nozero (rh_monoS hRH) w m hre

/-- Under RH, `ξ′` has no zero with `Re w ≤ 1/4 − 1/(m+1)`. A consequence of RH. -/
theorem rh_xid_nozero_left (hRH : RiemannHypothesis) (w : Cx) (m : Nat)
    (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc m))) : Eqv (Xid w) (ofR (R.ofQ 0)) → False :=
  monoS_xid_nozero_left (rh_monoS hRH) w m hre

/-- **Under RH, every zero of `ξ′` is on the critical line**: `ξ′(w) = 0` gives `Re w = 1/4` (`Re s = 1/2`).
  A consequence of RH. -/
theorem rh_xid_online (hRH : RiemannHypothesis) {w : Cx} (h0 : Eqv (Xid w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  monoS_xid_online (rh_monoS hRH) h0

/-! ## Under RH: one direction of Speiser's theorem at height `≥ 12` -/

/-- **Under RH, `ζ′` has no zero in the left half of the critical strip at height `≥ 12`**: `ζ′(2w) = 0` is
  impossible for `1/(j+1) ≤ Re w ≤ 1/4 − 1/(2d+2)`, `|Im w| ≥ 6` (`s = 2w`: `2/(j+1) ≤ Re s ≤ 1/2 − 1/(d+1)`,
  `|Im s| ≥ 12`). One direction of Speiser's theorem; a consequence of RH; no converse is claimed. -/
theorem rh_speiser12 (hRH : RiemannHypothesis) (d : Nat) {j S S' : Nat} {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1))))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) :
    Eqv (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) (ofR (R.ofQ 0)) → False :=
  speiser12_of_sign (rh_sign hRH) hRH d h1 hre hS hS' hy

/-- **The same with apartness**: under RH, `ζ′(2w)` is apart from `0` on the same region, with a bound computed
  from the hypotheses. A consequence of RH; no converse is claimed. -/
def rh_speiser12_apart (hRH : RiemannHypothesis) (d : Nat) {j S S' : Nat} {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1))))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) :
    Apart0 (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) :=
  speiser12_apart_of_sign (rh_sign hRH) hRH d h1 hre hS hS' hy

end Cx

end TDLean.Constructive
