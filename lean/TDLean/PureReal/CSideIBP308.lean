/-
  TDLean.PureReal.CSideIBP308 -- **H302: integration by parts along a horizontal side, with no axioms at all** (the parts of `TDLean.Constructive.CxSideIBP` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave402.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideLog308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- The integral of a sum, at any uniform-continuity data. -/
theorem R.integral_add_fn {f g : R → R} {M : Nat} {ωf ωg ω : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    (h : R.UCOn (fun x => f x + g x) M ω) {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.Eqv (R.integral h ha hb) (R.integral hf ha hb + R.integral hg ha hb) :=
  R.integral_unique (R.integral_spec h ha hb) (R.IsIntegralOn_add (R.integral_spec hf ha hb) (R.integral_spec hg ha hb))

namespace C

section Side
variable {r : Rct} {F F' : C → C} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

/-- `|t − c₀| ≤ M + B_{c₀}` on `[−M, M]`. -/
theorem lin_bdQ {M : Nat} {c0 : Q} {Bc0 : Nat} (hc0 : Q.Le (Q.abs c0) (qn Bc0)) {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (x + -R.ofQ c0)) (R.ofQ (qn (M + Bc0))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le hc0)))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn M + qn Bc0) (qn (M + Bc0)) by pring)))))

include hF hy1 hy2 in
/-- The bound of `w` along the side. -/
theorem sideWs_bd (m : Nat) (x : R) : R.Le (R.abs (sideWs F F' m r y x)) (R.ofQ (qn (hF.B' * (2 * hF.B * (m * m))))) :=
  R.le_trans (abs_re_le _) (wF_bd_r hF m (hp_in r hy1 hy2 x))

include hF hy1 hy2 in
/-- `w` along the side is uniformly continuous. -/
theorem sideWs_ucOn (m M : Nat) : ∃ ω, R.UCOn (sideWs F F' m r y) M ω :=
  ⟨_, reUCI (hp_uci (hF.ucs m).2 hy1 hy2 M)⟩

include hF hy1 hy2 in
/-- `(t − c₀) w(t)` is uniformly continuous. -/
theorem side_lin_ucOn (m M : Nat) {c0 : Q} {Bc0 : Nat} (hc0 : Q.Le (Q.abs c0) (qn Bc0)) :
    ∃ ω, R.UCOn (fun x => (x + -R.ofQ c0) * sideWs F F' m r y x) M ω := by
  obtain ⟨ω, hw⟩ := sideWs_ucOn hF hy1 hy2 m M
  exact ⟨_, R.ucOn_mul (R.ucOn_lin c0 M) hw (fun x hx => lin_bdQ hc0 hx) (fun x _ => sideWs_bd hF hy1 hy2 m x)⟩

include hF in
theorem sideUs_respects {c : Nat} {x x' : R} (h : R.Eqv x x') : R.Eqv (sideUs F r y c x) (sideUs F r y c x') :=
  R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (hF.eF (hp_resp y r.x1 r.x2 h))))

include hF hy1 hy2 in
/-- **Integration by parts along a horizontal side.** -/
theorem side_ibp {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (hp y r.x1 r.x2 t)))) {M : Nat} (hM : r.Bd M)
    {c0 : Q} {Bc0 : Nat} (hc0 : Q.Le (Q.abs c0) (qn Bc0)) {ω1 ω2 : Nat → Nat}
    (h1 : R.UCOn (fun x => (x + -R.ofQ c0) * sideWs F F' (E' + 1) r y x) M ω1) (h2 : R.UCOn (sideUs F r y c) M ω2) :
    R.Eqv (R.integral h1 hM.x1 hM.x2)
      ((R.ofQ r.x2 + -R.ofQ c0) * sideUs F r y c (R.ofQ r.x2) + -((R.ofQ r.x1 + -R.ofQ c0) * sideUs F r y c (R.ofQ r.x1)) +
        -R.integral h2 hM.x1 hM.x2) := by
  obtain ⟨ω, hU⟩ := sideUs_deriv hF hy1 hy2 hE hlow
  have hc : ∀ t : Q, Q.Le r.x1 t → Q.Le t r.x2 → R.Le (R.abs (R.ofQ t + -R.ofQ c0)) (R.ofQ (qn (M + Bc0))) := fun t h1t h2t =>
    lin_bdQ hc0 (R.abs_ofQ_le (abs_between h1t h2t hM.x1 hM.x2))
  have hP := R.HasDerivIQ.lin_mul (c := c0) (Bu := hF.B' * (2 * hF.B * ((E' + 1) * (E' + 1)))) hU hc
    (fun t _ _ => sideWs_bd hF hy1 hy2 _ _)
  have hg := R.ucOn_add h2 h1
  have hPe : ∀ x x', R.Eqv x x' → R.Eqv ((x + -R.ofQ c0) * sideUs F r y c x) ((x' + -R.ofQ c0) * sideUs F r y c x') :=
    fun x x' h => R.mul_respects (R.add_respects h (R.eqv_refl _)) (sideUs_respects hF h)
  have hftc := R.integral_eq_of_derivI hg (Q.le_of_lt' r.hx) hP hPe hM.x1 hM.x2
  have hsplit := R.integral_add_fn h2 h1 hg hM.x1 hM.x2
  -- `∫ U + ∫ (t − c₀) w = P(x₂) − P(x₁)`
  have e := R.eqv_trans (R.eqv_symm hsplit) hftc
  exact R.eqv_trans (RE.eqvQ [R.integral h1 hM.x1 hM.x2, R.integral h2 hM.x1 hM.x2]
      (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) (by decide +kernel))
    (R.add_respects e (R.eqv_refl _))

end Side

end C

end TDLean.PureReal
