/-
  TDLean.Constructive.CxThetaBridge -- **`Θ(t) = θ(2t) + π/2`: the phase of `G` on the critical line is the
  Riemann–Siegel theta** (W641, Turing's bound TB5, part 28).

  `Θ(t) = Im L₋ᵢ(¼ + it)` (`Cx.lftTheta`, the critical-line term of Turing's bound in moment form) and
  `θ(τ) = Im E(τ)` (`Cx.thetaRS`, `E = −w log π + φ(w) + ρ(w)` at `w = ¼ + iτ/2`). With `w = ¼ + it = wLine(2t)`,
  `L₋ᵢ(w) = log w + log(−i(w − ½)) − w log π + Sx(w)`, and
  * the Stirling parts agree: `Sx(w) = φ(w) + ρ(w)` with the two remainders `ρ_S`, `ρ_A` limits of the same series
    (`Cx.Sx_rhoA`, `Cx.dLim_congr`);
  * `Im log w + Im log(−i(w − ½)) = arctan(4t) + arctan(1/(4t)) = π/2` (`R.arctan_add_inv`; `−i(w − ½) = t + i/4`).
  Hence **`Θ(t) = θ(2t) + π/2`** exactly (`Cx.theta_bridge`, at the clamped height), and `∫ Θ = ∫ (θ(2t) + π/2)`
  (`Cx.theta_int_bridge`) in Turing's bound.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamBot
import TDLean.Constructive.CxThetaRS
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The Stirling remainder `Sx = φ + ρ_S` is `φ + ρ_A`** at equal points, any indices. -/
theorem Sx_rhoA {j j' : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j' + 1))) w'.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (h : Eqv w w') :
    Eqv (Sx w hd hZ) (phk w' hd' 0 + rhoA hd') := by
  have wR : ∀ k, Eqv (wk w k) (wk w' k) := fun k => add_respects h (eqv_refl _)
  have lR : ∀ k, Eqv (lzk w hd k) (lzk w' hd' k) := fun k => log_resp _ _ (wR k)
  refine add_respects (add_respects (mul_respects (add_respects (wR 0) (eqv_refl _)) (lR 0)) (neg_respects (wR 0))) ?_
  unfold rhoS rhoA
  exact dLim_congr _ _ fun n =>
    add_respects (mul_respects (add_respects (wR n) (eqv_refl _)) (add_respects (lR (n + 1)) (neg_respects (lR n))))
      (eqv_refl _)

theorem theta_br_alg (A1 A2 A3 A4 P : R) (h : R.Eqv (A1 + A2) P) :
    R.Eqv (((A1 + A2) + A3) + A4) ((A3 + A4) + P) :=
  R.eqv_trans (R.add_respects (R.add_respects h (R.eqv_refl _)) (R.eqv_refl _))
    (RE.eqv [P, A3, A4] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 1) (.var 2)) (.var 0))
      fun v => by qringc)

section
variable {r : Rct} {M : Nat} (hM : r.Bd M) {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1)
  (hk : Q.Le (invSucc k) r.y1) (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (mq Z0) r.y1)

/-- **`Θ(t) = θ(2t) + π/2`** on the line `Re w = ¼` (at the clamped height `t ∈ [y₁, y₂]`). -/
theorem theta_bridge (hx : Q.Eqv r.x1 (invSucc 3)) (t : R) :
    R.Eqv (lftTheta hM h6 hk he hZ t) (thetaRS (R.ofQ 2 * R.clampQ r.y1 r.y2 t) + R.piHalf) := by
  have h1 : LD (2 * 2 + 1) (M + M) (vp r.x1 r.y1 r.y2 t) := ⟨(vp_FDlR hM h6 hk t).1, (vp_FDlR hM h6 hk t).2.1⟩
  have hre : R.Eqv (vp r.x1 r.y1 r.y2 t).re (R.ofQ (invSucc 3)) := R.ofQ_eqv hx
  have pa : R.PosBound (vp r.x1 r.y1 r.y2 t).re := R.posBound_of_ge _ h1.1
  have pb : R.PosBound (vp r.x1 r.y1 r.y2 t).im := R.posBound_of_ge k (R.le_trans (R.ofQ_le hk) (R.clampQ_lo _ _ t))
  -- `Im log w = arctan(Im w / Re w)`
  have i1 : R.Eqv (lgD (2 * 2 + 1) (M + M) (vp r.x1 r.y1 r.y2 t) h1).im
      (R.arctan ((vp r.x1 r.y1 r.y2 t).im * R.inv (vp r.x1 r.y1 r.y2 t).re pa)) :=
    R.arctan_respects (R.mul_respects (R.eqv_refl _) (R.inv_resp _ _ (R.eqv_refl _)))
  -- `Im log(−i(w − ½)) = arctan(Re w / Im w)`, since `−i(w − ½) = Im w + i(½ − Re w)` and `½ − Re w = Re w`
  have eA : R.Eqv (-cI * (vp r.x1 r.y1 r.y2 t + -hf)).im (vp r.x1 r.y1 r.y2 t).re :=
    R.eqv_trans (RE.eqv [(vp r.x1 r.y1 r.y2 t).re, (vp r.x1 r.y1 r.y2 t).im]
      (e1 := .add (.mul (.neg (.const 0)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.neg (.const 1)) (.add (.var 0) (.neg (.const (invSucc 1))))))
      (e2 := .add (.const (invSucc 1)) (.neg (.var 0))) fun v => by qringc)
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hre))
        (R.eqv_trans (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3)))) (e2 := .const (invSucc 3))
          fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide) (R.eqv_symm hre)))
  have eB : R.Eqv (-cI * (vp r.x1 r.y1 r.y2 t + -hf)).re (vp r.x1 r.y1 r.y2 t).im :=
    RE.eqv [(vp r.x1 r.y1 r.y2 t).re, (vp r.x1 r.y1 r.y2 t).im]
      (e1 := .add (.mul (.neg (.const 0)) (.add (.var 0) (.neg (.const (invSucc 1)))))
        (.neg (.mul (.neg (.const 1)) (.add (.var 1) (.neg (.const 0))))))
      (e2 := .var 1) fun v => by qringc
  have i2 : R.Eqv (lgD e (M + M + 1) (-cI * (vp r.x1 r.y1 r.y2 t + -hf)) (vp_LDmiR hM he t)).im
      (R.arctan ((vp r.x1 r.y1 r.y2 t).re * R.inv (vp r.x1 r.y1 r.y2 t).im pb)) :=
    R.arctan_respects (R.mul_respects eA (R.inv_resp _ _ eB))
  -- the Stirling parts
  have ew : Eqv (vp r.x1 r.y1 r.y2 t) (wLine (R.ofQ 2 * R.clampQ r.y1 r.y2 t)) :=
    ⟨hre, RE.eqv [R.clampQ r.y1 r.y2 t] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.mul (.const 2) (.var 0)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc
        simp only [Q.mul_num, Q.mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring⟩
  have i3 := (neg_respects (mul_respects ew (eqv_refl (ofR R.lpi)))).2
  have i4 := (Sx_rhoA h1.1 (wLine_hd (R.ofQ 2 * R.clampQ r.y1 r.y2 t)) (vp_ZlR hZ t) ew).2
  show R.Eqv ((((lgD (2 * 2 + 1) (M + M) (vp r.x1 r.y1 r.y2 t) h1).im +
      (lgD e (M + M + 1) (-cI * (vp r.x1 r.y1 r.y2 t + -hf)) (vp_LDmiR hM he t)).im) +
      (-(vp r.x1 r.y1 r.y2 t * ofR R.lpi)).im) + (Sx (vp r.x1 r.y1 r.y2 t) h1.1 (vp_ZlR hZ t)).im) _
  refine R.eqv_trans (theta_br_alg _ _ _ _ _ (R.eqv_trans (R.add_respects i1 i2) (R.arctan_add_inv pa pb))) ?_
  exact R.add_respects (R.add_respects i3 i4) (R.eqv_refl _)


/-- **`∫ Θ = ∫ (θ(2t) + π/2)`** over any `[a, b]`. -/
theorem theta_int_bridge (hx : Q.Eqv r.x1 (invSucc 3)) {N : Nat} {ω : Nat → Nat}
    (hU : R.UCOn (fun t => thetaRS (R.ofQ 2 * R.clampQ r.y1 r.y2 t) + R.piHalf) N ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq N)) (hb : Q.Le (Q.abs b) (mq N)) (hab : Q.Le a b) :
    R.Eqv (R.integral (lftTheta_uc hM h6 hk he hZ N) ha hb) (R.integral hU ha hb) :=
  R.integral_unique (R.integral_spec (lftTheta_uc hM h6 hk he hZ N) ha hb)
    (R.IsIntegralOn_congr_on (f := fun t => thetaRS (R.ofQ 2 * R.clampQ r.y1 r.y2 t) + R.piHalf)
      (g := lftTheta hM h6 hk he hZ) hab (fun q _ _ => R.eqv_symm (theta_bridge hM h6 hk he hZ hx (R.ofQ q)))
      (R.integral_spec hU ha hb))

end

end Cx

end TDLean.Constructive
