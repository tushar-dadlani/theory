/-
  TDLean.Constructive.CxLxiFacts -- **two facts about the Stirling logarithm `L = Lxi` of the `Γ`-factor** (W631, Turing's
  bound TB5, part 18).

  * **`L₁` is real on the real axis** (rotation `u = 1`, `Cx.Lxi_real_im`): `log w`, `log(w − ½)` and `w log π` are real
    there, and so is the Stirling remainder `Sx = φ + ρ` (`Cx.phk0_im_real`, `Cx.rk_im_real`, `Cx.dLim_im_zero`);
  * **the two branches differ by `π/2`** (`Cx.Lxi_rot_im`): for `Re w > ½` and `Im w > 0`,
    `Im L₁(w) = Im L_{−i}(w) + π/2`, from `arctan(b/a) + arctan(a/b) = π/2` (`R.arctan_add_inv`).
  These fix the constants when the bottom side of Turing's rectangle (rotation `−i`) is compared with the zero count of
  the box below (right side with rotation `1`, folded at the real axis).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountSides
import TDLean.Constructive.CxGamSideH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`L₁` is real on the real axis.** -/
theorem Lxi_real_im {j S e' S' : Nat} {w : Cx} (h1 : LD (2 * j + 1) S w) (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (h0 : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (Lxi (ofR (R.ofQ 1)) w h1 h2 hZ).im (R.ofQ 0) := by
  have z0 : ∀ (x : R) (hx : R.PosBound x) (y : R), R.Eqv y (R.ofQ 0) → R.Eqv (R.arctan (y * R.inv x hx)) (R.ofQ 0) :=
    fun x hx y hy => R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects hy (R.eqv_refl _))
      (RE.eqv [R.inv x hx] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))) R.arctan_zero
  have i1 : R.Eqv (lgD (2 * j + 1) S w h1).im (R.ofQ 0) := z0 _ _ _ h0
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im (R.ofQ 0) :=
    z0 _ _ _ (R.eqv_trans (RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 1) (.add (.var 1) (.neg (.const 0))))
      (.mul (.const 0) (.add (.var 0) (.neg (.const qhalf))))) (e2 := .var 1) fun v => by qringc) h0)
  have i3 : R.Eqv (-(w * ofR R.lpi)).im (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by qringc) (R.eqv_trans (R.neg_respects
      (R.eqv_trans (R.mul_respects h0 (R.eqv_refl _)) (RE.eqv [R.lpi] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qringc))) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]))
  have i4 := phk0_im_real h1.1 h0
  have i5 : R.Eqv (rhoS w h1.1 hZ).im (R.ofQ 0) := dLim_im_zero (rk_dbound h1.1 hZ) fun n => rk_im_real h1.1 h0 n
  show R.Eqv ((((lgD (2 * j + 1) S w h1).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
    (-(w * ofR R.lpi)).im) + ((phk w h1.1 0).im + (rhoS w h1.1 hZ).im)) (R.ofQ 0)
  exact R.eqv_trans (R.add_respects (R.add_respects (R.add_respects i1 i2) i3) (R.add_respects i4 i5))
    (RE.eqv [] (e1 := .add (.add (.add (.const 0) (.const 0)) (.const 0)) (.add (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)

/-- **The two branches differ by `π/2`**: `Im L₁(w) = Im L_{−i}(w) + π/2` for `Re w > ½`, `Im w > 0`. -/
theorem Lxi_rot_im {j S e' S' e'' S'' : Nat} {w : Cx} (h1 : LD (2 * j + 1) S w)
    (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf))) (h2' : LD e'' S'' (-cI * (w + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) {kT : Nat} (him : R.Le (R.ofQ (invSucc kT)) w.im) :
    R.Eqv (Lxi (ofR (R.ofQ 1)) w h1 h2 hZ).im ((Lxi (-cI) w h1 h2' hZ).im + R.piHalf) := by
  have pa : R.PosBound (w + -hf).re := R.posBound_of_ge e' (R.le_trans h2.1 (R.le_of_eqv (RE.eqv
    [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by qringc)))
  have pb : R.PosBound (w + -hf).im := R.posBound_of_ge kT (R.le_trans him (R.le_of_eqv (RE.eqv [w.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc)))
  have hrot := R.arctan_add_inv pa pb
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im
      (R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)) :=
    R.arctan_respects (R.mul_respects (RE.eqv [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1) fun v => by qringc)
      (R.inv_resp _ _ (RE.eqv [(w + -hf).re, (w + -hf).im]
        (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0) fun v => by qringc)))
  have e_im : R.Eqv (-cI * (w + -hf)).im (-(w + -hf).re) :=
    RE.eqv [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qringc
  have e_re : R.Eqv (-cI * (w + -hf)).re (w + -hf).im :=
    RE.eqv [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1)
      fun v => by qringc
  have i2' : R.Eqv (lgD e'' S'' (-cI * (w + -hf)) h2').im
      (-R.arctan ((w + -hf).re * R.inv (w + -hf).im pb)) :=
    R.eqv_trans (R.arctan_respects (R.mul_respects e_im (R.inv_resp _ pb e_re)))
      (R.eqv_trans (R.arctan_respects (RE.eqv [(w + -hf).re, R.inv (w + -hf).im pb]
        (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc))
        (R.arctan_neg (Nat.succ_pos _) (R.abs_le_bound1 _)))
  show R.Eqv ((((lgD (2 * j + 1) S w h1).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
      (-(w * ofR R.lpi)).im) + (Sx w h1.1 hZ).im)
    (((((lgD (2 * j + 1) S w h1).im + (lgD e'' S'' (-cI * (w + -hf)) h2').im) +
      (-(w * ofR R.lpi)).im) + (Sx w h1.1 hZ).im) + R.piHalf)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) i2) (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.add_respects (R.eqv_refl _) i2') (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm hrot)) ?_
  exact RE.eqv [(lgD (2 * j + 1) S w h1).im, R.arctan ((w + -hf).re * R.inv (w + -hf).im pb),
      (-(w * ofR R.lpi)).im, (Sx w h1.1 hZ).im, R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)]
    (e1 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3)) (.add (.var 4) (.var 1)))
    (e2 := .add (.add (.add (.var 0) (.var 4)) (.var 2)) (.var 3)) fun v => by qringc

end Cx

end TDLean.Constructive
