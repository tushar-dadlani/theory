/-
  TDLean.Constructive.CxMainTerm -- **the main term of `N(T)` from `Im ΔL`**.

  At the conjugate corners `P₃ = 1/4 + iY` (top, rotation `−i`) and `P₀ = 1/4 − iY` (bottom, rotation `i`) of the
  right half of the contour, with `L = log w + log(u(w − ½)) − w log π + φ(w) + ρ(w)`,
  `φ(w) = (w − ½) log w − w`:
  **`Im(L(P₃) − L(P₀)) = 2Y·log|P₃| − 2Y − 2Y log π + E`, `|E| ≤ 3π + 2‖ρ‖_∞`** (`Cx.Lxi_conj`) --
  the classical `(T/π) log(T/2πe)` once divided by `π` with `T = 2Y` (`2N(T)` counts `|Im s| < T`).
  At the other two corners only the rotation of `w − ½` changes, by at most `π` (`Cx.Lxi_rot`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiSide

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The shape of `Im(L(P₃) − L(P₀))`, for abstract pieces. -/
theorem im_shape (A3 B3 w3 l3 r3 A0 B0 w0 l0 r0 : Cx) (lp : R) :
    R.Eqv ((((A3 + B3) + -(w3 * ofR lp)) + ((((w3 + ofR (R.ofQ (mq 0))) + -ofR (R.ofQ qhalf)) * l3 + -(w3 + ofR (R.ofQ (mq 0)))) + r3)) +
      -(((A0 + B0) + -(w0 * ofR lp)) + ((((w0 + ofR (R.ofQ (mq 0))) + -ofR (R.ofQ qhalf)) * l0 + -(w0 + ofR (R.ofQ (mq 0)))) + r0))).im
      ((((w3.im * l3.re + -(w0.im * l0.re)) + -(w3.im + -w0.im)) + -((w3.im + -w0.im) * lp)) +
        ((((A3.im + -A0.im) + (B3.im + -B0.im)) + ((w3.re + -R.ofQ qhalf) * l3.im + -((w0.re + -R.ofQ qhalf) * l0.im))) +
          (r3.im + -r0.im))) :=
  RE.eqv [A3.re, A3.im, B3.re, B3.im, w3.re, w3.im, lp, l3.re, l3.im, r3.re, r3.im, A0.re, A0.im, B0.re, B0.im, w0.re, w0.im, l0.re, l0.im, r0.re, r0.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 6))))) (.add (.add (.add (.mul (.add (.add (.var 4) (.const (mq 0))) (.neg (.const qhalf))) (.var 8)) (.mul (.add (.add (.var 5) (.const 0)) (.neg (.const 0))) (.var 7))) (.neg (.add (.var 5) (.const 0)))) (.var 10))) (.neg (.add (.add (.add (.var 12) (.var 14)) (.neg (.add (.mul (.var 15) (.const 0)) (.mul (.var 16) (.var 6))))) (.add (.add (.add (.mul (.add (.add (.var 15) (.const (mq 0))) (.neg (.const qhalf))) (.var 18)) (.mul (.add (.add (.var 16) (.const 0)) (.neg (.const 0))) (.var 17))) (.neg (.add (.var 16) (.const 0)))) (.var 20))))))
    (e2 := (.add (.add (.add (.add (.mul (.var 5) (.var 7)) (.neg (.mul (.var 16) (.var 17)))) (.neg (.add (.var 5) (.neg (.var 16))))) (.neg (.mul (.add (.var 5) (.neg (.var 16))) (.var 6)))) (.add (.add (.add (.add (.var 1) (.neg (.var 12))) (.add (.var 3) (.neg (.var 14)))) (.add (.mul (.add (.var 4) (.neg (.const qhalf))) (.var 8)) (.neg (.mul (.add (.var 15) (.neg (.const qhalf))) (.var 18))))) (.add (.var 10) (.neg (.var 20)))))) fun v => by qringc


theorem log_im_bd (z : Cx) (pb : R.PosBound z.re) : R.Le (R.abs (Cx.log z pb).im) R.piHalf := R.abs_arctan_le_piHalf _

theorem diff_im_bd {a b : Cx} (pa : R.PosBound a.re) (pb : R.PosBound b.re) :
    R.Le (R.abs ((Cx.log a pa).im + -(Cx.log b pb).im)) (R.piHalf + R.piHalf) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (log_im_bd _ _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (log_im_bd _ _)))

theorem quarter_shift_bd {x : R} (h : R.Eqv x (R.ofQ (invSucc 3))) (v : R) (hv : R.Le (R.abs v) R.piHalf) :
    R.Le (R.abs ((x + -R.ofQ qhalf) * v)) R.piHalf := by
  have hu : R.Le (R.abs (x + -R.ofQ qhalf)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.add_respects h (R.eqv_refl _)))
      (RE.eqv [] (e1 := .abs (.add (.const (invSucc 3)) (.neg (.const qhalf)))) (e2 := .const (Q.abs (invSucc 3 + -qhalf)))
        fun _ => Q.eqv_refl _))) (R.ofQ_le (by unfold Q.Le Q.abs invSucc qhalf; decide))
  exact R.le_trans (R.abs_mul_le_of (by unfold Q.Le; decide) hu) (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) hv)
    (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)))

/-- **The main term at the conjugate corners**:
  `|Im(L(P₃) − L(P₀)) − (2Y Re log P₃ − 2Y − 2Y log π)| ≤ 3π + 2‖ρ‖_∞`, `Y = Im P₃`. -/
theorem Lxi_conj {j S e' S' : Nat} {w3 w0 : Cx} (h13 : LD (2 * j + 1) S w3) (h23 : LD e' S' (-cI * (w3 + -hf)))
    (hZ3 : R.Le (R.ofQ (mq Z0)) (norm w3)) (h10 : LD (2 * j + 1) S w0) (h20 : LD e' S' (cI * (w0 + -hf)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) (hre3 : R.Eqv w3.re (R.ofQ (invSucc 3)))
    (hre0 : R.Eqv w0.re (R.ofQ (invSucc 3))) (him : R.Eqv w0.im (-w3.im)) :
    R.Le (R.abs ((Lxi (-cI) w3 h13 h23 hZ3 + -Lxi cI w0 h10 h20 hZ0).im +
      -((((w3.im + w3.im) * (lzk w3 h13.1 0).re) + -(w3.im + w3.im)) + -((w3.im + w3.im) * R.lpi))))
      (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK j * 2 + 2) + (rhoK j * 2 + 2)))) := by
  have Sh := im_shape (lgD (2 * j + 1) S w3 h13) (lgD e' S' (-cI * (w3 + -hf)) h23) w3 (lzk w3 h13.1 0) (rhoS w3 h13.1 hZ3)
    (lgD (2 * j + 1) S w0 h10) (lgD e' S' (cI * (w0 + -hf)) h20) w0 (lzk w0 h10.1 0) (rhoS w0 h10.1 hZ0) R.lpi
  -- `log |P₀| = log |P₃|`
  have hsq : R.Eqv ((w0 + ofR (R.ofQ (mq 0))).re * (w0 + ofR (R.ofQ (mq 0))).re + (w0 + ofR (R.ofQ (mq 0))).im * (w0 + ofR (R.ofQ (mq 0))).im)
      ((w3 + ofR (R.ofQ (mq 0))).re * (w3 + ofR (R.ofQ (mq 0))).re + (w3 + ofR (R.ofQ (mq 0))).im * (w3 + ofR (R.ofQ (mq 0))).im) := by
    change R.Eqv ((w0.re + R.ofQ (mq 0)) * (w0.re + R.ofQ (mq 0)) + (w0.im + R.ofQ 0) * (w0.im + R.ofQ 0))
      ((w3.re + R.ofQ (mq 0)) * (w3.re + R.ofQ (mq 0)) + (w3.im + R.ofQ 0) * (w3.im + R.ofQ 0))
    have e0 := R.add_respects (R.mul_respects (R.add_respects (R.eqv_trans hre0 (R.eqv_symm hre3)) (R.eqv_refl (R.ofQ (mq 0))))
      (R.add_respects (R.eqv_trans hre0 (R.eqv_symm hre3)) (R.eqv_refl (R.ofQ (mq 0)))))
      (R.mul_respects (R.add_respects him (R.eqv_refl (R.ofQ 0))) (R.add_respects him (R.eqv_refl (R.ofQ 0))))
    exact R.eqv_trans e0 (RE.eqv [w3.re, w3.im]
      (e1 := .add (.mul (.add (.var 0) (.const (mq 0))) (.add (.var 0) (.const (mq 0))))
        (.mul (.add (.neg (.var 1)) (.const 0)) (.add (.neg (.var 1)) (.const 0))))
      (e2 := .add (.mul (.add (.var 0) (.const (mq 0))) (.add (.var 0) (.const (mq 0))))
        (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0)))) fun v => by qringc)
  have hl : R.Eqv (lzk w0 h10.1 0).re (lzk w3 h13.1 0).re := R.mul_respects (R.eqv_refl _) (R.log_respects _ _ hsq)
  have hM : R.Eqv (((w3.im * (lzk w3 h13.1 0).re + -(w0.im * (lzk w0 h10.1 0).re)) + -(w3.im + -w0.im)) + -((w3.im + -w0.im) * R.lpi))
      ((((w3.im + w3.im) * (lzk w3 h13.1 0).re) + -(w3.im + w3.im)) + -((w3.im + w3.im) * R.lpi)) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects him hl)))
      (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects him)))) (R.neg_respects (R.mul_respects
        (R.add_respects (R.eqv_refl _) (R.neg_respects him)) (R.eqv_refl _)))) ?_
    exact RE.eqv [w3.im, (lzk w3 h13.1 0).re, R.lpi]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 1)))) (.neg (.add (.var 0) (.neg (.neg (.var 0))))))
        (.neg (.mul (.add (.var 0) (.neg (.neg (.var 0)))) (.var 2))))
      (e2 := .add (.add (.mul (.add (.var 0) (.var 0)) (.var 1)) (.neg (.add (.var 0) (.var 0)))) (.neg (.mul (.add (.var 0) (.var 0)) (.var 2))))
      fun v => by qringc
  -- the error terms
  have b1 := diff_im_bd (R.posBound_of_ge (2 * j + 1) h13.1) (R.posBound_of_ge (2 * j + 1) h10.1)
  have b2 := diff_im_bd (R.posBound_of_ge e' h23.1) (R.posBound_of_ge e' h20.1)
  have b3 : R.Le (R.abs ((w3.re + -R.ofQ qhalf) * (lzk w3 h13.1 0).im + -((w0.re + -R.ofQ qhalf) * (lzk w0 h10.1 0).im)))
      (R.piHalf + R.piHalf) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (quarter_shift_bd hre3 _ (log_im_bd _ _))
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (quarter_shift_bd hre0 _ (log_im_bd _ _))))
  have b4 : R.Le (R.abs ((rhoS w3 h13.1 hZ3).im + -(rhoS w0 h10.1 hZ0).im))
      (R.ofQ (mq (rhoK j * 2 + 2)) + R.ofQ (mq (rhoK j * 2 + 2))) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (abs_im_le _) (rhoS_bd _ _))
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (abs_im_le _) (rhoS_bd _ _))))
  have hE := R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add b1 b2)) b3)) b4)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (R.add_respects Sh (R.neg_respects (R.eqv_symm hM)))
    (RE.eqv [(((w3.im * (lzk w3 h13.1 0).re + -(w0.im * (lzk w0 h10.1 0).re)) + -(w3.im + -w0.im)) + -((w3.im + -w0.im) * R.lpi)),
      ((((lgD (2 * j + 1) S w3 h13).im + -(lgD (2 * j + 1) S w0 h10).im) +
        ((lgD e' S' (-cI * (w3 + -hf)) h23).im + -(lgD e' S' (cI * (w0 + -hf)) h20).im)) +
        ((w3.re + -R.ofQ qhalf) * (lzk w3 h13.1 0).im + -((w0.re + -R.ofQ qhalf) * (lzk w0 h10.1 0).im)) +
        ((rhoS w3 h13.1 hZ3).im + -(rhoS w0 h10.1 hZ0).im))]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc)))) (R.le_trans hE ?_)
  exact R.le_of_eqv (RE.eqv [R.piHalf + R.piHalf]
    (e1 := .add (.add (.add (.var 0) (.var 0)) (.var 0)) (.add (.const (mq (rhoK j * 2 + 2))) (.const (mq (rhoK j * 2 + 2)))))
    (e2 := .add (.mul (.const (mq 3)) (.var 0)) (.const (mq ((rhoK j * 2 + 2) + (rhoK j * 2 + 2))))) fun v => by
      generalize rhoK j * 2 + 2 = K; qringc)

theorem rot_shape (A B B' C D : Cx) : Eqv ((((A + B) + -C) + D) + -(((A + B') + -C) + D)) (B + -B') :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im, B'.re, B'.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.var 6)) (.neg (.add (.add (.add (.var 0) (.var 8)) (.neg (.var 4))) (.var 6)))))
    (e2 := (.add (.var 2) (.neg (.var 8)))) fun v => by qringc,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im, B'.re, B'.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.var 7)) (.neg (.add (.add (.add (.var 1) (.var 9)) (.neg (.var 5))) (.var 7)))))
    (e2 := (.add (.var 3) (.neg (.var 9)))) fun v => by qringc⟩

/-- **Changing the rotation at a corner costs at most `π`.** -/
theorem Lxi_rot {j S e' S' e'' S'' : Nat} {u u' w : Cx} (h1 : LD (2 * j + 1) S w) (h2 : LD e' S' (u * (w + -hf)))
    (h2' : LD e'' S'' (u' * (w + -hf))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) :
    R.Le (R.abs (Lxi u w h1 h2 hZ + -Lxi u' w h1 h2' hZ).im) (R.piHalf + R.piHalf) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (rot_shape _ _ _ _ _).2))
    (diff_im_bd (R.posBound_of_ge e' h2.1) (R.posBound_of_ge e'' h2'.1))

end Cx

end TDLean.Constructive
