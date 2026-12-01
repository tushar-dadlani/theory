/-
  TDLean.Millennium.BSD41ZeroCx10 -- **the Fricke rule `R(1/(2w)) + R(w) = Φ̂` for the Eichler integral of `32a2`
  on the whole right half-plane**, choice-free.

  On the positive real axis `x = e^{u − log√2}` (`u = log x + log√2`) the rule is `RZ41_axis_fricke`
  (the theta functional equation of `32a2`, `BSD41ZeroCx2`), since `1/(2x) = e^{−u − log√2}` (`ivZ41_real`).
  The constructive identity theorem (`fricke_of_axisZ41`, `BSD41ZeroCx8`) spreads it to the half-plane:
  **`frickeW32Z41 : FrickeZ41 (CF.aN CF.W32) aN_W32_bd PhZ41`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx8
import TDLean.Millennium.BSD41ZeroCx2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- An inverse is determined by one product: `z y = 1 ⇒ 1/z = y`. -/
theorem inv_uniqZ41 {z y : Cx} (a : Apart0 z) (h : Eqv (z * y) (ofR (R.ofQ 1))) : Eqv (inv z a) y := by
  have e1 : Eqv (inv z a) (inv z a * (z * y)) := eqv_symm (eqv_trans (mul_respects (eqv_refl _) h) (mul_one_eqv _))
  have e2 : Eqv (inv z a * (z * y)) ((z * inv z a) * y) :=
    CE.eqv [inv z a, z, y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (mul_respects (mul_inv z a) (eqv_refl _)) (one_mul_eqv' y)))

theorem ofR_mulZ41 (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by qrc⟩

/-- **`1/(2x) = e^{−u − log√2}`** for `x = e^{u − log√2}` on the real axis. -/
theorem ivZ41_real {j : Nat} {x : R} (hx : R.Le (R.ofQ (invSucc j)) x) :
    Eqv (ivZ41 j (ofR x)) (ofR (R.exp (-(R.log x (R.posBound_of_ge j hx) + c0Z41b) + -c0Z41b))) := by
  generalize hL : R.log x (R.posBound_of_ge j hx) = L
  have hxL : R.Eqv (R.exp L) x := by rw [← hL]; exact R.exp_log _ _
  have hcl : Eqv (clZ41 j (ofR x)) (ofR x) := clZ41_fix hx
  have hprod : Eqv (clZ41 j (ofR x) * ofR (R.exp (-L))) (ofR (R.ofQ 1)) := by
    refine eqv_trans (mul_respects hcl (eqv_refl _)) (eqv_trans (ofR_mulZ41 _ _) (ofR_respects' ?_))
    exact R.eqv_trans (R.mul_respects (R.eqv_symm hxL) (R.eqv_refl _)) (R.exp_mul_exp_neg _)
  have hinv := inv_uniqZ41 (apZ41 j (ofR x)) hprod
  unfold ivZ41
  refine eqv_trans (mul_respects (eqv_refl _) hinv) (eqv_trans (ofR_mulZ41 _ _) (ofR_respects' ?_))
  have e : R.Eqv (-(L + c0Z41b) + -c0Z41b) (-R.lnat 1 + -L) :=
    RE.eqv [L, R.lnat 1] (e1 := .add (.neg (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))))
        (.neg (.mul (.const (invSucc 1)) (.var 1))))
      (e2 := .add (.neg (.var 1)) (.neg (.var 0))) fun v => by qrc
  exact R.eqv_symm (R.eqv_trans (R.exp_respects e) (R.eqv_trans (R.exp_add _ _) (R.mul_respects
    (R.exp_neg_lnat 1) (R.eqv_refl _))))

/-- `x = e^{(log x + log√2) − log√2}`. -/
theorem real_expZ41 {j : Nat} {x : R} (hx : R.Le (R.ofQ (invSucc j)) x) :
    R.Eqv x (R.exp ((R.log x (R.posBound_of_ge j hx) + c0Z41b) + -c0Z41b)) :=
  R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [R.log x (R.posBound_of_ge j hx), c0Z41b]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrc)) (R.exp_log _ _))

/-- **The axis hypothesis for `32a2`.** -/
theorem axisW32Z41 : AxisZ41 aN_W32_bd PhZ41 := by
  intro x j k hj hk
  have hx : R.Le (R.ofQ (invSucc j)) x := hj
  have e1 := ivZ41_real hx
  have e2 : Eqv (ofR x) (ofR (R.exp ((R.log x (R.posBound_of_ge j hx) + c0Z41b) + -c0Z41b))) :=
    ofR_respects' (real_expZ41 hx)
  have h1 : R.Le (R.ofQ (invSucc k)) (R.exp (-(R.log x (R.posBound_of_ge j hx) + c0Z41b) + -c0Z41b)) :=
    R.le_of_le_of_eqv hk e1.1
  have h2 : R.Le (R.ofQ (invSucc j)) (R.exp ((R.log x (R.posBound_of_ge j hx) + c0Z41b) + -c0Z41b)) :=
    R.le_of_le_of_eqv hx (real_expZ41 hx)
  exact eqv_trans (add_respects (RZ41_respects _ _ k e1) (RZ41_respects _ _ j e2))
    (RZ41_axis_fricke _ k j h1 h2)

/-- **The Fricke rule for the Eichler integral of `32a2` on the right half-plane** (`z = iw`:
  `E(−1/(2z)) = −E(z) + Φ̂` on the upper half-plane). -/
theorem frickeW32Z41 : FrickeZ41 (CF.aN CF.W32) aN_W32_bd PhZ41 :=
  fricke_of_axisZ41 aN_W32_bd PhZ41 axisW32Z41

end TDLean.Millennium.BSD.MCx
