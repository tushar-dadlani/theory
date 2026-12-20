/-
  TDLean.Constructive.CxRH22 -- **W565: the Riemann hypothesis up to height 22.5, with both zeros
  located**.

  * The certified zero `ζ(1/2 + i·t₂) = 0`, `t₂ = zeta22 ∈ [21, 21.1]`, lies in the second hole of W565,
    so **`|t₂ − 21.02204| ≤ 2(hR₂ + η)`** (`Cx.rho22_loc`), and it is **simple** (`Cx.rho22_simple`).
  * **RH up to height 22.5** (`Cx.rh_upto_22`): every `s` with `0 ≤ Re s ≤ 1`, `|Im s| ≤ 22.5` and
    `ξ(s) = 0` has `Re s = 1/2`, and `s` is one of `ρ₁, ρ̄₁, ρ₂, ρ̄₂`: the box of W565 leaves only the two
    holes, where the certificates `H1`, `H2c` put every zero on the line and make it unique.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLine2
import TDLean.Constructive.CxXi22Zero
import TDLean.Constructive.CxRH15

namespace TDLean.Constructive


open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `qrc` without `push_cast` (core `push_cast` loops on the large constants here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))

/-- `qrz` without `push_cast`. -/
local macro "qrzN" : tactic => `(tactic| (qrcN; try simp))


/-- `ρ₂/2 = 1/4 + i t₂/2`, `t₂ = zeta22`. -/
abbrev rho22 : Cx := wLine zeta22

theorem rho22_zero : Eqv (Xi rho22) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_line zeta22) (ofR_respects zeta_zero_22.2.1)

theorem rho22_im_lo : R.Le (R.ofQ (invSucc 1 * mq 21)) rho22.im :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * mq 21)) (e2 := .mul (.const (invSucc 1)) (.const (mq 21)))
    fun _ => Q.eqv_refl _)) (R.mul_le_mul_ofQ (by decide) zeta_zero_22.2.2.1)

theorem rho22_im_hi : R.Le rho22.im (R.ofQ (invSucc 1 * (mq 211 * invSucc 9))) :=
  R.le_trans (R.mul_le_mul_ofQ (by decide) zeta_zero_22.2.2.2) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (invSucc 1)) (.const (mq 211 * invSucc 9))) (e2 := .const (invSucc 1 * (mq 211 * invSucc 9)))
    fun _ => Q.eqv_refl _))

/-- **The second zero lies in the second hole** (the first hole is too low). -/
theorem rho22_hole : R.Le (norm (rho22 + -wZc2)) (R.ofQ rH2) := by
  have h3 : R.Le (R.ofQ (-invSucc rdN)) rho22.im := R.le_trans (R.ofQ_le (by decide)) rho22_im_lo
  have h4 : R.Le rho22.im (R.ofQ (mq 45 * invSucc 3)) := R.le_trans rho22_im_hi (R.ofQ_le (by decide))
  rcases zero_in_hole22 (R.ofQ_le (by decide)) (R.ofQ_le (by decide)) h3 (R.le_trans h4 (R.ofQ_le (by decide)))
    rho22_zero with hh | hh
  · exfalso
    have hi : R.Le (rho22 + -wZc).im (R.ofQ rH) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le _) hh)
    have hi' : R.Le rho22.im (R.ofQ (rH + (bC1 + uzC1.2))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [rho22.im] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.add (.const bC1) (.const uzC1.2)))) (.add (.const bC1) (.const uzC1.2)))
        fun v => by qrcN)) (R.le_trans (R.add_le_add hi (R.le_refl _)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const rH) (.add (.const bC1) (.const uzC1.2))) (e2 := .const (rH + (bC1 + uzC1.2)))
          fun _ => Q.eqv_refl _)))
    exact absurd (R.ofQ_le_reflect (R.le_trans rho22_im_lo hi')) (by decide)
  · exact hh

/-- In the second hole, `|t − 2 Im w_z₂| ≤ 2(hR₂ + η)`. -/
theorem line_loc2 {t : R} (h : R.Le (norm (wLine t + -wZc2)) (R.ofQ rH2)) :
    R.Le (R.abs (t + -R.ofQ (mq 2 * (bC2 + uzC2.2)))) (R.ofQ (mq 2 * rH2)) := by
  have hi := R.le_trans (abs_im_le _) h
  have E : R.Eqv (t + -R.ofQ (mq 2 * (bC2 + uzC2.2))) (R.ofQ (mq 2) * (wLine t + -wZc2).im) :=
    RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (mq 2 * (bC2 + uzC2.2)))))
      (e2 := .mul (.const (mq 2)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.const bC2) (.const uzC2.2)))))
      fun v => by qrzN
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects E) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (by decide))) (R.eqv_refl _))))) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) hi) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const rH2))
        (e2 := .const (mq 2 * rH2)) fun _ => Q.eqv_refl _)))

/-- **`|t₂ − 21.02204| ≤ 2(hR₂ + η)`.** -/
theorem rho22_loc : R.Le (R.abs (zeta22 + -R.ofQ (mq 2 * (bC2 + uzC2.2)))) (R.ofQ (mq 2 * rH2)) :=
  line_loc2 rho22_hole

/-- **The second zero is simple**: `|dξ(2w)/dw| ≥ 1/(2K₂)` at `w = ρ₂/2`. -/
theorem rho22_simple : R.Le (R.ofQ (invSucc (2 * KF2 - 1))) (norm (Xid rho22)) := by
  have hB : Ball (11 + 1) rho22 := ball_of_near H2c.zC_ball (R.le_trans rho22_hole (R.ofQ_le (by decide)))
  have h := inj_simple H2c.inj (r1 := rH2) rho22_hole rho22_zero hB (j := 199) (by decide)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * KF2 - 1)))
    (e2 := .mul (.const (invSucc (KF2 - 1))) (.const (invSucc 1)))
    fun _ => show Q.Eqv (invSucc (2 * KF2 - 1)) (invSucc (KF2 - 1) * invSucc 1) by decide)) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) h) (R.le_of_eqv (RE.eqv [norm (Xid rho22)]
        (e1 := .mul (.const (invSucc (KF2 - 1))) (.mul (.const (mq KF2)) (.var 0))) (e2 := .var 0) fun v => by qrzN; rw [Int.mul_assoc, Int.mul_left_comm])))

/-! ## RH up to height 22.5 -/

/-- The upper half: `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 45/4`. -/
theorem rh22_upper {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 45 * invSucc 3)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) ∧ (Eqv w rho15 ∨ Eqv w rho22) := by
  rcases zero_in_hole22 h1 h2 h3 (R.le_trans h4 (R.ofQ_le (by decide))) hz with hw | hw
  · exact ⟨hole_line hw hz, Or.inl (hole_unique hw rho15_hole hz rho15_zero)⟩
  · exact ⟨hole2_line hw hz, Or.inr (hole2_unique hw rho22_hole hz rho22_zero)⟩

/-- **The Riemann hypothesis up to height 22.5**, with `s = 2w`: every zero of `ξ` with
`0 ≤ Re s ≤ 1`, `|Im s| ≤ 22.5` has `Re s = 1/2` and is one of `ρ₁, ρ̄₁, ρ₂, ρ̄₂`. -/
theorem rh_upto_22 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-(mq 45 * invSucc 3))) w.im) (h4 : R.Le w.im (R.ofQ (mq 45 * invSucc 3)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) ∧
      (Eqv w rho15 ∨ Eqv w (conj rho15) ∨ Eqv w rho22 ∨ Eqv w (conj rho22)) := by
  cases (inferInstance : Decidable (Q.Le 0 (w.im.seq rdN))) with
  | isTrue hs =>
    have h3' : R.Le (R.ofQ (-invSucc rdN)) w.im :=
      R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-invSucc rdN) (0 + -invSucc rdN) by decide))
        (Q.add_le_add hs (Q.le_refl _)))) (read_lo _)
    have r := rh22_upper h1 h2 h3' h4 hz
    rcases r.2 with e | e
    · exact ⟨r.1, Or.inl e⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inl e))⟩
  | isFalse hs =>
    have hup : R.Le w.im (R.ofQ (invSucc rdN)) :=
      R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le hs)) (Q.le_refl _))
        (by decide)))
    have h3' : R.Le (R.ofQ (-invSucc rdN)) (conj w).im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc rdN)) (e2 := .neg (.const (invSucc rdN)))
        fun v => by qrz)) (R.neg_le_neg hup)
    have h4' : R.Le (conj w).im (R.ofQ (mq 45 * invSucc 3)) :=
      R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 45 * invSucc 3))))
        (e2 := .const (mq 45 * invSucc 3)) fun v => by qrz))
    have hz' : Eqv (Xi (conj w)) (ofR (R.ofQ 0)) :=
      eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrz⟩)
    have r := rh22_upper (w := conj w) h1 h2 h3' h4' hz'
    have cc : Eqv (conj (conj w)) w := ⟨R.eqv_refl _, RE.eqv [w.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => by qrz⟩
    rcases r.2 with e | e
    · exact ⟨r.1, Or.inr (Or.inl (eqv_trans (eqv_symm cc) (conj_resp e)))⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inr (eqv_trans (eqv_symm cc) (conj_resp e))))⟩

end Cx

end TDLean.Constructive
