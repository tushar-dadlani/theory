/-
  TDLean.Constructive.CxRH29 -- **W566: the Riemann hypothesis up to height 29.25, with three zeros
  located**.

  * The certified zero `ζ(1/2 + i·t₃) = 0`, `t₃ = zeta25 ∈ [24.91, 25.11]`, lies in the third hole of W566,
    so **`|t₃ − 25.0109| ≤ 2(hR₃ + η)`** (`Cx.rho25_loc`), and it is **simple** (`Cx.rho25_simple`).
  * **RH up to height 29.25** (`Cx.rh_upto_29`): every `s` with `0 ≤ Re s ≤ 1`, `|Im s| ≤ 117/4` and
    `ξ(s) = 0` has `Re s = 1/2`, and `s` is one of `ρ₁, ρ̄₁, ρ₂, ρ̄₂, ρ₃, ρ̄₃`: the box of W566 leaves only
    the three holes, where the certificates `H1`, `H2c`, `H3c` put every zero on the line and make it unique.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLine3
import TDLean.Constructive.CxXi25Zero
import TDLean.Constructive.CxRH22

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


/-- `ρ₃/2 = 1/4 + i t₃/2`, `t₃ = zeta25`. -/
abbrev rho25 : Cx := wLine zeta25

theorem rho25_zero : Eqv (Xi rho25) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_line zeta25) (ofR_respects zeta_zero_25.2.1)

theorem rho25_im_lo : R.Le (R.ofQ (invSucc 1 * (mq 2491 * invSucc 99))) rho25.im :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * (mq 2491 * invSucc 99)))
    (e2 := .mul (.const (invSucc 1)) (.const (mq 2491 * invSucc 99))) fun _ => Q.eqv_refl _))
    (R.mul_le_mul_ofQ (by decide) zeta_zero_25.2.2.1)

theorem rho25_im_hi : R.Le rho25.im (R.ofQ (invSucc 1 * (mq 2511 * invSucc 99))) :=
  R.le_trans (R.mul_le_mul_ofQ (by decide) zeta_zero_25.2.2.2) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (invSucc 1)) (.const (mq 2511 * invSucc 99))) (e2 := .const (invSucc 1 * (mq 2511 * invSucc 99)))
    fun _ => Q.eqv_refl _))

/-- A zero too high for a hole: `Im w ≥ L > rH' + Im(hole centre)` excludes it. -/
theorem not_in_hole {w V : Cx} {rH' L : Q} (hh : R.Le (norm (w + -V)) (R.ofQ rH')) (hw : R.Le (R.ofQ L) w.im)
    {bV uV : Q} (hV : R.Eqv V.im (R.ofQ (bV + uV))) (hL : ¬ Q.Le L (rH' + (bV + uV))) : False := by
  have hi : R.Le (w + -V).im (R.ofQ rH') := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le _) hh)
  have hi' : R.Le w.im (R.ofQ (rH' + (bV + uV))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [w.im, V.im] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrc)) ?_
    exact R.le_trans (R.add_le_add hi (R.le_of_eqv hV)) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
  exact absurd (R.ofQ_le_reflect (R.le_trans hw hi')) hL

/-- **The third zero lies in the third hole** (the first two holes are too low). -/
theorem rho25_hole : R.Le (norm (rho25 + -wZc3)) (R.ofQ rH3) := by
  have h3 : R.Le (R.ofQ (-invSucc rdN)) rho25.im := R.le_trans (R.ofQ_le (by decide)) rho25_im_lo
  have h4 : R.Le rho25.im (R.ofQ (mq 117 * invSucc 7)) := R.le_trans rho25_im_hi (R.ofQ_le (by decide))
  rcases zero_in_hole29 (R.ofQ_le (by decide)) (R.ofQ_le (by decide)) h3 h4 rho25_zero with hh | hh | hh
  · exact absurd (not_in_hole hh rho25_im_lo (bV := bC1) (uV := uzC1.2) (R.eqv_refl _) (by decide)) id
  · exact absurd (not_in_hole hh rho25_im_lo (bV := bC2) (uV := uzC2.2) (R.eqv_refl _) (by unfold bC2; decide)) id
  · exact hh

/-- In the third hole, `|t − 2 Im w_z₃| ≤ 2(hR₃ + η)`. -/
theorem line_loc3 {t : R} (h : R.Le (norm (wLine t + -wZc3)) (R.ofQ rH3)) :
    R.Le (R.abs (t + -R.ofQ (mq 2 * (bC3 + uzC3.2)))) (R.ofQ (mq 2 * rH3)) := by
  have hi := R.le_trans (abs_im_le _) h
  have E : R.Eqv (t + -R.ofQ (mq 2 * (bC3 + uzC3.2))) (R.ofQ (mq 2) * (wLine t + -wZc3).im) :=
    RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (mq 2 * (bC3 + uzC3.2)))))
      (e2 := .mul (.const (mq 2)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.const bC3) (.const uzC3.2)))))
      fun v => by qrzN
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects E) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (by decide))) (R.eqv_refl _))))) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) hi) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const rH3))
        (e2 := .const (mq 2 * rH3)) fun _ => Q.eqv_refl _)))

/-- **`|t₃ − 25.0109| ≤ 2(hR₃ + η)`.** -/
theorem rho25_loc : R.Le (R.abs (zeta25 + -R.ofQ (mq 2 * (bC3 + uzC3.2)))) (R.ofQ (mq 2 * rH3)) :=
  line_loc3 rho25_hole

/-- **The third zero is simple**: `|dξ(2w)/dw| ≥ 1/(2K₃)` at `w = ρ₃/2`. -/
theorem rho25_simple : R.Le (R.ofQ (invSucc (2 * KF3 - 1))) (norm (Xid rho25)) := by
  have hB : Ball (13 + 1) rho25 := ball_of_near H3c.zC_ball (R.le_trans rho25_hole (R.ofQ_le (by decide)))
  have h := inj_simple H3c.inj (r1 := rH3) rho25_hole rho25_zero hB (j := 199) (by decide)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * KF3 - 1)))
    (e2 := .mul (.const (invSucc (KF3 - 1))) (.const (invSucc 1)))
      fun _ => show Q.Eqv (invSucc (2 * KF3 - 1)) (invSucc (KF3 - 1) * invSucc 1) by decide)) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) h) (R.le_of_eqv (RE.eqv [norm (Xid rho25)]
        (e1 := .mul (.const (invSucc (KF3 - 1))) (.mul (.const (mq KF3)) (.var 0))) (e2 := .var 0) fun v => by qrzN; rw [Int.mul_assoc, Int.mul_left_comm])))

/-! ## RH up to height 29.25 -/

/-- The upper half: `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 117/8`. -/
theorem rh29_upper {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 117 * invSucc 7)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) ∧ (Eqv w rho15 ∨ Eqv w rho22 ∨ Eqv w rho25) := by
  rcases zero_in_hole29 h1 h2 h3 h4 hz with hw | hw | hw
  · exact ⟨hole_line hw hz, Or.inl (hole_unique hw rho15_hole hz rho15_zero)⟩
  · exact ⟨hole2_line hw hz, Or.inr (Or.inl (hole2_unique hw rho22_hole hz rho22_zero))⟩
  · exact ⟨hole3_line hw hz, Or.inr (Or.inr (hole3_unique hw rho25_hole hz rho25_zero))⟩

/-- **The Riemann hypothesis up to height 29.25**, with `s = 2w`: every zero of `ξ` with
`0 ≤ Re s ≤ 1`, `|Im s| ≤ 29.25` has `Re s = 1/2` and is one of `ρ₁, ρ̄₁, ρ₂, ρ̄₂, ρ₃, ρ̄₃`. -/
theorem rh_upto_29 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-(mq 117 * invSucc 7))) w.im) (h4 : R.Le w.im (R.ofQ (mq 117 * invSucc 7)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) ∧
      (Eqv w rho15 ∨ Eqv w (conj rho15) ∨ Eqv w rho22 ∨ Eqv w (conj rho22) ∨ Eqv w rho25 ∨ Eqv w (conj rho25)) := by
  cases (inferInstance : Decidable (Q.Le 0 (w.im.seq rdN))) with
  | isTrue hs =>
    have h3' : R.Le (R.ofQ (-invSucc rdN)) w.im :=
      R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-invSucc rdN) (0 + -invSucc rdN) by decide))
        (Q.add_le_add hs (Q.le_refl _)))) (read_lo _)
    have r := rh29_upper h1 h2 h3' h4 hz
    rcases r.2 with e | e | e
    · exact ⟨r.1, Or.inl e⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inl e))⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
  | isFalse hs =>
    have hup : R.Le w.im (R.ofQ (invSucc rdN)) :=
      R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le hs)) (Q.le_refl _))
        (by decide)))
    have h3' : R.Le (R.ofQ (-invSucc rdN)) (conj w).im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc rdN)) (e2 := .neg (.const (invSucc rdN)))
        fun v => by qrz)) (R.neg_le_neg hup)
    have h4' : R.Le (conj w).im (R.ofQ (mq 117 * invSucc 7)) :=
      R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 117 * invSucc 7))))
        (e2 := .const (mq 117 * invSucc 7)) fun v => by qrz))
    have hz' : Eqv (Xi (conj w)) (ofR (R.ofQ 0)) :=
      eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrz⟩)
    have r := rh29_upper (w := conj w) h1 h2 h3' h4' hz'
    have cc : Eqv (conj (conj w)) w := ⟨R.eqv_refl _, RE.eqv [w.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => by qrz⟩
    rcases r.2 with e | e | e
    · exact ⟨r.1, Or.inr (Or.inl (eqv_trans (eqv_symm cc) (conj_resp e)))⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inr (Or.inl (eqv_trans (eqv_symm cc) (conj_resp e)))))⟩
    · exact ⟨r.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eqv_trans (eqv_symm cc) (conj_resp e))))))⟩

end Cx

end TDLean.Constructive
