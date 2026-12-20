/-
  TDLean.Constructive.CxRH15 -- **W284–285: the Riemann hypothesis up to height 15, with the zero
  located**.

  * The certified zero `ζ(1/2 + i·t₁) = 0`, `t₁ = zeta15 ∈ [0, 15]` (`Cx.zeta_zero_15`), lies in the
    hole of W282, so **`|t₁ − 14.134724| ≤ 0.0255`** (`Cx.rho15_loc`).
  * **The zero is simple** (`Cx.rho15_simple`): `|ξ′(ρ₁)| ≥ 1/192000` (in `|Re| + |Im|`), from
    injectivity at a short real step and the derivative of `ξ`; so it has multiplicity one.
  * **RH up to height 15** (`Cx.rh_upto_15`): every `s` with `0 ≤ Re s ≤ 1`, `|Im s| ≤ 15` and
    `ξ(s) = 0` has `Re s = 1/2`, and `s` is `ρ₁ = 1/2 + i t₁` or its conjugate. So in that region `ξ`
    has exactly the two zeros `ρ₁, ρ̄₁` (as points): the box of W282 leaves only the hole, where W283
    puts every zero on the line and makes it unique; negative heights follow by `ξ(s̄) = conj ξ(s)`,
    and the height `0` is split by a rational reading of `Im s`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLine
import TDLean.Constructive.CxXi15Zero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

macro "qrz" : tactic => `(tactic| (qrc; try simp))

/-- `qrz` without `push_cast` (core `push_cast` loops on the large constants here). -/
local macro "qrzN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; (try iring); try simp))

/-- `xi_box` with the lower edge moved to `Im w ≥ −1/(N+1)` (the same proof). -/
theorem xi_box' {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 15 * invSucc 1))) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi w))) ∨
      R.Le (norm (w + -(vB bC1 + cqc uzC1))) (R.ofQ (hRC1 + etaL)) := by
  cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (mq 15 * invSucc 3))) with
  | isTrue hs =>
    have him : R.Le (R.abs (w + -vB bC0).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC0)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (by decide)) h3)
        (R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add hs (Q.le_refl _)) (by decide))))
    rcases cover0 (re_shiftB bC0 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
    · exfalso
      have hn : R.Le (norm (w + -vB bC0)) (R.ofQ rhoM) :=
        R.le_trans (R.add_le_add (re_shiftB bC0 h1 h2) him) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const 2)) (e2 := .const rhoM)
          fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
      have t : R.Le (R.ofQ (qcNrm uzC0)) (norm (w + -vB bC0) + norm ((w + -vB bC0) + -cqc uzC0)) :=
        R.le_trans (norm_cqc_ge uzC0) (R.le_of_eqv_of_le (norm_respects (trix_alg (w + -vB bC0) (cqc uzC0)))
          (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) (R.le_refl _)))))
      have t2 := R.ofQ_le_reflect (R.le_trans t (R.le_trans (R.add_le_add hn hh) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const rhoM) (.const (hRC0 + etaL))) (e2 := .const (rhoM + (hRC0 + etaL))) fun _ => Q.eqv_refl _))))
      exact absurd t2 (by decide)
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    have him : R.Le (R.abs (w + -vB bC1).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC1)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hs' (Q.le_refl _))))
        (read_lo _)) (R.le_trans h4 (R.ofQ_le (by decide)))
    rcases cover1 (re_shiftB bC1 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
    · exact Or.inr (R.le_of_eqv_of_le (norm_respects (eqv_symm (vsub_alg w _ _))) hh)

/-- **Every zero of `ξ` in the box lies in the hole.** -/
theorem zero_in_hole {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 15 * invSucc 1)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Le (norm (w + -wZc)) (R.ofQ rH) := by
  rcases xi_box' h1 h2 h3 h4 with ⟨m, hm, hle⟩ | hh
  · have h0 : Q.Le m 0 := R.ofQ_le_reflect (R.le_trans hle (R.le_of_eqv (norm_zero_eqv hz)))
    exact absurd hm (Q.not_lt_of_le h0)
  · exact hh

/-! ## The first zero -/

/-- `ρ₁/2 = 1/4 + i t₁/2`, `t₁ = zeta15`. -/
abbrev rho15 : Cx := wLine zeta15

/-- A zero of `Ξ` at height `t ∈ [0, 15]` lies in the hole. -/
theorem line_hole {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ (mq 15))) (hz : R.Eqv (RXi t) (R.ofQ 0)) :
    R.Le (norm (wLine t + -wZc)) (R.ofQ rH) := by
  refine zero_in_hole (R.ofQ_le (by decide)) (R.ofQ_le (by decide)) ?_ ?_ (eqv_trans (Xi_line t) (ofR_respects hz))
  · exact R.le_trans (R.ofQ_le (by decide : Q.Le (-invSucc rdN) 0)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun v => by qrz)) (R.mul_le_mul_ofQ (by decide) ht0))
  · exact R.le_trans (R.mul_le_mul_ofQ (by decide) ht1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 1)) (.const (mq 15))) (e2 := .const (mq 15 * invSucc 1)) fun v => by qrz))

/-- In the hole, `|t − 2 Im w_z| ≤ 2(hR + η)`. -/
theorem line_loc {t : R} (h : R.Le (norm (wLine t + -wZc)) (R.ofQ rH)) :
    R.Le (R.abs (t + -R.ofQ (mq 2 * (bC1 + uzC1.2)))) (R.ofQ (mq 2 * rH)) := by
  have hi := R.le_trans (abs_im_le _) h
  have E : R.Eqv (t + -R.ofQ (mq 2 * (bC1 + uzC1.2))) (R.ofQ (mq 2) * (wLine t + -wZc).im) :=
    RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (mq 2 * (bC1 + uzC1.2)))))
      (e2 := .mul (.const (mq 2)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.const bC1) (.const uzC1.2)))))
      fun v => by qrzN
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects E) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (by decide))) (R.eqv_refl _))))) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) hi) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const rH))
        (e2 := .const (mq 2 * rH)) fun _ => Q.eqv_refl _)))

theorem rho15_zero : Eqv (Xi rho15) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_line zeta15) (ofR_respects zeta_zero_15.2.1)

theorem rho15_hole : R.Le (norm (rho15 + -wZc)) (R.ofQ rH) :=
  line_hole zeta_zero_15.2.2.1 zeta_zero_15.2.2.2 zeta_zero_15.2.1

/-- **`|t₁ − 14.134724| ≤ 2(hR + η) ≈ 0.0255`.** -/
theorem rho15_loc : R.Le (R.abs (zeta15 + -R.ofQ (mq 2 * (bC1 + uzC1.2)))) (R.ofQ (mq 2 * rH)) :=
  line_loc rho15_hole

/-- **The first zero is simple**: `|dξ(2w)/dw| ≥ 1/96000` at `w = ρ₁/2`, i.e. `|ξ′(ρ₁)| ≥ 1/192000` (norms `|Re| + |Im|`). -/
theorem rho15_simple : R.Le (R.ofQ (invSucc 95999)) (norm (Xid rho15)) := by
  have hB : Ball (8 + 1) rho15 := ball_of_near H1.zC_ball (R.le_trans rho15_hole (R.ofQ_le (by decide)))
  have h := inj_simple H1.inj (r1 := rH) rho15_hole rho15_zero hB (j := 199) (by decide)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 95999))
    (e2 := .mul (.const (invSucc 47999)) (.const (invSucc 1))) fun v => by qrzN)) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) h) (R.le_of_eqv (RE.eqv [norm (Xid rho15)]
        (e1 := .mul (.const (invSucc 47999)) (.mul (.const (mq 48000)) (.var 0))) (e2 := .var 0) fun v => by qrzN)))

/-! ## RH up to height 15 -/

/-- The upper half: `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 15/2`. -/
theorem rh15_upper {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 15 * invSucc 1)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) ∧ Eqv w rho15 :=
  have hw := zero_in_hole h1 h2 h3 h4 hz
  ⟨hole_line hw hz, hole_unique hw rho15_hole hz rho15_zero⟩

/-- **The Riemann hypothesis up to height 15**, with `s = 2w`: every zero of `ξ` with
`0 ≤ Re s ≤ 1`, `|Im s| ≤ 15` has `Re s = 1/2` and is `ρ₁` or `ρ̄₁`. -/
theorem rh_upto_15 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-(mq 15 * invSucc 1))) w.im) (h4 : R.Le w.im (R.ofQ (mq 15 * invSucc 1)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) ∧ (Eqv w rho15 ∨ Eqv w (conj rho15)) := by
  cases (inferInstance : Decidable (Q.Le 0 (w.im.seq rdN))) with
  | isTrue hs =>
    have h3' : R.Le (R.ofQ (-invSucc rdN)) w.im :=
      R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-invSucc rdN) (0 + -invSucc rdN) by decide))
        (Q.add_le_add hs (Q.le_refl _)))) (read_lo _)
    have r := rh15_upper h1 h2 h3' h4 hz
    exact ⟨r.1, Or.inl r.2⟩
  | isFalse hs =>
    have hup : R.Le w.im (R.ofQ (invSucc rdN)) :=
      R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le hs)) (Q.le_refl _))
        (by decide)))
    have h3' : R.Le (R.ofQ (-invSucc rdN)) (conj w).im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc rdN)) (e2 := .neg (.const (invSucc rdN)))
        fun v => by qrz)) (R.neg_le_neg hup)
    have h4' : R.Le (conj w).im (R.ofQ (mq 15 * invSucc 1)) :=
      R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 15 * invSucc 1))))
        (e2 := .const (mq 15 * invSucc 1)) fun v => by qrz))
    have hz' : Eqv (Xi (conj w)) (ofR (R.ofQ 0)) :=
      eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrz⟩)
    have r := rh15_upper (w := conj w) h1 h2 h3' h4' hz'
    have cc : Eqv (conj (conj w)) w := ⟨R.eqv_refl _, RE.eqv [w.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => by qrz⟩
    exact ⟨r.1, Or.inr (eqv_trans (eqv_symm cc) (conj_resp r.2))⟩

end Cx

end TDLean.Constructive
