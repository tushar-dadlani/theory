/-
  TDLean.PureReal.CRH15 -- **H142: the Riemann hypothesis up to height 15, with the zero located and simple, with no
  axioms at all** (the parts of `TDLean.Constructive.CxRH15` the RH chain uses): the certified zero
  `ζ(1/2 + i·t₁) = 0`, `t₁ = zeta15 ∈ [0, 15]` (`C.zeta_zero_15`), lies in the hole of `C.xi_box`, so
  `|t₁ − 14.134724| ≤ 0.0255` (`C.rho15_loc`); **the zero is simple**, `|ξ′(ρ₁)| ≥ 1/192000` in `|Re| + |Im|`
  (**`C.rho15_simple`**); and **RH up to height 15** (**`C.rh_upto_15`**): every `s = 2w` with `0 ≤ Re s ≤ 1`,
  `|Im s| ≤ 15` and `ξ(s) = 0` has `Re s = 1/2` and is `ρ₁` or `ρ̄₁`.

  Guards: `TDLean/Audit/PureRealWave182.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiLine
import TDLean.PureReal.CXi15Zero

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C


/-- `xi_box` with the lower edge moved to `Im w ≥ −1/(N+1)` (the same proof). -/
theorem xi_box' {w : C} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (qn 15 * invSucc 1))) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (n1 (Xi w))) ∨
      R.Le (n1 (w + -(vB bC1 + cqc uzC1))) (R.ofQ (hRC1 + etaL)) := by
  cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (qn 15 * invSucc 3))) with
  | isTrue hs =>
    have him : R.Le (R.abs (w + -vB bC0).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC0)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (by decide)) h3)
        (R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add hs (Q.le_refl _)) (by decide))))
    rcases cover0 (re_shiftB bC0 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (n1_respects (Xi_respects (vshift_alg w _)))⟩
    · exfalso
      have hn : R.Le (n1 (w + -vB bC0)) (R.ofQ rhoM) :=
        R.le_trans (R.add_le_add (re_shiftB bC0 h1 h2) him) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const 2)) (e2 := .const rhoM)
          fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
      have t : R.Le (R.ofQ (qcNrm uzC0)) (n1 (w + -vB bC0) + n1 ((w + -vB bC0) + -cqc uzC0)) :=
        R.le_trans (norm_cqc_ge uzC0) (R.le_of_eqv_of_le (n1_respects (trix_alg (w + -vB bC0) (cqc uzC0)))
          (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) (R.le_refl _)))))
      have t2 := R.le_of_ofQ_le (R.le_trans t (R.le_trans (R.add_le_add hn hh) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const rhoM) (.const (hRC0 + etaL))) (e2 := .const (rhoM + (hRC0 + etaL))) fun _ => Q.eqv_refl' _))))
      exact absurd t2 (by decide)
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    have him : R.Le (R.abs (w + -vB bC1).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC1)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hs' (Q.le_refl _))))
        (read_lo _)) (R.le_trans h4 (R.ofQ_le (by decide)))
    rcases cover1 (re_shiftB bC1 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (n1_respects (Xi_respects (vshift_alg w _)))⟩
    · exact Or.inr (R.le_of_eqv_of_le (n1_respects (eqv_symm (vsub_alg w _ _))) hh)

/-- **Every zero of `ξ` in the box lies in the hole.** -/
theorem zero_in_hole {w : C} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (qn 15 * invSucc 1)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Le (n1 (w + -wZc)) (R.ofQ rH) := by
  rcases xi_box' h1 h2 h3 h4 with ⟨m, hm, hle⟩ | hh
  · have h0 : Q.Le m 0 := R.le_of_ofQ_le (R.le_trans hle (R.le_of_eqv (n1_zero_eqv hz)))
    exact absurd hm (Q.not_lt_of_le h0)
  · exact hh

/-! ## The first zero -/

/-- `ρ₁/2 = 1/4 + i t₁/2`, `t₁ = zeta15`. -/
abbrev rho15 : C := wLine zeta15

/-- A zero of `Ξ` at height `t ∈ [0, 15]` lies in the hole. -/
theorem rh_re1  :
    Q.Eqv ((invSucc 1) * (qn 15)) (qn 15 * invSucc 1) := by pring

theorem line_hole {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ (qn 15))) (hz : R.Eqv (RXi t) (R.ofQ 0)) :
    R.Le (n1 (wLine t + -wZc)) (R.ofQ rH) := by
  refine zero_in_hole (R.ofQ_le (by decide)) (R.ofQ_le (by decide)) ?_ ?_ (eqv_trans (Xi_line t) (ofR_respects hz))
  · exact R.le_trans (R.ofQ_le (by decide : Q.Le (-invSucc rdN) 0)) (R.le_trans (R.le_of_eqv (RE.eqvQ []
      (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) (by decide +kernel))) (R.mul_le_mul_ofQ (by decide) ht0))
  · exact R.le_trans (R.mul_le_mul_ofQ (by decide) ht1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 1)) (.const (qn 15))) (e2 := .const (qn 15 * invSucc 1)) fun v => rh_re1 ))

/-- In the hole, `|t − 2 Im w_z| ≤ 2(hR + η)`. -/
theorem rh_re2 (v0 : Q) :
    Q.Eqv ((v0) + (-(qn 2 * (bC1 + uzC1.2)))) ((qn 2) * (((invSucc 1) * (v0)) + (-((bC1) + (uzC1.2))))) := by pring

theorem line_loc {t : R} (h : R.Le (n1 (wLine t + -wZc)) (R.ofQ rH)) :
    R.Le (R.abs (t + -R.ofQ (qn 2 * (bC1 + uzC1.2)))) (R.ofQ (qn 2 * rH)) := by
  have hi := R.le_trans (abs_im_le _) h
  have E : R.Eqv (t + -R.ofQ (qn 2 * (bC1 + uzC1.2))) (R.ofQ (qn 2) * (wLine t + -wZc).im) :=
    RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (qn 2 * (bC1 + uzC1.2)))))
      (e2 := .mul (.const (qn 2)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.const bC1) (.const uzC1.2)))))
      fun v => rh_re2 (v 0)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects E) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (by decide))) (R.eqv_refl _))))) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) hi) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const rH))
        (e2 := .const (qn 2 * rH)) fun _ => Q.eqv_refl' _)))

theorem rho15_zero : Eqv (Xi rho15) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_line zeta15) (ofR_respects zeta_zero_15.2.1)

theorem rho15_hole : R.Le (n1 (rho15 + -wZc)) (R.ofQ rH) :=
  line_hole zeta_zero_15.2.2.1 zeta_zero_15.2.2.2 zeta_zero_15.2.1

/-- **`|t₁ − 14.134724| ≤ 2(hR + η) ≈ 0.0255`.** -/
theorem rho15_loc : R.Le (R.abs (zeta15 + -R.ofQ (qn 2 * (bC1 + uzC1.2)))) (R.ofQ (qn 2 * rH)) :=
  line_loc rho15_hole

/-- **The first zero is simple**: `|dξ(2w)/dw| ≥ 1/96000` at `w = ρ₁/2`, i.e. `|ξ′(ρ₁)| ≥ 1/192000` (norms `|Re| + |Im|`). -/
theorem rh_re3 (v0 : Q) :
    Q.Eqv ((invSucc 47999) * ((qn 48000) * (v0))) (v0) := by pring

theorem rho15_simple : R.Le (R.ofQ (invSucc 95999)) (n1 (Xid rho15)) := by
  have hB : Ball (8 + 1) rho15 := ball_of_near H1.zC_ball (R.le_trans rho15_hole (R.ofQ_le (by decide)))
  have h := inj_simple H1.inj (r1 := rH) rho15_hole rho15_zero hB (j := 199) (by decide)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (invSucc 95999))
    (e2 := .mul (.const (invSucc 47999)) (.const (invSucc 1))) (by decide +kernel))) (R.le_trans
      (R.mul_le_mul_ofQ (by decide) h) (R.le_of_eqv (RE.eqv [n1 (Xid rho15)]
        (e1 := .mul (.const (invSucc 47999)) (.mul (.const (qn 48000)) (.var 0))) (e2 := .var 0) fun v => rh_re3 (v 0))))

/-! ## RH up to height 15 -/

/-- The upper half: `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 15/2`. -/
theorem rh15_upper {w : C} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (qn 15 * invSucc 1)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) ∧ Eqv w rho15 :=
  have hw := zero_in_hole h1 h2 h3 h4 hz
  ⟨hole_line hw hz, hole_unique hw rho15_hole hz rho15_zero⟩

/-- **The Riemann hypothesis up to height 15**, with `s = 2w`: every zero of `ξ` with
`0 ≤ Re s ≤ 1`, `|Im s| ≤ 15` has `Re s = 1/2` and is `ρ₁` or `ρ̄₁`. -/
theorem rh_re4  :
    Q.Eqv (-invSucc rdN) (-(invSucc rdN)) := by pring

theorem rh_re5  :
    Q.Eqv (-(-(qn 15 * invSucc 1))) (qn 15 * invSucc 1) := by pring

theorem rh_upto_15 {w : C} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-(qn 15 * invSucc 1))) w.im) (h4 : R.Le w.im (R.ofQ (qn 15 * invSucc 1)))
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
        fun v => rh_re4 )) (R.neg_le_neg hup)
    have h4' : R.Le (conj w).im (R.ofQ (qn 15 * invSucc 1)) :=
      R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(qn 15 * invSucc 1))))
        (e2 := .const (qn 15 * invSucc 1)) fun v => rh_re5 ))
    have hz' : Eqv (Xi (conj w)) (ofR (R.ofQ 0)) :=
      eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
        ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩)
    have r := rh15_upper (w := conj w) h1 h2 h3' h4' hz'
    have cc : Eqv (conj (conj w)) w := ⟨R.eqv_refl _, RE.eqvQ [w.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      (by decide +kernel)⟩
    exact ⟨r.1, Or.inr (eqv_trans (eqv_symm cc) (conj_resp r.2))⟩

end C

end TDLean.PureReal
