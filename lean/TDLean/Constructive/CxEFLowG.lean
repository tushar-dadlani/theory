/-
  TDLean.Constructive.CxEFLowG -- **EF7c-b: `G = (s−1)ζ` bounded below near the real axis**.

  From the uniform certificate bound `‖ξ(w)‖ ≥ 1/10` on `0 ≤ Re w ≤ 1/2`, `|Im w| ≤ 31/8` (`Cx.xi_low0`, and its
  conjugate, `Cx.xi_low_sym`): `ξ(w) = w·Γ(w)·π^{−w}·G(2w)` and `w·Γ(w) = Γ(w+1)` is bounded by the series bound for
  `Γ` on `Re ≥ 1` (`Cx.xi_G_low`). So **`|G(s)|` is bounded below for `0 < Re s ≤ 1 − ε`, `|Im s| ≤ 31/4`**, with a
  constant independent of how close `Re s` is to `0` (`Cx.G_low_cert`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiMin0
import TDLean.Constructive.CxEFStackZ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem xg_alg (w E Gm Z : Cx) : Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * ((E * Gm) * Z)) ((w * Gm) * (E * ((w + w + -ofR (R.ofQ 1)) * Z))) :=
  ⟨RE.eqv [(w).re, (w).im, (E).re, (E).im, (Gm).re, (Gm).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7))))) (.neg (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 7)) (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 6))))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 7)) (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 6)))) (.mul (.var 3) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 7))))))))))
      fun v => by qrpr,
   RE.eqv [(w).re, (w).im, (E).re, (E).im, (Gm).re, (Gm).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))) (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 7)) (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 6)))) (.mul (.var 3) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 7))))))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 7)) (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.var 6)))))))))
      fun v => by qrpr⟩

theorem xvb_alg (vB0 w : Cx) : Eqv (vB0 + (w + -vB0)) (w) :=
  ⟨RE.eqv [(vB0).re, (vB0).im, (w).re, (w).im]
      (e1 := (.add (.var 0) (.add (.var 2) (.neg (.var 0)))))
      (e2 := (.var 2))
      fun v => by qr2,
   RE.eqv [(vB0).re, (vB0).im, (w).re, (w).im]
      (e1 := (.add (.var 1) (.add (.var 3) (.neg (.var 1)))))
      (e2 := (.var 3))
      fun v => by qr2⟩


/-- `31/8`. -/
abbrev q318 : Q := ⟨31, 8, by decide⟩

theorem xi_low_up {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ (invSucc 1)))
    (hi1 : R.Le (R.ofQ (-invSucc 7)) w.im) (hi2 : R.Le w.im (R.ofQ q318)) :
    R.Le (R.ofQ (invSucc 9)) (norm (Xi w)) := by
  have hre : R.Le (R.abs (w + -vB bC0).re) (R.ofQ (invSucc 3)) :=
    abs_subq_le (u := w.re) (c := invSucc 3) h0 h1 (by decide) (by decide)
  have him : R.Le (R.abs (w + -vB bC0).im) (R.ofQ 2) :=
    abs_subq_le (u := w.im) (c := bC0) hi1 hi2 (by unfold bC0; decide) (by unfold bC0; decide)
  exact R.le_of_le_of_eqv (xi_low0 hre him) (norm_respects (Xi_respects (xvb_alg (vB bC0) w)))

/-- **`‖ξ(w)‖ ≥ 1/10`** on `0 ≤ Re w ≤ 1/2`, `|Im w| ≤ 31/8`. -/
theorem xi_low_sym {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ (invSucc 1)))
    (hi : R.Le (R.abs w.im) (R.ofQ q318)) : R.Le (R.ofQ (invSucc 9)) (norm (Xi w)) := by
  have hi2 : R.Le w.im (R.ofQ q318) := R.le_trans (R.le_abs_self' _) hi
  have hi1 : R.Le (-R.ofQ q318) w.im := R.le_trans (R.neg_le_neg hi) (R.neg_abs_le_self' _)
  refine R.le_cases w.im (fun hn => ?_) (fun hp => ?_)
  · have c := xi_low_up (w := conj w) h0 h1 (R.le_trans (R.ofQ_le (by decide)) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by show Q.Eqv 0 (-0); decide)) (R.neg_le_neg hn)))
      (R.le_trans (R.neg_le_neg hi1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const q318))) (e2 := .const q318)
        fun _ => by show Q.Eqv (-(-q318)) q318; decide)))
    exact R.le_of_le_of_eqv c (R.eqv_trans (norm_respects (eqv_symm (cj_Xi w))) (cj_norm _))
  · exact xi_low_up h0 h1 (R.le_trans (R.ofQ_le (by decide)) hp) hi2

theorem halfsq_eqv (c : Nat) :
    R.Eqv (R.ofQ (invSucc (2 * ((c + 1) * (c + 1)) - 1))) (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c))) := by
  have hD : 1 ≤ 2 * ((c + 1) * (c + 1)) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine RE.eqv [] (e1 := .const (invSucc (2 * ((c + 1) * (c + 1)) - 1)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc c)) (.const (invSucc c)))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc]; push_cast
  rw [Int.natCast_sub hD]; push_cast; iring

/-- The constant of `Cx.xi_G_low`. -/
abbrev CGX (S c : Nat) : Nat := GamB 0 (S + 1) * GamB 0 (S + 1) * (2 * ((c + 1) * (c + 1))) - 1

/-- **`|G(2w)| ≥ 1/(CGX+1)` from `‖ξ(w)‖ ≥ 1/(c+1)`**, through `w·Γ(w) = Γ(w+1)`. -/
theorem xi_G_low {j S k c : Nat} {w : Cx} (hw : FD j S k w) (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi w))) :
    R.Le (R.ofQ (invSucc (CGX S c))) (norm ((w + w + -ofR (R.ofQ 1)) *
      zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) := by
  have st := Xi_strip hw
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hw.1
  have hs1 : ZStrip j (w + ofR (R.ofQ 1)) := R.le_trans hw.1 (le_add_nn (R.ofQ_le (by unfold Q.Le; decide)))
  have hS1 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) := bd_add hw.2.1 norm_one_le
  have h01 : ZStrip 0 (w + ofR (R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 0) (.const 1))
      fun _ => by show Q.Eqv (invSucc 0) (0 + 1); decide)) (R.add_le_add h0 (R.le_refl _))
  have g1 := Gam_succ hw.1 hw.2.1 hs1 hS1
  have g2 := Gam_resp (eqv_refl (w + ofR (R.ofQ 1))) hs1 hS1 h01 hS1
  have hWG : R.Le (norm (w * Gam j S w hw.1 hw.2.1)) (R.ofQ (mq (GamB 0 (S + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm g1) g2)) (Gam_le h01 hS1)
  have hE := exp_lpi_up h0
  have e := eqv_trans st (xg_alg w _ _ _)
  have hGB : 1 ≤ GamB 0 (S + 1) := by unfold GamB; omega
  unfold CGX
  generalize (w + w + -ofR (R.ofQ 1)) * zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2
    ⟨k, (FD_cdom hw).2⟩ = Z at e ⊢
  generalize w * Gam j S w (FD_gd hw).1 (FD_gd hw).2 = W at e hWG
  generalize exp (-(w * ofR R.lpi)) = E at e hE
  generalize GamB 0 (S + 1) = B at hWG hGB ⊢
  have ic : R.Le (R.ofQ 0) (R.ofQ (invSucc c)) := R.ofQ_le (invSucc_nonneg c)
  have low : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c))) (normSq (Xi w)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hX hX (norm_nonneg _) ic))
      (normSq_ge_half _)
  have eN : R.Eqv (normSq (Xi w)) (normSq W * (normSq E * normSq Z)) :=
    R.eqv_trans (normSq_respects e) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))
  have up : R.Le (normSq W * (normSq E * normSq Z)) ((R.ofQ (mq B) * R.ofQ (mq B)) * (R.ofQ 1 * normSq Z)) :=
    rmul_le2 (normSq_le_of_norm hWG) (R.mul_le_mul_nonneg hE (normSq_nonneg' _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (normSq_nonneg' _) (normSq_nonneg' _))
  have hP : 1 ≤ 2 * ((c + 1) * (c + 1)) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have h1 : R.Le (R.ofQ (invSucc (2 * ((c + 1) * (c + 1)) - 1))) (R.ofQ (mq (B * B)) * normSq Z) :=
    R.le_trans (R.le_of_eqv (halfsq_eqv c)) (R.le_trans low (R.le_trans (R.le_of_eqv eN) (R.le_trans up
      (R.le_of_eqv (RE.eqv [normSq Z] (e1 := .mul (.mul (.const (mq B)) (.const (mq B))) (.mul (.const 1) (.var 0)))
        (e2 := .mul (.const (mq (B * B))) (.var 0)) fun v => by qringc)))))
  exact norm_ge_of_normSq (inv_div (Nat.mul_pos hGB hGB) hP h1)


/-- `‖½z‖ ≥ e/2` from `|Re z| ≥ e`. -/
theorem half_re_ge {z : Cx} {e : Q} (h : R.Le (R.ofQ e) (R.abs z.re)) :
    R.Le (R.ofQ (invSucc 1 * e)) (norm (hf * z)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ z)
    (R.mul_respects (R.abs_of_nonneg h0) (R.eqv_refl _)))))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * e)) (e2 := .mul (.const (invSucc 1)) (.const e))
    fun _ => Q.eqv_refl _)) (R.mul_le_mul_left' h0 (R.le_trans h (abs_re_le z)))

/-- `|Re(s − 1)| ≥ e` from `Re s ≤ 1 − e`. -/
theorem sub1_re_ge {s : Cx} {e : Q} (h : R.Le s.re (R.ofQ (1 + -e))) : R.Le (R.ofQ e) (R.abs (s + -ofR (R.ofQ 1)).re) := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.add_le_add h (R.le_refl (-R.ofQ 1))))
  exact RE.eqv [] (e1 := .const e) (e2 := .neg (.add (.const (1 + -e)) (.neg (.const 1)))) fun v => by qrpr

/-- **`|1 + (s−1)η(s)| ≥ 1/(CGX+1)` on `0 < Re s ≤ 1 − 1/(E+1)`, `|Im s| ≤ 7`**, from the certificate. -/
theorem G_low_cert {j S E : Nat} {s : Cx} (hj : R.Le (R.ofQ (invSucc j)) s.re)
    (hre : R.Le s.re (R.ofQ (1 + -invSucc E))) (him : R.Le (R.abs s.im) (R.ofQ (mq 7)))
    (hS : R.Le (norm s) (R.ofQ (mq S))) {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (CGX S 9))) (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j' S' s hs' hS')) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ewi : R.Eqv (hf * s).im (R.ofQ (invSucc 1) * s.im) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrpr
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hj
  have hw1 : ZStrip (2 * j + 1) (hf * s) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc j))) fun v => by qrpr))
      (R.le_trans (R.mul_le_mul_left' h0 hj) (R.le_of_eqv (R.eqv_symm ewr)))
  have hw2 : R.Le (norm (hf * s)) (R.ofQ (mq S)) := by
    have h := R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_hf_le hS (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg s))) (R.le_of_eqv (mq_mul 1 S))
    rwa [Nat.one_mul] at h
  have hd : R.Le (R.ofQ (invSucc 1 * invSucc E)) (norm (hf * s + -hf)) :=
    R.le_of_le_of_eqv (half_re_ge (z := s + -ofR (R.ofQ 1)) (sub1_re_ge hre)) (norm_respects (eqv_symm (rf_wsub_alg s)))
  have hw3 : R.Le (R.ofQ (invSucc (2 * E + 1))) (norm (hf * s + -hf)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * E + 1)))
      (e2 := .const (invSucc 1 * invSucc E)) fun v => by qrpr)) hd
  have hw : FD (2 * j + 1) S (2 * E + 1) (hf * s) := ⟨hw1, hw2, hw3⟩
  -- `ξ(s/2)`
  have hre1 : R.Le (hf * s).re (R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_of_eqv ewr) (R.le_trans (R.mul_le_mul_left' h0 (R.le_trans hre (R.ofQ_le
      (show Q.Le (1 + -invSucc E) 1 by unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1))
        fun v => by qrpr; decide)))
  have hre0 : R.Le (R.ofQ 0) (hf * s).re :=
    R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw1
  have him2 : R.Le (R.abs (hf * s).im) (R.ofQ q318) := by
    have hi1 : R.Le (-R.ofQ (mq 7)) s.im := R.le_trans (R.neg_le_neg him) (R.neg_abs_le_self' _)
    have hi2 : R.Le s.im (R.ofQ (mq 7)) := R.le_trans (R.le_abs_self' _) him
    refine R.le_of_eqv_of_le (R.abs_respects ewi) (abs_btw (a := -(invSucc 1 * mq 7)) (b := invSucc 1 * mq 7) ?_ ?_
      (by unfold q318; decide) (by unfold q318; decide))
    · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 1 * mq 7)))
        (e2 := .mul (.const (invSucc 1)) (.neg (.const (mq 7)))) fun v => by qrpr; decide)) (R.mul_le_mul_left' h0 hi1)
    · exact R.le_trans (R.mul_le_mul_left' h0 hi2) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 7)))
        (e2 := .const (invSucc 1 * mq 7)) fun v => Q.eqv_refl _))
  have hX := xi_low_sym hre0 hre1 him2
  have hG := xi_G_low hw hX
  -- back to `1 + (s−1)η(s)`
  have a : Apart s (ofR (R.ofQ 1)) := ⟨E, R.le_trans (sub1_re_ge hre) (abs_re_le _)⟩
  have e1 : Eqv ((hf * s + hf * s + -ofR (R.ofQ 1)) * zetaC (2 * j + 1) (S + S) (hf * s + hf * s)
      (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨2 * E + 1, (FD_cdom hw).2⟩) ((s + -ofR (R.ofQ 1)) * zetaC j' S' s hs' hS' a) :=
    mul_respects (add_respects (rf_dbl_alg s) (eqv_refl _)) (zetaC_eqv2 (rf_dbl_alg s) _ _ _ _ _ _)
  have e2 : Eqv ((s + -ofR (R.ofQ 1)) * zetaC j' S' s hs' hS' a)
      (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j' S' s hs' hS') :=
    eqv_trans (eqv_symm (gtz_alg _ _ _)) (add_respects (mul_inv _ a) (eqv_refl _))
  exact R.le_of_le_of_eqv hG (norm_respects (eqv_trans e1 e2))

end Cx

end TDLean.Constructive
