/-
  TDLean.PureReal.CMomSand308 -- **H326: the moment sandwich without a zero list, with no axioms at all** (the parts of `TDLean.Constructive.CxMomSand` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave426.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPolyMoment308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem wdiff_alg (z c0 A B k1 k2 : C) :
    Eqv ((z + -c0) * (A * k1) + -((z + -c0) * (B * k2))) ((z + -c0) * ((A + -B) * k1 + B * (k1 + -k2))) :=
  CE.eqvQ [z, c0, A, B, k1, k2]
    (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.var 4)))
      (.neg (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 3) (.var 5)))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.mul (.add (.var 2) (.neg (.var 3))) (.var 4))
      (.mul (.var 3) (.add (.var 4) (.neg (.var 5)))))) (by decide +kernel) (by decide +kernel)

/-- The pointwise bound for the difference of two weighted integrands. -/
theorem cmomsa_re1 (ε : Q) (L D1 K1 BB KL : Nat) :
    Q.Eqv ((qn L) * (((qn D1 * ε) * (qn K1)) + ((qn BB) * (qn KL * ε)))) (qn (L * (D1 * K1 + BB * KL)) * ε) := by pring

theorem wdiff_bd {z c0 A B k1 k2 : C} {L D1 K1 BB KL : Nat} {ε : Q} (hε : Q.Le 0 ε)
    (hz : R.Le (n1 (z + -c0)) (R.ofQ (qn L))) (hAB : R.Le (n1 (A + -B)) (R.ofQ (qn D1 * ε)))
    (hk1 : R.Le (n1 k1) (R.ofQ (qn K1))) (hB : R.Le (n1 B) (R.ofQ (qn BB)))
    (hk : R.Le (n1 (k1 + -k2)) (R.ofQ (qn KL * ε))) :
    R.Le (n1 ((z + -c0) * (A * k1) + -((z + -c0) * (B * k2)))) (R.ofQ (qn (L * (D1 * K1 + BB * KL)) * ε)) := by
  have h1 : R.Le (n1 ((A + -B) * k1)) (R.ofQ (qn D1 * ε) * R.ofQ (qn K1)) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 hAB hk1 (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) hε)) (n1_nonneg _))
  have h2 : R.Le (n1 (B * (k1 + -k2))) (R.ofQ (qn BB) * R.ofQ (qn KL * ε)) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 hB hk (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have h3 := R.le_trans (n1_add_le _ _) (R.add_le_add h1 h2)
  refine R.le_trans (R.le_of_eqv (n1_respects (wdiff_alg z c0 A B k1 k2))) (R.le_trans (n1_mul_le _ _)
    (R.le_trans (rmul_le2 hz h3 (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (qn L)) (.add (.mul (.const (qn D1 * ε)) (.const (qn K1)))
      (.mul (.const (qn BB)) (.const (qn KL * ε)))))
    (e2 := .const (qn (L * (D1 * K1 + BB * KL)) * ε)) fun v => cmomsa_re1 ε L D1 K1 BB KL

theorem re_close_lo (W X : C) : R.Le X.re (W.re + n1 (W + -X)) := by
  have h : R.Le (-(W + -X).re) (n1 (W + -X)) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (R.le_of_eqv (RE.eqvQ [R.abs (W + -X).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl W.re) h)
  exact RE.eqvQ [W.re, X.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel)

theorem re_close_hi (W X : C) : R.Le W.re (X.re + n1 (W + -X)) := by
  have h : R.Le (W + -X).re (n1 (W + -X)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqvQ [R.abs (W + -X).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl X.re) h)
  exact RE.eqvQ [W.re, X.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)

theorem q_sand (M C j E : Nat) : Q.Le (qn 4 * (qn C * invSucc (16 * M * C * (j + 1) + E)) * qn (4 * M)) (invSucc j) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := 16 * M * C) (p := 16 * M * C * (j + 1) + E) (m := j)
    (Nat.le_trans (Nat.le_add_right _ E) (Nat.le_succ _)))
  generalize 16 * M * C * (j + 1) + E = N; pring

theorem q_geo1 (L' : Nat) : Q.Le (qn 4 * rho 24 + qn (L' + 1) * invSucc 7) (qn (4 * (L' + 1))) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg L') (by decide : Q.Le 0 (Q.frac 31 7)))
    (by decide : Q.Le 0 (Q.frac 743 199)))) (show Q.Eqv (qn 4 * invSucc 24 + qn (L' + 1) * invSucc 7 +
      (qn L' * Q.frac 31 7 + Q.frac 743 199)) (qn (4 * (L' + 1))) by unfold Q.frac; pring)

theorem q_geo2 (L' : Nat) : Q.Le (qn 3 * rho 24 + qn (L' + 1) * invSucc 7) (qn (L' + 1) * invSucc 3) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg L') (Q.invSucc_nonneg 7))
    (Q.invSucc_nonneg 199))) (show Q.Eqv (qn 3 * invSucc 24 + qn (L' + 1) * invSucc 7 +
      (qn L' * invSucc 7 + invSucc 199)) (qn (L' + 1) * invSucc 3) by pring)

theorem q_geo3 (L' : Nat) : Q.Le (qn (L' + 1) * invSucc 7) (qn (L' + 1) * invSucc 3) :=
  Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_anti (by decide))

theorem ms_le (a : Nat) : a ≤ 2 * a + 1 := Nat.le_succ_of_le (Nat.two_mul a ▸ Nat.le_add_right a a)

theorem near_tri {w x z0 : C} {a b : Q} (h1 : R.Le (n1 (w + -x)) (R.ofQ a)) (h2 : R.Le (n1 (x + -z0)) (R.ofQ b)) :
    R.Le (n1 (w + -z0)) (R.ofQ (a + b)) := by
  have e : Eqv (w + -z0) ((w + -x) + (x + -z0)) :=
    CE.eqvQ [w, x, z0] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv R.ofQ_add)))

section Main
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)

include hB hsub in
/-- **The moment sandwich**: winding number `n` puts `Re ∮ (z − c₀) F'/F` in the moment box of `n` points of `r`. -/
theorem mom_sand {r : Rct} {MB : Nat} (hMB : rB.Bd MB) (hF : HoloR r F F')
    (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 7)))
    {c M n : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r F c)
    (hw : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (qn n)))) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    R.Le (momLo r c0 n) (wind1 hF (mK c) hM c0 hc).re ∧ R.Le (wind1 hF (mK c) hM c0 hc).re (momHi r c0 n) := by
  suffices key : ∀ j, ∃ X : C, R.Le (n1 (wind1 hF (mK c) hM c0 hc + -X)) (R.ofQ (invSucc j)) ∧
      R.Le (momLo r c0 n) X.re ∧ R.Le X.re (momHi r c0 n) by
    have one : ∀ j, R.Le (R.ofQ (invSucc j)) (R.ofQ (qn 1 * invSucc j)) := fun j =>
      R.ofQ_le (Q.le_of_eqv (show Q.Eqv (invSucc j) (qn 1 * invSucc j) by generalize invSucc j = x; pring))
    refine ⟨R.le_of_le_add_small (c := 1) fun j => ?_, R.le_of_le_add_small (c := 1) fun j => ?_⟩
    · obtain ⟨X, hX, hl, _⟩ := key j
      exact R.le_trans hl (R.le_trans (re_close_lo _ X) (R.add_le_add (R.le_refl _) (R.le_trans hX (one j))))
    · obtain ⟨X, hX, _, hu⟩ := key j
      exact R.le_trans (re_close_hi _ X) (R.add_le_add hu (R.le_trans hX (one j)))
  intro j
  -- the constants, fixed before the model
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = 2 * (2 * (2 * c + 1) + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Cpt, hCpt⟩ : ∃ Cpt, Cpt = (M + M + Bc) * (dCst 24 * (2 * (hF.B + 1) * ((E2 + 1) * (E2 + 1))) +
      (hF.B' + dCst 24) * kL (E2 + 1) (hF.B + 1)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 16 * M * Cpt * (j + 1) + E2 := ⟨_, rfl⟩
  have hEE : 2 * (2 * (2 * c + 1) + 1) + 1 ≤ E2 := Nat.le_of_eq hE2.symm
  have hE1 : 2 * (2 * c + 1) + 1 ≤ E2 := Nat.le_trans (ms_le _) hEE
  -- the model
  have hκ := sclK_norm L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have herr := fun z (hz : R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) => herr_e hB z0 L' hsub e hz
  generalize sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = κ at hκ herr
  have hlen := sclP_length hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have hlead := sclP_lead hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  generalize sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = p at hlen hlead herr
  have herrR : ∀ z, r.In z → R.Le (n1 (F z + -(κ * peval p z))) (R.ofQ (invSucc e)) := fun z hz =>
    herr z (R.le_trans (hin z hz) (R.ofQ_le (q_geo3 L')))
  have herr4 : ∀ z, r.In z → R.Le (n1 (F z + -(κ * peval p z))) (R.ofQ (invSucc (4 * c + 3))) := fun z hz =>
    R.le_trans (herrR z hz) (R.ofQ_le (Q.le_trans (Q.invSucc_anti (Nat.le_trans hE1 (by rw [he]; exact Nat.le_add_left _ _)))
      (Q.le_of_eqv (show Q.Eqv (invSucc (2 * (2 * c + 1) + 1)) (invSucc (4 * c + 3)) by generalize c = a; pring))))
  -- Rouché against the model
  have hbd : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (n1 (F z)) →
      R.Le (n1 (F z + -(κ * peval p z)) + R.ofQ (invSucc (2 * c + 1))) (n1 (κ * peval p z)) := fun z hz hl => by
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * c + 3))) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (herr4 z hz) (R.le_refl _)) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
      (R.ofQ_eqv (eps_algW c)))) ?_
    exact R.le_trans hl (R.le_trans (norm_split_w _ _) (R.add_le_add (R.le_refl _) (herr4 z hz)))
  have hR : BdRou r F (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨hbd _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) (hlow t).1,
     hbd _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) (hlow t).2.1,
     hbd _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) (hlow t).2.2.1,
     hbd _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩
  have hlowG : BdLowF r (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.2.2⟩
  have e1 := rouche hF ((polyHolo p hM).smul _ hκ) hEE hM hM1 hR
  have e2 := windI_smul (polyHolo p hM) hκ hEE hM hlowG
  have hlowp := bdlow_of_smul hκ hlowG
  obtain ⟨k, hk, hlo, hhi⟩ := poly_mom hM hM1 hlen hlead hlowp hEE c0 hc
  -- the count of the model is `n`
  have hm := windI_mod hF (c := c) (E1 := 2 * (2 * c + 1) + 1) (E2 := E2) (Nat.le_refl _) hE1 hM hlow
  have hkn : n = k := by
    have hx := eqv_trans (eqv_symm hw) (eqv_trans hm (eqv_trans e1 (eqv_trans e2 hk)))
    have hn : R.Le (n1 (c2pi * ofR (R.ofQ (qn n)) + -(c2pi * ofR (R.ofQ (qn k)))))
        (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects hx (eqv_refl _)) (sub_self_zero _))))
        (R.ofQ_le (by decide))
    exact int_close (n := Z.ofNat n) (k := Z.ofNat k) hn
  subst hkn
  refine ⟨wind1 (polyHolo p hM) (E2 + 1) hM c0 hc, ?_, hlo, hhi⟩
  -- the two weighted integrals are close
  have hPB : HoloR rB (fun z => κ * peval p z) (fun z => κ * peval (pder p) z) := (polyHolo p hMB).smul κ hκ
  have m1 := wind1_mod hF (c := c) (E1 := 2 * (2 * c + 1) + 1) (E2 := E2) (Nat.le_refl _) hE1 hM hlow c0 hc
  have m2 := wind1_smul (polyHolo p hM) hκ hEE hM hlowG c0 hc
  have pt : ∀ z, r.In z → R.Le (n1 (wF1 F F' (E2 + 1) c0 z + -wF1 (fun z => κ * peval p z)
      (fun z => κ * peval (pder p) z) (E2 + 1) c0 z)) (R.ofQ (qn Cpt * invSucc e)) := fun z hz => by
    have hD := deriv_close hB hPB (m := 24) (x := z)
      (fun w hw => hsub w (R.le_trans (near_tri hw (hin z hz)) (R.ofQ_le (q_geo1 L'))))
      (K := e) (fun w hw => herr w (R.le_trans (near_tri hw (hin z hz)) (R.ofQ_le (q_geo2 L'))))
    have hFb : R.Le (n1 (F z)) (R.ofQ (qn (hF.B + 1))) :=
      R.le_trans (hF.bF z hz) (R.ofQ_le (diq_le_of (Nat.le_succ _)))
    have hPb : R.Le (n1 (κ * peval p z)) (R.ofQ (qn (hF.B + 1))) :=
      R.le_trans (ntri2 (F z) _) (R.le_trans (R.add_le_add (hF.bF z hz) (R.le_trans (herrR z hz)
        (R.ofQ_le (show Q.Le (invSucc e) 1 from Q.le_trans (Q.invSucc_anti (Nat.zero_le _)) (by decide)))))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn hF.B + 1) (qn (hF.B + 1)) by generalize hF.B = a; pring)))))
    have hP'b : R.Le (n1 (κ * peval (pder p) z)) (R.ofQ (qn (hF.B' + dCst 24))) :=
      R.le_trans (ntri2 (F' z) _) (R.le_trans (R.add_le_add (hF.bF' z hz) (R.le_trans hD
        (R.ofQ_le (show Q.Le (qn (dCst 24) * invSucc e) (qn (dCst 24)) from Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _)
          (show Q.Le (invSucc e) 1 from Q.le_trans (Q.invSucc_anti (Nat.zero_le _)) (by decide)))
          (Q.le_of_eqv (by generalize qn (dCst 24) = d; pring))))))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn hF.B' + qn (dCst 24)) (qn (hF.B' + dCst 24)) by
          generalize hF.B' = a; generalize dCst 24 = d; pring)))))
    have hk := R.le_trans (kern_lip 0 0 (E2 + 1) (pbox_of_norm hFb) (pbox_of_norm hPb))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (herrR z hz)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    have hb := wdiff_bd (Q.invSucc_nonneg e) (lin0_bd hM hc hz) hD (kern_bd_box (pbox_of_norm hFb)) hP'b hk
    rw [hCpt]
    exact hb
  have hd := rint_sub_le (ucs_wF1 hF (E2 + 1) hM c0 hc).2 (ucs_wF1 ((polyHolo p hM).smul κ hκ) (E2 + 1) hM c0 hc).2 hM
    (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg e)) pt
  refine R.le_trans (R.le_of_eqv (n1_respects (add_respects m1 (neg_respects (eqv_symm m2))))) (R.le_trans hd (R.ofQ_le ?_))
  rw [he]
  exact Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)))
    (sz_le4 hM)) (q_sand M Cpt j E2)

end Main

end C

end TDLean.PureReal
