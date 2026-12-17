/-
  TDLean.Constructive.CxMomSand -- **the moment sandwich without a zero list** (W644, Turing's bound TB5, part 31).

  Setting of `Cx.wind_zero_low`: `F` holomorphic on `rB ⊇ {‖z − z₀‖ ≤ 4L}` (`rB` bounded), the rectangle `r` inside
  `{‖z − z₀‖ ≤ L/8}`, `|F| ≥ 1/(c+1)` on `∂r`. If **`∮_{∂r} F'/F = 2πi n`** then for every centre `c₀`
  **`2πn (Im c₀ − y₂) ≤ Re ∮_{∂r} (z − c₀) F'/F ≤ 2πn (Im c₀ − y₁)`** (`Cx.mom_sand`). With `c₀` on the top edge:
  `0 ≤ Re M₁ ≤ 2π(y₂ − y₁) n`, which is `0 ≤ Σ (y₂ − γ) ≤ (y₂ − y₁) n` with no list of the zeros.

  For each precision `1/(j+1)` take the monic model `F ≈ κp` of `Cx.herr_e` at a precision `1/(e+1)` fixed after the
  constants: Rouché gives `∮ p'/p = 2πi n` (`Cx.rouche`, `Cx.windI_smul`), the polynomial moment lies in the box
  (`Cx.poly_mom`, `Cx.wind1_smul`), and the two weighted integrals differ by `≤ 1/(j+1)`: pointwise
  `(z − c₀)(F'k(F) − P'k(P)) = (z − c₀)((F' − P')k(F) + P'(k(F) − k(P)))`, with `|F' − P'| ≤ C/(e+1)` from the
  Cauchy estimate (`Cx.deriv_close`) and `k` Lipschitz (`Cx.kern_lip`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDerivClose
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qmqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; iring))


theorem wdiff_alg (z c0 A B k1 k2 : Cx) :
    Eqv ((z + -c0) * (A * k1) + -((z + -c0) * (B * k2))) ((z + -c0) * ((A + -B) * k1 + B * (k1 + -k2))) :=
  CE.eqv [z, c0, A, B, k1, k2]
    (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.var 4)))
      (.neg (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 3) (.var 5)))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.mul (.add (.var 2) (.neg (.var 3))) (.var 4))
      (.mul (.var 3) (.add (.var 4) (.neg (.var 5)))))) (fun v => by cering) (fun v => by cering)

/-- The pointwise bound for the difference of two weighted integrands. -/
theorem wdiff_bd {z c0 A B k1 k2 : Cx} {L D1 K1 BB KL : Nat} {ε : Q} (hε : Q.Le 0 ε)
    (hz : R.Le (norm (z + -c0)) (R.ofQ (mq L))) (hAB : R.Le (norm (A + -B)) (R.ofQ (mq D1 * ε)))
    (hk1 : R.Le (norm k1) (R.ofQ (mq K1))) (hB : R.Le (norm B) (R.ofQ (mq BB)))
    (hk : R.Le (norm (k1 + -k2)) (R.ofQ (mq KL * ε))) :
    R.Le (norm ((z + -c0) * (A * k1) + -((z + -c0) * (B * k2)))) (R.ofQ (mq (L * (D1 * K1 + BB * KL)) * ε)) := by
  have h1 : R.Le (norm ((A + -B) * k1)) (R.ofQ (mq D1 * ε) * R.ofQ (mq K1)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hAB hk1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) hε)) (norm_nonneg _))
  have h2 : R.Le (norm (B * (k1 + -k2))) (R.ofQ (mq BB) * R.ofQ (mq KL * ε)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hB hk (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have h3 := R.le_trans (norm_add_le _ _) (R.add_le_add h1 h2)
  refine R.le_trans (R.le_of_eqv (norm_respects (wdiff_alg z c0 A B k1 k2))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hz h3 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq L)) (.add (.mul (.const (mq D1 * ε)) (.const (mq K1)))
      (.mul (.const (mq BB)) (.const (mq KL * ε)))))
    (e2 := .const (mq (L * (D1 * K1 + BB * KL)) * ε)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, Int.natCast_add]; push_cast; iring_nf

theorem re_close_lo (W X : Cx) : R.Le X.re (W.re + norm (W + -X)) := by
  have h : R.Le (-(W + -X).re) (norm (W + -X)) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (W + -X).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl W.re) h)
  exact RE.eqv [W.re, X.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qringc

theorem re_close_hi (W X : Cx) : R.Le W.re (X.re + norm (W + -X)) := by
  have h : R.Le (W + -X).re (norm (W + -X)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (W + -X).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl X.re) h)
  exact RE.eqv [W.re, X.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc

theorem q_sand (M C j E : Nat) : Q.Le (mq 4 * (mq C * invSucc (16 * M * C * (j + 1) + E)) * mq (4 * M)) (invSucc j) := by
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have h : 4 * ((C : Int) * 1) * (4 * (M : Int)) * ((j : Int) + 1) = 16 * (M : Int) * C * (j + 1) := by iring
  rw [h]; omega

theorem q_geo1 (L' : Nat) : Q.Le (mq 4 * rho 24 + mq (L' + 1) * invSucc 7) (mq (4 * (L' + 1))) := by
  unfold Q.Le rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; omega

theorem q_geo2 (L' : Nat) : Q.Le (mq 3 * rho 24 + mq (L' + 1) * invSucc 7) (mq (L' + 1) * invSucc 3) := by
  unfold Q.Le rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; omega

theorem q_geo3 (L' : Nat) : Q.Le (mq (L' + 1) * invSucc 7) (mq (L' + 1) * invSucc 3) :=
  Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti (by omega))

theorem near_tri {w x z0 : Cx} {a b : Q} (h1 : R.Le (norm (w + -x)) (R.ofQ a)) (h2 : R.Le (norm (x + -z0)) (R.ofQ b)) :
    R.Le (norm (w + -z0)) (R.ofQ (a + b)) := by
  have e : Eqv (w + -z0) ((w + -x) + (x + -z0)) :=
    CE.eqv [w, x, z0] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv R.ofQ_add)))

section Main
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)

include hB hsub in
/-- **The moment sandwich**: winding number `n` puts `Re ∮ (z − c₀) F'/F` in the moment box of `n` points of `r`. -/
theorem mom_sand {r : Rct} {MB : Nat} (hMB : rB.Bd MB) (hF : HoloR r F F')
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 7)))
    {c M n : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r F c)
    (hw : Eqv (windI hF (mK c) hM) (c2pi * ofR (R.ofQ (mq n)))) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    R.Le (momLo r c0 n) (wind1 hF (mK c) hM c0 hc).re ∧ R.Le (wind1 hF (mK c) hM c0 hc).re (momHi r c0 n) := by
  suffices key : ∀ j, ∃ X : Cx, R.Le (norm (wind1 hF (mK c) hM c0 hc + -X)) (R.ofQ (invSucc j)) ∧
      R.Le (momLo r c0 n) X.re ∧ R.Le X.re (momHi r c0 n) by
    have one : ∀ j, R.Le (R.ofQ (invSucc j)) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc j)) := fun j =>
      R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, ofInt]; push_cast; iring_nf))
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
  have hEE : 2 * (2 * (2 * c + 1) + 1) + 1 ≤ E2 := by omega
  -- the model
  have hκ := sclK_norm L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have herr := fun z (hz : R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) => herr_e hB z0 L' hsub e hz
  generalize sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = κ at hκ herr
  have hlen := sclP_length hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have hlead := sclP_lead hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  generalize sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = p at hlen hlead herr
  have herrR : ∀ z, r.In z → R.Le (norm (F z + -(κ * peval p z))) (R.ofQ (invSucc e)) := fun z hz =>
    herr z (R.le_trans (hin z hz) (R.ofQ_le (q_geo3 L')))
  have herr4 : ∀ z, r.In z → R.Le (norm (F z + -(κ * peval p z))) (R.ofQ (invSucc (4 * c + 3))) := fun z hz =>
    R.le_trans (herrR z hz) (R.ofQ_le (invSucc_anti (by omega)))
  -- Rouché against the model
  have hbd : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (norm (F z)) →
      R.Le (norm (F z + -(κ * peval p z)) + R.ofQ (invSucc (2 * c + 1))) (norm (κ * peval p z)) := fun z hz hl => by
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * c + 3))) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (herr4 z hz) (R.le_refl _)) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
      (R.ofQ_eqv (eps_alg c)))) ?_
    exact R.le_trans hl (R.le_trans (norm_split_w _ _) (R.add_le_add (R.le_refl _) (herr4 z hz)))
  have hR : BdRou r F (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨hbd _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
     hbd _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
     hbd _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
     hbd _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩
  have hlowG : BdLowF r (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.2⟩
  have e1 := rouche hF ((polyHolo p hM).smul _ hκ) hEE hM hM1 hR
  have e2 := windI_smul (polyHolo p hM) hκ hEE hM hlowG
  have hlowp := bdlow_of_smul hκ hlowG
  obtain ⟨k, hk, hlo, hhi⟩ := poly_mom hM hM1 hlen hlead hlowp hEE c0 hc
  -- the count of the model is `n`
  have hm := windI_mod hF (c := c) (E1 := 2 * (2 * c + 1) + 1) (E2 := E2) (Nat.le_refl _) (by omega) hM hlow
  have hkn : n = k := by
    have hx := eqv_trans (eqv_symm hw) (eqv_trans hm (eqv_trans e1 (eqv_trans e2 hk)))
    have hn : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((n : Nat) : Int))) + -(c2pi * ofR (R.ofQ (ofInt ((k : Nat) : Int))))))
        (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hx (eqv_refl _)) (sub_self_zero _))))
        (R.ofQ_le (by unfold Q.Le; decide))
    have := int_close hn
    omega
  subst hkn
  refine ⟨wind1 (polyHolo p hM) (E2 + 1) hM c0 hc, ?_, hlo, hhi⟩
  -- the two weighted integrals are close
  have hPB : HoloR rB (fun z => κ * peval p z) (fun z => κ * peval (pder p) z) := (polyHolo p hMB).smul κ hκ
  have m1 := wind1_mod hF (c := c) (E1 := 2 * (2 * c + 1) + 1) (E2 := E2) (Nat.le_refl _) (by omega) hM hlow c0 hc
  have m2 := wind1_smul (polyHolo p hM) hκ hEE hM hlowG c0 hc
  have pt : ∀ z, r.In z → R.Le (norm (wF1 F F' (E2 + 1) c0 z + -wF1 (fun z => κ * peval p z)
      (fun z => κ * peval (pder p) z) (E2 + 1) c0 z)) (R.ofQ (mq Cpt * invSucc e)) := fun z hz => by
    have hD := deriv_close hB hPB (m := 24) (x := z)
      (fun w hw => hsub w (R.le_trans (near_tri hw (hin z hz)) (R.ofQ_le (q_geo1 L'))))
      (K := e) (fun w hw => herr w (R.le_trans (near_tri hw (hin z hz)) (R.ofQ_le (q_geo2 L'))))
    have hFb : R.Le (norm (F z)) (R.ofQ (mq (hF.B + 1))) :=
      R.le_trans (hF.bF z hz) (R.ofQ_le (ofInt_le (by omega)))
    have hPb : R.Le (norm (κ * peval p z)) (R.ofQ (mq (hF.B + 1))) :=
      R.le_trans (ntri2 (F z) _) (R.le_trans (R.add_le_add (hF.bF z hz) (R.le_trans (herrR z hz)
        (R.ofQ_le (show Q.Le (invSucc e) 1 from Q.le_trans (invSucc_anti (Nat.zero_le _)) (by unfold Q.Le invSucc; decide)))))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by qmq)))))
    have hP'b : R.Le (norm (κ * peval (pder p) z)) (R.ofQ (mq (hF.B' + dCst 24))) :=
      R.le_trans (ntri2 (F' z) _) (R.le_trans (R.add_le_add (hF.bF' z hz) (R.le_trans hD
        (R.ofQ_le (show Q.Le (mq (dCst 24) * invSucc e) (mq (dCst 24)) from Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
          (show Q.Le (invSucc e) 1 from Q.le_trans (invSucc_anti (Nat.zero_le _)) (by unfold Q.Le invSucc; decide)))
          (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.mul_one, Nat.mul_one]))))))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by qmqN)))))
    have hk := R.le_trans (kern_lip 0 0 (E2 + 1) (pbox_of_norm hFb) (pbox_of_norm hPb))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (herrR z hz)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    have hb := wdiff_bd (invSucc_nonneg e) (lin0_bd hM hc hz) hD (kern_bd_box (pbox_of_norm hFb)) hP'b hk
    rw [hCpt]
    exact hb
  have hd := rint_sub_le (ucs_wF1 hF (E2 + 1) hM c0 hc).2 (ucs_wF1 ((polyHolo p hM).smul κ hκ) (E2 + 1) hM c0 hc).2 hM
    (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg e)) pt
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects m1 (neg_respects (eqv_symm m2))))) (R.le_trans hd (R.ofQ_le ?_))
  rw [he]
  exact Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
    (sz_le4 hM)) (q_sand M Cpt j E2)

end Main

end Cx

end TDLean.Constructive
