/-
  TDLean.Constructive.CxPsiJk -- **W899: the `k`-th digamma term in closed form** (Move 10, digamma identity,
  stage C, part 5).

  On the right edge `w = rE t = 3/4 + it` put `z = −2t + i` (the line `Im z = 1`); then `w + k = (−i/2)(z − a_k)`,
  `a_k = i p_k`, so `(w + k)^{−1} = 2i·K_a(z)` (`Cx.inv_eqA`) and `tfW(w) = h(z)` (`Cx.tfW_rE`).
  * `Cx.gAk k w = h(w + i)K_a(w + i)` and `Cx.gA_point`: `gAk = 6ψ₀ − 4ψ₁ − 4ψ₋₁ + ψ₂ + ψ₋₂` (`ψ_m = Cx.lineA k m 1`,
    from `Cx.sp_point`); line data `Cx.gA_loc`, `Cx.gA_dec`;
  * **`Cx.gA_int`**: `∫ gAk = 4V_{−1,k} − V_{−2,k}` (`Cx.JA_pos` for `m = 0, 1, 2`, `Cx.JA_neg` for `m = −1, −2`);
  * `Cx.wsF_pt`: `tfW(w)(1/(k+1) − 1/(w+k)) = tfW(w)/(k+1) − 2i·gAk(−2t)`;
  * **`Cx.wsF_val`**: **`∫ wsF k = wInt0/(k+1) − J_k`** with `J_k = Cx.Jr k = −2π q⁴(4e^{p} − e^{2p} − 3 − 2p + (2/3)p³)`,
    `p = −(2k+½)`, `q = 2/(4k+1)` (W898).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiVA
import TDLean.Constructive.CxPsiLink
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qk2" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The weight times `K_a` on `Im z = 1` -/

/-- **`h(w + i)·K_a(w + i)`.** -/
abbrev gAk (k : Nat) (w : R) : Cx := tfH ⟨w, R.ofQ (mq 1)⟩ * KAk k ⟨w, R.ofQ (mq 1)⟩

/-- The five-term combination `6ψ₀ − 4ψ₁ − 4ψ₋₁ + ψ₂ + ψ₋₂`. -/
abbrev combA (k : Nat) (w : R) : Cx :=
  ofR (R.ofQ (mq 6)) * lineA k (R.ofQ 0) (mq 1) w + (ofR (R.ofQ (-mq 4)) * lineA k (R.ofQ 0 + R.ofQ 1) (mq 1) w +
    (ofR (R.ofQ (-mq 4)) * lineA k (R.ofQ 0 + R.ofQ (-1)) (mq 1) w + (lineA k (R.ofQ 0 + R.ofQ (mq 2)) (mq 1) w +
      lineA k (R.ofQ 0 + R.ofQ (-mq 2)) (mq 1) w)))

theorem eIm_zero (z : Cx) : Eqv (eIm (R.ofQ 0) z) (ofR (R.ofQ 1)) :=
  eqv_trans (eIm_exp _ z) (eqv_trans (exp_respects (CE.eqv [z] (e1 := .add (.mul (.mul .ci (.const 0)) (.var 0)) (.const 0))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering))) exp_zero)

theorem pk_comm (k : Nat) (m : R) (w : R) :
    Eqv (lineK4 1 m (mq 1) w * KAk k ⟨w, R.ofQ (mq 1)⟩) (lineA k m (mq 1) w) :=
  eqv_trans (CE.eqv [lineK4 1 m (mq 1) w, KAk k ⟨w, R.ofQ (mq 1)⟩] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering)) (eqv_symm (psA_split k m _))

theorem gA_dist (X0 X1 X2 X3 X4 Ka : Cx) :
    Eqv ((ofR (R.ofQ (mq 6)) * X0 + (ofR (R.ofQ (-mq 4)) * X1 + (ofR (R.ofQ (-mq 4)) * X2 + (X3 + X4)))) * Ka)
      (ofR (R.ofQ (mq 6)) * (X0 * Ka) + (ofR (R.ofQ (-mq 4)) * (X1 * Ka) + (ofR (R.ofQ (-mq 4)) * (X2 * Ka) +
        (X3 * Ka + X4 * Ka)))) :=
  CE.eqv [X0, X1, X2, X3, X4, Ka]
    (e1 := .mul (.add (.mul (.const (mq 6)) (.var 0)) (.add (.mul (.const (-mq 4)) (.var 1))
      (.add (.mul (.const (-mq 4)) (.var 2)) (.add (.var 3) (.var 4))))) (.var 5))
    (e2 := .add (.mul (.const (mq 6)) (.mul (.var 0) (.var 5))) (.add (.mul (.const (-mq 4)) (.mul (.var 1) (.var 5)))
      (.add (.mul (.const (-mq 4)) (.mul (.var 2) (.var 5))) (.add (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 5))))))
    (fun v => by cering) (fun v => by cering)

/-- **The pointwise split** `h K_a = 6ψ₀ − 4ψ₁ − 4ψ₋₁ + ψ₂ + ψ₋₂` on `Im z = 1`. -/
theorem gA_point (k : Nat) (w : R) : Eqv (gAk k w) (combA k w) := by
  have e0 : Eqv (tfH ⟨w, R.ofQ (mq 1)⟩) (hLine (R.ofQ 0) w) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eIm_zero _)) (CE.eqv [tfH ⟨w, R.ofQ (mq 1)⟩] (e1 := .mul (.var 0)
      (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  refine eqv_trans (mul_respects (eqv_trans e0 (sp_point (R.ofQ 0) w)) (eqv_refl _)) (eqv_trans (gA_dist _ _ _ _ _ _) ?_)
  exact add_respects (mul_respects (eqv_refl _) (pk_comm k _ w)) (add_respects (mul_respects (eqv_refl _) (pk_comm k _ w))
    (add_respects (mul_respects (eqv_refl _) (pk_comm k _ w)) (add_respects (pk_comm k _ w) (pk_comm k _ w))))

theorem hu00 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) := R.abs_ofQ_le pa_q0

/-- Local uniform continuity of `gAk k`. -/
def gA_loc (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (gAk k) ω :=
  have U := locuc_add (locuc_cmul (ofR (R.ofQ (mq 6))) (lineA_loc k (hm0 hu00) hY1).2)
    (locuc_add (locuc_cmul (ofR (R.ofQ (-mq 4))) (lineA_loc k (abs_shift hu00 qa1) hY1).2)
      (locuc_add (locuc_cmul (ofR (R.ofQ (-mq 4))) (lineA_loc k (abs_shift hu00 qam1) hY1).2)
        (locuc_add (lineA_loc k (abs_shift hu00 qa2) hY1).2 (lineA_loc k (abs_shift hu00 qam2) hY1).2)))
  ⟨_, locuc_congr (fun w => eqv_symm (gA_point k w)) U⟩

/-- Decay of `gAk k`. -/
def gA_dec (k : Nat) : (K : Nat) ×' TDecay (gAk k) K :=
  have F := far0_up (Q.le_refl (mq 1))
  have A := farA_up (k := k) (Q.le_refl (mq 1))
  have D := tdecay_add' (decay_cmul (ofR (R.ofQ (mq 6))) (lineA_tdecay k (hm0 hu00) F A hY1))
    (tdecay_add' (decay_cmul (ofR (R.ofQ (-mq 4))) (lineA_tdecay k (abs_shift hu00 qa1) F A hY1))
      (tdecay_add' (decay_cmul (ofR (R.ofQ (-mq 4))) (lineA_tdecay k (abs_shift hu00 qam1) F A hY1))
        (tdecay_add' (lineA_tdecay k (abs_shift hu00 qa2) F A hY1) (lineA_tdecay k (abs_shift hu00 qam2) F A hY1))))
  ⟨_, decay_congr (fun w => eqv_symm (gA_point k w)) D⟩

theorem VAk_resp (k : Nat) {m m' : R} (h : R.Eqv m m') : Eqv (VAk k m) (VAk k m') :=
  paVA_resp _ _ (mul_respects (eqv_refl cI) (ofR_respR h))

theorem gA_fin (V1 V2 V1' V2' : Cx) (h1 : Eqv V1 V1') (h2 : Eqv V2 V2') :
    Eqv (ofR (R.ofQ (mq 6)) * ofR (R.ofQ 0) + (ofR (R.ofQ (-mq 4)) * ofR (R.ofQ 0) + (ofR (R.ofQ (-mq 4)) * -V1 +
      (ofR (R.ofQ 0) + -V2)))) (ofR (R.ofQ (mq 4)) * V1' + -V2') := by
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _)
    (neg_respects h1)) (add_respects (eqv_refl _) (neg_respects h2))))) ?_
  exact CE.eqv [V1', V2'] (e1 := .add (.mul (.const (mq 6)) (.const 0)) (.add (.mul (.const (-mq 4)) (.const 0))
      (.add (.mul (.const (-mq 4)) (.neg (.var 0))) (.add (.const 0) (.neg (.var 1))))))
    (e2 := .add (.mul (.const (mq 4)) (.var 0)) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)

set_option maxRecDepth 4000 in
/-- **`∫ h(x+i)K_a(x+i) dx = 4V_{−1,k} − V_{−2,k}`.** -/
theorem gA_int (k : Nat) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (gAk k) ω) (hD : TDecay (gAk k) K) :
    Eqv (LInt (gAk k) hU hD) (ofR (R.ofQ (mq 4)) * VAk k (R.ofQ (-1)) + -VAk k (R.ofQ (-mq 2))) := by
  have F := far0_up (Q.le_refl (mq 1))
  have A := farA_up (k := k) (Q.le_refl (mq 1))
  have m0 := hm0 hu00
  have m1 := abs_shift hu00 qa1
  have m2 := abs_shift hu00 qam1
  have m3 := abs_shift hu00 qa2
  have m4 := abs_shift hu00 qam2
  have U0 := (lineA_loc k m0 hY1).2
  have U1 := (lineA_loc k m1 hY1).2
  have U2 := (lineA_loc k m2 hY1).2
  have U3 := (lineA_loc k m3 hY1).2
  have U4 := (lineA_loc k m4 hY1).2
  have D0 := lineA_tdecay k m0 F A hY1
  have D1 := lineA_tdecay k m1 F A hY1
  have D2 := lineA_tdecay k m2 F A hY1
  have D3 := lineA_tdecay k m3 F A hY1
  have D4 := lineA_tdecay k m4 F A hY1
  have U0c := locuc_cmul (ofR (R.ofQ (mq 6))) U0
  have U1c := locuc_cmul (ofR (R.ofQ (-mq 4))) U1
  have U2c := locuc_cmul (ofR (R.ofQ (-mq 4))) U2
  have D0c := decay_cmul (ofR (R.ofQ (mq 6))) D0
  have D1c := decay_cmul (ofR (R.ofQ (-mq 4))) D1
  have D2c := decay_cmul (ofR (R.ofQ (-mq 4))) D2
  have U34 := locuc_add U3 U4
  have D34 := tdecay_add' D3 D4
  have U234 := locuc_add U2c U34
  have D234 := tdecay_add' D2c D34
  have U1234 := locuc_add U1c U234
  have D1234 := tdecay_add' D1c D234
  have UA := locuc_add U0c U1234
  have DA := tdecay_add' D0c D1234
  have c1 := LInt_congr hU hD UA DA (gA_point k)
  have a1 := LInt_add' U0c D0c U1234 D1234 UA DA
  have a2 := LInt_add' U1c D1c U234 D234 U1234 D1234
  have a3 := LInt_add' U2c D2c U34 D34 U234 D234
  have a4 := LInt_add' U3 D3 U4 D4 U34 D34
  have k0 := LInt_cmul (ofR (R.ofQ (mq 6))) U0 D0 U0c D0c
  have k1 := LInt_cmul (ofR (R.ofQ (-mq 4))) U1 D1 U1c D1c
  have k2 := LInt_cmul (ofR (R.ofQ (-mq 4))) U2 D2 U2c D2c
  have j0 := JA_pos k m0 (R.le_refl _) U0 D0
  have j1 := JA_pos k m1 (shift_ge (R.ofQ_le (by decide))) U1 D1
  have j2 := JA_neg k m2 (shift_le (R.ofQ_le (by decide))) U2 D2
  have j3 := JA_pos k m3 (shift_ge (R.ofQ_le (by decide))) U3 D3
  have j4 := JA_neg k m4 (shift_le (R.ofQ_le (by decide))) U4 D4
  have r1 : R.Eqv (R.ofQ 0 + R.ofQ (-1)) (R.ofQ (-1)) :=
    RE.eqv [] (e1 := .add (.const 0) (.const (-1))) (e2 := .const (-1)) fun v => by qk2
  have r2 : R.Eqv (R.ofQ 0 + R.ofQ (-mq 2)) (R.ofQ (-mq 2)) :=
    RE.eqv [] (e1 := .add (.const 0) (.const (-mq 2))) (e2 := .const (-mq 2)) fun v => by qk2
  refine eqv_trans c1 (eqv_trans a1 (eqv_trans (add_respects (eqv_trans k0 (mul_respects (eqv_refl _) j0))
    (eqv_trans a2 (add_respects (eqv_trans k1 (mul_respects (eqv_refl _) j1))
      (eqv_trans a3 (add_respects (eqv_trans k2 (mul_respects (eqv_refl _) j2))
        (eqv_trans a4 (add_respects j3 j4))))))) ?_))
  exact gA_fin _ _ _ _ (VAk_resp k r1) (VAk_resp k r2)

/-! ## The `k`-th term -/

/-- `2i`. -/
abbrev cI2 : Cx := cI * ofR (R.ofQ (qr 2 0))

/-- `(w + k)·2i = z − a_k` for `w = 3/4 + it`, `z = −2t + i`. -/
theorem rk_alg (k : Nat) (t : R) :
    Eqv ((rE t + ofR (R.ofQ (mq k))) * cI2) ((⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) + -ctr 0 (pyk k)) :=
  ⟨RE.eqv [t] (e1 := .add (.mul (.add (.const (invSucc 3 + invSucc 1)) (.const (mq k)))
        (.add (.mul (.const 0) (.const (qr 2 0))) (.neg (.mul (.const 1) (.const 0)))))
        (.neg (.mul (.add (.var 0) (.const 0)) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (qr 2 0)))))))
      (e2 := .add (.mul (.const (qr 2 0)) (.neg (.var 0))) (.neg (.const 0))) fun v => by qk2,
   RE.eqv [t] (e1 := .add (.mul (.add (.const (invSucc 3 + invSucc 1)) (.const (mq k)))
        (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (qr 2 0)))))
        (.mul (.add (.var 0) (.const 0)) (.add (.mul (.const 0) (.const (qr 2 0))) (.neg (.mul (.const 1) (.const 0))))))
      (e2 := .add (.const (mq 1)) (.neg (.const (pyk k)))) fun v => by qk2⟩

/-- **`(w + k)^{−1} = 2i·K_a(z)`.** -/
theorem inv_eqA (k : Nat) (t : R) :
    Eqv (inv (rE t + ofR (R.ofQ (mq k))) (wsA t k)) (cI2 * KAk k ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  have hfar : Far 0 (pyk k) 1 (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) := Or.inr (farA_up (Q.le_refl _))
  have hK := kern_mul (far_dsq (Nat.le_refl 1) hfar)
  refine inv_unique (mul_inv _ (wsA t k)) ?_
  refine eqv_trans (CE.eqv [rE t + ofR (R.ofQ (mq k)), cI2, KAk k ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (rk_alg k t) (eqv_refl _)) hK)

theorem wsF_alg2 (W I C Ka : Cx) :
    Eqv (W * (I + -(C * Ka))) (I * W + ofR (R.ofQ (-mq 1)) * (C * (W * Ka))) :=
  CE.eqv [W, I, C, Ka] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.mul (.var 2) (.var 3)))))
    (e2 := .add (.mul (.var 1) (.var 0)) (.mul (.const (-mq 1)) (.mul (.var 2) (.mul (.var 0) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **`tfW(w)(1/(k+1) − 1/(w+k)) = tfW(w)/(k+1) − 2i·gAk(−2t)`.** -/
theorem wsF_pt (k : Nat) (t : R) :
    Eqv (wsF k t) (ofR (R.ofQ (invSucc k)) * tfW (rE t) + ofR (R.ofQ (-mq 1)) * (cI2 * gAk k (R.ofQ (qr 2 0) * -t))) := by
  show Eqv (tfW (rE t) * (ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (mq k))) (wsA t k)))
    (ofR (R.ofQ (invSucc k)) * tfW (rE t) + ofR (R.ofQ (-mq 1)) * (cI2 * (tfH ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ *
      KAk k ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩)))
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (inv_eqA k t)))) ?_
  exact eqv_trans (wsF_alg2 _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (tfW_rE t) (eqv_refl _)))))

theorem wsF_alg (L2 G V : Cx) (hL : Eqv (ofR (R.ofQ (qr 2 0)) * L2) G) (hG : Eqv (cI * G) V) :
    Eqv (ofR (R.ofQ (-mq 1)) * (cI2 * L2)) (-V) := by
  refine eqv_trans (CE.eqv [ofR (R.ofQ (qr 2 0)), L2] (e1 := .mul (.const (-mq 1)) (.mul (.mul .ci (.var 0)) (.var 1)))
    (e2 := .neg (.mul .ci (.mul (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)) ?_
  exact neg_respects (eqv_trans (mul_respects (eqv_refl _) hL) hG)

/-- **The `k`-th term**: `∫ tfW(rE t)(1/(k+1) − 1/(rE t + k)) dt = wInt0/(k+1) − J_k`. -/
theorem wsF_val (k : Nat) :
    Eqv (LInt (wsF k) (wsF_loc k).2 (tdecay_m ws_tpb k)) (ofR (R.ofQ (invSucc k)) * wInt0 + -ofR (Jr k)) := by
  have UG := (gA_loc k).2
  have DG := (gA_dec k).2
  have U2 := locuc_sc2 UG
  have D2 := decay_sc2 DG
  have U2n := locuc_neg U2
  have D2n := decay_neg D2
  have UC := locuc_cmul cI2 U2n
  have DC := decay_cmul cI2 D2n
  have UM := locuc_cmul (ofR (R.ofQ (-mq 1))) UC
  have DM := decay_cmul (ofR (R.ofQ (-mq 1))) DC
  have UW := locuc_cmul (ofR (R.ofQ (invSucc k))) w0_loc.2
  have DW := decay_cmul (ofR (R.ofQ (invSucc k))) w0_dec
  have UA := locuc_add UW UM
  have DA := tdecay_add' DW DM
  have c1 := LInt_congr (wsF_loc k).2 (tdecay_m ws_tpb k) UA DA (wsF_pt k)
  have c2 := LInt_add' UW DW UM DM UA DA
  have c3 := LInt_cmul (ofR (R.ofQ (invSucc k))) w0_loc.2 w0_dec UW DW
  have c4 := LInt_cmul (ofR (R.ofQ (-mq 1))) UC DC UM DM
  have c5 := LInt_cmul cI2 U2n D2n UC DC
  have c6 := LInt_neg U2 D2 U2n D2n
  have c7 := LInt_scale (p := 2) (q := 0) (by decide) UG DG U2 D2
  have c8 := gA_int k UG DG
  refine eqv_trans c1 (eqv_trans c2 (add_respects c3 (eqv_trans c4 ?_)))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans c5 (mul_respects (eqv_refl _) c6))) ?_
  exact wsF_alg _ _ _ (eqv_trans c7 c8) (JA_val k)

end Cx

end TDLean.Constructive
