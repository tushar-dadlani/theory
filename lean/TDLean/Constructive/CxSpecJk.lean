/-
  TDLean.Constructive.CxSpecJk -- **W916: the `k`-th digamma term of a spectral weight** (move 10, family certificates).

  For a spectral weight `S` (`Cx.Spec`) with nonnegative frequencies (`Cx.SpecPos`), on the line `Im z = 1`:
  * `Cx.gAkS S k w = H(w+i)·K_a(w+i)` and **`Cx.gAS_point`**: `gAkS = c₀ψ_{0,k} + Σ_j c_j(ψ_{λ_j,k} + ψ_{−λ_j,k})`
    (`ψ_{m,k} = Cx.lineA k m 1`, from `Cx.sl_point`, W910); line data `Cx.slCombA_loc`, `Cx.slCombA_dec`;
  * **`Cx.slCombA_int`**: `∫ gAkS = Σ_j c_j·(−V_{−λ_j,k})` (`Cx.slVA`; `Cx.JA_pos` for the frequencies `0, λ_j ≥ 0`,
    `Cx.JA_neg` for `−λ_j ≤ 0`, W897);
  * **`Cx.gwsF_valS`**: `∫ gwsF S.adm k = gwInt0 S.adm/(k+1) − i·∫ gAkS`;
  * **`Cx.gwsF_realS`**: `= gwInt0 S.adm/(k+1) − J_S(k)` with the real `J_S(k) = Σ_j c_j·VAr(−λ_j, p_k, q_k, e^{λ_j p_k})`
    (`Cx.JrS`, the per-frequency value of `Cx.VA_eval`, W898).

  The W899 statements for the hat, made generic in the frequency list. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWPsi

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight times `K_a` on `Im z = 1` -/

/-- **`H(w + i)·K_a(w + i)`.** -/
abbrev gAkS (S : Spec) (k : Nat) (w : R) : Cx := spH S.L ⟨w, R.ofQ (mq 1)⟩ * KAk k ⟨w, R.ofQ (mq 1)⟩

/-- The combination `c₀ψ_u + Σ_j c_j(ψ_{u+λ_j} + ψ_{u−λ_j})`. -/
def slCombA (k : Nat) (c0 : Cx) : List (Q × Q) → R → R → Cx
  | [], u, w => c0 * lineA k u (mq 1) w
  | p :: L, u, w => ofR (R.ofQ p.2) * (lineA k (u + R.ofQ p.1) (mq 1) w + lineA k (u + R.ofQ (-p.1)) (mq 1) w) +
      slCombA k c0 L u w

theorem slA_nil_alg (c X K : Cx) : Eqv (c * X * K) (c * (X * K)) :=
  CE.eqv [c, X, K] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem slA_cons_alg (C X1 X2 Rr K : Cx) : Eqv ((C * (X1 + X2) + Rr) * K) (C * (X1 * K + X2 * K) + Rr * K) :=
  CE.eqv [C, X1, X2, Rr, K] (e1 := .mul (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3)) (.var 4))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 4)))) (.mul (.var 3) (.var 4)))
    (fun v => by cering) (fun v => by cering)

theorem slA_dist (k : Nat) (c0 : Cx) (u w : R) :
    ∀ L : List (Q × Q), Eqv (slComb c0 L u w * KAk k ⟨w, R.ofQ (mq 1)⟩) (slCombA k c0 L u w)
  | [] => eqv_trans (slA_nil_alg _ _ _) (mul_respects (eqv_refl _) (pk_comm k _ w))
  | _ :: L => eqv_trans (slA_cons_alg _ _ _ _ _) (add_respects (mul_respects (eqv_refl _)
      (add_respects (pk_comm k _ w) (pk_comm k _ w))) (slA_dist k c0 u w L))

/-- **The pointwise split** of `H·K_a` on `Im z = 1`. -/
theorem gAS_point (S : Spec) (k : Nat) (w : R) : Eqv (gAkS S k w) (slCombA k S.c0 S.L (R.ofQ 0) w) := by
  have e0 : Eqv (spH S.L ⟨w, R.ofQ (mq 1)⟩) (spLine S.L (R.ofQ 0) w) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eIm_zero _)) (CE.eqv [spH S.L ⟨w, R.ofQ (mq 1)⟩] (e1 := .mul (.var 0)
      (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  exact eqv_trans (mul_respects (eqv_trans e0 (sl_point S (R.ofQ 0) w)) (eqv_refl _)) (slA_dist k S.c0 (R.ofQ 0) w S.L)

/-! ## Line data -/

def slCombA_loc (k : Nat) (c0 : Cx) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (L : List (Q × Q)) → (ω : Nat → Nat → Nat) ×' LocUC (slCombA k c0 L u) ω
  | [] => ⟨_, locuc_cmul c0 (lineA_loc k hu hY1).2⟩
  | p :: L => ⟨_, locuc_add (locuc_cmul (ofR (R.ofQ p.2)) (locuc_add (lineA_loc k (sl_abs hu p.1) hY1).2
      (lineA_loc k (sl_abs hu (-p.1)) hY1).2)) (slCombA_loc k c0 hu L).2⟩

def slCombA_dec (k : Nat) (c0 : Cx) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (L : List (Q × Q)) → (K : Nat) ×' TDecay (slCombA k c0 L u) K
  | [] => ⟨_, decay_cmul c0 (lineA_tdecay k hu (far0_up (Q.le_refl (mq 1))) (farA_up (k := k) (Q.le_refl (mq 1))) hY1)⟩
  | p :: L => ⟨_, tdecay_add' (decay_cmul (ofR (R.ofQ p.2)) (tdecay_add'
      (lineA_tdecay k (sl_abs hu p.1) (far0_up (Q.le_refl (mq 1))) (farA_up (k := k) (Q.le_refl (mq 1))) hY1)
      (lineA_tdecay k (sl_abs hu (-p.1)) (far0_up (Q.le_refl (mq 1))) (farA_up (k := k) (Q.le_refl (mq 1))) hY1)))
      (slCombA_dec k c0 hu L).2⟩

def gAS_loc (S : Spec) (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (gAkS S k) ω :=
  ⟨_, locuc_congr (fun w => eqv_symm (gAS_point S k w)) (slCombA_loc k S.c0 hu00 S.L).2⟩

def gAS_dec (S : Spec) (k : Nat) : (K : Nat) ×' TDecay (gAkS S k) K :=
  ⟨_, decay_congr (fun w => eqv_symm (gAS_point S k w)) (slCombA_dec k S.c0 hu00 S.L).2⟩

/-! ## The integral -/

/-- All frequencies nonnegative. -/
def SpecPos : List (Q × Q) → Prop
  | [] => True
  | p :: L => Q.Le 0 p.1 ∧ SpecPos L

/-- `Σ_j c_j·(0 + (−V_{−λ_j,k}))`. -/
def slVA (k : Nat) : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: L => ofR (R.ofQ p.2) * (ofR (R.ofQ 0) + -VAk k (R.ofQ 0 + R.ofQ (-p.1))) + slVA k L

theorem sp_negle {l : Q} (h : Q.Le 0 l) : R.Le (R.ofQ 0 + R.ofQ (-l)) (R.ofQ 0) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.neg_le_neg' h)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (-0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))

theorem sp_posge {l : Q} (h : Q.Le 0 l) : R.Le (R.ofQ 0) (R.ofQ 0 + R.ofQ l) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add (R.le_refl _) (R.ofQ_le h))

/-- **`∫ (c₀ψ_0 + Σ_j c_j(ψ_{λ_j} + ψ_{−λ_j})) = c₀·0 + Σ_j c_j·(−V_{−λ_j,k})`.** -/
theorem slCombA_int (k : Nat) (c0 : Cx) :
    ∀ (L : List (Q × Q)), SpecPos L →
      Eqv (LInt (slCombA k c0 L (R.ofQ 0)) (slCombA_loc k c0 hu00 L).2 (slCombA_dec k c0 hu00 L).2)
        (c0 * ofR (R.ofQ 0) + slVA k L)
  | [], _ => by
    have F := far0_up (Q.le_refl (mq 1))
    have A := farA_up (k := k) (Q.le_refl (mq 1))
    have U := (lineA_loc k hu00 hY1).2
    have D := lineA_tdecay k hu00 F A hY1
    exact eqv_trans (LInt_cmul c0 U D (slCombA_loc k c0 hu00 []).2 (slCombA_dec k c0 hu00 []).2)
      (eqv_trans (mul_respects (eqv_refl _) (JA_pos k hu00 (R.le_refl _) U D)) (eqv_symm (sl_tail_alg _)))
  | p :: L, ⟨h0, hL⟩ => by
    have F := far0_up (Q.le_refl (mq 1))
    have A := farA_up (k := k) (Q.le_refl (mq 1))
    have U1 := (lineA_loc k (sl_abs hu00 p.1) hY1).2
    have U2 := (lineA_loc k (sl_abs hu00 (-p.1)) hY1).2
    have D1 := lineA_tdecay k (sl_abs hu00 p.1) F A hY1
    have D2 := lineA_tdecay k (sl_abs hu00 (-p.1)) F A hY1
    have U12 := locuc_add U1 U2
    have D12 := tdecay_add' D1 D2
    have UP := locuc_cmul (ofR (R.ofQ p.2)) U12
    have DP := decay_cmul (ofR (R.ofQ p.2)) D12
    have a1 := LInt_add' UP DP (slCombA_loc k c0 hu00 L).2 (slCombA_dec k c0 hu00 L).2 (slCombA_loc k c0 hu00 (p :: L)).2
      (slCombA_dec k c0 hu00 (p :: L)).2
    have k1 := LInt_cmul (ofR (R.ofQ p.2)) U12 D12 UP DP
    have a2 := LInt_add' U1 D1 U2 D2 U12 D12
    refine eqv_trans a1 (eqv_trans (add_respects (eqv_trans k1 (mul_respects (eqv_refl _) (eqv_trans a2
      (add_respects (JA_pos k (sl_abs hu00 p.1) (sp_posge h0) U1 D1) (JA_neg k (sl_abs hu00 (-p.1)) (sp_negle h0) U2 D2)))))
      (slCombA_int k c0 L hL)) ?_)
    exact sl_add_alg _ _ _

/-- **`∫ H(x+i)K_a(x+i) dx = Σ_j c_j·(−V_{−λ_j,k})`** for any line data. -/
theorem gAS_int (S : Spec) (hp : SpecPos S.L) (k : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (gAkS S k) ω) (hD : TDecay (gAkS S k) K) :
    Eqv (LInt (gAkS S k) hU hD) (S.c0 * ofR (R.ofQ 0) + slVA k S.L) :=
  eqv_trans (LInt_congr hU hD (slCombA_loc k S.c0 hu00 S.L).2 (slCombA_dec k S.c0 hu00 S.L).2 (gAS_point S k))
    (slCombA_int k S.c0 S.L hp)

/-! ## The `k`-th term -/

/-- **`adW(w)(1/(k+1) − 1/(w+k)) = adW(w)/(k+1) − 2i·gAkS(−2t)`.** -/
theorem gwsF_ptS (S : Spec) (k : Nat) (t : R) :
    Eqv (gwsF S.adm k t) (ofR (R.ofQ (invSucc k)) * adW S.adm (rE t) +
      ofR (R.ofQ (-mq 1)) * (cI2 * gAkS S k (R.ofQ (qr 2 0) * -t))) := by
  show Eqv (adW S.adm (rE t) * (ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (mq k))) (wsA t k)))
    (ofR (R.ofQ (invSucc k)) * adW S.adm (rE t) + ofR (R.ofQ (-mq 1)) * (cI2 * (spH S.L ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ *
      KAk k ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩)))
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (inv_eqA k t)))) ?_
  exact eqv_trans (wsF_alg2 _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (adW_rE S.adm t) (eqv_refl _)))))

/-- **The `k`-th term**: `∫ adW S.adm (rE t)(1/(k+1) − 1/(rE t + k)) dt = gwInt0/(k+1) − i·∫ gAkS`. -/
theorem gwsF_valS (S : Spec) (hp : SpecPos S.L) (k : Nat) :
    Eqv (LInt (gwsF S.adm k) (gwsF_loc S.adm k).2 (tdecay_m (gws_tpb S.adm) k))
      (ofR (R.ofQ (invSucc k)) * gwInt0 S.adm + -(cI * (S.c0 * ofR (R.ofQ 0) + slVA k S.L))) := by
  have UG := (gAS_loc S k).2
  have DG := (gAS_dec S k).2
  have U2 := locuc_sc2 UG
  have D2 := decay_sc2 DG
  have U2n := locuc_neg U2
  have D2n := decay_neg D2
  have UC := locuc_cmul cI2 U2n
  have DC := decay_cmul cI2 D2n
  have UM := locuc_cmul (ofR (R.ofQ (-mq 1))) UC
  have DM := decay_cmul (ofR (R.ofQ (-mq 1))) DC
  have UW := locuc_cmul (ofR (R.ofQ (invSucc k))) (gw0_loc S.adm).2
  have DW := decay_cmul (ofR (R.ofQ (invSucc k))) (gw0_dec S.adm)
  have UA := locuc_add UW UM
  have DA := tdecay_add' DW DM
  have c1 := LInt_congr (gwsF_loc S.adm k).2 (tdecay_m (gws_tpb S.adm) k) UA DA (gwsF_ptS S k)
  have c2 := LInt_add' UW DW UM DM UA DA
  have c3 := LInt_cmul (ofR (R.ofQ (invSucc k))) (gw0_loc S.adm).2 (gw0_dec S.adm) UW DW
  have c4 := LInt_cmul (ofR (R.ofQ (-mq 1))) UC DC UM DM
  have c5 := LInt_cmul cI2 U2n D2n UC DC
  have c6 := LInt_neg U2 D2 U2n D2n
  have c7 := LInt_scale (p := 2) (q := 0) (by decide) UG DG U2 D2
  have c8 := gAS_int S hp k UG DG
  refine eqv_trans c1 (eqv_trans c2 (add_respects c3 (eqv_trans c4 ?_)))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans c5 (mul_respects (eqv_refl _) c6))) ?_
  exact wsF_alg _ _ _ (eqv_trans c7 c8) (eqv_refl _)

/-! ## The real form -/

/-- The per-frequency value `VAr(−λ, p_k, q_k, e^{λ p_k})`. -/
abbrev Jr1 (k : Nat) (l : Q) : R :=
  VAr (R.ofQ 0 + R.ofQ (-l)) (pR k) (qR k) (R.exp (-((R.ofQ 0 + R.ofQ (-l)) * pR k)))

/-- **`J_S(k) = Σ_j c_j·VAr(−λ_j, p_k, q_k, e^{λ_j p_k})`.** -/
def JrS (k : Nat) : List (Q × Q) → R
  | [] => R.ofQ 0
  | p :: L => R.ofQ p.2 * Jr1 k p.1 + JrS k L

theorem jr_piece (c V : R) : R.Eqv (-(R.ofQ 1 * (c * (R.ofQ 0 + -V)))) (c * V) :=
  RE.eqv [c, V] (e1 := .neg (.mul (.const 1) (.mul (.var 0) (.add (.const 0) (.neg (.var 1))))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem jr_cons_alg (X Y : Cx) : Eqv (cI * (X + Y)) (cI * X + cI * Y) :=
  CE.eqv [X, Y] (e1 := .mul .ci (.add (.var 0) (.var 1))) (e2 := .add (.mul .ci (.var 0)) (.mul .ci (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem slVA_real (k : Nat) : ∀ L : List (Q × Q), Eqv (cI * slVA k L) (ofR (JrS k L))
  | [] => eqv_trans (iq_ir cI_i (rq_refl _)) ⟨R.eqv_refl _, RE.eqv [] (e1 := .mul (.const 1) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩
  | p :: L => by
    have hv := JA_v k (R.ofQ 0 + R.ofQ (-p.1))
    have h1 : Eqv (ofR (R.ofQ p.2) * (ofR (R.ofQ 0) + -VAk k (R.ofQ 0 + R.ofQ (-p.1))))
        ⟨R.ofQ 0, R.ofQ p.2 * (R.ofQ 0 + -Jr1 k p.1)⟩ :=
      iq_ri (rq_refl _) (iq_add (iq_refl (R.ofQ 0)) (iq_ineg hv))
    have h2 := eqv_trans (iq_ii cI_i h1) (ofR_respR (jr_piece _ _))
    exact eqv_trans (jr_cons_alg _ _) (eqv_trans (add_respects h2 (slVA_real k L)) (eqv_symm (ofR_add _ _)))

theorem jr_c0_alg (c X : Cx) : Eqv (cI * (c * ofR (R.ofQ 0) + X)) (cI * X) :=
  CE.eqv [c, X] (e1 := .mul .ci (.add (.mul (.var 0) (.const 0)) (.var 1))) (e2 := .mul .ci (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- **The `k`-th term, real form**: `∫ gwsF S.adm k = gwInt0 S.adm/(k+1) − J_S(k)`. -/
theorem gwsF_realS (S : Spec) (hp : SpecPos S.L) (k : Nat) :
    Eqv (LInt (gwsF S.adm k) (gwsF_loc S.adm k).2 (tdecay_m (gws_tpb S.adm) k))
      (ofR (R.ofQ (invSucc k)) * gwInt0 S.adm + -ofR (JrS k S.L)) :=
  eqv_trans (gwsF_valS S hp k) (add_respects (eqv_refl _) (neg_respects (eqv_trans (jr_c0_alg _ _) (slVA_real k S.L))))

end Cx

end TDLean.Constructive
