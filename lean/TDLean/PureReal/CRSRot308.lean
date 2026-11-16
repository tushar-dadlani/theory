/-
  TDLean.PureReal.CRSRot308 -- **H252: the rotated representation of `Λ₀`, with no axioms at all** (the parts of `TDLean.Constructive.CxRSRot` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave299.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDirMisc308
import TDLean.PureReal.CRSThetaHolo308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The real axis -/

theorem clS_real (φ : Q) (hφ : Q.Le 0 φ) (x : R) : Eqv (clS φ ⟨x, R.ofQ 0⟩) (ofR (R.rpos x)) :=
  ⟨R.eqv_refl _, R.clampQ_eqv (R.le_refl _) (R.ofQ_le hφ)⟩

theorem negR_mul_ofR (a b : R) : Eqv (-(ofR a) * ofR b) (-ofR (a * b)) :=
  ⟨RE.eqvQ [a, b] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel),
   RE.eqvQ [a, b] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .neg (.const 0)) (by decide +kernel)⟩

/-- `e^{v u₀} tₘ(u₀) = thT v m (x⁺)` for `u₀ = clS ⟨x, 0⟩`. -/
theorem term_real (v : C) (φ : Q) (hφ : Q.Le 0 φ) (x : R) (m : Nat) :
    Eqv (cexp (v * clS φ ⟨x, R.ofQ 0⟩) * tmC m (clS φ ⟨x, R.ofQ 0⟩)) (thT v m (R.rpos x)) := by
  have e := clS_real φ hφ x
  have he : Eqv (cexp (clS φ ⟨x, R.ofQ 0⟩)) (ofR (R.exp (R.rpos x))) := eqv_trans (cexp_respects e) (cexp_ofR _)
  refine eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (add_respects (mul_respects (eqv_refl _) e) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) he) (negR_mul_ofR _ _)

/-- **The real theta integrand is the restriction of `Hth` to the real axis.** -/
theorem Gv_eq_Hth (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) (x : R) : Eqv (Gv v hS x) (Hth v φ hc hφ ⟨x, R.ofQ 0⟩) := by
  have hb : DBound (fun n => cexp (v * clS φ ⟨x, R.ofQ 0⟩) * tmC n (clS φ ⟨x, R.ofQ 0⟩))
      (cxM (cexp (v * clS φ ⟨x, R.ofQ 0⟩)) * (Kk + 1)) 0 := fun n => by
    refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (n1_le_cxM _)
      (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) (clS_DK hc hφ _) n) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) ?_)
    exact R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (qn (cxM (cexp (v * clS φ ⟨x, R.ofQ 0⟩))))) (.mul (.const (qn (Kk + 1))) (.var 0)))
      (e2 := .mul (.const (qn (cxM (cexp (v * clS φ ⟨x, R.ofQ 0⟩)) * (Kk + 1)))) (.var 0)) fun vv => by show Q.Eqv ((qn (cxM (cexp (v * clS φ ⟨x, R.ofQ 0⟩)))) * ((qn (Kk + 1)) * (vv 0))) ((qn (cxM (cexp (v * clS φ ⟨x, R.ofQ 0⟩)) * (Kk + 1))) * (vv 0)); generalize vv 0 = v0; pring)
  have h1 : Eqv (Hth v φ hc hφ ⟨x, R.ofQ 0⟩)
      (dLim (fun n => cexp (v * clS φ ⟨x, R.ofQ 0⟩) * tmC n (clS φ ⟨x, R.ofQ 0⟩)) hb) :=
    eqv_symm (dLim_cmul _ (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) (clS_DK hc hφ _)) hb)
  exact eqv_symm (eqv_trans h1 (dLim_congr _ _ fun m => term_real v φ hφ x m))

/-! ## The line `Im u = φ` -/

/-- The restriction of `Hth` to `Im u = φ`. -/
abbrev gth (v : C) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (x : R) : C := Hth v φ hc hφ ⟨x, R.ofQ φ⟩

theorem clS_idem (φ : Q) (hφ : Q.Le 0 φ) (z : C) : Eqv (clS φ (clS φ z)) (clS φ z) :=
  ⟨R.rpos_of_nonneg (R.rpos_nonneg _), R.clampQ_eqv (R.clampQ_lo _ _ _) (R.clampQ_hi hφ _)⟩

theorem Hth_clS (v : C) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : C) :
    Eqv (Hth v φ hc hφ z) (Hth v φ hc hφ (clS φ z)) :=
  eqv_symm (mul_respects (cexp_respects (mul_respects (eqv_refl _) (clS_idem φ hφ z)))
    (Psi_respects (clS_idem φ hφ z) _ _))

theorem clS_in {φ : Q} (hφ : Q.Lt 0 φ) {A : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn A))) (y : R) :
    (rHS A hφ).In (clS φ ⟨x, y⟩) :=
  ⟨⟨R.rpos_nonneg _, R.le_trans (R.le_trans (R.le_abs_self' _) (R.rpos_abs x))
      (R.le_trans hx (R.ofQ_le (mq_le_of (Nat.le_succ A))))⟩,
   ⟨R.clampQ_lo _ _ _, R.clampQ_hi (Q.le_of_lt hφ) _⟩⟩

theorem gth_locuc {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    LocUC (gth v φ hc (Q.le_of_lt hφ)) (fun A k => ωUS S Kk Bb A k) := by
  intro A k x y hx hy hxy
  have hU := Hth_ucs hS hc hφ hbB A
  refine R.le_of_eqv_of_le (n1_respects (add_respects (Hth_clS v φ hc _ ⟨x, R.ofQ φ⟩)
    (neg_respects (Hth_clS v φ hc _ ⟨y, R.ofQ φ⟩)))) (hU k _ _ (clS_in hφ hx _) (clS_in hφ hy _) ?_)
  show R.Le (R.abs (R.rpos x + -R.rpos y) + R.abs (R.clampQ 0 φ (R.ofQ φ) + -R.clampQ 0 φ (R.ofQ φ))) _
  refine R.le_trans (R.add_le_add (R.rpos_lip x y) (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.add_neg_self' _))
    R.abs_zero_eqv))) (R.le_trans (R.le_of_eqv (R.add_zero0 _)) hxy)

theorem gth_rdecay {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    RDecay (gth v φ hc (Q.le_of_lt hφ)) (KsTh S Kk Bb) := fun n x hx =>
  Hth_decay hS hc _ hbB n ⟨x, R.ofQ φ⟩ hx (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _)

/-- `X(v) = ∫_{[0, iφ]} H_v + ∫_0^∞ H_v(x + iφ) dx`. -/
def Xrot (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) : C :=
  vpiece (Hth v φ hc (Q.le_of_lt hφ)) hφ hbB (Hth_ucs hS hc hφ hbB 0) +
    HInt (gth v φ hc (Q.le_of_lt hφ)) (gth_locuc hS hc hφ hbB) (gth_rdecay hS hc hφ hbB)

/-- **One half-line integral of `Λ₀`, rotated**: `I(v) = X(v)`. -/
theorem Iw_rot (v : C) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv (Iw v) (Xrot v (n1_le_cxM v) hc hφ hbB) :=
  hint_rotate (Hth_respects v φ hc _) hφ hbB (Hth_ucs (n1_le_cxM v) hc hφ hbB) (Hth_deriv (n1_le_cxM v) hc hφ hbB)
    (Hth_decay (n1_le_cxM v) hc _ hbB) (Gv_eq_Hth v (n1_le_cxM v) hc _) (fun _ => eqv_refl _)
    (Gv_locuc v (n1_le_cxM v)) (Gv_rdecay v (n1_le_cxM v)) (gth_locuc (n1_le_cxM v) hc hφ hbB)
    (gth_rdecay (n1_le_cxM v) hc hφ hbB)

/-! ## Conjugation -/

theorem conj_resp2 {a b : C} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem conj_conj' (z : C) : Eqv (conj (conj z)) z := ⟨R.eqv_refl _, R.neg_neg_eqv _⟩

theorem conj_ofR' (r : R) : Eqv (conj (ofR r)) (ofR r) :=
  ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

theorem conj_exp (w : C) : Eqv (conj (cexp w)) (cexp (conj w)) := eqv_symm (exp_conj w)

theorem intI_conj {g : R → C} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (h : UCI (fun t => conj (g t)) M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun t => conj (g t)) h ha hb) (conj (intI g hg ha hb)) :=
  intI_of_spec h ha hb (R.integral_spec (reUCI hg) ha hb) (R.IsIntegralOn_neg (R.integral_spec (imUCI hg) ha hb))

theorem conj_neg' (z : C) : Eqv (conj (-z)) (-conj z) := eqv_refl _

theorem thT_conj (v : C) (m : Nat) (t : R) : Eqv (thT (conj v) m t) (conj (thT v m t)) := by
  refine eqv_trans (cexp_respects ?_) (eqv_symm (conj_exp _))
  exact eqv_symm (eqv_trans (conj_add' _ _) (add_respects (eqv_trans (conj_mul' _ _)
    (mul_respects (eqv_refl _) (conj_ofR' _))) (eqv_trans (conj_neg' _) (neg_respects (conj_ofR' _)))))

theorem dsum_conj (f : Nat → C) : ∀ N, Eqv (dsum (fun n => conj (f n)) N) (conj (dsum f N))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_conj f N) (eqv_refl _)) (eqv_symm (conj_add' _ _))

theorem dbound_conj {f : Nat → C} {K j : Nat} (hf : DBound f K j) : DBound (fun n => conj (f n)) K j :=
  fun n => R.le_of_eqv_of_le (n1_conj _) (hf n)

/-- **Series commute with conjugation.** -/
theorem dLim_conj {f : Nat → C} {K j K' j' : Nat} (hf : DBound f K j) (hf' : DBound (fun n => conj (f n)) K' j') :
    Eqv (dLim (fun n => conj (f n)) hf') (conj (dLim f hf)) := by
  refine dLim_eqv_of hf' (Cn := 2) (fun k => dμ K j k) fun k N hN => ?_
  have e := dLim_spec hf k N hN
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (dsum_conj f N) (eqv_refl _))
    (eqv_symm (eqv_trans (conj_add' _ _) (add_respects (eqv_refl _) (conj_neg' _)))))) ?_
  refine R.le_of_eqv_of_le (n1_conj _) (R.le_trans e (R.le_of_eqv (R.ofQ_eqv (by pring))))

theorem locuc_conj {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) : LocUC (fun x => conj (f x)) ω :=
  fun A k x y hx hy h => R.le_of_eqv_of_le (R.eqv_trans (n1_respects (eqv_symm (eqv_trans (conj_add' _ _)
    (add_respects (eqv_refl _) (conj_neg' _))))) (n1_conj _)) (hU A k x y hx hy h)

theorem rdecay_conj {f : R → C} {K : Nat} (hD : RDecay f K) : RDecay (fun x => conj (f x)) K :=
  fun n u hu => R.le_of_eqv_of_le (n1_conj _) (hD n u hu)

/-- **Half-line integrals commute with conjugation.** -/
theorem HInt_conj {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC (fun x => conj (f x)) ω') (hD' : RDecay (fun x => conj (f x)) K') :
    Eqv (HInt (fun x => conj (f x)) hU' hD') (conj (HInt f hU hD)) :=
  eqv_trans (dLim_congr _ (dbound_conj (hpiece_bound hU hD)) fun n =>
    intI_conj (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) q_abs0 q_abs1) (dLim_conj _ _)

/-- `Gv (conj v) = conj (Gv v)`. -/
theorem Gv_conj (v : C) {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) (hS' : R.Le (n1 (conj v)) (R.ofQ (qn S')))
    (x : R) : Eqv (Gv (conj v) hS' x) (conj (Gv v hS x)) :=
  eqv_trans (dLim_congr _ (dbound_conj (rpb_dbound (thTc_rpb hS) x)) fun m => thT_conj v m (R.rpos x)) (dLim_conj _ _)

/-- **`I(v) = conj I(conj v)`.** -/
theorem Iw_conj (v : C) : Eqv (Iw v) (conj (Iw (conj v))) := by
  have h1 : ∀ x, Eqv (GV v x) (conj (GV (conj v) x)) := fun x =>
    eqv_trans (Gv_congr (eqv_symm (conj_conj' v)) (n1_le_cxM v) (n1_le_cxM (conj (conj v))) x)
      (Gv_conj (conj v) (n1_le_cxM (conj v)) (n1_le_cxM (conj (conj v))) x)
  show Eqv (HInt (GV v) (Gv_locuc v (n1_le_cxM v)) (Gv_rdecay v (n1_le_cxM v))) _
  exact eqv_trans (HInt_congr _ _ (locuc_conj (Gv_locuc (conj v) (n1_le_cxM _))) (rdecay_conj (Gv_rdecay (conj v) (n1_le_cxM _))) h1)
    (HInt_conj (Gv_locuc (conj v) (n1_le_cxM _)) (Gv_rdecay (conj v) (n1_le_cxM _)) _ _)

/-! ## The rotated representation -/

/-- **`Λ₀(w) = X(w) + conj X(conj(½ − w))`.** -/
theorem Lz_rot (w : C) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv (Lz w) (Xrot w (n1_le_cxM w) hc hφ hbB + conj (Xrot (conj (hf + -w)) (n1_le_cxM _) hc hφ hbB)) :=
  add_respects (Iw_rot w hc hφ hbB) (eqv_trans (Iw_conj _) (conj_resp2 (Iw_rot _ hc hφ hbB)))

theorem Hth_resp_v {v v' : C} (e : Eqv v v') (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : C) :
    Eqv (Hth v φ hc hφ z) (Hth v' φ hc hφ z) :=
  mul_respects (cexp_respects (mul_respects e (eqv_refl _))) (eqv_refl _)

theorem Xrot_resp {v v' : C} (e : Eqv v v') {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 v') (R.ofQ (qn S'))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) : Eqv (Xrot v hS hc hφ hbB) (Xrot v' hS' hc hφ hbB) :=
  add_respects (intI_congr _ _ _ _ _ _ fun t => mul_respects (Hth_resp_v e φ hc _ _) (eqv_refl _))
    (HInt_congr _ _ _ _ fun x => Hth_resp_v e φ hc _ _)

/-- On the critical line `conj(½ − w) = w`. -/
theorem conj_hfw_line (t : R) : Eqv (conj (hf + -wLine t)) (wLine t) :=
  ⟨RE.eqvQ [] (e1 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3)))) (e2 := .const (invSucc 3))
      (by decide +kernel),
   RE.eqvQ [t] (e1 := .neg (.add (.const 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) (by decide +kernel)⟩

/-- **On the critical line `Λ₀(w) = X(w) + conj X(w)`**, `w = ¼ + it/2`. -/
theorem Lz_line (t : R) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv (Lz (wLine t)) (Xrot (wLine t) (n1_le_cxM _) hc hφ hbB + conj (Xrot (wLine t) (n1_le_cxM _) hc hφ hbB)) :=
  eqv_trans (Lz_rot (wLine t) hc hφ hbB) (add_respects (eqv_refl _) (conj_resp2 (Xrot_resp (conj_hfw_line t) _ _ hc hφ hbB)))

theorem crsrot_re1 (v0 : Q) :
    Q.Eqv ((v0) + (v0)) ((qn 2) * (v0)) := by pring

theorem Lz_line_re (t : R) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    R.Eqv (Lz (wLine t)).re (R.ofQ (qn 2) * (Xrot (wLine t) (n1_le_cxM _) hc hφ hbB).re) :=
  R.eqv_trans (Lz_line t hc hφ hbB).1 (RE.eqv [(Xrot (wLine t) (n1_le_cxM _) hc hφ hbB).re]
    (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (qn 2)) (.var 0)) fun v => crsrot_re1 (v 0))

theorem Lz_line_im (t : R) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    R.Eqv (Lz (wLine t)).im (R.ofQ 0) :=
  R.eqv_trans (Lz_line t hc hφ hbB).2 (R.add_neg_self' _)

/-- **`Ξ(t) = 2w(w − ½)(X + conj X) + ½`**, `w = ¼ + it/2`: the rotated representation of `Ξ`. -/
theorem Xi_line_rot (t : R) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv (Xi (wLine t)) ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) *
      (Xrot (wLine t) (n1_le_cxM _) hc hφ hbB + conj (Xrot (wLine t) (n1_le_cxM _) hc hφ hbB)) + hf) :=
  add_respects (mul_respects (eqv_refl _) (Lz_line t hc hφ hbB)) (eqv_refl _)

end C

end TDLean.PureReal
