/-
  TDLean.Constructive.CxHardyLam -- **G6b (Hardy): the single-`β` identity**.

  For the Gaussian-weighted transform `Λ(β) = ∫ e^{−εt²}e^{βt}·Bot(t) dt`, `Bot(t) = ∫ H(s)e^{its/2} ds`,
  the contour shift (`Cx.hshift_rect`) and `Cx.fubini_rect` give
  `Λ(β) ≈ ∫_s H(s + 2iβ)·(∫_t e^{−εt²}e^{its/2} dt) ds`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyFG
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `e^{itz/2}` at `z = x + iy` splits as `e^{−ty/2}·e^{itx/2}`. -/
theorem eHt_split (t x y : R) : Eqv (eHt t ⟨x, y⟩) (ofR (R.exp (-(R.ofQ (invSucc 1) * t * y))) * phH t x) := by
  refine eqv_trans (exp_respects ?_) (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _)))
  exact ⟨RE.eqv [t, x, y] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2))))
      (e2 := .add (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2))) (.add (.mul (.const 0) (.var 1))
        (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [t, x, y] (e1 := .add (.mul (.const 0) (.var 2)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem mul_lcomm (a b c : Cx) : Eqv (a * (b * c)) (b * (a * c)) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_comm _ _) (eqv_refl _)) (mul_assoc _ _ _))

section Lam
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- `F_t` on the horizontal line at height `y`. -/
theorem FHt_hp (t : R) (U : Nat) (y : Q) (s : R) :
    Eqv (FHt A hy0 hcos t (hp y (-(mq (U + 1))) (mq (U + 1)) s))
      (ofR (R.exp (-(R.ofQ (invSucc 1) * t * R.ofQ y))) * (HT A hy0 hcos (hp y (-(mq (U + 1))) (mq (U + 1)) s) * phH t (clU U s))) :=
  eqv_trans (mul_respects (eqv_refl _) (eHt_split t _ _)) (mul_lcomm _ _ _)

end Lam

/-! ### `e^{βt}` -/

/-- `e^{βt}`. -/
abbrev eBt (β : Q) (t : R) : Cx := exp (ofR (R.ofQ β * t))

theorem eBt_norm {β : Q} {Bβ M : Nat} (hβ : Q.Le (Q.abs β) (mq Bβ)) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Le (norm (eBt β t)) (R.ofQ (mq (2 * eB (Bβ * M)))) :=
  norm_exp_ball (R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_mul_eqv _ _)))
    (R.le_trans (rmul_le2 (R.abs_ofQ_le hβ) ht (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Bβ)) (.const (mq M))) (e2 := .const (mq (Bβ * M))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))

/-- The modulus of `e^{βt}` on `[−M, M]`. -/
abbrev ωeB (Bβ M k : Nat) : Nat := 2 * (2 * eB (Bβ * M) + 1) * (1 + 1 * eB 1) * (Bβ + 1) * (k + 1)

theorem uci_eBt {β : Q} {Bβ : Nat} (hβ : Q.Le (Q.abs β) (mq Bβ)) (M : Nat) : UCI (eBt β) M (ωeB Bβ M) := by
  intro k t t' ht ht' htt
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = invSucc (ωeB Bβ M k) := ⟨_, rfl⟩
  rw [← hδ] at htt
  have hd : R.Le (norm (ofR (R.ofQ β * t) + -ofR (R.ofQ β * t'))) (R.ofQ (mq Bβ * δ)) := by
    change R.Le (R.abs (R.ofQ β * t + -(R.ofQ β * t')) + R.abs (R.ofQ 0 + -R.ofQ 0)) _
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ β, t, t']
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring))) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 (R.abs_ofQ_le hβ) htt
        (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)))) (R.le_of_eqv (rabs_self_sub _))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (mq Bβ)) (.const δ)) (.const 0)) (e2 := .const (mq Bβ * δ)) fun v => by
      simp only [RE.ev]; qeq
  have hω : Bβ * (0 + 1) ≤ ωeB Bβ M k := by
    unfold ωeB
    have h1 : Bβ ≤ Bβ + 1 := Nat.le_succ _
    have h2 : 1 * 1 ≤ 2 * (2 * eB (Bβ * M) + 1) * (1 + 1 * eB 1) := Nat.mul_le_mul (by omega) (by omega)
    calc Bβ * (0 + 1) = 1 * 1 * Bβ * 1 := by iring
      _ ≤ 2 * (2 * eB (Bβ * M) + 1) * (1 + 1 * eB 1) * (Bβ + 1) * (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h2 h1) (by omega)
  have hMd : Q.Le (mq Bβ * δ) (mq 1) := by
    rw [hδ]; exact Q.le_trans (qsmall' hω) (by unfold Q.Le invSucc mq ofInt; decide)
  have hs := exp_sub_le (ofR (R.ofQ β * t)) (ofR (R.ofQ β * t')) (W := 1) (R.le_trans hd (R.ofQ_le hMd))
  have b1 : R.Le (norm (exp (ofR (R.ofQ β * t'))) * (R.ofQ (mq (1 + 1 * eB 1)) * norm (ofR (R.ofQ β * t) + -ofR (R.ofQ β * t'))))
      (R.ofQ (mq (2 * eB (Bβ * M))) * (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq Bβ * δ))) := by
    have p1 : R.Le (norm (exp (ofR (R.ofQ β * t')))) (R.ofQ (mq (2 * eB (Bβ * M)))) := eBt_norm hβ ht'
    have p2 : R.Le (R.ofQ (mq (1 + 1 * eB 1)) * norm (ofR (R.ofQ β * t) + -ofR (R.ofQ β * t')))
        (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq Bβ * δ)) := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd
    have p4 : R.Le (R.ofQ 0) (R.ofQ (mq (1 + 1 * eB 1)) * norm (ofR (R.ofQ β * t) + -ofR (R.ofQ β * t'))) :=
      R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
    exact rmul_le2 p1 p2 (R.ofQ_le (ofInt_nonneg _)) p4
  have E : R.Eqv (R.ofQ (mq (2 * eB (Bβ * M))) * (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq Bβ * δ)))
      (R.ofQ (mq (2 * eB (Bβ * M)) * (mq (1 + 1 * eB 1) * (mq Bβ * δ)))) :=
    RE.eqv [] (e1 := .mul (.const (mq (2 * eB (Bβ * M)))) (.mul (.const (mq (1 + 1 * eB 1))) (.const (mq Bβ * δ))))
      (e2 := .const (mq (2 * eB (Bβ * M)) * (mq (1 + 1 * eB 1) * (mq Bβ * δ)))) fun _ => Q.eqv_refl _
  have hω2 : (2 * eB (Bβ * M) * (1 + 1 * eB 1) * Bβ) * (k + 1) ≤ ωeB Bβ M k := by
    unfold ωeB
    have h1 : 2 * eB (Bβ * M) ≤ 2 * (2 * eB (Bβ * M) + 1) := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_refl _)) (Nat.le_succ _)) (Nat.le_refl _)
  have Qf : Q.Le (mq (2 * eB (Bβ * M)) * (mq (1 + 1 * eB 1) * (mq Bβ * δ))) (invSucc k) := by
    rw [hδ]
    refine Q.le_trans (Q.le_of_eqv ?_) (qsmall' hω2)
    generalize invSucc (ωeB Bβ M k) = d
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  exact R.le_trans hs (R.le_trans b1 (R.le_trans (R.le_of_eqv E) (R.ofQ_le Qf)))

section Kern
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

/-- `K_y(t, s) = H(s + iy)e^{its/2}`. -/
abbrev Kf (U : Nat) (y : Q) (t s : R) : Cx := HT A hy0 hcos (hp y (-(mq (U + 1))) (mq (U + 1)) s) * phH t (clU U s)

include hy in
theorem Kf_bd {U : Nat} (hU : U + 1 ≤ A) {y : Q} (hy1 : Q.Le 0 y) (hyy : Q.Le y y0) (t s : R) :
    R.Le (norm (Kf A hy0 hcos U y t s)) (R.ofQ (mq (bHT A C0 * 2))) :=
  bd_mul (HT_bd A hy0 hcos hy (hp_box A hy0 hU hy1 hyy s)) (phH_norm t _)

include hy in
theorem uc2_Kf {U M : Nat} (hU : U + 1 ≤ A) (hUM : U + 1 ≤ M) {y : Q} (hy1 : Q.Le 0 y) (hyy : Q.Le y y0) :
    ∃ ω, UC2 (Kf A hy0 hcos U y) M ω := by
  obtain ⟨ωH, hH⟩ := HT_ucs A hy0 hcos hy
  have hHs : UCI (fun s => HT A hy0 hcos (hp y (-(mq (U + 1))) (mq (U + 1)) s)) M ωH := fun k s s' _ _ h =>
    hH k _ _ (hp_box A hy0 hU hy1 hyy s) (hp_box A hy0 hU hy1 hyy s') (R.le_trans (norm_hp_sub _ _ _ s s') h)
  exact ⟨_, uc2_mul (uc2_of_s hHs) (uc2_phU U M hUM)
    (fun _ s _ _ => HT_bd A hy0 hcos hy (hp_box A hy0 hU hy1 hyy s)) (fun t s _ _ => phH_norm t (clU U s))⟩

include hy in
/-- **A weight in `t` times the kernel**: jointly uniformly continuous. -/
theorem uc2_wK {w : R → Cx} {M Bw : Nat} {ωw' : Nat → Nat} (hw : UCI w M ωw')
    (hwb : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (norm (w t)) (R.ofQ (mq Bw)))
    {U : Nat} (hU : U + 1 ≤ A) (hUM : U + 1 ≤ M) {y : Q} (hy1 : Q.Le 0 y) (hyy : Q.Le y y0) :
    ∃ ω, UC2 (fun t s => w t * Kf A hy0 hcos U y t s) M ω := by
  obtain ⟨ωK, hK⟩ := uc2_Kf A hy0 hcos hy hU hUM hy1 hyy
  exact ⟨_, uc2_mul (uc2_of_t hw) hK (fun t _ ht _ => hwb t ht) (fun t s _ _ => Kf_bd A hy0 hcos hy hU hy1 hyy t s)⟩

include hy in
/-- **Bottom versus shifted top**, for one `t`: `|e^{−ty/2}·∫ K_y(t, ·) − ∫ K_0(t, ·)| ≤ 4C|y|`. -/
theorem bot_top {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m)
    (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A') (hU' : U + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    {y : Q} (hyp : Q.Lt 0 y) (hyy : Q.Le y y1) {Yb : Nat} (hyB : Q.Le y (mq Yb)) {M' : Nat} {ω0 ω1 : Nat → Nat}
    (h0 : UCI (Kf A hy0 hcos U 0 t) M' ω0) (h1 : UCI (Kf A hy0 hcos U y t) M' ω1)
    (ha : Q.Le (Q.abs (-(mq (U + 1)))) (mq M')) (hb : Q.Le (Q.abs (mq (U + 1))) (mq M')) :
    R.Le (norm (ofR (R.exp (-(R.ofQ (invSucc 1) * t * R.ofQ y))) * intI (Kf A hy0 hcos U y t) h1 ha hb +
      -intI (Kf A hy0 hcos U 0 t) h0 ha hb))
      ((vC A C0 T U * R.ofQ (Q.abs (y - 0)) + vC A C0 T U * R.ofQ (Q.abs (y - 0))) +
        (vC A C0 T U * R.ofQ (Q.abs (y - 0)) + vC A C0 T U * R.ofQ (Q.abs (y - 0)))) := by
  obtain ⟨ωF, hFs⟩ := FHt_ucs A hy0 hcos hy ht
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hyy0 : Q.Le y y0 := Q.le_trans hyy (Q.le_trans (Q.le_add_of_nonneg_right h4) hy1)
  have hF : UCS (rHk U y hyp).In (FHt A hy0 hcos t) ωF := UCS.mono (fun z hz => rHk_box hU' hy0 hyp hyy0 hz) hFs
  have hM := rHk_bd U hyp hyB
  have hr := hshift_rect A hy0 hcos hy ht hm hA hUA hU' hy1 hyp hyy (by omega) hM hF
  -- the top
  have eT : Eqv (intI (fun s => FHt A hy0 hcos t (hp y (-(mq (U + 1))) (mq (U + 1)) s))
      (hp_uci hF (Q.le_of_lt (rHk U y hyp).hy) (Q.le_refl _) (U + 1 + Yb)) hM.x1 hM.x2)
      (ofR (R.exp (-(R.ofQ (invSucc 1) * t * R.ofQ y))) * intI (Kf A hy0 hcos U y t) h1 ha hb) := by
    have hc := uci_congr (hp_uci hF (Q.le_of_lt (rHk U y hyp).hy) (Q.le_refl _) (U + 1 + Yb)) (fun s => FHt_hp A hy0 hcos t U y s)
    exact eqv_trans (intI_congr _ hc _ _ hM.x1 hM.x2 (fun s => FHt_hp A hy0 hcos t U y s))
      (eqv_trans (intI_congr hc (uci_cmul _ h1) _ _ ha hb (fun _ => eqv_refl _)) (intI_cmul _ h1 _ ha hb))
  have p0 : ∀ s, Eqv (FHt A hy0 hcos t (hp 0 (-(mq (U + 1))) (mq (U + 1)) s)) (Kf A hy0 hcos U 0 t s) := fun s =>
    eqv_trans (FHt_hp A hy0 hcos t U 0 s) (eqv_trans (mul_respects (ofR_respects' (R.eqv_trans (R.exp_respects
      (RE.eqv [t] (e1 := .neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; qeq)) R.exp_zero)) (eqv_refl _)) (one_mulC _))
  have eB0 : Eqv (intI (fun s => FHt A hy0 hcos t (hp 0 (-(mq (U + 1))) (mq (U + 1)) s))
      (hp_uci hF (Q.le_refl _) (Q.le_of_lt (rHk U y hyp).hy) (U + 1 + Yb)) hM.x1 hM.x2) (intI (Kf A hy0 hcos U 0 t) h0 ha hb) :=
    intI_congr _ h0 _ _ ha hb p0
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eT) (neg_respects (eqv_symm eB0)))) hr

end Kern

/-! ### Clamping `t`, and real bounds on intervals -/

theorem rHk_q2' {T M : Nat} (h : T ≤ M) : Q.Le (mq T) (mq M) := by
  unfold Q.Le mq ofInt; push_cast; omega

theorem uc2_clampT {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω) {T0 : Nat} (hT : T0 ≤ M) :
    UC2 (fun t s => F (clM T0 t) s) M ω := fun k t t' v v' _ _ hv hv' htt hvv =>
  hF k _ _ v v' (R.le_trans (clM_abs T0 t) (R.ofQ_le (rHk_q2' hT))) (R.le_trans (clM_abs T0 t') (R.ofQ_le (rHk_q2' hT))) hv hv'
    (R.le_trans (R.abs_clampQ_sub _ _ t t') htt) hvv

theorem uci_of_uc2t {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 (fun t _ => f t) M ω) : UCI f M ω :=
  fun k t t' ht ht' h => hF k t t' (R.ofQ 0) (R.ofQ 0) ht ht' (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _)))
    (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg _))) h
    (rabs_zero_le _ _ (invSucc_nonneg _))

theorem uci_slice {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    UCI (F t) M ω := fun k x y hx hy h => hF k t t x y ht ht hx hy (rabs_zero_le _ _ (invSucc_nonneg _)) h

/-- **Close integrands, close integrals**, with a real bound. -/
theorem intI_close_R {g1 g2 : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M ω1) (h2 : UCI g2 M ω2)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {c : R} (hc : R.Le (R.ofQ 0) c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g1 y + -g2 y)) c) :
    R.Le (norm (intI g1 h1 ha hb + -intI g2 h2 ha hb)) (c * R.ofQ (Q.abs (b - a)) + c * R.ofQ (Q.abs (b - a))) := by
  have hs := uci_sub h1 h2
  have hn : UCI (fun x => -g2 x) M ω2 := fun k x y hx hy hxy =>
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (nn_sub_alg (g2 x) (g2 y))) (norm_neg _)) (h2 k x y hx hy hxy)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (intI_add h1 hn hs ha hb) (add_respects (eqv_refl _)
    (intI_neg h2 hn ha hb))))) (intI_bound_R hs ha hb hc hB)

theorem lam_alg (g e X Bo Tp : Cx) (h : Eqv (e * X) (ofR (R.ofQ 1))) :
    Eqv ((g * e) * Bo + -(g * Tp)) (-((g * e) * (X * Tp + -Bo))) := by
  have e1 : Eqv Tp ((e * X) * Tp) := eqv_trans (eqv_symm (one_mulC Tp)) (mul_respects (eqv_symm h) (eqv_refl _))
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) e1))) ?_
  exact ⟨RE.eqv [g.re, g.im, e.re, e.im, X.re, X.im, Bo.re, Bo.im, Tp.re, Tp.im]
      (e1 := .add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6))
          (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7))))
        (.neg (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 8))
            (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 9)))))
          (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 9))
            (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 8))))))))
      (e2 := .neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
          (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.neg (.var 6))))
        (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
          (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.neg (.var 7)))))))
      fun v => by qring,
    RE.eqv [g.re, g.im, e.re, e.im, X.re, X.im, Bo.re, Bo.im, Tp.re, Tp.im]
      (e1 := .add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7))
          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6)))
        (.neg (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 9))
            (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 8))))
          (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 8))
            (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 9))))))))
      (e2 := .neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
          (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.neg (.var 7))))
        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
          (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.neg (.var 6))))))
      fun v => by qring⟩

theorem eBt_inv (β : Q) (t : R) :
    Eqv (eBt β t * ofR (R.exp (-(R.ofQ (invSucc 1) * t * R.ofQ (β + β))))) (ofR (R.ofQ 1)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_ofR _))) (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects ?_) (eqv_trans (exp_ofR _) (ofR_respects' R.exp_zero))))
  exact ⟨RE.eqv [t] (e1 := .add (.mul (.const β) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.const β) (.const β)))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

section LamS
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

/-- The left integrand `e^{−εt²}e^{βt}·H(s)e^{its/2}`, `t` clamped to `[−T₀, T₀]`. -/
abbrev FLs (E : Nat) (β : Q) (U T0 : Nat) (t s : R) : Cx :=
  (gEa (R.ofQ (invSucc E)) (clM T0 t) * eBt β (clM T0 t)) * Kf A hy0 hcos U 0 (clM T0 t) s

/-- The right integrand `e^{−εt²}·H(s + 2iβ)e^{its/2}`. -/
abbrev FRs (E : Nat) (β : Q) (U T0 : Nat) (t s : R) : Cx :=
  gEa (R.ofQ (invSucc E)) (clM T0 t) * Kf A hy0 hcos U (β + β) (clM T0 t) s

/-- The size of the contour error. -/
abbrev lamCt (A C0 Bβ T0 U : Nat) (y : Q) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq (2 * eB (Bβ * T0))) * ((vC A C0 T0 U * R.ofQ (Q.abs (y - 0)) + vC A C0 T0 U * R.ofQ (Q.abs (y - 0))) +
    (vC A C0 T0 U * R.ofQ (Q.abs (y - 0)) + vC A C0 T0 U * R.ofQ (Q.abs (y - 0)))))

theorem lamCt_nonneg (A C0 Bβ T0 U : Nat) (y : Q) : R.Le (R.ofQ 0) (lamCt A C0 Bβ T0 U y) := by
  have v := vC_nonneg A C0 T0 U
  have q := R.ofQ_le (abs_nonneg (y - 0))
  have p := R.add_nonneg' (R.mul_nonneg v q) (R.mul_nonneg v q)
  exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' p p))

include hy in
/-- **The single-`β` identity**: `|∫_t e^{−εt²}e^{βt}Bot(t) dt − ∫_s ∫_t e^{−εt²}H(s + 2iβ)e^{its/2} dt ds|` is at most
  the contour error. -/
theorem lam_shift {E : Nat} {β : Q} {Bβ : Nat} (hβ : Q.Le (Q.abs β) (mq Bβ)) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m)
    (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A') (hU' : U + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    (hyp : Q.Lt 0 (β + β)) (hyy : Q.Le (β + β) y1) {Yb : Nat} (hyB : Q.Le (β + β) (mq Yb))
    {T0 M : Nat} (hTM : T0 + (U + 1) ≤ M)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωL ωR : Nat → Nat} (hFL : UC2 (FLs A hy0 hcos E β U T0) M ωL) (hFR : UC2 (FRs A hy0 hcos E β U T0) M ωR) :
    R.Le (norm (intI (PhiF hFL hc hd) (PhiF_uci hFL hc hd) ha hb + -intI (PsiF hFR ha hb) (PsiF_uci hFR ha hb) hc hd))
      (lamCt A C0 Bβ T0 U (β + β) * R.ofQ (Q.abs (mq T0 - -(mq T0))) + lamCt A C0 Bβ T0 U (β + β) * R.ofQ (Q.abs (mq T0 - -(mq T0)))) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hyy0 : Q.Le (β + β) y0 := Q.le_trans hyy (Q.le_trans (Q.le_add_of_nonneg_right h4) hy1)
  have hy00 : Q.Le 0 (0 : Q) := Q.le_refl 0
  have fub := fubini_rect hFR ha hb hc hd
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm fub)))) ?_
  refine intI_close_R (PhiF_uci hFL hc hd) (PhiF_uci hFR hc hd) ha hb (lamCt_nonneg A C0 Bβ T0 U _) (fun t _ => ?_)
  have ht1 : R.Le (R.abs (clM T0 (clM M t))) (R.ofQ (mq T0)) := clM_abs T0 _
  have ht1M : R.Le (R.abs (clM T0 (clM M t))) (R.ofQ (mq M)) := R.le_trans ht1 (R.ofQ_le (rHk_q2' (by omega)))
  obtain ⟨ω0, hK0⟩ := uc2_Kf A hy0 hcos hy hU' (show U + 1 ≤ M by omega) hy00 hy0
  obtain ⟨ω1, hK1⟩ := uc2_Kf A hy0 hcos hy hU' (show U + 1 ≤ M by omega) (Q.le_of_lt hyp) hyy0
  have s0 := uci_slice hK0 ht1M
  have s1 := uci_slice hK1 ht1M
  have eL := intI_cmul _ s0 (uc2_v hFL t) hc hd
  have eR := intI_cmul _ s1 (uc2_v hFR t) hc hd
  have bt := bot_top A hy0 hcos hy ht1 hm hA hUA hU' hy1 hyp hyy hyB s0 s1 hc hd
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects eL (neg_respects eR))
    (lam_alg _ _ _ _ _ (eBt_inv β _)))) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) ?_))
  exact rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 (gEa_norm (R.ofQ_le (invSucc_nonneg _)) _)
    (eBt_norm hβ ht1) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) bt
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _) |> fun h =>
      R.le_trans h (R.le_of_eqv (R.mul_assoc _ _ _))

end LamS

end Cx

end TDLean.Constructive
