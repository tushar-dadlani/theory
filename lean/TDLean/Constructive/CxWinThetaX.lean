/-
  TDLean.Constructive.CxWinThetaX -- **W1165: the complex Taylor expansion of `E_δ` at `3`** (move 18 / Θ link,
  step 3; exponent-shifted CxQShiftX).

  * `Cx.twxRem δ C s n u = F(u)e^{−su} − Σ_{k≤n} c_k F(u)uᵏe^{−3u}`, `F(u) = Ce^{δu} − qSh u`, `c_k = (3−s)ᵏ/k!`;
    `Cx.twx_rem_pt` (closed form), **`Cx.twx_rem_bd`** (`≤ 2θ^{n+1}·F(u)e^{−u/(j_b+1)}`);
  * **`Cx.twx_phiB`**: `Re ∫₀^∞ F e^{−u/(j_b+1)} ≤ (C+M)(j_d+1)` when `δ + 1/(j_d+1) ≤ 1/(j_b+1)` (Landau at `1/(j_b+1)`);
  * **`Cx.twx_taylor`**: `‖E_δ(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C+M)(j_d+1)` for `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))`,
    `m̃_k = ∫₀^∞ F(u)uᵏe^{−3u} du`.

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaE
import TDLean.Constructive.CxQShiftX
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The remainder of the expansion, as a function of `u`. -/
abbrev twxRem (δ : Q) (C : R) (s : Cx) (n : Nat) (u : R) : Cx :=
  twoF δ C s u + ofR (R.ofQ (-1)) * dsum (fun k => qxc s k * twtF δ C k u) n

theorem twxRem_pt (δ : Q) (C : R) (s : Cx) (n : Nat) (u : R) :
    Eqv (twxRem δ C s n u) (qxRem (C * R.exp (R.ofQ δ * u)) s n u) :=
  add_respects (two_pt δ C s u) (mul_respects (eqv_refl _)
    (dsum_respects (fun k => mul_respects (eqv_refl _) (twt_pt δ C k u)) n))

theorem twx_rem_pt (δ : Q) (C : R) (s : Cx) (n : Nat) (u : R) :
    Eqv (twxRem δ C s n u) (ofR ((C * R.exp (R.ofQ δ * u) + -qSh u) * R.pw u 0) * (exp (-(ofR (R.ofQ 3) * ofR u)) *
      (exp (qxr s * ofR u) + -psumN ecoef (qxr s * ofR u) n))) :=
  eqv_trans (twxRem_pt δ C s n u) (qx_rem_pt _ s n u)

/-- **The remainder bound**: `‖rem(u)‖ ≤ 2θ^{n+1}·Re φ_b(u)`, `φ_b = F(u)e^{−u/(j_b+1)}`. -/
theorem twx_rem_bd (H : QsHd) {s : Cx} {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {jb : Nat}
    (hs : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (twxRem H.δ H.C s n u))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * (twoF H.δ H.C (ofR (R.ofQ (invSucc jb))) u).re) := by
  have hF := twl_F_nonneg H.hC hu
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (qxb jb)) := R.ofQ_le (by
    unfold Q.Le qxb mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hP : R.Le (R.ofQ 0) ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u 0) := R.mul_nonneg hF (R.pw_nonneg hu 0)
  have hw : R.Le (norm (qxr s * ofR u)) (R.ofQ θ * (R.ofQ (qxb jb) * u)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hs (norm_nonneg _)) (R.le_trans
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (norm_ofR u) (R.abs_of_nonneg hu))))
      (R.le_of_eqv (RE.eqv [R.ofQ θ, R.ofQ (qxb jb), u] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc))))
  have ht := qx_exp_tail _ hθ0 hθ1 (R.mul_nonneg hb0 hu) hw n
  have hE : R.Le (norm (exp (-(ofR (R.ofQ 3) * ofR u)))) (R.ofQ (mq 2) * R.exp (-(R.ofQ 3 * u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv (R.exp_respects (qe_re_lin _ u))))
  have hp := R.pw_nonneg (R.ofQ_le hθ0) (n + 1)
  refine R.le_trans (R.le_of_eqv (norm_respects (twx_rem_pt H.δ H.C s n u))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (norm_mul_le _ _)) (R.le_trans
      (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hP)))
        (rmul_le2 hE ht (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))
        hP (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) (R.le_of_eqv ?_))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (two_re H.δ H.C (invSucc jb) u)))
  exact qx_alg _ _ _ _ _ _ (qx_ee jb u)

/-- The combined moment pieces `Σ_{k≤n} c_k ∫_m^{m+1} F uᵏe^{−3u}`. -/
abbrev twxComb (H : QsHd) (s : Cx) (n m : Nat) : Cx :=
  dsum (fun k => qxc s k * hpiece (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 m) n

def twx_cb (H : QsHd) (s : Cx) : ∀ n, (K : Nat) ×' DBound (fun m => twxComb H s n m) K 0
  | 0 => ⟨_, DBound_cmul (qxc s 0) (hpiece_bound (twt_loc H.hG H.δ H.C 0).2 (twt_dec H.hG H.hδ1 H.C 0))⟩
  | n + 1 => ⟨_, DBound_add (twx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (twt_loc H.hG H.δ H.C (n + 1)).2 (twt_dec H.hG H.hδ1 H.C (n + 1))))⟩

/-- **`Σ_{k≤n} c_k m̃_k` is the sum of the combined pieces.** -/
theorem twx_dlim_comb (H : QsHd) (s : Cx) : ∀ n,
    Eqv (dLim (fun m => twxComb H s n m) (twx_cb H s n).2)
      (dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n)
  | 0 => dLim_cmul (qxc s 0) _ _
  | n + 1 => eqv_trans (dLim_add (twx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (twt_loc H.hG H.δ H.C (n + 1)).2 (twt_dec H.hG H.hδ1 H.C (n + 1)))) _)
      (add_respects (twx_dlim_comb H s n) (dLim_cmul (qxc s (n + 1)) _ _))

/-- One piece of the remainder. -/
theorem twx_piece (H : QsHd) (s : Cx) (n m : Nat) :
    ∃ (ω : Nat → Nat) (T : UCI (fun τ => twxRem H.δ H.C s n (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 ω),
      Eqv (tweP H s m + ofR (R.ofQ (-1)) * twxComb H s n m) (intI _ T q_abs0 q_abs1) := by
  have u1 := pc_uc (two_loc H.hG H.δ H.C s).2 (argR_abs m)
  have hk : ∀ k, UCI (fun τ => qxc s k * twtF H.δ H.C k (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 _ := fun k =>
    uci_cmul (qxc s k) (pc_uc (twt_loc H.hG H.δ H.C k).2 (argR_abs m))
  have uD := uci_dsum hk n
  have uN := uci_cmul (ofR (R.ofQ (-1))) uD
  have T := uci_add u1 uN
  refine ⟨_, T, eqv_symm ?_⟩
  refine eqv_trans (intI_add u1 uN T q_abs0 q_abs1) (add_respects (eqv_refl _) (eqv_trans
    (intI_cmul _ uD uN q_abs0 q_abs1) (mul_respects (eqv_refl _) (eqv_trans (intI_dsum hk q_abs0 q_abs1 n)
      (dsum_respects (fun k => intI_cmul (qxc s k) _ _ q_abs0 q_abs1) n)))))

theorem twx_phi_re (H : QsHd) (σ : Q) {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (twoF H.δ H.C (ofR (R.ofQ σ)) u).re :=
  R.le_trans (R.mul_nonneg (twl_F_nonneg H.hC hu) (R.mul_nonneg (R.pw_nonneg hu 0) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (two_re H.δ H.C σ u)))

/-- `Re ∫₀^∞ F e^{−u/(j_b+1)} ≤ (C + M)(j_d+1)` as a sum of pieces, where `δ + 1/(j_d+1) ≤ 1/(j_b+1)`. -/
theorem twx_phiB (H : QsHd) {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) :
    R.Le (dLim (tweP H (ofR (R.ofQ (invSucc jb)))) (twe_bound H jd (R.ofQ_le hq))).re
      ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1))) := by
  refine qx_dlim_le _ fun N => ?_
  have h2 := (hpiece_dsum (two_loc H.hG H.δ H.C (ofR (R.ofQ (invSucc jb)))).2 N).1
  have hσδ : Q.Le H.δ (invSucc jb) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  have h3 := twl_landau H.hG H.hM H.hδ0 H.hδ1 H.hC0 H.hC (σ := invSucc jb) hσδ
    (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)) N
  have hpos := qt_piece_nonneg (two_loc H.hG H.δ H.C (ofR (R.ofQ (invSucc jb)))).2 (fun u hu => twx_phi_re H _ hu)
  have h0 := qe_dsum_nonneg hpos N
  have hd : R.Le (R.ofQ (invSucc jd)) (R.ofQ (invSucc jb + -H.δ)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc jd)) (e2 := .add (.const (H.δ + invSucc jd)) (.neg (.const H.δ)))
      fun v => by simp only [RE.ev]; generalize H.δ = d; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]
                  push_cast; iring)) (R.le_trans (R.add_le_add (R.ofQ_le hq) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (tw_sub_eq _ _))))
  generalize (intI (twoF H.δ H.C (ofR (R.ofQ (invSucc jb))))
    ((two_loc H.hG H.δ H.C (ofR (R.ofQ (invSucc jb)))).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re = X
    at h2 h3
  have hX0 : R.Le (R.ofQ 0) X := R.le_trans h0 (R.le_of_eqv h2)
  refine R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (jd + 1))) (.mul (.const (invSucc jd)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.mul_le_mul_nonneg hd hX0) h3)) (R.le_of_eqv ?_)))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (jd + 1))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (jd + 1)))) fun v => by qrc

/-- **The complex Taylor expansion of `E` at `3`**:
  `‖E(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C + M)(j_b+1)` for `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))`. -/
theorem twx_taylor (H : QsHd) {j : Nat} {s : Cx} (hs : tweDom H.δ j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) :
    R.Le (norm (twE H j s hs + ofR (R.ofQ (-1)) *
        dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1)))) := by
  have hc := DBound_cmul (ofR (R.ofQ (-1))) (twx_cb H s n).2
  have hfg := DBound_add (twe_bound H j hs) hc
  have e1 := dLim_add (twe_bound H j hs) hc hfg
  have e2 := dLim_cmul (ofR (R.ofQ (-1))) (twx_cb H s n).2 hc
  have e3 := twx_dlim_comb H s n
  have hφ := twe_bound H jd (s := ofR (R.ofQ (invSucc jb))) (R.ofQ_le hq)
  have hG := DBound_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ
  have hp0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg (R.ofQ_le hθ0) _)
  have hd := dLim_dom hfg hG (dsum_dom fun m => by
    obtain ⟨ω, T, eT⟩ := twx_piece H s n m
    refine R.le_trans (R.le_of_eqv (norm_respects eT)) ?_
    have hU := (two_loc H.hG H.δ H.C (ofR (R.ofQ (invSucc jb)))).2
    have hp := pc_uc hU (argR_abs m)
    have hq := uci_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hp
    have d := intI_dom T hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
      R.le_trans (twx_rem_bd H hθ0 hθ1 hr n (R.le_trans (R.ofQ_le (ofInt_nonneg _)) (argR_ge m y)))
        (R.le_of_eqv (R.eqv_symm (qe_re_cmul _ _))))
    refine R.le_trans d (R.le_of_eqv ?_)
    exact R.eqv_trans (intI_re_cmul _ hp hq q_abs0 q_abs1) (R.eqv_symm (qe_re_cmul _ _)))
  have eG := dLim_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ hG
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _)
    (eqv_trans e2 (mul_respects (eqv_refl _) e3))))))) (R.le_trans hd (R.le_trans (R.le_of_eqv
      (R.eqv_trans eG.1 (qe_re_cmul _ _))) (R.mul_le_mul_left' hp0 (twx_phiB H hq))))
end Cx

end TDLean.Constructive
