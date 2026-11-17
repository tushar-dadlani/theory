/-
  TDLean.Constructive.CxPsiSeries -- **W891: the Weierstrass series of `ψ` at the right edge**,
  `ψ(w) = −γ + Σ_{k≥0} (1/(k+1) − 1/(w+k))` for `w = rE t = 3/4 + it`, as a `dLim`.

  * The terms `Cx.wsT t k = 1/(k+1) − 1/(w+k)` and their `DBound` `Cx.ws_db` are in `CxPsiTerm`.
  * `Cx.dsum_ws`: `Σ_{k ≤ N} wsT t k = H_{N+1} − Σ_{k ≤ N} 1/(w+k)`.
  * **`Cx.phDD_diff`**: `‖φ′(1+N) − φ′(w+N)‖ ≤ (lgK 1 2 + 2)(B+1)/(N+1)` once `2(B+1) ≤ N+1`: with
    `w + N = (N+1)(1+u)`, `u = (w−1)/(N+1)`, `log(w+N) = log(N+1) + log(1+u)` (`log_scale`), `‖log(1+u)‖ ≤ K‖u‖`
    (`log1p_lip`), and `(w+N)⁻¹ − (1+N)⁻¹ = (w+N)⁻¹(1+N)⁻¹(1 − w)`.
  * `Cx.farOK_q`: the `psiFarOK` family at `x1 = 3/4`.
  * `Cx.dLim_eqv_of`: a `dLim` equals `V` once the partial sums come within `2/(k+1)` of `V` beyond `dμ`.
  * **`Cx.psi_weier`**: `dLim (wsT t) (ws_db t) ≈ ψ(rE t) + Re γ` (any witnesses; `psiRE_eqv` gives `psiRE t`), from `psi_shift_far` at `w` and at `1`
    (the difference of the partial sum and `ψ(w) − ψ(1)` is `X₁ − X_w`) and `Cx.psi_one`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiOne
import TDLean.Constructive.CxPsiTerm
import TDLean.Constructive.CxWeilPrime
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxLog1p
import TDLean.Constructive.CxStirTel
import TDLean.Constructive.CxZetaNear
import TDLean.Constructive.CxStirR
import TDLean.Constructive.CxRDeriv

namespace TDLean.Constructive

open Q

namespace Cx

theorem phs_alg (L w h I : Cx) (e : Eqv (w * I) (ofR (R.ofQ 1))) :
    Eqv (ofR (R.ofQ 1) * L + (w + -h) * I + -ofR (R.ofQ 1)) (L + -(h * I)) :=
  eqv_trans (CE.eqv [L, w, h, I] (e1 := .add (.add (.mul (.const 1) (.var 0)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))
      (.neg (.const 1)))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 2) (.var 3)))) (.add (.mul (.var 1) (.var 3)) (.neg (.const 1))))
    (fun v => by cering) (fun v => by cering))
    (eqv_trans (add_respects (eqv_refl _) (add_respects e (eqv_refl _)))
      (CE.eqv [L, h, I] (e1 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.add (.const 1) (.neg (.const 1))))
        (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)))


/-- **The partial sums**: `Σ_{k ≤ N} wsT t k = H_{N+1} − Σ_{k ≤ N} 1/(w+k)`. -/
theorem dsum_ws (t : R) (hs : ZStrip 3 (rE t)) : ∀ N,
    Eqv (dsum (wsT t) N) (ofR (R.ofQ (hqN1 (N + 1))) + -sumI hs (N + 1))
  | 0 => by
    have e := inv_respects (eqv_refl (rE t + ofR (R.ofQ (mq 0)))) (wsA t 0)
      (apart_of_re (zs_shift hs (ofInt_nonneg 0)))
    show Eqv (wsT t 0) (ofR (R.ofQ (0 + invSucc 0)) + -(ofR (R.ofQ 0) + inv _ (apart_of_re (zs_shift hs (ofInt_nonneg 0)))))
    unfold wsT
    generalize inv _ (apart_of_re (zs_shift hs (ofInt_nonneg 0))) = J at e ⊢
    generalize inv (rE t + ofR (R.ofQ (mq 0))) (wsA t 0) = I at e ⊢
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects e)) ?_
    exact CE.eqv [J] (e1 := .add (.const (invSucc 0)) (.neg (.var 0)))
      (e2 := .add (.const (0 + invSucc 0)) (.neg (.add (.const 0) (.var 0)))) (fun v => by cering) (fun v => by cering)
  | N + 1 => by
    have ih := dsum_ws t hs N
    have e := inv_respects (eqv_refl (rE t + ofR (R.ofQ (mq (N + 1))))) (wsA t (N + 1))
      (apart_of_re (zs_shift hs (ofInt_nonneg (N + 1))))
    show Eqv (dsum (wsT t) N + wsT t (N + 1)) (ofR (R.ofQ (hqN1 (N + 1) + invSucc (N + 1))) +
      -(sumI hs (N + 1) + inv _ (apart_of_re (zs_shift hs (ofInt_nonneg (N + 1))))))
    unfold wsT
    generalize inv _ (apart_of_re (zs_shift hs (ofInt_nonneg (N + 1)))) = J at e ⊢
    generalize inv (rE t + ofR (R.ofQ (mq (N + 1)))) (wsA t (N + 1)) = I at e ⊢
    generalize sumI hs (N + 1) = Sm at ih ⊢
    refine eqv_trans (add_respects ih (add_respects (eqv_refl _) (neg_respects e))) ?_
    exact CE.eqv [Sm, J] (e1 := .add (.add (.const (hqN1 (N + 1))) (.neg (.var 0)))
        (.add (.const (invSucc (N + 1))) (.neg (.var 1))))
      (e2 := .add (.const (hqN1 (N + 1) + invSucc (N + 1))) (.neg (.add (.var 0) (.var 1))))
      (fun v => by cering) (fun v => by cering)

/-! ## `φ′(1+N) − φ′(w+N)` -/

set_option maxHeartbeats 1000000 in
theorem phDD_diff (t : R) {S S' N : Nat} (hzw : SD 1 S (rE t + ofR (R.ofQ (mq N))))
    (hz1 : SD 1 S' (ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) (hN : 2 * (cxM (rE t) + 1) ≤ N + 1) :
    R.Le (norm (phDD 1 S' _ hz1 + -phDD 1 S _ hzw))
      (R.ofQ (mq (lgK 1 2) * (mq (cxM (rE t) + 1) * invSucc N) + mq 2 * (mq (cxM (rE t) + 1) * invSucc N))) := by
  show R.Le (norm ((ofR (R.ofQ 1) * lgD (2 * 1 + 1) S' _ hz1.1 + ((ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) +
    -ofR (R.ofQ qhalf)) * inv _ (apart_of_re hz1.1.1) + -ofR (R.ofQ 1)) + -(ofR (R.ofQ 1) * lgD (2 * 1 + 1) S _ hzw.1 +
    ((rE t + ofR (R.ofQ (mq N))) + -ofR (R.ofQ qhalf)) * inv _ (apart_of_re hzw.1.1) + -ofR (R.ofQ 1)))) _
  -- the two `φ′` as `log − ½ z⁻¹`
  have p1 := phs_alg (lgD (2 * 1 + 1) S' _ hz1.1) (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) (ofR (R.ofQ qhalf))
    (inv _ (apart_of_re hz1.1.1)) (mul_inv _ _)
  have pw := phs_alg (lgD (2 * 1 + 1) S _ hzw.1) (rE t + ofR (R.ofQ (mq N))) (ofR (R.ofQ qhalf))
    (inv _ (apart_of_re hzw.1.1)) (mul_inv _ _)
  -- logs
  have hu : R.Le (norm ((rE t + -ofR (R.ofQ 1)) * ofR (R.ofQ (invSucc N)))) (R.ofQ (mq (cxM (rE t) + 1) * invSucc N)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (rE_sub_one t) (norm_ofQ_inv N) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (ofQ_mul_eqv _ _)))
  have hu2 : R.Le (norm ((rE t + -ofR (R.ofQ 1)) * ofR (R.ofQ (invSucc N)))) (R.ofQ (invSucc 1)) := by
    refine R.le_trans hu (R.ofQ_le ?_)
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega
  generalize hud : (rE t + -ofR (R.ofQ 1)) * ofR (R.ofQ (invSucc N)) = u at hu hu2
  have hv := ld1p hu2
  have e1 : Eqv (rE t + ofR (R.ofQ (mq N))) (ofR (R.ofQ (mq (N + 1))) * (ofR (R.ofQ 1) + u)) := by
    rw [← hud]
    exact CE.eqv [rE t] (e1 := .add (.var 0) (.const (mq N)))
      (e2 := .mul (.const (mq (N + 1))) (.add (.const 1) (.mul (.add (.var 0) (.neg (.const 1))) (.const (invSucc N)))))
      (fun v => by cering) (fun v => by cering)
  have hLD : LD (2 * 1 + 1) S (ofR (R.ofQ (mq (N + 1))) * (ofR (R.ofQ 1) + u)) :=
    ⟨R.le_trans hzw.1.1 (R.le_of_eqv e1.1), R.le_of_eqv_of_le (norm_respects (eqv_symm e1)) hzw.1.2⟩
  have lw : Eqv (lgD (2 * 1 + 1) S _ hzw.1) (ofR (R.lnat N) + lgD 1 2 (ofR (R.ofQ 1) + u) hv) :=
    eqv_trans (log_resp _ (R.posBound_of_ge _ hLD.1) e1)
      (log_scale (R.natPB N) (R.posBound_of_ge 1 hv.1) (R.posBound_of_ge _ hLD.1))
  have l1 : Eqv (lgD (2 * 1 + 1) S' _ hz1.1) (ofR (R.lnat N)) := ⟨log_nat1_re hz1.1, log_nat1_im hz1.1⟩
  have hlog := log1p_lip hu2
  -- inverses
  have hi1 := inv_nat1 N (apart_of_re hz1.1.1)
  have zw1 := mul_inv _ (apart_of_re hzw.1.1)
  have z11 := mul_inv _ (apart_of_re hz1.1.1)
  have hIw : R.Le (norm (inv _ (apart_of_re hzw.1.1))) (R.ofQ (mq 2)) :=
    R.le_trans (inv_bd_re _ N (rE_shift_re t N)) (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  generalize inv (rE t + ofR (R.ofQ (mq N))) (apart_of_re hzw.1.1) = Iw at pw zw1 hIw ⊢
  generalize inv (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) (apart_of_re hz1.1.1) = I1 at p1 hi1 z11 ⊢
  generalize lgD (2 * 1 + 1) S' _ hz1.1 = L1 at p1 l1 ⊢
  generalize lgD (2 * 1 + 1) S _ hzw.1 = Lw at pw lw ⊢
  generalize lgD 1 2 (ofR (R.ofQ 1) + u) hv = lv at lw hlog
  -- P₁ − P_w = −lv + ½ (I_w − I₁),  I_w − I₁ = I_w I₁ (1 − w)
  have hdiff : Eqv ((ofR (R.ofQ 1) * L1 + ((ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) + -ofR (R.ofQ qhalf)) * I1 +
      -ofR (R.ofQ 1)) + -(ofR (R.ofQ 1) * Lw + ((rE t + ofR (R.ofQ (mq N))) + -ofR (R.ofQ qhalf)) * Iw + -ofR (R.ofQ 1)))
      (-lv + ofR (R.ofQ qhalf) * ((Iw * I1) * (ofR (R.ofQ 1) + -rE t))) := by
    refine eqv_trans (add_respects p1 (neg_respects pw)) ?_
    refine eqv_trans (add_respects (add_respects l1 (eqv_refl _)) (neg_respects (add_respects lw (eqv_refl _)))) ?_
    refine eqv_trans (CE.eqv [ofR (R.lnat N), lv, Iw, I1] (e1 := .add (.add (.var 0) (.neg (.mul (.const qhalf) (.var 3))))
        (.neg (.add (.add (.var 0) (.var 1)) (.neg (.mul (.const qhalf) (.var 2))))))
      (e2 := .add (.neg (.var 1)) (.mul (.const qhalf) (.add (.var 2) (.neg (.var 3)))))
      (fun v => by unfold qhalf; cering) (fun v => by unfold qhalf; cering)) ?_
    refine add_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (CE.eqv [Iw, I1] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.mul (.var 0) (.mul (.const 1) (.const 1))) (.neg (.mul (.var 1) (.mul (.const 1) (.const 1)))))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm z11)))
      (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm zw1))))) ?_
    exact CE.eqv [Iw, I1, rE t]
      (e1 := .add (.mul (.var 0) (.mul (.const 1) (.mul (.add (.const 1) (.const (mq N))) (.var 1))))
        (.neg (.mul (.var 1) (.mul (.const 1) (.mul (.add (.var 2) (.const (mq N))) (.var 0))))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.const 1) (.neg (.var 2))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects hdiff)) (R.le_trans (norm_add_le _ _) ?_)
  have b1 : R.Le (norm (-lv)) (R.ofQ (mq (lgK 1 2) * (mq (cxM (rE t) + 1) * invSucc N))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans hlog (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hu)
      (R.le_of_eqv (ofQ_mul_eqv _ _))))
  have hw1 : R.Le (norm (ofR (R.ofQ 1) + -rE t)) (R.ofQ (mq (cxM (rE t) + 1))) :=
    R.le_of_eqv_of_le (norm_sub_comm _ _) (rE_sub_one t)
  have hI1 : R.Le (norm I1) (R.ofQ (invSucc N)) := R.le_of_eqv_of_le (norm_respects hi1) (norm_ofQ_inv N)
  have b2 : R.Le (norm (ofR (R.ofQ qhalf) * ((Iw * I1) * (ofR (R.ofQ 1) + -rE t))))
      (R.ofQ (mq 1 * ((mq 2 * invSucc N) * mq (cxM (rE t) + 1)))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hf_bd (R.le_trans (norm_mul_le _ _)
      (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hIw hI1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
        hw1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.mul (.mul (.const (mq 2)) (.const (invSucc N))) (.const (mq (cxM (rE t) + 1)))))
      (e2 := .const (mq 1 * ((mq 2 * invSucc N) * mq (cxM (rE t) + 1)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _
  refine R.le_trans (R.add_le_add b1 b2) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_of_eqv ?_)))
  glq

/-! ## The rational check at `x1 = 3/4` -/

theorem farOK_q (i M : Nat) (hM : 64 * (i + 2) + 5 ≤ M) :
    psiFarOK (invSucc 3 + invSucc 1) (M + 1) (64 * (i + 2)) (32 * i + 31) = true := by
  have c1 : Q.Le (invSucc 3) (invSucc 3 + invSucc 1) := by decide
  have c2 : Z0 ≤ 64 * (i + 2) + 1 := by show 8 * (5 + 1) ≤ 64 * (i + 2) + 1; omega
  have c3 : Q.Le (mq (64 * (i + 2) + 6)) (invSucc 3 + invSucc 1 + mq (M + 1)) := by
    unfold Q.Le; simp only [add_num, add_den, mq, ofInt, invSucc]; push_cast; omega
  have h4 := rho4_le (64 * (i + 2))
  have c4 : Q.Le (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)) + (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2))))
      (invSucc 63) := Q.le_trans h4 (by unfold Q.Le invSucc; push_cast; omega)
  have c5 : Q.Le ((rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)) + (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)))) *
      ⟨127, 125, by decide⟩) (invSucc (32 * i + 31)) := by
    refine Q.le_trans (Q.mul_le_mul (rho4_nonneg _) h4 (by decide) (Q.le_refl _)) ?_
    unfold Q.Le; simp only [mul_num, mul_den, invSucc]; push_cast; omega
  simp only [psiFarOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩

/-! ## Identifying a `dLim` -/

theorem dLim_eqv_of' {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {V : Cx}
    (h : ∀ k, ∃ N, dμ K j k ≤ N ∧ R.Le (norm (dsum f N + -V)) (R.ofQ (invSucc k + invSucc k))) :
    Eqv (dLim f hf) V := by
  refine eqv_of_norm_sub (R.le_of_le_add_all fun i => ?_)
  obtain ⟨N, hN, hV⟩ := h (4 * i + 3)
  have hs := dLim_spec hf (4 * i + 3) N hN
  have e : Eqv (dLim f hf + -V) (-(dsum f N + -dLim f hf) + (dsum f N + -V)) :=
    CE.eqv [dLim f hf, V, dsum f N] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hs) hV) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le (Q.le_of_eqv ?_)))
  glq

/-! ## The series -/

theorem one_strip3 : ZStrip 3 (ofR (R.ofQ 1)) := R.ofQ_le (by decide)

theorem psi1_eqv : Eqv (GamD 3 1 _ one_strip3 norm_one_le * inv _ (gaA one_strip3 norm_one_le) + ofR eulerGamma.re)
    (ofR (R.ofQ 0)) := by
  obtain ⟨hr, hi⟩ := psi_one (j := 3) (S := 1) one_strip3 norm_one_le (gaA one_strip3 norm_one_le)
  generalize GamD 3 1 _ one_strip3 norm_one_le * inv _ (gaA one_strip3 norm_one_le) = p at hr hi
  generalize eulerGamma.re = G at hr ⊢
  exact ⟨R.eqv_trans (R.add_respects hr (R.eqv_refl _)) (RE.eqv [G] (e1 := .add (.neg (.var 0)) (.var 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; try glr),
    R.eqv_trans (R.add_respects hi (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; try glr)⟩

set_option maxHeartbeats 1000000 in
/-- **The Weierstrass series**: `Σ_{k≥0} (1/(k+1) − 1/(w+k)) = ψ(w) + γ` at `w = rE t`. -/
theorem psi_weier (t : R) {j S : Nat} (h1 : ZStrip j (rE t)) (h2 : R.Le (norm (rE t)) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S (rE t) h1 h2)) :
    Eqv (dLim (wsT t) (ws_db t)) (GamD j S (rE t) h1 h2 * inv _ a + ofR eulerGamma.re) := by
  refine dLim_eqv_of' (ws_db t) fun k => ?_
  obtain ⟨D, hD⟩ : ∃ D, dμ (3 * (cxM (rE t) + 1)) 0 k = D := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0, (lgK 1 2 + 2) * (cxM (rE t) + 1) * (k + 1) = P0 := ⟨_, rfl⟩
  have hM : 64 * (k + 2) + 5 ≤ 64 * (k + 2) + 5 + P0 + D := by omega
  obtain ⟨hsw, hzw, Xw, -, hXw, hEw⟩ := psi_shift_far (m := 0) (farOK_q k _ hM) h1 h2 a (R.le_refl _)
  obtain ⟨hs1, hz1, X1, -, hX1, hE1⟩ := psi_shift_far (m := 0) (farOK_fam k _ hM) one_strip3 norm_one_le
    (gaA one_strip3 norm_one_le) (R.le_refl _)
  have h2B : 2 * (cxM (rE t) + 1) ≤ P0 := by
    rw [← hP0]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ lgK 1 2 + 2 by omega)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hpd := phDD_diff t hzw hz1 (by omega)
  have hds := dsum_ws t hsw (64 * (k + 2) + 5 + P0 + D)
  have hS1 := sumI_one hs1 (64 * (k + 2) + 5 + P0 + D + 1)
  have hp1 := psi1_eqv
  refine ⟨64 * (k + 2) + 5 + P0 + D, by omega, ?_⟩
  generalize phDD 1 _ _ hzw = Pw at hXw hpd
  generalize phDD 1 _ _ hz1 = P1 at hX1 hpd
  generalize sumI hsw (64 * (k + 2) + 5 + P0 + D + 1) = Sw at hEw hds
  generalize sumI hs1 (64 * (k + 2) + 5 + P0 + D + 1) = S1 at hE1 hS1
  generalize GamD 3 1 _ one_strip3 norm_one_le * inv _ (gaA one_strip3 norm_one_le) = p1 at hE1 hp1
  have hpsi : Eqv (GamD j S (rE t) h1 h2 * inv _ a) (Xw + -Sw) := hEw
  generalize GamD j S (rE t) h1 h2 * inv _ a = pw at hpsi ⊢
  generalize dsum (wsT t) (64 * (k + 2) + 5 + P0 + D) = ds at hds ⊢
  generalize ofR eulerGamma.re = G at hp1 ⊢
  -- ds − (pw + G) = (X1 − Xw) − (p1 + G)
  have e : Eqv (ds + -(pw + G)) ((X1 + -P1) + ((P1 + -Pw) + (Pw + -Xw)) + -(p1 + G)) := by
    refine eqv_trans (add_respects hds (neg_respects (add_respects hpsi (eqv_refl _)))) ?_
    refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_symm hE1) (eqv_refl _))))
    refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (add_respects (add_respects (eqv_refl _)
      (neg_respects (eqv_symm hS1))) (eqv_refl _))))
    exact CE.eqv [Sw, Xw, X1, P1, Pw, G] (e1 := .add (.add (.const (hqN1 (64 * (k + 2) + 5 + P0 + D + 1))) (.neg (.var 0)))
        (.neg (.add (.add (.var 1) (.neg (.var 0))) (.var 5))))
      (e2 := .add (.add (.add (.var 2) (.neg (.var 3))) (.add (.add (.var 3) (.neg (.var 4))) (.add (.var 4) (.neg (.var 1)))))
        (.neg (.add (.add (.var 2) (.neg (.const (hqN1 (64 * (k + 2) + 5 + P0 + D + 1))))) (.var 5))))
      (fun v => by cering) (fun v => by cering)
  have h0 : R.Le (norm (-(p1 + G))) (R.ofQ 0) :=
    R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_respects hp1) (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add hX1 (R.le_trans (norm_add_le _ _) (R.add_le_add hpd
      (R.le_of_eqv_of_le (norm_sub_comm _ _) hXw))))) h0) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const _) (.add (.const _) (.const _))) (.const 0))
    (e2 := .const _) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le ?_)
  -- rational bookkeeping
  have hb : Q.Le (mq (lgK 1 2) * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1)) +
      mq 2 * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1))) (invSucc k) := by
    have e2 : Q.Eqv (mq (lgK 1 2) * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1)) +
        mq 2 * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1)))
        (⟨(((lgK 1 2 + 2) * (cxM (rE t) + 1) : Nat) : Int), 64 * (k + 2) + 5 + P0 + D + 1 + 1, Nat.succ_pos _⟩ : Q) := by
      glq
    exact Q.le_of_eqv_of_le (Q.eqv_symm e2) (frac_le_inv (by rw [hP0]; omega))
  have ha : Q.Le (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * k + 31) +
      mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * k + 31)) (invSucc k) := by
    have e3 : Q.Eqv (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * k + 31) +
        mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * k + 31)) (⟨16, 32 * k + 32, by omega⟩ : Q) := by glq
    refine Q.le_of_eqv_of_le (Q.eqv_symm e3) ?_
    unfold Q.Le invSucc; push_cast; omega
  generalize mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * k + 31) = qa at ha ⊢
  generalize mq (lgK 1 2) * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1)) +
      mq 2 * (mq (cxM (rE t) + 1) * invSucc (64 * (k + 2) + 5 + P0 + D + 1)) = qb at hb ⊢
  have e4 : Q.Eqv (qa + (qb + qa) + 0) (qb + (qa + qa)) := by glq
  exact Q.le_of_eqv_of_le (Q.eqv_symm e4) (Q.le_trans (Q.add_le_add hb ha) (Q.le_of_eqv (Q.add_comm _ _)))

end Cx

end TDLean.Constructive
