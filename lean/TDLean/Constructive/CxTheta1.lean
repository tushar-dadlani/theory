/-
  TDLean.Constructive.CxTheta1 -- **the Gaussian integral**: `r A(r²) = A(1)` for rational `r > 0`
  (rescaling), and `A(1) = ∫_ℝ e^{−πu²} du = 1` (Poisson at `x = 1`, where both sides are
  `θ(1) ≥ 1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoisson4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `r² = (P+1)²/(Q+1)²` as `(p'+1)/(q+1)`. -/
theorem gx_sq (P Qn : Nat) :
    Q.Eqv (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (qr (P + 1) Qn * qr (P + 1) Qn) := by
  unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem gG_scale_pt (P Qn : Nat) (u : R) :
    Eqv (gG 0 0 (R.ofQ (qr (P + 1) Qn) * u)) (gG (P * P + 2 * P) (Qn * Qn + 2 * Qn) u) := by
  have hx1 : Q.Eqv (gx 0 0) 1 := by unfold gx qr Q.Eqv mq ofInt invSucc; decide
  refine exp_respects (neg_respects ?_)
  have e2 : R.Eqv (R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn)))
      (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (P + 1) Qn)) :=
    R.eqv_trans (R.ofQ_eqv (gx_sq P Qn)) (RE.eqv [] (e1 := .const (qr (P + 1) Qn * qr (P + 1) Qn))
      (e2 := .mul (.const (qr (P + 1) Qn)) (.const (qr (P + 1) Qn))) fun _ => Q.eqv_refl _)
  refine ⟨?_, ?_⟩
  · change R.Eqv ((R.pi * R.ofQ (gx 0 0)) * ((R.ofQ (qr (P + 1) Qn) * u) * (R.ofQ (qr (P + 1) Qn) * u) +
      -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * ((R.ofQ (qr (P + 1) Qn) * u) * R.ofQ 0 +
        R.ofQ 0 * (R.ofQ (qr (P + 1) Qn) * u))))
      ((R.pi * R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn))) * (u * u + -(R.ofQ 0 * R.ofQ 0)) +
        -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u)))
    rw [show gx (P * P + 2 * P) (Qn * Qn + 2 * Qn) = gx (P * P + 2 * P) (Qn * Qn + 2 * Qn) from rfl]
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.ofQ_eqv hx1)) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_trans ?_ (R.add_respects
        (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e2)) (R.eqv_refl _))
        (R.eqv_refl _)))
    exact RE.eqv [R.pi, R.ofQ (qr (P + 1) Qn), u]
      (e1 := .add (.mul (.mul (.var 0) (.const 1)) (.add (.mul (.mul (.var 1) (.var 2))
        (.mul (.var 1) (.var 2))) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.mul (.var 1) (.var 2)) (.const 0))
          (.mul (.const 0) (.mul (.var 1) (.var 2)))))))
      (e2 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2))
        (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0))
          (.mul (.const 0) (.var 2)))))) fun v => by qringc
  · change R.Eqv ((R.pi * R.ofQ (gx 0 0)) * ((R.ofQ (qr (P + 1) Qn) * u) * R.ofQ 0 +
      R.ofQ 0 * (R.ofQ (qr (P + 1) Qn) * u)) + R.ofQ 0 * ((R.ofQ (qr (P + 1) Qn) * u) *
        (R.ofQ (qr (P + 1) Qn) * u) + -(R.ofQ 0 * R.ofQ 0)))
      ((R.pi * R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn))) * (u * R.ofQ 0 + R.ofQ 0 * u) +
        R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0)))
    exact RE.eqv [R.pi, R.ofQ (gx 0 0), R.ofQ (qr (P + 1) Qn), u,
        R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn))]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.mul (.var 2) (.var 3)) (.const 0))
        (.mul (.const 0) (.mul (.var 2) (.var 3))))) (.mul (.const 0) (.add (.mul (.mul (.var 2)
          (.var 3)) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .add (.mul (.mul (.var 0) (.var 4)) (.add (.mul (.var 3) (.const 0))
        (.mul (.const 0) (.var 3)))) (.mul (.const 0) (.add (.mul (.var 3) (.var 3))
          (.neg (.mul (.const 0) (.const 0)))))) fun v => by qringc

/-- **`r A(r²) = A(1)`** for `r = (P+1)/(Q+1)`. -/
theorem gA_scale (P Qn : Nat) :
    Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * gA (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (gA 0 0) := by
  have hU' := locuc_congr (fun u => eqv_symm (gG_scale_pt P Qn u)) (gG_locuc (P * P + 2 * P) (Qn * Qn + 2 * Qn))
  have hD' := decay_congr (fun u => eqv_symm (gG_scale_pt P Qn u)) (gG_tdecay (P * P + 2 * P) (Qn * Qn + 2 * Qn))
  have sc := LInt_scale (p := P + 1) (q := Qn) (by omega) (gG_locuc 0 0) (gG_tdecay 0 0) hU' hD'
  have c := LInt_congr hU' hD' (gG_locuc (P * P + 2 * P) (Qn * Qn + 2 * Qn))
    (gG_tdecay (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (gG_scale_pt P Qn)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm c)) sc

/-! ## Real positive series -/

theorem dLim_re_ge {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {c : R} (N0 : Nat)
    (h : ∀ N, N0 ≤ N → R.Le c (dsum f N).re) : R.Le c (dLim f hf).re := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k + N0) (Nat.le_add_right _ _)
  have h1 := h (dμ K j k + N0) (Nat.le_add_left _ _)
  generalize dLim f hf = L at e ⊢
  generalize dsum f (dμ K j k + N0) = S at e h1
  have hre : R.Le (S.re + -L.re) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le (S + -L)) e)
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [S.re, L.re]
    (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
    (R.add_le_add (R.le_refl _) (R.le_trans hre (R.le_of_eqv (two_k_eqv k)))))

theorem dsum_im_zero {f : Nat → Cx} (h : ∀ n, R.Eqv (f n).im (R.ofQ 0)) :
    ∀ N, R.Eqv (dsum f N).im (R.ofQ 0)
  | 0 => h 0
  | N + 1 => R.eqv_trans (R.add_respects (dsum_im_zero h N) (h _)) (RE.eqv [] (e1 := .add (.const 0)
      (.const 0)) (e2 := .const 0) fun v => by qr2)

theorem dLim_im_zero {f : Nat → Cx} {K j : Nat} (hf : DBound f K j)
    (h : ∀ n, R.Eqv (f n).im (R.ofQ 0)) : R.Eqv (dLim f hf).im (R.ofQ 0) := by
  refine R.eqv_of_small (C := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have hs := dsum_im_zero h (dμ K j k)
  generalize dLim f hf = L at e ⊢
  generalize dsum f (dμ K j k) = S at e hs
  have him : R.Le (R.abs (S.im + -L.im)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (abs_im_le (S + -L)) e
  have eq : R.Eqv (L.im + -R.ofQ 0) (-(S.im + -L.im) + S.im) :=
    RE.eqv [S.im, L.im] (e1 := .add (.var 1) (.neg (.const 0)))
      (e2 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) fun v => by qringc
  refine R.le_trans (R.le_of_eqv (R.abs_respects eq)) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_neg_eqv _) him)
      (R.le_of_eqv (R.eqv_trans (R.abs_respects hs) R.abs_zero_eqv))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const 0))
    (e2 := .const (ofInt ((2 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)


section
variable (p' q : Nat)

/-- The Gaussian on the real line is real. -/
theorem gF_real (a u : R) : Eqv (gF a ⟨u, R.ofQ 0⟩) (ofR (R.exp (-(a * (u * u))))) := by
  have h : Eqv (-(ofR a * ((⟨u, R.ofQ 0⟩ : Cx) * ⟨u, R.ofQ 0⟩))) (ofR (-(a * (u * u)))) := by
    refine ⟨?_, ?_⟩
    · show R.Eqv (-(a * (u * u + -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u))))
        (-(a * (u * u)))
      exact RE.eqv [a, u]
        (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))))
        (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qringc
    · show R.Eqv (-(a * (u * R.ofQ 0 + R.ofQ 0 * u) + R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0))))
        (R.ofQ 0)
      exact RE.eqv [a, u]
        (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))
          (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))))
        (e2 := .const 0) fun v => by qringc
  exact eqv_trans (exp_respects h) (exp_ofR _)

/-- `g(u) = e^{−πxu²}` is real. -/
theorem gG_real (u : R) : Eqv (gG p' q u) (ofR (R.exp (-(ga p' q * (u * u))))) :=
  gF_real _ u

theorem gG_re_nonneg (u : R) : R.Le (R.ofQ 0) (gG p' q u).re :=
  R.le_trans (R.exp_nonneg _) (R.le_of_eqv (R.eqv_symm (gG_real p' q u).1))

theorem gG_im_zero (u : R) : R.Eqv (gG p' q u).im (R.ofQ 0) := (gG_real p' q u).2

theorem gG_zero : Eqv (gG p' q (R.ofQ (mq 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (gG_real p' q _) (ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [ga p' q]
    (e1 := .neg (.mul (.var 0) (.mul (.const (mq 0)) (.const (mq 0))))) (e2 := .const 0)
    fun v => by qringc)) R.exp_zero))

theorem dsum_re_nonneg {f : Nat → Cx} (h : ∀ n, R.Le (R.ofQ 0) (f n).re) :
    ∀ N, R.Le (R.ofQ 0) (dsum f N).re
  | 0 => h 0
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (dsum_re_nonneg h N) (h _))

end

theorem gC00 (m : Nat) : Eqv (gC 0 0 m) (gG 0 0 (R.ofQ (mq m))) := by
  have hb : Q.Eqv (gb 0 0 m) (mq m) := by
    unfold gb qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
  have hbR : R.Eqv (R.ofQ (gb 0 0 m)) (R.ofQ (mq m)) := R.ofQ_eqv hb
  refine exp_respects ⟨?_, ?_⟩
  · refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hbR hbR))) ?_
    exact RE.eqv [ga 0 0, R.ofQ (mq m)] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
      (e2 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))))
      fun v => by qringc
  · exact RE.eqv [ga 0 0, R.ofQ (mq m)] (e1 := .neg (.const 0))
      (e2 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))))
      fun v => by qringc

/-- **`∫_ℝ e^{−πu²} du = 1`.** -/
theorem gA_one : Eqv (gA 0 0) (ofR (R.ofQ 1)) := by
  have hDa := dbA1 0 0
  generalize hDadef : dLim _ hDa = Da
  -- `θ(1) = 1 + 2 Da` and `W = 1 + 2 Da`
  have hθ : Eqv (gPer 0 0 (R.ofQ 0)) (ofR (R.ofQ 1) + (Da + Da)) := by
    refine eqv_trans (gPer_zero 0 0) ?_
    have sA := dLim_succ (dbA 0 0) hDa
    have cB : Eqv (dLim _ (dbB1 0 0)) (dLim _ hDa) := dLim_congr _ _ fun n => gG_even 0 0 _
    rw [hDadef] at sA cB
    refine eqv_trans (add_respects (eqv_trans sA (add_respects (gG_zero 0 0) (eqv_refl _))) cB) ?_
    exact ⟨RE.eqv [Da.re] (e1 := .add (.add (.const 1) (.var 0)) (.var 0))
        (e2 := .add (.const 1) (.add (.var 0) (.var 0))) fun v => by qring,
      RE.eqv [Da.im] (e1 := .add (.add (.const 0) (.var 0)) (.var 0))
        (e2 := .add (.const 0) (.add (.var 0) (.var 0))) fun v => by qring⟩
  have hW : Eqv (gWW 0 0) (ofR (R.ofQ 1) + (Da + Da)) := by
    have c : Eqv (gD 0 0) Da := by
      rw [← hDadef]; exact dLim_congr _ _ fun i => gC00 (i + 1)
    exact add_respects (eqv_refl _) (add_respects c c)
  have hP := poisson 0 0
  -- realness and positivity of `θ(1)`
  have hDre : R.Le (R.ofQ 0) Da.re := by
    rw [← hDadef]; exact dLim_re_ge _ 0 fun N _ => dsum_re_nonneg (fun n => gG_re_nonneg 0 0 _) N
  have hDim : R.Eqv Da.im (R.ofQ 0) := by
    rw [← hDadef]; exact dLim_im_zero _ fun n => gG_im_zero 0 0 _
  generalize gPer 0 0 (R.ofQ 0) = θ at hθ hP
  generalize gA 0 0 = A at hP ⊢
  have hθA : Eqv θ (A * θ) := eqv_trans hP (mul_respects (eqv_refl _) (eqv_trans hW (eqv_symm hθ)))
  have ht : Eqv θ (ofR (R.ofQ 1 + (Da.re + Da.re))) := eqv_trans hθ ⟨R.eqv_refl _,
    R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects hDim hDim)) (RE.eqv []
      (e1 := .add (.const 0) (.add (.const 0) (.const 0))) (e2 := .const 0) fun v => by qr2)⟩
  have ht1 : R.Le (R.ofQ 1) (R.ofQ 1 + (Da.re + Da.re)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.add (.const 0)
      (.const 0))) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.add_le_add hDre hDre))
  generalize R.ofQ 1 + (Da.re + Da.re) = t at ht ht1
  -- `θ (A − 1) = 0`
  have hAt : Eqv (A * ofR t) (ofR t) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm ht)) (eqv_trans (eqv_symm hθA) ht)
  have h0 : Eqv (ofR t * (A + -ofR (R.ofQ 1))) (ofR (R.ofQ 0)) := by
    have e : Eqv (ofR t * (A + -ofR (R.ofQ 1))) (A * ofR t + -ofR t) :=
      ⟨RE.eqv [t, A.re, A.im] (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.const 1))))
          (.neg (.mul (.const 0) (.add (.var 2) (.neg (.const 0))))))
        (e2 := .add (.add (.mul (.var 1) (.var 0)) (.neg (.mul (.var 2) (.const 0)))) (.neg (.var 0)))
        fun v => by qringc,
       RE.eqv [t, A.re, A.im] (e1 := .add (.mul (.var 0) (.add (.var 2) (.neg (.const 0))))
          (.mul (.const 0) (.add (.var 1) (.neg (.const 1)))))
        (e2 := .add (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.var 0))) (.neg (.const 0)))
        fun v => by qringc⟩
    refine eqv_trans e (eqv_trans (add_respects hAt (eqv_refl _)) ?_)
    exact ⟨RE.eqv [t] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc,
      RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩
  have t0 : R.Le (R.ofQ 0) t := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .const 0) fun v => by qr2)) (show R.Le (R.ofQ 0) (R.ofQ 1) from
      R.ofQ_le (by unfold Q.Le; decide))) ht1
  generalize hE : A + -ofR (R.ofQ 1) = E at h0
  have n0 : R.Le (R.abs t * norm E) (R.ofQ 0) :=
    R.le_of_eqv (R.eqv_trans (R.eqv_symm (norm_ofR_mul t E)) (norm_zero_eqv h0))
  have n1 : R.Le (t * norm E) (R.abs t * norm E) :=
    R.le_of_eqv (R.mul_respects (R.eqv_symm (R.abs_of_nonneg t0)) (R.eqv_refl _))
  have n2 : R.Le (R.ofQ 1 * norm E) (t * norm E) := R.mul_le_mul_nonneg ht1 (norm_nonneg _)
  have n3 : R.Le (norm E) (R.ofQ 1 * norm E) := R.le_of_eqv (RE.eqv [norm E] (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
  have n4 : R.Le (norm E) (R.ofQ 0) := R.le_trans n3 (R.le_trans n2 (R.le_trans n1 n0))
  rw [← hE] at n4
  exact eqv_of_norm_sub n4

/-- **The `θ` transformation at rational squares**: for `r = (P+1)/(Qn+1)`,
`r Σ_{n∈ℤ} e^{−πr²n²} = Σ_{m∈ℤ} e^{−πm²/r²}`. -/
theorem theta_sq (P Qn : Nat) :
    Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * gPer (P * P + 2 * P) (Qn * Qn + 2 * Qn) (R.ofQ 0))
      (gWW (P * P + 2 * P) (Qn * Qn + 2 * Qn)) :=
  eqv_trans (mul_respects (eqv_refl _) (poisson _ _)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (eqv_trans (gA_scale P Qn) gA_one) (eqv_refl _)) (one_mul_eqv' _)))

end Cx

end TDLean.Constructive
