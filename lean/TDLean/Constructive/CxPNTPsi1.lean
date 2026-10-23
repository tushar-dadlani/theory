/-
  TDLean.Constructive.CxPNTPsi1 -- **W302: `ψ₁(X) = X²/2 + error`, the contour assembled**.

  For `X = N+1`, `c = 1 + 1/(j+1)` and the height `T`:
  `‖2πi ψ₁(X) − 2πi X²/2‖ ≤ (128/(T+2)) X·X^c·S(j) + 4·(QB + 2/(T+2)) X·2X^c (2/(T+2))²·2
      + 2·(QB + 2(E+1)) X·2X^{1−δ/2}·16·(2T+4)` (`Cx.psi1_bound`):
  the contour identity (`Cx.contour_val`), the right side through the `ψ₁` identity (`Cx.psi1_perron`, with
  `Q + 1/(s−1) = −ζ'/ζ` there), the horizontal sides (`Cx.horiz_bd`) and the left side (`Cx.left_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTSides

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem assoc3' (a b c : Cx) : Eqv ((a * b) * c) (a * (b * c)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    fun v => by qr2,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul
      (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qr2⟩

theorem tri4_alg (A B C V : Cx) : Eqv (A + -V) (-(B + -A) + -(C + -B) + (C + -V)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, V.re, V.im]
    (e1 := (.add (.var 0) (.neg (.var 6))))
    (e2 := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 4) (.neg (.var
      2))))) (.add (.var 4) (.neg (.var 6)))))
    fun v => by qr2,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, V.re, V.im]
    (e1 := (.add (.var 1) (.neg (.var 7))))
    (e2 := (.add (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.neg (.add (.var 5) (.neg (.var
      3))))) (.add (.var 5) (.neg (.var 7)))))
    fun v => by qr2⟩

/-- `‖A − V‖ ≤ ‖B − A‖ + ‖C − B‖` when `C = V`. -/
theorem tri_gen {A B C V : Cx} (hC : Eqv C V) : R.Le (norm (A + -V)) (norm (B + -A) + norm (C + -B)) := by
  have e : Eqv (C + -V) (ofR (R.ofQ 0)) := eqv_trans (add_respects hC (eqv_refl _)) (sub_self_zero V)
  refine R.le_of_eqv_of_le (norm_respects (tri4_alg A B C V)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_neg _))
      (R.le_of_eqv (norm_neg _)))) (R.le_of_eqv (norm_zero_eqv e))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (B + -A), norm (C + -B)] (e1 := .add (.add (.var 0) (.var 1)) (.const 0))
    (e2 := .add (.var 0) (.var 1)) fun v => by qr2

/-! ### The line `Re s = c` -/

/-- `Φ = Q + 1/(s−1)` on the line. -/
def PhiL (T j : Nat) (t : R) : Cx := qTot T (pz (cj j) T t) + kern 1 0 (pE1 T j + 1) (pz (cj j) T t)

theorem pz_in (T j : Nat) (t : R) : (zcR T j).In (pz (cj j) T t) :=
  vp_in (zcR T j) (Q.le_of_lt (zcR T j).hx) (Q.le_refl _) t

theorem pE1_ge (T j : Nat) : j ≤ pE1 T j := by unfold pE1; omega

/-- **`Φ = −ζ'/ζ` on the line.** -/
theorem PhiL_Lam (T j : Nat) (t : R) : Eqv (PhiL T j t) (Lam j (pz (cj j) T t) (hzj j T t)) := by
  have hz := zcR_in (pz_in T j t)
  have hfar : Far 1 0 j (pz (cj j) T t) :=
    Or.inl (farLo (show Q.Le (1 + invSucc j) (cj j) from Q.le_refl _) (R.le_refl _))
  have ek : Eqv (kern 1 0 (pE1 T j + 1) (pz (cj j) T t)) (pinv j (pz (cj j) T t) (pdom_of_zhalf (hzj j T t))) :=
    eqv_trans (kern_eq_inv (far_dsq (pE1_ge T j) hfar) ⟨j, far_norm hfar⟩)
      (inv_respects (eqv_refl _) _ _)
  exact eqv_trans (add_respects (qTot_eq hz) ek) (rQ_Lam (zReg (T + 3)) hz (hzj j T t))

theorem far00 (T j : Nat) (t : R) : Far 0 0 0 (pz (cj j) T t) :=
  Or.inl (farLo (show Q.Le (0 + invSucc 0) (cj j) from Q.le_trans (by unfold Q.Le invSucc; decide)
    (Q.le_of_lt (cj_gt j))) (R.le_refl _))
theorem farm10 (T j : Nat) (t : R) : Far (-1) 0 0 (pz (cj j) T t) :=
  Or.inl (farLo (show Q.Le (-1 + invSucc 0) (cj j) from Q.le_trans (by unfold Q.Le invSucc; decide)
    (Q.le_of_lt (cj_gt j))) (R.le_refl _))

theorem pk2_pk (T j : Nat) (t : R) : Eqv (pk2 (pz (cj j) T t)) (pk (pz (cj j) T t)) := by
  have f0 := far00 T j t
  have f1 := farm10 T j t
  exact mul_respects
    (eqv_trans (kern_eq_inv (far_dsq (Nat.zero_le 1) f0) ⟨0, far_norm f0⟩)
      (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 0) f0) ⟨0, far_norm f0⟩)))
    (eqv_trans (kern_eq_inv (far_dsq (Nat.zero_le 1) f1) ⟨0, far_norm f1⟩)
      (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 0) f1) ⟨0, far_norm f1⟩)))

/-- **The right side of the contour is the `ψ₁` integrand.** -/
theorem Fz_line (N T j : Nat) (t : R) :
    Eqv (Fz N T j (vp (zcR T j).x2 (zcR T j).y1 (zcR T j).y2 t) * cI) (PhiL T j t * gfac N (cj j) T t) := by
  show Eqv ((PhiL T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk2 (pz (cj j) T t))) * cI)
    (PhiL T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk (pz (cj j) T t) * cI))
  exact eqv_trans (assoc3' _ _ _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
    (pk2_pk T j t)) (eqv_refl _)))

/-! ### The assembly -/

theorem Fz_ucs (N T j : Nat) : ∃ ω, UCS (zcR T j).In (Fz N T j) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (zcR T j).In a → (zcR T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨ωq, hq⟩ := zq_ucs T j
  have hbox : ∀ z, (zcR T j).In z → PBox 1 0 (T + 4 + 1) z := fun z hz => in_pboxP (zcR_bd T j) hz q_abs1 q_abs0
  have hk := (kern_ucs 1 0 (pE1 T j + 1) (T + 4 + 1)).mono hbox
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := holo_gz N T j
  have hg := ucs_of_deriv hDe (fun h => gz_respects N h) d2 b2'
  exact ⟨_, ucs_mul (ucs_add hq hk) hg (fun z hz => bd_add (qTot_bd T j hz) (kern_bd_box (hbox z hz)))
    (fun z hz => b2 z hz)⟩

/-- The pointwise bound on the horizontal sides. -/
abbrev ehB (N T j : Nat) : R := (R.ofQ (mq (QB T)) + R.ofQ (tw T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))
/-- The pointwise bound on the left side. -/
abbrev evB (N T j : Nat) : R := (R.ofQ (mq (QB T)) + R.ofQ (mq (2 * (pE1 T j + 1)))) *
  gzB N (1 + -(invSucc 1 * zdT T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))

theorem gzB_nonneg (N : Nat) (σ : Q) {k : R} (hk : R.Le (R.ofQ 0) k) : R.Le (R.ofQ 0) (gzB N σ k) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))) hk

theorem ehB_nonneg (N T j : Nat) : R.Le (R.ofQ 0) (ehB N T j) :=
  R.mul_nonneg (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (tw_nonneg T)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evB_nonneg (N T j : Nat) : R.Le (R.ofQ 0) (evB N T j) :=
  R.mul_nonneg (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

theorem wx_bd (T j : Nat) : Q.Le (Q.abs ((zcR T j).x2 - (zcR T j).x1)) (mq 2) := by
  have h0 : Q.Le 0 ((zcR T j).x2 - (zcR T j).x1) :=
    Q.le_of_eqv_of_le (Q.add_neg_self _) (Q.add_le_add (Q.le_of_lt (zcR T j).hx) (Q.le_refl _))
  have hx1 : Q.Le 0 (zcR T j).x1 := zero_le_one_sub (half_le_one T)
  have hn : Q.Le (-(zcR T j).x1) 0 := by
    unfold Q.Le at hx1 ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at hx1 ⊢; omega
  refine pabsQ_le h0 (Q.le_trans (Q.add_le_add (cj_le2 j) hn) ?_)
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; decide

/-- **`ψ₁(X) = X²/2 + error`**: `‖2πi ψ₁(X) − 2πi X²/2‖ ≤ (W299 error) + (horizontal sides) + (left side)`. -/
theorem psi1_bound (N j T : Nat) :
    R.Le (norm (c2pi * ofR (psi1 N) + -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))))
      (pB N (cj j) T * R.ofQ (SB j) +
        ((ehB N T j * R.ofQ (mq 2) + ehB N T j * R.ofQ (mq 2)) + (ehB N T j * R.ofQ (mq 2) + ehB N T j * R.ofQ (mq 2)) +
          (evB N T j * R.ofQ (mq (2 * T + 4)) + evB N T j * R.ofQ (mq (2 * T + 4))))) := by
  obtain ⟨ω, hF⟩ := Fz_ucs N T j
  have cv := contour_val N T j hF
  have hb : ∀ t, R.Le (norm (Fz N T j (hp (zcR T j).y1 (zcR T j).x1 (zcR T j).x2 t))) (ehB N T j) ∧
      R.Le (norm (Fz N T j (hp (zcR T j).y2 (zcR T j).x1 (zcR T j).x2 t))) (ehB N T j) ∧
      R.Le (norm (Fz N T j (vp (zcR T j).x1 (zcR T j).y1 (zcR T j).y2 t))) (evB N T j) := fun t =>
    ⟨horiz_bd N T j (hp_in _ (Q.le_refl _) (Q.le_of_lt (zcR T j).hy) t)
        (farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      horiz_bd N T j (hp_in _ (Q.le_of_lt (zcR T j).hy) (Q.le_refl _) t)
        (farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      left_bd N T j (vp_in _ (Q.le_refl _) (Q.le_of_lt (zcR T j).hx) t) (R.eqv_refl _)⟩
  have sides := rint_sub_right2 hF (zcR_bd T j) (ehB_nonneg N T j) (evB_nonneg N T j) hb
  have hI := uci_congr (vp_uci hF (Q.le_of_lt (zcR T j).hx) (Q.le_refl _) (pM T T)) (fun t => Fz_line N T j t)
  have p := psi1_perron N j T (PhiL T j) (PhiL_Lam T j) hI
  have eR := intI_congr (vp_uci hF (Q.le_of_lt (zcR T j).hx) (Q.le_refl _) (T + 4)) hI
    (zcR_bd T j).y1 (zcR_bd T j).y2 (pI_ha T) (pI_hb T) (fun t => Fz_line N T j t)
  have tg := tri_gen (A := c2pi * ofR (psi1 N))
    (B := intI (fun t => PhiL T j t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T)) cv
  have hW := R.ofQ_le (wx_bd T j)
  have hY := R.ofQ_le (wA_y T)
  have e0 := ehB_nonneg N T j
  have v0 := evB_nonneg N T j
  refine R.le_trans tg (R.add_le_add p ?_)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eR))))
    (R.le_trans sides (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW))
      (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW)))
      (R.add_le_add (R.mul_le_mul_left' v0 hY) (R.mul_le_mul_left' v0 hY))))

end Cx

end TDLean.Constructive
