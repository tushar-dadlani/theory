/-
  TDLean.Constructive.CxPoisson4 -- **Poisson summation for the Gaussian**:
  `F(0) = Σ_{n∈ℤ} e^{−πxn²} = A W`, `A = ∫_ℝ e^{−πxu²}`, `W = Σ_{m∈ℤ} e^{−πm²/x}`.

  Fejér at `0` for the periodization `F` (with `F(1) = F(0)`), `∫₀¹ F K_M = S_M A`, and
  `S_M = M W + O(1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoisson3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p' q : Nat)

theorem gG_abs_ge (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (R.ofQ (mq n))) := R.le_abs_self' _
theorem gG_abs_ge' (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (-R.ofQ (mq n))) :=
  R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))
theorem gG_abs_ge1 (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (R.ofQ (mq (n + 1)))) :=
  R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ n)))) (R.le_abs_self' _)
theorem gG_abs_ge1' (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (-R.ofQ (mq (n + 1)))) :=
  R.le_trans (gG_abs_ge1 n) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))

theorem dbA : DBound (fun n => gG p' q (R.ofQ (mq n))) (gHK (4 * (p' + 1)) 0 q) 0 :=
  fun n => gG_tdecay p' q n _ (gG_abs_ge n)
theorem dbB : DBound (fun n => gG p' q (-R.ofQ (mq n))) (gHK (4 * (p' + 1)) 0 q) 0 :=
  fun n => gG_tdecay p' q n _ (gG_abs_ge' n)
theorem dbA1 : DBound (fun n => gG p' q (R.ofQ (mq (n + 1)))) (gHK (4 * (p' + 1)) 0 q) 0 :=
  fun n => gG_tdecay p' q n _ (gG_abs_ge1 n)
theorem dbB1 : DBound (fun n => gG p' q (-R.ofQ (mq (n + 1)))) (gHK (4 * (p' + 1)) 0 q) 0 :=
  fun n => gG_tdecay p' q n _ (gG_abs_ge1' n)

theorem gPer_zero : Eqv (gPer p' q (R.ofQ 0))
    (dLim _ (dbA p' q) + dLim _ (dbB1 p' q)) := by
  have c0 := clamp_self (show Q.Le 0 0 from Q.le_refl _) (show Q.Le (0 : Q) 1 by unfold Q.Le; decide)
  refine eqv_trans (dLim_congr _ (DBound_add (dbA p' q) (dbB1 p' q)) fun n => add_respects
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (RE.eqv [] (e1 := .add (.const
      (mq n)) (.const 0)) (e2 := .const (mq n)) fun v => by qr2), R.eqv_refl _⟩)
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (RE.eqv [] (e1 := .add (.neg
      (.const (mq (n + 1)))) (.const 0)) (e2 := .neg (.const (mq (n + 1)))) fun v => by qr2),
      R.eqv_refl _⟩)) (dLim_add _ _ _)

theorem gPer_one : Eqv (gPer p' q (R.ofQ 1))
    (dLim _ (dbA1 p' q) + dLim _ (dbB p' q)) := by
  have c1 := clamp_self (show Q.Le 0 1 by unfold Q.Le; decide) (show Q.Le (1 : Q) 1 from Q.le_refl _)
  refine eqv_trans (dLim_congr _ (DBound_add (dbA1 p' q) (dbB p' q)) fun n => add_respects
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (R.eqv_symm (mq_succ_eqv n)),
      R.eqv_refl _⟩)
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (negmq_succ_eqv n),
      R.eqv_refl _⟩)) (dLim_add _ _ _)

/-- **The periodization is periodic**: `F(1) = F(0)`. -/
theorem gPer_per : Eqv (gPer p' q (R.ofQ 1)) (gPer p' q (R.ofQ 0)) := by
  refine eqv_trans (gPer_one p' q) (eqv_trans ?_ (eqv_symm (gPer_zero p' q)))
  have sA := dLim_succ (dbA p' q) (dbA1 p' q)
  have sB := dLim_succ (dbB p' q) (dbB1 p' q)
  have e0 : Eqv (gG p' q (-R.ofQ (mq 0))) (gG p' q (R.ofQ (mq 0))) := gG_even p' q _
  refine eqv_trans (add_respects (eqv_refl _) sB) (eqv_trans (add_respects (eqv_refl _)
    (add_respects e0 (eqv_refl _))) (eqv_trans ?_ (add_respects (eqv_symm sA) (eqv_refl _))))
  generalize dLim _ (dbA1 p' q) = X
  generalize dLim _ (dbB1 p' q) = Y
  generalize gG p' q (R.ofQ (mq 0)) = g0
  exact ⟨RE.eqv [X.re, Y.re, g0.re] (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
      (e2 := .add (.add (.var 2) (.var 0)) (.var 1)) fun v => by qring,
    RE.eqv [X.im, Y.im, g0.im] (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
      (e2 := .add (.add (.var 2) (.var 0)) (.var 1)) fun v => by qring⟩

end

theorem pois_alg (F0 A W S : Cx) (m : R) :
    Eqv (ofR m * (F0 + -(A * W))) (-(S * A + -(ofR m * F0)) + (S + -(ofR m * W)) * A) :=
  ⟨RE.eqv [F0.re, F0.im, A.re, A.im, W.re, W.im, S.re, S.im, m]
      (e1 := .add (.mul (.var 8) (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 4))
        (.neg (.mul (.var 3) (.var 5))))))) (.neg (.mul (.const 0) (.add (.var 1)
          (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))))
      (e2 := .add (.neg (.add (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3))))
          (.neg (.add (.mul (.var 8) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))
        (.add (.mul (.add (.var 6) (.neg (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.const 0)
          (.var 5)))))) (.var 2)) (.neg (.mul (.add (.var 7) (.neg (.add (.mul (.var 8) (.var 5))
            (.mul (.const 0) (.var 4))))) (.var 3))))) fun v => by qringc,
   RE.eqv [F0.re, F0.im, A.re, A.im, W.re, W.im, S.re, S.im, m]
      (e1 := .add (.mul (.var 8) (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 5))
        (.mul (.var 3) (.var 4)))))) (.mul (.const 0) (.add (.var 0)
          (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
      (e2 := .add (.neg (.add (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))
          (.neg (.add (.mul (.var 8) (.var 1)) (.mul (.const 0) (.var 0))))))
        (.add (.mul (.add (.var 6) (.neg (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.const 0)
          (.var 5)))))) (.var 3)) (.mul (.add (.var 7) (.neg (.add (.mul (.var 8) (.var 5))
            (.mul (.const 0) (.var 4))))) (.var 2)))) fun v => by qringc⟩

section
variable (p' q : Nat)

/-- **Poisson summation for the Gaussian**: `Σ_{n∈ℤ} e^{−πxn²} = A Σ_{m∈ℤ} e^{−πm²/x}`. -/
theorem poisson : Eqv (gPer p' q (R.ofQ 0)) (gA p' q * gWW p' q) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  generalize hCf : fejC ((gKK p' q) * (0 + 2) + 2) (gPerω p' q k + 1) = Cf
  generalize hM : (2 * Cf + 4 * gKc p' * cxM (gA p' q) + 1) * (k + 1) = M
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (gPer p' q t)) (R.ofQ (mq ((gKK p' q) * (0 + 2) + 2))) := fun t _ => gPer_bd p' q t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (FS M t * FSc M t)) (R.ofQ (mq (M * 2 * (M * 2)))) :=
    fun t _ => bd_mul (FS_bd M t) (FSc_bd M t)
  have hG := uc_mul (gPer_uc p' q) (FK_uc M) b1 b2
  have fj := fejer (gPer_uc p' q) (fun t _ => gPer_bd p' q t) (gPer_per p' q) k M hG
  rw [hCf] at fj
  have ik := int_FKF p' q M hG
  have sc := gS_close' p' q M
  have hz : R.Le (norm (ofR (R.ofQ (mq M)) * (gPer p' q (R.ofQ 0) + -(gA p' q * gWW p' q))))
      (R.ofQ (mq 2) * (R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq Cf)) +
        R.ofQ (mq (4 * gKc p')) * R.ofQ (mq (cxM (gA p' q)))) := by
    refine R.le_of_eqv_of_le (norm_respects (pois_alg _ _ _ (gS p' q M) _)) (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le
        (norm_respects (add_respects (eqv_symm ik) (eqv_refl _))) fj)) (R.le_trans (norm_mul_le _ _)
          (rmul_le2 sc (norm_le_cxM _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))))
  generalize gPer p' q (R.ofQ 0) + -(gA p' q * gWW p' q) = z at hz ⊢
  subst hM
  generalize hY : 4 * gKc p' * cxM (gA p' q) = Y at hz
  have hY' : 4 * gKc p' * cxM (gA p' q) = Y := hY
  -- `2 Cf + Y ≤ M/(k+1)`
  have qf : Q.Le (mq (2 * Cf + Y)) (mq ((2 * Cf + 4 * gKc p' * cxM (gA p' q) + 1) * (k + 1)) * invSucc k) := by
    rw [hY']
    refine Q.le_trans (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  rw [hY'] at qf
  have hpos : 1 ≤ (2 * Cf + Y + 1) * (k + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (by omega) (by omega))
  generalize (2 * Cf + Y + 1) * (k + 1) = M at hz qf hpos ⊢
  have hzM : R.Le (R.ofQ (mq M) * norm z) (R.ofQ (mq M) * R.ofQ (ofInt ((3 : Nat) : Int) * invSucc k)) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))) (R.le_trans hz ?_)
    have hY0 : R.Le (R.ofQ (mq (4 * gKc p')) * R.ofQ (mq (cxM (gA p' q)))) (R.ofQ (mq Y)) :=
      R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (4 * gKc p'))) (.const (mq (cxM (gA p' q)))))
        (e2 := .const (mq Y)) fun v => by
          simp only [RE.ev]; rw [← hY']; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))
    refine R.le_trans (R.add_le_add (R.le_refl _) hY0) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (mq 2)) (.add (.mul (.const (invSucc k)) (.const (mq M)))
        (.const (mq Cf)))) (.const (mq Y)))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
        (.const (mq (2 * Cf + Y)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
          first | iring | (push_cast; iring))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le qf)) (R.le_of_eqv
            (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
              (.const (mq M * invSucc k)))
              (e2 := .mul (.const (mq M)) (.const (ofInt ((3 : Nat) : Int) * invSucc k)))
              fun v => by
                simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
                simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))
  -- cancel `M ≥ 1`
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have e1 : Q.Eqv (invSucc M' * mq (M' + 1)) 1 := by
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have cancel : ∀ X : R, R.Eqv (R.ofQ (invSucc M') * (R.ofQ (mq (M' + 1)) * X)) X := fun X =>
    R.eqv_trans (RE.eqv [X] (e1 := .mul (.const (invSucc M')) (.mul (.const (mq (M' + 1))) (.var 0)))
      (e2 := .mul (.const (invSucc M' * mq (M' + 1))) (.var 0)) fun v => by qring)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv e1) (R.eqv_refl X)) (RE.eqv [X]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (cancel _))) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (invSucc_nonneg _)) hzM) (R.le_trans (R.le_of_eqv (cancel _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (ofInt ((3 : Nat) : Int) * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((3 : Nat) : Int) * invSucc k))) fun v => by qr2

end

end Cx

end TDLean.Constructive
