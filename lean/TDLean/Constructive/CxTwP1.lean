/-
  TDLean.Constructive.CxTwP1 -- **W1335: twisted Poisson summation, part 1 — the twisted double sums**
  (Dirichlet L-function layer, rung L2a: toward the functional equation of `L(s, χ)`).

  UNCONDITIONAL. Nothing here is about zeros. For the Gaussian data of `CxPoisson2` (`c_m = e^{−πm²/x}`, `x` rational)
  and any real `α`, with `e(t) = e^{2πit}`:
  * the twisted coefficients `tww j l = e((l − j)α) c_{|j−l|}` (`Cx.tww`), which will be the Fourier coefficients of
    the periodization of `u ↦ e^{−πx(u+α)²}` (part 2);
  * `S^α_M = Σ_{j,l<M} tww j l` (`Cx.twS`); reversing the new column and row gives
    **`Cx.twS_succ`**: `S^α_{M+1} = S^α_M + Σ_{i<M} d_i + 1`, `d_i = (e((i+1)α) + e(−(i+1)α)) c_{i+1}` (`Cx.twd`);
  * `W_α = 1 + Σ_{i≥0} d_i = Σ_{m∈ℤ} e(mα) c_{|m|}` (`Cx.twW`), and **`Cx.twS_close'`**: `‖S^α_M − M W_α‖ ≤ 8K`
    uniformly in `M` (the twisted `gS_close'`, with `|d_i| ≤ 4c_{i+1}`).
  At `α = 0` this is `CxPoisson3` up to the constant.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoisson4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p' q : Nat) (α : R)

/-- The twisted coefficients `e((l − j)α) c_{|j−l|}`. -/
def tww (j l : Nat) : Cx := ee ((R.ofQ (mq l) + -R.ofQ (mq j)) * α) * gw p' q j l

/-- `d_i = (e((i+1)α) + e(−(i+1)α)) c_{i+1}`. -/
def twd (i : Nat) : Cx := (ee (R.ofQ (mq (i + 1)) * α) + ee (-(R.ofQ (mq (i + 1)) * α))) * gC p' q (i + 1)

/-- `S^α_M = Σ_{j,l<M} e((l−j)α) c_{|j−l|}`. -/
def twS (M : Nat) : Cx := esum (fun j => esum (fun l => tww p' q α j l) M) M

theorem twd_le (i : Nat) : R.Le (norm (twd p' q α i)) (R.ofQ (mq 4) * norm (gC p' q (i + 1))) :=
  norm_mul_le_of (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ee_le _) (norm_ee_le _))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4))
      fun v => by qr2))))

theorem twd_bd (i : Nat) :
    R.Le (norm (twd p' q α i)) (R.ofQ (mq (4 * gKc p')) * (r2 (i + 1) * r2 (i + 1))) :=
  R.le_trans (twd_le p' q α i) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (gC_bd p' q (i + 1))) (R.le_of_eqv (RE.eqv [r2 (i + 1) * r2 (i + 1)]
      (e1 := .mul (.const (mq 4)) (.mul (.const (mq (gKc p'))) (.var 0)))
      (e2 := .mul (.const (mq (4 * gKc p'))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem twd_dbound : DBound (twd p' q α) (4 * gKc p') 0 := fun i =>
  R.le_trans (twd_bd p' q α i) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (rmul_le2 (r2_anti (Nat.le_succ i)) (r2_le_one (i + 1)) (r2_nonneg i)
      (r2_nonneg _)) (R.le_of_eqv (RE.eqv [r2 i] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qringc))))

/-- The tail `Σ_{i≥M} d_i`. -/
def twTail (M : Nat) : Cx := dLim (fun i => twd p' q α (M + i)) (DBound_shift (twd_dbound p' q α) M)

theorem twTail_bd (M : Nat) :
    R.Le (norm (twTail p' q α M)) ((R.ofQ (mq (4 * gKc p')) * r2 (M + 1)) * R.ofQ (mq (0 + 2))) := by
  refine dLim_norm_real _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg _)) fun i => ?_
  refine R.le_trans (twd_bd p' q α (M + i)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le
    (ofInt_nonneg _)) (rmul_le2 (r2_anti (by omega : M + 1 ≤ M + i + 1))
      (r2_anti (by omega : i ≤ M + i + 1)) (r2_nonneg _) (r2_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 (M + 1), r2 i] (e1 := .mul (.const (mq (4 * gKc p'))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (mq (4 * gKc p'))) (.var 0)) (.var 1)) fun v => by qring

/-- `‖Σ_{i≥M} d_i‖ ≤ 8K (1/(M+1) − 1/(M+2))`. -/
theorem twTail_tele (M : Nat) :
    R.Le (norm (twTail p' q α M)) (R.ofQ (mq (8 * gKc p')) *
      (R.rpowNeg (R.ofQ (invSucc 0)) M + -R.rpowNeg (R.ofQ (invSucc 0)) (M + 1))) := by
  have t := R.rpow_tele' 0 M
  refine R.le_trans (twTail_bd p' q α M) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) t) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) M, R.rpowNeg (R.ofQ (invSucc 0)) (M + 1)]
    (e1 := .mul (.mul (.const (mq (4 * gKc p'))) (.mul (.const (mq (0 + 1)))
      (.add (.var 0) (.neg (.var 1))))) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq (8 * gKc p'))) (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-! ## The increment -/

theorem mq_sub_rev {M i : Nat} (hi : i < M) :
    R.Eqv (R.ofQ (mq M) + -R.ofQ (mq (M - 1 - i))) (R.ofQ (mq (i + 1))) := by
  obtain ⟨t, rfl⟩ : ∃ t, M = t + (i + 1) := ⟨M - (i + 1), by omega⟩
  rw [show t + (i + 1) - 1 - i = t by omega]
  exact RE.eqv [] (e1 := .add (.const (mq (t + (i + 1)))) (.neg (.const (mq t))))
    (e2 := .const (mq (i + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
      first | iring | (push_cast; iring)

theorem tw_col (M : Nat) :
    Eqv (esum (fun j => tww p' q α j M) M) (esum (fun i => ee (R.ofQ (mq (i + 1)) * α) * gC p' q (i + 1)) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  unfold tww gw
  rw [if_neg (by omega), if_pos (by omega), show M - (M - 1 - i) = i + 1 by omega]
  exact mul_respects (ee_respects (R.mul_respects (mq_sub_rev hi) (R.eqv_refl _))) (eqv_refl _)

theorem tw_row (M : Nat) :
    Eqv (esum (fun l => tww p' q α M l) M)
      (esum (fun i => ee (-(R.ofQ (mq (i + 1)) * α)) * gC p' q (i + 1)) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  unfold tww gw
  rw [if_neg (by omega), if_neg (by omega), show M - (M - 1 - i) = i + 1 by omega]
  refine mul_respects (ee_respects ?_) (eqv_refl _)
  have h := mq_sub_rev hi
  generalize R.ofQ (mq M) = a at h ⊢
  generalize R.ofQ (mq (M - 1 - i)) = b at h ⊢
  generalize R.ofQ (mq (i + 1)) = c at h ⊢
  refine R.eqv_trans (RE.eqv [a, b, α] (e1 := .mul (.add (.var 1) (.neg (.var 0))) (.var 2))
    (e2 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))) fun v => by qring)
    (R.neg_respects (R.mul_respects h (R.eqv_refl _)))

theorem tw_diag (M : Nat) : Eqv (tww p' q α M M) (ofR (R.ofQ 1)) := by
  unfold tww gw
  rw [if_pos rfl]
  refine eqv_trans (mul_respects (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq M), α]
    (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0) fun v => by qringc))
      ee_zero) (eqv_refl _)) (one_mul_eqv' _)

theorem tw_cr_alg (a b c : Cx) : Eqv (a * c + b * c) ((a + b) * c) := eqv_symm (rdist_alg _ _ _)

/-- **The increment**: `S^α_{M+1} = S^α_M + Σ_{i<M} d_i + 1`. -/
theorem twS_succ (M : Nat) :
    Eqv (twS p' q α (M + 1)) (twS p' q α M + esum (twd p' q α) M + ofR (R.ofQ 1)) := by
  unfold twS
  change Eqv (esum (fun j => esum (fun l => tww p' q α j l) M + tww p' q α j M) M +
    (esum (fun l => tww p' q α M l) M + tww p' q α M M)) _
  have hsum : Eqv (esum (fun j => tww p' q α j M) M + esum (fun l => tww p' q α M l) M)
      (esum (twd p' q α) M) :=
    eqv_trans (add_respects (tw_col p' q α M) (tw_row p' q α M)) (eqv_trans (eqv_symm (esum_add2 _ _ M))
      (esum_respects' fun i _ => tw_cr_alg _ _ _))
  refine eqv_trans (add_respects (esum_add2 _ _ M) (add_respects (eqv_refl _) (tw_diag p' q α M))) ?_
  refine eqv_trans ?_ (add_respects (add_respects (eqv_refl _) hsum) (eqv_refl _))
  generalize esum (fun j => esum (fun l => tww p' q α j l) M) M = S
  generalize esum (fun j => tww p' q α j M) M = X
  generalize esum (fun l => tww p' q α M l) M = Y
  exact ⟨RE.eqv [S.re, X.re, Y.re] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.const 1)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.const 1)) fun v => by qringc,
    RE.eqv [S.im, X.im, Y.im] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.const 0)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.const 0)) fun v => by qringc⟩

/-! ## Close to `M W_α` -/

/-- `D_α = Σ_{i≥0} d_i`. -/
def twD : Cx := dLim (twd p' q α) (twd_dbound p' q α)

/-- **`W_α = 1 + Σ_{m≥1} (e(mα) + e(−mα)) c_m = Σ_{m∈ℤ} e(mα) c_{|m|}`.** -/
def twW : Cx := ofR (R.ofQ 1) + twD p' q α

theorem twD_split (M : Nat) : Eqv (twD p' q α + -esum (twd p' q α) M) (twTail p' q α M) := by
  have e := dLim_shiftM (twd_dbound p' q α) M
  unfold twD twTail
  generalize esum (twd p' q α) M = X at e ⊢
  refine eqv_trans (add_respects e (eqv_refl _)) ?_
  generalize dLim (fun i => twd p' q α (M + i)) _ = T
  exact ⟨RE.eqv [X.re, T.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring,
    RE.eqv [X.im, T.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring⟩

end

theorem E_step1 (S X W D T : Cx) (M : Nat) (hW : Eqv W (ofR (R.ofQ 1) + D)) (hT : Eqv (D + -X) T) :
    Eqv ((S + X + ofR (R.ofQ 1)) + -(ofR (R.ofQ (mq (M + 1))) * W))
      ((S + -(ofR (R.ofQ (mq M)) * W)) + -T) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hW))) ?_
  refine eqv_trans ?_ (add_respects (add_respects (eqv_refl _) (neg_respects (mul_respects
    (eqv_refl _) (eqv_symm hW)))) (neg_respects hT))
  exact ⟨RE.eqv [S.re, X.re, D.re, D.im]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.const 1))
        (.neg (.add (.mul (.const (mq (M + 1))) (.add (.const 1) (.var 2)))
          (.neg (.mul (.const 0) (.add (.const 0) (.var 3)))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.add (.const 1) (.var 2)))
          (.neg (.mul (.const 0) (.add (.const 0) (.var 3)))))))
        (.neg (.add (.var 2) (.neg (.var 1)))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        generalize v 3 = d; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [S.im, X.im, D.re, D.im]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.const 0))
        (.neg (.add (.mul (.const (mq (M + 1))) (.add (.const 0) (.var 3)))
          (.mul (.const 0) (.add (.const 1) (.var 2))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.add (.const 0) (.var 3)))
          (.mul (.const 0) (.add (.const 1) (.var 2))))))
        (.neg (.add (.var 3) (.neg (.var 1)))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        generalize v 3 = d; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

section
variable (p' q : Nat) (α : R)

/-- **`‖S^α_M − M W_α‖ ≤ 8K (1 − 1/(M+1))`.** -/
theorem twS_close : ∀ M, R.Le (norm (twS p' q α M + -(ofR (R.ofQ (mq M)) * twW p' q α)))
    (R.ofQ (mq (8 * gKc p')) * (R.ofQ 1 + -R.rpowNeg (R.ofQ (invSucc 0)) M))
  | 0 => by
    have h0 : Eqv (twS p' q α 0 + -(ofR (R.ofQ (mq 0)) * twW p' q α)) (ofR (R.ofQ 0)) := by
      unfold twS; change Eqv (ofR (R.ofQ 0) + -(ofR (R.ofQ (mq 0)) * twW p' q α)) _
      generalize twW p' q α = W
      exact ⟨RE.eqv [W.re, W.im] (e1 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 0))
          (.neg (.mul (.const 0) (.var 1)))))) (e2 := .const 0) fun v => by qringc,
        RE.eqv [W.re, W.im] (e1 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 1))
          (.mul (.const 0) (.var 0))))) (e2 := .const 0) fun v => by qringc⟩
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _)
      R.abs_zero_eqv))) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _)
        (R.add_respects (R.eqv_refl _) (R.neg_respects (rpow_zero_eqv _)))) (RE.eqv []
          (e1 := .mul (.const (mq (8 * gKc p'))) (.add (.const 1) (.neg (.const 1))))
          (e2 := .const 0) fun v => by qr2))))
  | M + 1 => by
    have st := E_step1 (twS p' q α M) (esum (twd p' q α) M) (twW p' q α) (twD p' q α) (twTail p' q α M) M
      (eqv_refl _) (twD_split p' q α M)
    have ih := twS_close M
    have tl := twTail_tele p' q α M
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (twS_succ p' q α M) (eqv_refl _))
      st)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (R.le_of_eqv_of_le (norm_neg _)
        tl)) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) M, R.rpowNeg (R.ofQ (invSucc 0)) (M + 1)]
      (e1 := .add (.mul (.const (mq (8 * gKc p'))) (.add (.const 1) (.neg (.var 0))))
        (.mul (.const (mq (8 * gKc p'))) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .mul (.const (mq (8 * gKc p'))) (.add (.const 1) (.neg (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize gKc p' = K
        unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
        first | iring | (push_cast; iring)

/-- **`‖S^α_M − M W_α‖ ≤ 8K`**, uniformly in `M`. -/
theorem twS_close' (M : Nat) :
    R.Le (norm (twS p' q α M + -(ofR (R.ofQ (mq M)) * twW p' q α))) (R.ofQ (mq (8 * gKc p'))) :=
  R.le_trans (twS_close p' q α M) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.rpow_nonneg _ M))) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (8 * gKc p'))) (.const 1))
      (e2 := .const (mq (8 * gKc p'))) fun v => by qr2)))

end

end Cx

end TDLean.Constructive
