/-
  TDLean.Constructive.CxPoisson3 -- **Poisson summation for the Gaussian**, part 3: the averaged
  double sums `S_M = Σ_{j,l<M} c_{|j−l|}` stay within a constant of `M W`, `W = 1 + 2 Σ_{m≥1} c_m`.

  `c_m = e^{−πm²/x} ≤ K (m+1)^{−4}`, the tails `Σ_{i≥M} c_{i+1} ≤ 2K/(M+2)²`, and
  `S_{M+1} = S_M + 2 Σ_{i<M} c_{i+1} + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoisson2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p' q : Nat)

/-- The constant `2 (6(p'+1)²)²`. -/
abbrev gKc : Nat := 2 * (6 * (p' + 1) * (p' + 1)) * (6 * (p' + 1) * (p' + 1))

theorem gb_ge (m : Nat) : Q.Le (mq m * invSucc p') (gb p' q m) := by
  unfold gb qr; refine Q.mul_le_mul_left' (ofInt_nonneg _) ?_
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_symm (one_mul' _))) (Q.mul_le_mul (by unfold Q.Le; decide)
    ?_ (invSucc_nonneg _) (Q.le_refl _))
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **`c_m ≤ K (m+1)^{−4}`.** -/
theorem gC_bd (m : Nat) : R.Le (norm (gC p' q m)) (R.ofQ (mq (gKc p')) * (r2 m * r2 m)) := by
  have hpi2 := R.two_le_pi
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi2
  have hi0 : Q.Le 0 (invSucc p') := invSucc_nonneg _
  have hb := gb_ge p' q m
  have hb0 : Q.Le 0 (mq m * invSucc p') := Q.mul_nonneg (ofInt_nonneg _) hi0
  -- `a b² = π m b ≥ 2 m (m/(p'+1)) ≥ 2m/(p'+1)`
  have hab : R.Eqv (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))
      (R.pi * (R.ofQ (mq m) * R.ofQ (gb p' q m))) :=
    R.eqv_trans (RE.eqv [R.pi, R.ofQ (gx p' q), R.ofQ (gb p' q m)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 2))) fun v => by qring)
      (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_trans (RE.eqv []
        (e1 := .mul (.const (gx p' q)) (.const (gb p' q m))) (e2 := .const (gx p' q * gb p' q m))
        fun _ => Q.eqv_refl _) (R.ofQ_eqv (gx_gb p' q m))) (R.eqv_refl _)))
  have hmm : Q.Le (mq m * invSucc p') (mq m * (mq m * invSucc p')) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast; iring_nf; omega
    · refine Q.le_trans (Q.le_of_eqv (Q.eqv_symm (one_mul' _))) (Q.mul_le_mul (by unfold Q.Le; decide)
        ?_ hb0 (Q.le_refl _))
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; omega
  have hy : R.Le (R.ofQ (invSucc p' * mq m) + R.ofQ (invSucc p' * mq m))
      (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hab))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc p' * mq m))
      (.const (invSucc p' * mq m))) (e2 := .mul (.const 2) (.const (mq m * invSucc p')))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le hmm)) ?_
    refine rmul_le2 hpi2 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq m * (mq m * invSucc p')))
      (e2 := .mul (.const (mq m)) (.const (mq m * invSucc p'))) fun _ => Q.eqv_refl _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hb))) hpi0
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) hb0))
  have hre : R.Eqv (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))).re
      (-(ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))) := R.eqv_refl _
  have hE := exp_neg_lin_le p' m
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv hre) (R.neg_le_neg hy))) (R.le_trans
      (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (invSucc p' * mq m)]
        (e1 := .neg (.add (.var 0) (.var 0))) (e2 := .add (.neg (.var 0)) (.neg (.var 0)))
        fun v => by qring)) (R.exp_add _ _))) (rmul_le2 hE hE (R.mul_nonneg (R.ofQ_le
          (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (R.exp_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 m] (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (6 * (p' + 1) * (p' + 1))))
      (.var 0)) (.mul (.const (mq (6 * (p' + 1) * (p' + 1)))) (.var 0))))
    (e2 := .mul (.const (mq (gKc p'))) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold gKc Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

end

theorem DBound_shift {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (M : Nat) :
    DBound (fun i => f (M + i)) K j := fun i =>
  R.le_trans (hf (M + i)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_mono_n (rpowj_nonneg' j) (Nat.le_add_left i M)))

/-- **Splitting off the first `M` terms**: `Σ f = Σ_{i<M} f(i) + Σ f(M + i)`. -/
theorem dLim_shiftM {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) : ∀ M,
    Eqv (dLim f hf) (esum f M + dLim (fun i => f (M + i)) (DBound_shift hf M))
  | 0 => eqv_trans (dLim_congr hf (DBound_shift hf 0) fun i => by rw [Nat.zero_add]; exact eqv_refl _)
      (eqv_symm (zero_add' _))
  | M + 1 => by
    have hb : DBound (fun n => f (M + (n + 1))) K j := fun n => by
      have h := DBound_shift hf (M + 1) n
      simp only [] at h ⊢
      rw [show M + (n + 1) = M + 1 + n by omega]; exact h
    refine eqv_trans (dLim_shiftM hf M) (eqv_trans (add_respects (eqv_refl _)
      (dLim_succ (DBound_shift hf M) hb)) ?_)
    have c : Eqv (dLim (fun n => f (M + (n + 1))) hb)
        (dLim (fun i => f (M + 1 + i)) (DBound_shift hf (M + 1))) :=
      dLim_congr hb (DBound_shift hf (M + 1)) fun i => by
        rw [show M + (i + 1) = M + 1 + i by omega]; exact eqv_refl _
    refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) c)) ?_
    change Eqv (esum f M + (f (M + 0) + _)) (esum f M + f M + _)
    rw [Nat.add_zero]
    exact ⟨RE.eqv [(esum f M).re, (f M).re, (dLim (fun i => f (M + 1 + i)) (DBound_shift hf (M + 1))).re]
        (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
        fun v => by qring,
      RE.eqv [(esum f M).im, (f M).im, (dLim (fun i => f (M + 1 + i)) (DBound_shift hf (M + 1))).im]
        (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
        fun v => by qring⟩

section
variable (p' q : Nat)

/-- `d_i = c_{i+1}`. -/
abbrev gcd (i : Nat) : Cx := gC p' q (i + 1)

theorem r2_nonneg (n : Nat) : R.Le (R.ofQ 0) (r2 n) := R.rpow_nonneg _ n
theorem r2_le_one (n : Nat) : R.Le (r2 n) (R.ofQ 1) := rpow_le_one' (rpowj_nonneg' 0) n
theorem r2_anti {n m : Nat} (h : n ≤ m) : R.Le (r2 m) (r2 n) := R.rpow_mono_n (rpowj_nonneg' 0) h

theorem gcd_dbound : DBound (gcd p' q) (gKc p') 0 := fun i =>
  R.le_trans (gC_bd p' q (i + 1)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (rmul_le2 (r2_anti (Nat.le_succ i)) (r2_le_one (i + 1)) (r2_nonneg i)
      (r2_nonneg _)) (R.le_of_eqv (RE.eqv [r2 i] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qringc))))

/-- The tail `Σ_{i≥M} c_{i+1}`. -/
def gTail (M : Nat) : Cx := dLim (fun i => gcd p' q (M + i)) (DBound_shift (gcd_dbound p' q) M)

theorem gTail_bd (M : Nat) :
    R.Le (norm (gTail p' q M)) ((R.ofQ (mq (gKc p')) * r2 (M + 1)) * R.ofQ (mq (0 + 2))) := by
  refine dLim_norm_real _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg _)) fun i => ?_
  refine R.le_trans (gC_bd p' q (M + i + 1)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le
    (ofInt_nonneg _)) (rmul_le2 (r2_anti (by omega : M + 1 ≤ M + i + 1))
      (r2_anti (by omega : i ≤ M + i + 1)) (r2_nonneg _) (r2_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 (M + 1), r2 i] (e1 := .mul (.const (mq (gKc p'))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (mq (gKc p'))) (.var 0)) (.var 1)) fun v => by qring

/-- `‖Σ_{i≥M} c_{i+1}‖ ≤ 2K (1/(M+1) − 1/(M+2))`. -/
theorem gTail_tele (M : Nat) :
    R.Le (norm (gTail p' q M)) (R.ofQ (mq (2 * gKc p')) *
      (R.rpowNeg (R.ofQ (invSucc 0)) M + -R.rpowNeg (R.ofQ (invSucc 0)) (M + 1))) := by
  have t := R.rpow_tele' 0 M
  refine R.le_trans (gTail_bd p' q M) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) t) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) M, R.rpowNeg (R.ofQ (invSucc 0)) (M + 1)]
    (e1 := .mul (.mul (.const (mq (gKc p'))) (.mul (.const (mq (0 + 1)))
      (.add (.var 0) (.neg (.var 1))))) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq (2 * gKc p'))) (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul]
      first | iring | (push_cast; iring)

end

theorem add_comm' (a b : Cx) : Eqv (a + b) (b + a) :=
  ⟨RE.eqv [a.re, b.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring,
   RE.eqv [a.im, b.im] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring⟩

theorem add_assoc' (a b c : Cx) : Eqv ((a + b) + c) (a + (b + c)) :=
  ⟨RE.eqv [a.re, b.re, c.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring,
   RE.eqv [a.im, b.im, c.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring⟩

theorem esum_shift1 (f : Nat → Cx) : ∀ n, Eqv (esum f (n + 1)) (f 0 + esum (fun i => f (i + 1)) n)
  | 0 => eqv_trans (zero_add' _) (add_zero' _)
  | n + 1 => eqv_trans (add_respects (esum_shift1 f n) (eqv_refl _)) (add_assoc' _ _ _)

/-- **Reversing a finite sum.** -/
theorem esum_rev : ∀ (N : Nat) (f : Nat → Cx), Eqv (esum f N) (esum (fun i => f (N - 1 - i)) N)
  | 0, _ => eqv_refl _
  | N + 1, f => by
    refine eqv_trans (esum_shift1 f N) (eqv_trans (add_respects (eqv_refl _)
      (esum_rev N (fun i => f (i + 1)))) ?_)
    change Eqv _ (esum (fun i => f (N + 1 - 1 - i)) N + f (N + 1 - 1 - N))
    rw [show N + 1 - 1 - N = 0 by omega]
    refine eqv_trans (add_comm' _ _) (add_respects (esum_respects' fun i hi => ?_) (eqv_refl _))
    rw [show N - 1 - i + 1 = N + 1 - 1 - i by omega]
    exact eqv_refl _

theorem esum_add2 (a b : Nat → Cx) : ∀ M, Eqv (esum (fun j => a j + b j) M) (esum a M + esum b M)
  | 0 => eqv_trans (add_zero' _) (eqv_refl _)
  | M + 1 => eqv_trans (add_respects (esum_add2 a b M) (eqv_refl _))
      ⟨RE.eqv [(esum a M).re, (esum b M).re, (a M).re, (b M).re]
          (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
          (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring,
       RE.eqv [(esum a M).im, (esum b M).im, (a M).im, (b M).im]
          (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
          (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring⟩

section
variable (p' q : Nat)

theorem gw_col (M : Nat) : Eqv (esum (fun j => gw p' q j M) M) (esum (gcd p' q) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  unfold gw
  rw [if_neg (by omega), if_pos (by omega), show M - (M - 1 - i) = i + 1 by omega]
  exact eqv_refl _

theorem gw_row (M : Nat) : Eqv (esum (fun l => gw p' q M l) M) (esum (gcd p' q) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  unfold gw
  rw [if_neg (by omega), if_neg (by omega), show M - (M - 1 - i) = i + 1 by omega]
  exact eqv_refl _

/-- **The increment**: `S_{M+1} = S_M + 2 Σ_{i<M} c_{i+1} + 1`. -/
theorem gS_succ (M : Nat) :
    Eqv (gS p' q (M + 1)) (gS p' q M + (esum (gcd p' q) M + esum (gcd p' q) M) + ofR (R.ofQ 1)) := by
  unfold gS
  change Eqv (esum (fun j => esum (fun l => gw p' q j l) M + gw p' q j M) M +
    (esum (fun l => gw p' q M l) M + gw p' q M M)) _
  have hMM : gw p' q M M = ofR (R.ofQ 1) := by unfold gw; rw [if_pos rfl]
  rw [hMM]
  refine eqv_trans (add_respects (eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _)
    (gw_col p' q M))) (add_respects (gw_row p' q M) (eqv_refl _))) ?_
  generalize esum (fun j => esum (fun l => gw p' q j l) M) M = S
  generalize esum (gcd p' q) M = X
  exact ⟨RE.eqv [S.re, X.re] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 1) (.const 1)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.const 1)) fun v => by qringc,
    RE.eqv [S.im, X.im] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 1) (.const 0)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.const 0)) fun v => by qringc⟩

end

section
variable (p' q : Nat)

/-- `D = Σ_{m≥1} c_m`. -/
def gD : Cx := dLim (gcd p' q) (gcd_dbound p' q)
/-- `W = 1 + 2 Σ_{m≥1} c_m = Σ_{m∈ℤ} c_{|m|}`. -/
def gWW : Cx := ofR (R.ofQ 1) + (gD p' q + gD p' q)

theorem gD_split (M : Nat) : Eqv (gD p' q + -esum (gcd p' q) M) (gTail p' q M) := by
  have e := dLim_shiftM (gcd_dbound p' q) M
  unfold gD gTail
  generalize esum (gcd p' q) M = X at e ⊢
  refine eqv_trans (add_respects e (eqv_refl _)) ?_
  generalize dLim (fun i => gcd p' q (M + i)) _ = T
  exact ⟨RE.eqv [X.re, T.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring,
    RE.eqv [X.im, T.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring⟩

theorem E_step (S X W D T : Cx) (M : Nat) (hW : Eqv W (ofR (R.ofQ 1) + (D + D)))
    (hT : Eqv (D + -X) T) :
    Eqv ((S + (X + X) + ofR (R.ofQ 1)) + -(ofR (R.ofQ (mq (M + 1))) * W))
      ((S + -(ofR (R.ofQ (mq M)) * W)) + -(T + T)) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hW))) ?_
  refine eqv_trans ?_ (add_respects (add_respects (eqv_refl _) (neg_respects (mul_respects
    (eqv_refl _) (eqv_symm hW)))) (neg_respects (add_respects hT hT)))
  exact ⟨RE.eqv [S.re, X.re, D.re, D.im]
      (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.const 1))
        (.neg (.add (.mul (.const (mq (M + 1))) (.add (.const 1) (.add (.var 2) (.var 2))))
          (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 3) (.var 3))))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.add (.const 1) (.add (.var 2)
          (.var 2)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 3) (.var 3))))))))
        (.neg (.add (.add (.var 2) (.neg (.var 1))) (.add (.var 2) (.neg (.var 1))))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        generalize v 3 = d; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [S.im, X.im, D.re, D.im]
      (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.const 0))
        (.neg (.add (.mul (.const (mq (M + 1))) (.add (.const 0) (.add (.var 3) (.var 3))))
          (.mul (.const 0) (.add (.const 1) (.add (.var 2) (.var 2)))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.add (.const 0) (.add (.var 3)
          (.var 3)))) (.mul (.const 0) (.add (.const 1) (.add (.var 2) (.var 2)))))))
        (.neg (.add (.add (.var 3) (.neg (.var 1))) (.add (.var 3) (.neg (.var 1))))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        generalize v 3 = d; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- **`‖S_M − M W‖ ≤ 4K (1 − 1/(M+1))`.** -/
theorem gS_close : ∀ M, R.Le (norm (gS p' q M + -(ofR (R.ofQ (mq M)) * gWW p' q)))
    (R.ofQ (mq (4 * gKc p')) * (R.ofQ 1 + -R.rpowNeg (R.ofQ (invSucc 0)) M))
  | 0 => by
    have h0 : Eqv (gS p' q 0 + -(ofR (R.ofQ (mq 0)) * gWW p' q)) (ofR (R.ofQ 0)) := by
      unfold gS; change Eqv (ofR (R.ofQ 0) + -(ofR (R.ofQ (mq 0)) * gWW p' q)) _
      generalize gWW p' q = W
      exact ⟨RE.eqv [W.re, W.im] (e1 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 0))
          (.neg (.mul (.const 0) (.var 1)))))) (e2 := .const 0) fun v => by qringc,
        RE.eqv [W.re, W.im] (e1 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 1))
          (.mul (.const 0) (.var 0))))) (e2 := .const 0) fun v => by qringc⟩
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _)
      R.abs_zero_eqv))) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _)
        (R.add_respects (R.eqv_refl _) (R.neg_respects (rpow_zero_eqv _)))) (RE.eqv []
          (e1 := .mul (.const (mq (4 * gKc p'))) (.add (.const 1) (.neg (.const 1))))
          (e2 := .const 0) fun v => by qr2))))
  | M + 1 => by
    have st := E_step (gS p' q M) (esum (gcd p' q) M) (gWW p' q) (gD p' q) (gTail p' q M) M
      (eqv_refl _) (gD_split p' q M)
    have ih := gS_close M
    have tl := gTail_tele p' q M
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (gS_succ p' q M) (eqv_refl _))
      st)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (R.le_of_eqv_of_le (norm_neg _)
        (R.le_trans (norm_add_le _ _) (R.add_le_add tl tl)))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) M, R.rpowNeg (R.ofQ (invSucc 0)) (M + 1)]
      (e1 := .add (.mul (.const (mq (4 * gKc p'))) (.add (.const 1) (.neg (.var 0))))
        (.add (.mul (.const (mq (2 * gKc p'))) (.add (.var 0) (.neg (.var 1))))
          (.mul (.const (mq (2 * gKc p'))) (.add (.var 0) (.neg (.var 1))))))
      (e2 := .mul (.const (mq (4 * gKc p'))) (.add (.const 1) (.neg (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize gKc p' = K
        unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
        first | iring | (push_cast; iring)

theorem gS_close' (M : Nat) :
    R.Le (norm (gS p' q M + -(ofR (R.ofQ (mq M)) * gWW p' q))) (R.ofQ (mq (4 * gKc p'))) :=
  R.le_trans (gS_close p' q M) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.rpow_nonneg _ M))) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (4 * gKc p'))) (.const 1))
      (e2 := .const (mq (4 * gKc p'))) fun v => by qr2)))

end

end Cx

end TDLean.Constructive
