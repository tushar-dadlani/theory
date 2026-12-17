/-
  TDLean.Constructive.CxPlanch2 -- **P1b (Selberg): geometric sums and the Gaussian on blocks**.

  `Σ_{m ≤ n} e^{−mx} ≤ K + 2` for `x = 1/(K+1)` (`geo_bound`, from `(1+x)e^{−x} ≤ 1`). With `E + 1 = W²`, the Gaussian
  `e^{−t²/W²}` is `≤ 2e^{−b}` on the blocks `±[bW, (b+1)W]`, so **`|∫_{−QW}^{QW} e^{−t²/W²} dt| ≤ 16W`** (`gauss_int_le`):
  the Gaussian integral is `O(W)`, not `O(W⁴)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch1
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Geometric sums -/

theorem pw_nonneg' {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ m, R.Le (R.ofQ 0) (R.pw x m)
  | 0 => R.ofQ_le (by decide)
  | m + 1 => R.mul_nonneg (pw_nonneg' hx m) hx

theorem geo_tel (ρ : R) : ∀ n, R.Eqv (R.sumR (fun m => R.pw ρ m) n * (R.ofQ 1 + -ρ) + R.pw ρ (n + 1)) (R.ofQ 1)
  | 0 => by
    show R.Eqv (R.ofQ 1 * (R.ofQ 1 + -ρ) + R.ofQ 1 * ρ) (R.ofQ 1)
    exact RE.eqv [ρ] (e1 := .add (.mul (.const 1) (.add (.const 1) (.neg (.var 0)))) (.mul (.const 1) (.var 0)))
      (e2 := .const 1) fun _ => by simp only [RE.ev]; qeqA
  | n + 1 => by
    show R.Eqv ((R.sumR (fun m => R.pw ρ m) n + R.pw ρ (n + 1)) * (R.ofQ 1 + -ρ) + R.pw ρ (n + 1) * ρ) (R.ofQ 1)
    refine R.eqv_trans ?_ (geo_tel ρ n)
    exact RE.eqv [R.sumR (fun m => R.pw ρ m) n, R.pw ρ (n + 1), ρ]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.const 1) (.neg (.var 2)))) (.mul (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.var 1)) fun _ => by simp only [RE.ev]; qeqA

/-- **`Σ_{m ≤ n} e^{−m/(K+1)} ≤ K + 2`.** -/
theorem geo_bound (K : Nat) (n : Nat) :
    R.Le (R.sumR (fun m => R.pw (R.exp (-(R.ofQ (invSucc K)))) m) n) (R.ofQ (mq (K + 2))) := by
  iset x := R.ofQ (invSucc K)
  iset ρ := R.exp (-x)
  iset S := R.sumR (fun m => R.pw ρ m) n
  have hx0 : R.Le (R.ofQ 0) x := R.ofQ_le (invSucc_nonneg K)
  have hρ0 : R.Le (R.ofQ 0) ρ := R.exp_nonneg _
  have hS0 : R.Le (R.ofQ 0) S := sumR_nonneg' (fun m => pw_nonneg' hρ0 m) n
  -- `S(1 − ρ) ≤ 1`
  have h1 : R.Le (S * (R.ofQ 1 + -ρ)) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [S * (R.ofQ 1 + -ρ)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_refl _) (pw_nonneg' hρ0 (n + 1)))
        (R.le_of_eqv (geo_tel ρ n)))
  -- `(1 + x)ρ ≤ 1`
  have h2 : R.Le ((R.ofQ 1 + x) * ρ) (R.ofQ 1) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.one_add_le_exp hx0) hρ0) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA
  -- `xS ≤ 1 + x`
  have h3 : R.Le (x * S) (R.ofQ 1 + x) := by
    have hA : R.Le ((R.ofQ 1 + x) * ρ * S) S := R.le_trans (R.mul_le_mul_nonneg h2 hS0) (R.le_of_eqv
      (RE.eqv [S] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA))
    have hB : R.Le ((R.ofQ 1 + x) * (S * (R.ofQ 1 + -ρ))) ((R.ofQ 1 + x) * R.ofQ 1) :=
      R.mul_le_mul_left' (R.add_nonneg' (R.ofQ_le (by decide)) hx0) h1
    have e1 : R.Eqv (x * S) ((R.ofQ 1 + x) * (S * (R.ofQ 1 + -ρ)) + ((R.ofQ 1 + x) * ρ * S + -S)) :=
      RE.eqv [x, S, ρ] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.add (.const 1) (.var 0)) (.mul (.var 1)
        (.add (.const 1) (.neg (.var 2))))) (.add (.mul (.mul (.add (.const 1) (.var 0)) (.var 2)) (.var 1)) (.neg (.var 1))))
        fun _ => by simp only [RE.ev]; qeqA
    have hC : R.Le ((R.ofQ 1 + x) * ρ * S + -S) (R.ofQ 0) := by
      have := R.add_le_add hA (R.le_refl (-S))
      exact R.le_trans this (R.le_of_eqv (RE.eqv [S] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; qeqA))
    refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add hB hC) (R.le_of_eqv ?_))
    exact RE.eqv [x] (e1 := .add (.mul (.add (.const 1) (.var 0)) (.const 1)) (.const 0)) (e2 := .add (.const 1) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA
  -- multiply by `K + 1`
  have h4 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (K + 1))) h3
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
  · exact RE.eqv [S] (e1 := .var 0) (e2 := .mul (.const (mq (K + 1))) (.mul (.const (invSucc K)) (.var 0))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [] (e1 := .mul (.const (mq (K + 1))) (.add (.const 1) (.const (invSucc K)))) (e2 := .const (mq (K + 2)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## The Gaussian `e^{−t²/W²}` on blocks -/

section GBlock
variable {E W : Nat} (hE : E + 1 = W * W)

/-- `e^{−1}`. -/
abbrev rho1 : R := R.exp (-(R.ofQ (invSucc 0)))

/-- The Gaussian integrand `e^{−t²/(E+1)}`. -/
abbrev gWt (E : Nat) : R → Cx := gHl (R.ofQ (invSucc E)) 0

theorem gWt_uci (E M : Nat) : UCI (gWt E) M ((fun A' k => gLip 1 (A' + 0) * (k + 1)) M) :=
  gHl_locuc (invE_norm E) (zero_abs_le 0) M

theorem gWt_resp (E : Nat) : ∀ x y, R.Eqv x y → Eqv (gWt E x) (gWt E y) := fun _ _ h =>
  gF_respects _ ⟨h, R.eqv_refl _⟩

include hE in
/-- `e^{−y²/W²} ≤ e^{−b}` for `|y| ≥ bW`. -/
theorem gWt_pt {b : Nat} {y : R} (hy : R.Le (R.ofQ (mq (b * W))) (R.abs y)) :
    R.Le (norm (gWt E y)) (R.ofQ (mq 2) * R.pw rho1 b) := by
  refine R.le_trans (gF_norm_le _ _ _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_)
  refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_neg_mq_mul _ b))
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq (b * W))) := R.ofQ_le (ofInt_nonneg _)
  have hsq : R.Le (R.ofQ (mq (b * W)) * R.ofQ (mq (b * W))) (y * y) :=
    R.le_trans (rmul_le2 hy hy (R.le_trans h0 hy) h0) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _))
      (R.abs_of_nonneg (R.mul_self_nonneg _))))
  have hb : R.Le (R.ofQ (mq b)) (R.ofQ (invSucc E) * (y * y)) := by
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg E)) hsq)
    refine R.le_trans (R.ofQ_le (show Q.Le (mq b) (mq (b * b)) by
      unfold Q.Le mq ofInt; push_cast
      have : (0 : Int) ≤ b := Int.natCast_nonneg _
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; decide
      · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ b by omega) this; omega)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_trans (ofQ_mulA (invSucc E) (mq (b * W) * mq (b * W)))
      (R.mul_respects (R.eqv_refl _) (ofQ_mulA (mq (b * W)) (mq (b * W)))))
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    have hE' : (E : Int) + 1 = (W : Int) * W := by
      have := congrArg (fun n : Nat => (n : Int)) hE; push_cast at this; exact this
    rw [hE']; iring
  have hb' : R.Le (R.ofQ (mq b) * R.ofQ (invSucc 0)) (R.ofQ (invSucc E) * (y * y)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq b)) (.const (invSucc 0))) (e2 := .const (mq b)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)) hb
  refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg hb')
  exact RE.eqv [R.ofQ (invSucc E) * (y * y)] (e1 := .add (.mul (.const (invSucc E)) (.mul (.const 0) (.const 0))) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun _ => by simp only [RE.ev]; qeqA

include hE in
/-- **A positive block**: `|∫_{bW}^{bW+W} e^{−t²/W²}| ≤ 4W e^{−b}`. -/
theorem gblock_pos (b M : Nat) (hM : b * W + W ≤ M) :
    R.Le (norm (intI (gWt E) (gWt_uci E M) (mq_abs_le' (show b * W ≤ M by omega)) (mq_abs_le' hM)))
      (R.ofQ (mq (4 * W)) * R.pw rho1 b) := by
  have hab : Q.Le (mq (b * W)) (mq (b * W + W)) := by unfold Q.Le mq ofInt; push_cast; omega
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.pw rho1 b) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pw_nonneg' (R.exp_nonneg _) b)
  refine R.le_trans (intI_bound_on _ _ _ hab hC fun y h1 _ => gWt_pt hE (R.le_trans h1 (R.le_abs_self' y))) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (mq_sub_abs _ _)))
    (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (mq_sub_abs _ _)))) ?_
  exact RE.eqv [R.pw rho1 b] (e1 := .add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq W)))
    (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq W)))) (e2 := .mul (.const (mq (4 * W))) (.var 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

include hE in
/-- **A negative block**: `|∫_{−bW−W}^{−bW} e^{−t²/W²}| ≤ 4W e^{−b}`. -/
theorem gblock_neg (b M : Nat) (hM : b * W + W ≤ M) :
    R.Le (norm (intI (gWt E) (gWt_uci E M) (negmq_abs_le' hM) (negmq_abs_le' (show b * W ≤ M by omega))))
      (R.ofQ (mq (4 * W)) * R.pw rho1 b) := by
  have hab : Q.Le (-mq (b * W + W)) (-mq (b * W)) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.pw rho1 b) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pw_nonneg' (R.exp_nonneg _) b)
  refine R.le_trans (intI_bound_on _ _ _ hab hC fun y _ h2 => gWt_pt hE ?_) (R.le_of_eqv ?_)
  · refine R.le_trans ?_ (R.le_trans (R.neg_le_neg h2) (R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (mq (b * W))) (e2 := .neg (.const (-mq (b * W)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den]; push_cast; iring)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (negmq_sub_abs _ _)))
    (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (negmq_sub_abs _ _)))) ?_
  exact RE.eqv [R.pw rho1 b] (e1 := .add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq W)))
    (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq W)))) (e2 := .mul (.const (mq (4 * W))) (.var 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

include hE in
theorem ghalf_pos (hW : 1 ≤ W) : ∀ q M (hM : q * W + W ≤ M),
    R.Le (norm (intI (gWt E) (gWt_uci E M) (zero_abs_le M) (mq_abs_le' hM)))
      (R.ofQ (mq (4 * W)) * R.sumR (fun b => R.pw rho1 b) q)
  | 0, M, hM => by
    have h := gblock_pos hE 0 M hM
    rw [intI_eq_of_eq _ _ _ (zero_abs_le M) (mq_abs_le' hM) (by rw [Nat.zero_mul]; rfl) rfl] at h
    exact h
  | q + 1, M, hM => by
    have hc : q * W + W ≤ M := by rw [Nat.succ_mul] at hM; omega
    have ih := ghalf_pos hW q M hc
    have hb := gblock_pos hE (q + 1) M hM
    rw [intI_eq_of_eq _ _ _ (mq_abs_le' hc) (mq_abs_le' hM) (by rw [Nat.succ_mul]) rfl] at hb
    have hsp := intI_split (gWt_uci E M) (gWt_resp E) (zero_abs_le M) (mq_abs_le' hc) (mq_abs_le' hM)
      (by unfold Q.Lt mq ofInt; show (0 : Int) * 1 < ((q * W + W : Nat) : Int) * 1; push_cast; omega)
      (by unfold Q.Lt mq ofInt; show ((q * W + W : Nat) : Int) * 1 < (((q + 1) * W + W : Nat) : Int) * 1
          rw [Nat.succ_mul]; push_cast; omega)
    refine R.le_trans (R.le_of_eqv (norm_respects hsp)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih hb)
      (R.le_of_eqv ?_)))
    exact R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (RE.eqv [R.ofQ (mq (4 * W)),
      R.sumR (fun b => R.pw rho1 b) q, R.pw rho1 (q + 1)] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun _ => by simp only [RE.ev]; qeqA))

include hE in
theorem ghalf_neg (hW : 1 ≤ W) : ∀ q M (hM : q * W + W ≤ M),
    R.Le (norm (intI (gWt E) (gWt_uci E M) (negmq_abs_le' hM) (zero_abs_le M)))
      (R.ofQ (mq (4 * W)) * R.sumR (fun b => R.pw rho1 b) q)
  | 0, M, hM => by
    have h := gblock_neg hE 0 M hM
    rw [intI_eq_of_eq _ _ _ (negmq_abs_le' hM) (zero_abs_le M) rfl (by rw [Nat.zero_mul]; rfl)] at h
    exact h
  | q + 1, M, hM => by
    have hc : q * W + W ≤ M := by rw [Nat.succ_mul] at hM; omega
    have ih := ghalf_neg hW q M hc
    have hb := gblock_neg hE (q + 1) M hM
    rw [intI_eq_of_eq _ _ _ (negmq_abs_le' hM) (negmq_abs_le' hc) rfl (by rw [Nat.succ_mul])] at hb
    have hsp := intI_split (gWt_uci E M) (gWt_resp E) (negmq_abs_le' hM) (negmq_abs_le' hc) (zero_abs_le M)
      (by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]
          show -(((q + 1) * W + W : Nat) : Int) * 1 < -((q * W + W : Nat) : Int) * 1; rw [Nat.succ_mul]; push_cast; omega)
      (by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]
          show -((q * W + W : Nat) : Int) * 1 < (0 : Int) * 1; push_cast; omega)
    refine R.le_trans (R.le_of_eqv (norm_respects hsp)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hb ih)
      (R.le_of_eqv ?_)))
    exact R.eqv_symm (RE.eqv [R.ofQ (mq (4 * W)), R.sumR (fun b => R.pw rho1 b) q, R.pw rho1 (q + 1)]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1)))
      fun _ => by simp only [RE.ev]; qeqA)

include hE in
/-- **`|∫_{−(q+1)W}^{(q+1)W} e^{−t²/W²} dt| ≤ 16W`.** -/
theorem gauss_int_le (hW : 1 ≤ W) (q M : Nat) (hM : q * W + W ≤ M) :
    R.Le (norm (intI (gWt E) (gWt_uci E M) (negmq_abs_le' hM) (mq_abs_le' hM))) (R.ofQ (mq (16 * W))) := by
  have hsp := intI_split (gWt_uci E M) (gWt_resp E) (negmq_abs_le' hM) (zero_abs_le M) (mq_abs_le' hM)
    (by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; show -((q * W + W : Nat) : Int) * 1 < (0 : Int) * 1; push_cast; omega)
    (by unfold Q.Lt mq ofInt; show (0 : Int) * 1 < ((q * W + W : Nat) : Int) * 1; push_cast; omega)
  have hg := geo_bound 0 q
  have h4 : R.Le (R.ofQ 0) (R.ofQ (mq (4 * W))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (norm_respects hsp)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (ghalf_neg hE hW q M hM) (R.mul_le_mul_left' h4 hg)) (R.le_trans (ghalf_pos hE hW q M hM)
      (R.mul_le_mul_left' h4 hg))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (4 * W))) (.const (mq (0 + 2)))) (.mul (.const (mq (4 * W))) (.const (mq (0 + 2)))))
    (e2 := .const (mq (16 * W))) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

end GBlock

end Cx

end TDLean.Constructive
