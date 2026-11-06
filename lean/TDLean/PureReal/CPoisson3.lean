/-
  TDLean.PureReal.CPoisson3 -- **H69: Poisson summation for the Gaussian, part 3, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPoisson3` the RH chain uses): the averaged double sums `S_M = Σ_{j,l<M} c_{|j−l|}` stay within a
  constant of `M W`, `W = 1 + 2 Σ_{m≥1} c_m` (**`C.gS_close'`**).

  `c_m = e^{−πm²/x} ≤ K (m+1)^{−4}` (`C.gC_bd`), the tails `Σ_{i≥M} c_{i+1} ≤ 2K (1/(M+1) − 1/(M+2))` (`C.gTail_tele`), and
  `S_{M+1} = S_M + 2 Σ_{i<M} c_{i+1} + 1` (`C.gS_succ`).

  Guards: `TDLean/Audit/PureRealWave109.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoisson2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def add_comm'L : CE := (.add (.var 0) (.var 1))
def add_comm'R : CE := (.add (.var 1) (.var 0))

theorem add_comm' (a b : C) : Eqv (a + b) (b + a) := by
  have e : Eqv (add_comm'L.toC [a, b]) (add_comm'R.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def add_assoc'L : CE := (.add (.add (.var 0) (.var 1)) (.var 2))
def add_assoc'R : CE := (.add (.var 0) (.add (.var 1) (.var 2)))

theorem add_assoc' (a b c : C) : Eqv ((a + b) + c) (a + (b + c)) := by
  have e : Eqv (add_assoc'L.toC [a, b, c]) (add_assoc'R.toC [a, b, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gssucc_algL : CE := (.add (.add (.var 0) (.var 1)) (.add (.var 1) (.ofQ 1)))
def gssucc_algR : CE := (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.ofQ 1))

theorem gssucc_alg (S X : C) : Eqv ((S + X) + (X + (ofR (R.ofQ 1)))) ((S + (X + X)) + (ofR (R.ofQ 1))) := by
  have e : Eqv (gssucc_algL.toC [S, X]) (gssucc_algR.toC [S, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gdsplit_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def gdsplit_algR : CE := (.var 1)

theorem gdsplit_alg (X T : C) : Eqv ((X + T) + (-X)) T := by
  have e : Eqv (gdsplit_algL.toC [X, T]) (gdsplit_algR.toC [X, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def Estep_algL : CE := (.add (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.ofQ 1)) (.neg (.mul (.add (.var 3) (.ofQ 1)) (.add (.ofQ 1) (.add (.var 2) (.var 2))))))
def Estep_algR : CE := (.add (.add (.var 0) (.neg (.mul (.var 3) (.add (.ofQ 1) (.add (.var 2) (.var 2)))))) (.neg (.add (.add (.var 2) (.neg (.var 1))) (.add (.var 2) (.neg (.var 1))))))

theorem Estep_alg (S X D Mc : C) : Eqv (((S + (X + X)) + (ofR (R.ofQ 1))) + (-(((Mc + (ofR (R.ofQ 1))) * ((ofR (R.ofQ 1)) + (D + D)))))) ((S + (-((Mc * ((ofR (R.ofQ 1)) + (D + D)))))) + (-(((D + (-X)) + (D + (-X)))))) := by
  have e : Eqv (Estep_algL.toC [S, X, D, Mc]) (Estep_algR.toC [S, X, D, Mc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gs0_algL : CE := (.add (.ofQ 0) (.neg (.mul (.ofQ 0) (.var 0))))
def gs0_algR : CE := (.ofQ 0)

theorem gs0_alg (W : C) : Eqv ((ofR (R.ofQ 0)) + (-(((ofR (R.ofQ 0)) * W)))) (ofR (R.ofQ 0)) := by
  have e : Eqv (gs0_algL.toC [W]) (gs0_algR.toC [W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


section
variable (p' q : Nat)

/-- The constant `2 (6(p'+1)²)²`. -/
abbrev gKc : Nat := 2 * (6 * (p' + 1) * (p' + 1)) * (6 * (p' + 1) * (p' + 1))

theorem gb_ge (m : Nat) : Q.Le (qn m * invSucc p') (gb p' q m) :=
  Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (invSucc p') (1 * invSucc p') by generalize invSucc p' = i; pring))
    (Q.mul_le_mul (by decide) (one_le_mq_succ' q) (Q.invSucc_nonneg _) (Q.le_refl _)))

theorem gC_c (K : Nat) (x : R) : R.Eqv (R.ofQ (qn 2) * ((R.ofQ (qn K) * x) * (R.ofQ (qn K) * x))) (R.ofQ (qn (2 * K * K)) * (x * x)) :=
  RE.eqv [x] (e1 := .mul (.const (qn 2)) (.mul (.mul (.const (qn K)) (.var 0)) (.mul (.const (qn K)) (.var 0))))
    (e2 := .mul (.const (qn (2 * K * K))) (.mul (.var 0) (.var 0))) fun v => by
      show Q.Eqv (qn 2 * (qn K * v 0 * (qn K * v 0))) (qn (2 * K * K) * (v 0 * v 0))
      generalize v 0 = y; pring

/-- **`c_m ≤ K (m+1)^{−4}`.** -/
theorem gC_bd (m : Nat) : R.Le (n1 (gC p' q m)) (R.ofQ (qn (gKc p')) * (r2 m * r2 m)) := by
  have hpi2 := R.two_le_piM
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by decide)) hpi2
  have hi0 : Q.Le 0 (invSucc p') := Q.invSucc_nonneg _
  have hb := gb_ge p' q m
  have hb0 : Q.Le 0 (qn m * invSucc p') := Q.mul_nonneg (Q.ofNat_nonneg _) hi0
  have hab : R.Eqv (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) (R.pi * (R.ofQ (qn m) * R.ofQ (gb p' q m))) := by
    have e := R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (gx_gb p' q m))
    show R.Eqv (R.pi * R.ofQ (gx p' q) * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) _
    generalize R.ofQ (gx p' q) = G at e ⊢
    generalize R.ofQ (gb p' q m) = Bq at e ⊢
    refine R.eqv_trans (RE.eqv [R.pi, G, Bq] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 * (v 2 * v 2)) (v 0 * (v 1 * v 2 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) (R.mul_respects (R.eqv_refl _) (R.mul_respects e (R.eqv_refl _)))
  have hmm : Q.Le (qn m * invSucc p') (qn m * (qn m * invSucc p')) := by
    cases m with
    | zero => exact Q.le_of_eqv' (by generalize invSucc p' = i; pring)
    | succ m' =>
      have e : Q.Eqv (qn (m' + 1) * invSucc p') (1 * (qn (m' + 1) * invSucc p')) := by generalize qn (m' + 1) * invSucc p' = y; pring
      exact Q.le_trans (Q.le_of_eqv' e) (Q.mul_le_mul (by decide) (one_le_mq_succ' m') hb0 (Q.le_refl _))
  have hy : R.Le (R.ofQ (invSucc p' * qn m) + R.ofQ (invSucc p' * qn m)) (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hab))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (invSucc p' * qn m + invSucc p' * qn m) (2 * (qn m * invSucc p')) by
      generalize invSucc p' = i; generalize qn m = a; pring)) (R.eqv_symm (R.ofQ_mulE _ _))))) ?_
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (by decide)) (R.ofQ_le hmm)) ?_
    exact rmul_le2 hpi2 (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le hb))) hpi0
      (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) hb0))
  have hE := exp_neg_lin_le p' m
  have hre : R.Eqv (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))).re (-(ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))) := R.eqv_refl _
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv hre) (R.neg_le_neg hy))) (R.le_trans
      (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (invSucc p' * qn m)] (e1 := .neg (.add (.var 0) (.var 0))) (e2 := .add (.neg (.var 0)) (.neg (.var 0)))
        fun v => by
          show Q.Eqv (-(v 0 + v 0)) (-v 0 + -v 0)
          generalize v 0 = a; pring)) (R.exp_add _ _))) (rmul_le2 hE hE (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ _)) (R.exp_nonneg _)))))
    (R.le_of_eqv (gC_c _ _)))

end

theorem DBound_shift {f : Nat → C} {K j : Nat} (hf : DBound f K j) (M : Nat) : DBound (fun i => f (M + i)) K j := fun i =>
  R.le_trans (hf (M + i)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_mono_nL (rpowj_nonneg' j) (Nat.le_add_left i M)))

/-- **Splitting off the first `M` terms**: `Σ f = Σ_{i<M} f(i) + Σ f(M + i)`. -/
theorem dLim_shiftM {f : Nat → C} {K j : Nat} (hf : DBound f K j) : ∀ M, Eqv (dLim f hf) (esum f M + dLim (fun i => f (M + i)) (DBound_shift hf M))
  | 0 => eqv_trans (dLim_congr hf (DBound_shift hf 0) fun i => by rw [Nat.zero_add]; exact eqv_refl _) (eqv_symm (zero_add' _))
  | M + 1 => by
    have hb : DBound (fun n => f (M + (n + 1))) K j := fun n => by
      have h := DBound_shift hf (M + 1) n
      show R.Le (n1 (f (M + (n + 1)))) _
      rw [show M + (n + 1) = M + 1 + n by nring]; exact h
    refine eqv_trans (dLim_shiftM hf M) (eqv_trans (add_respects (eqv_refl _) (dLim_succ (DBound_shift hf M) hb)) ?_)
    have c : Eqv (dLim (fun n => f (M + (n + 1))) hb) (dLim (fun i => f (M + 1 + i)) (DBound_shift hf (M + 1))) :=
      dLim_congr hb (DBound_shift hf (M + 1)) fun i => by rw [show M + (i + 1) = M + 1 + i by nring]; exact eqv_refl _
    refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) c)) ?_
    show Eqv (esum f M + (f (M + 0) + _)) (esum f M + f M + _)
    rw [Nat.add_zero]
    exact eqv_symm (add_assoc' _ _ _)

section
variable (p' q : Nat)

/-- `d_i = c_{i+1}`. -/
abbrev gcd (i : Nat) : C := gC p' q (i + 1)

theorem r2_nonneg (n : Nat) : R.Le (R.ofQ 0) (r2 n) := R.rpow_nonneg _ n
theorem r2_le_one (n : Nat) : R.Le (r2 n) (R.ofQ 1) := rpow_le_one' (rpowj_nonneg' 0) n
theorem r2_anti {n m : Nat} (h : n ≤ m) : R.Le (r2 m) (r2 n) := R.rpow_mono_nL (rpowj_nonneg' 0) h

theorem gcd_dbound : DBound (gcd p' q) (gKc p') 0 := fun i =>
  R.le_trans (gC_bd p' q (i + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (rmul_le2 (r2_anti (Nat.le_succ i)) (r2_le_one (i + 1)) (r2_nonneg i) (r2_nonneg _)) (R.le_of_eqv (R.mul_one_eqv _))))

/-- The tail `Σ_{i≥M} c_{i+1}`. -/
def gTail (M : Nat) : C := dLim (fun i => gcd p' q (M + i)) (DBound_shift (gcd_dbound p' q) M)

theorem gTail_bd (M : Nat) : R.Le (n1 (gTail p' q M)) ((R.ofQ (qn (gKc p')) * r2 (M + 1)) * R.ofQ (qn (0 + 2))) := by
  refine dLim_norm_real _ (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (r2_nonneg _)) fun i => ?_
  refine R.le_trans (gC_bd p' q (M + i + 1)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (rmul_le2 (r2_anti (Nat.succ_le_succ (Nat.le_add_right M i))) (r2_anti (Nat.le_succ_of_le (Nat.le_add_left i M))) (r2_nonneg _) (r2_nonneg _))) (R.le_of_eqv ?_))
  exact R.eqv_symm (R.mul_assoc _ _ _)

theorem gtl_c (K : Nat) (a b : R) :
    R.Eqv ((R.ofQ (qn K) * (R.ofQ (qn (0 + 1)) * (a + -b))) * R.ofQ (qn (0 + 2))) (R.ofQ (qn (2 * K)) * (a + -b)) :=
  RE.eqv [a, b] (e1 := .mul (.mul (.const (qn K)) (.mul (.const (qn (0 + 1))) (.add (.var 0) (.neg (.var 1))))) (.const (qn (0 + 2))))
    (e2 := .mul (.const (qn (2 * K))) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (qn K * (qn (0 + 1) * (v 0 + -v 1)) * qn (0 + 2)) (qn (2 * K) * (v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = y; pring

/-- `n1 (Σ_{i≥M} c_{i+1}) ≤ 2K (1/(M+1) − 1/(M+2))`. -/
theorem gTail_tele (M : Nat) :
    R.Le (n1 (gTail p' q M)) (R.ofQ (qn (2 * gKc p')) * (R.rpowNeg (R.ofQ (invSucc 0)) M + -R.rpowNeg (R.ofQ (invSucc 0)) (M + 1))) := by
  have t := R.rpow_tele' 0 M
  exact R.le_trans (gTail_bd p' q M) (R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) t) (R.ofQ_le (Q.ofNat_nonneg _)))
    (R.le_of_eqv (gtl_c _ _ _)))

end

theorem esum_shift1 (f : Nat → C) : ∀ n, Eqv (esum f (n + 1)) (f 0 + esum (fun i => f (i + 1)) n)
  | 0 => eqv_trans (zero_add' _) (eqv_symm (add_zero_c _))
  | n + 1 => eqv_trans (add_respects (esum_shift1 f n) (eqv_refl _)) (add_assoc' _ _ _)

theorem sub1P (n : Nat) : n + 1 - 1 = n := by
  rw [Nat.add_comm]; exact add_sub_cancel_left' 1 n

theorem subselfP (n : Nat) : n - n = 0 := add_sub_cancel_left' n 0

theorem rev_idx (i m : Nat) : i + (m + 1) - 1 - i + 1 = i + (m + 1) + 1 - 1 - i := by
  show i + m + 1 - 1 - i + 1 = i + m + 1 + 1 - 1 - i
  rw [sub1P, sub1P, add_sub_cancel_left' i m]
  exact (add_sub_cancel_left' i (m + 1)).symm

/-- **Reversing a finite sum.** -/
theorem esum_rev : ∀ (N : Nat) (f : Nat → C), Eqv (esum f N) (esum (fun i => f (N - 1 - i)) N)
  | 0, _ => eqv_refl _
  | N + 1, f => by
    refine eqv_trans (esum_shift1 f N) (eqv_trans (add_respects (eqv_refl _) (esum_rev N (fun i => f (i + 1)))) ?_)
    show Eqv _ (esum (fun i => f (N + 1 - 1 - i)) N + f (N + 1 - 1 - N))
    rw [sub1P, subselfP]
    refine eqv_trans (add_comm' _ _) (add_respects (esum_respects' fun i hi => ?_) (eqv_refl _))
    have hN := split_gap hi
    generalize N - (i + 1) = m at hN
    subst hN
    show Eqv (f (i + (m + 1) - 1 - i + 1)) (f (i + (m + 1) + 1 - 1 - i))
    rw [rev_idx]
    exact eqv_refl _

theorem esum_add2 (a b : Nat → C) : ∀ M, Eqv (esum (fun j => a j + b j) M) (esum a M + esum b M)
  | 0 => eqv_symm (add_zero_c _)
  | M + 1 => eqv_trans (add_respects (esum_add2 a b M) (eqv_refl _)) (swapL4_alg _ _ _ _)

theorem col_idx (i m : Nat) : i + (m + 1) - 1 - i = m := by
  show i + m + 1 - 1 - i = m
  rw [sub1P, add_sub_cancel_left' i m]

section
variable (p' q : Nat)

theorem gw_col (M : Nat) : Eqv (esum (fun j => gw p' q j M) M) (esum (gcd p' q) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  have hN := split_gap hi
  generalize M - (i + 1) = m at hN
  subst hN
  show Eqv (gw p' q (i + (m + 1) - 1 - i) (i + (m + 1))) _
  rw [col_idx]
  have hlt : m < i + (m + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_left _ _)
  unfold gw
  rw [if_neg (Nat.ne_of_lt hlt), if_pos hlt, show i + (m + 1) - m = i + 1 by rw [show i + (m + 1) = m + (i + 1) by nring]; exact add_sub_cancel_left' m (i + 1)]
  exact eqv_refl _

theorem gw_row (M : Nat) : Eqv (esum (fun l => gw p' q M l) M) (esum (gcd p' q) M) := by
  refine eqv_trans (esum_rev M _) (esum_respects' fun i hi => ?_)
  have hN := split_gap hi
  generalize M - (i + 1) = m at hN
  subst hN
  show Eqv (gw p' q (i + (m + 1)) (i + (m + 1) - 1 - i)) _
  rw [col_idx]
  have hlt : m < i + (m + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_left _ _)
  unfold gw
  rw [if_neg (Nat.ne_of_gt hlt), if_neg (Nat.not_lt_of_le (Nat.le_of_lt hlt)),
    show i + (m + 1) - m = i + 1 by rw [show i + (m + 1) = m + (i + 1) by nring]; exact add_sub_cancel_left' m (i + 1)]
  exact eqv_refl _

/-- **The increment**: `S_{M+1} = S_M + 2 Σ_{i<M} c_{i+1} + 1`. -/
theorem gS_succ (M : Nat) : Eqv (gS p' q (M + 1)) (gS p' q M + (esum (gcd p' q) M + esum (gcd p' q) M) + ofR (R.ofQ 1)) := by
  unfold gS
  show Eqv (esum (fun j => esum (fun l => gw p' q j l) M + gw p' q j M) M + (esum (fun l => gw p' q M l) M + gw p' q M M)) _
  have hMM : gw p' q M M = ofR (R.ofQ 1) := by unfold gw; rw [if_pos rfl]
  rw [hMM]
  refine eqv_trans (add_respects (eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (gw_col p' q M))) (add_respects (gw_row p' q M) (eqv_refl _))) ?_
  exact gssucc_alg _ _

end

section
variable (p' q : Nat)

/-- `D = Σ_{m≥1} c_m`. -/
def gD : C := dLim (gcd p' q) (gcd_dbound p' q)
/-- `W = 1 + 2 Σ_{m≥1} c_m = Σ_{m∈ℤ} c_{|m|}`. -/
def gWW : C := ofR (R.ofQ 1) + (gD p' q + gD p' q)

theorem gD_split (M : Nat) : Eqv (gD p' q + -esum (gcd p' q) M) (gTail p' q M) := by
  have e := dLim_shiftM (gcd_dbound p' q) M
  unfold gD gTail
  exact eqv_trans (add_respects e (eqv_refl _)) (gdsplit_alg _ _)

theorem E_step (S X W D T : C) (M : Nat) (hW : Eqv W (ofR (R.ofQ 1) + (D + D))) (hT : Eqv (D + -X) T) :
    Eqv ((S + (X + X) + ofR (R.ofQ 1)) + -(ofR (R.ofQ (qn (M + 1))) * W)) ((S + -(ofR (R.ofQ (qn M)) * W)) + -(T + T)) := by
  have hM : Eqv (ofR (R.ofQ (qn (M + 1)))) (ofR (R.ofQ (qn M)) + ofR (R.ofQ 1)) := eqv_trans (ofR_respects' (qn_succ_eqvR M)) (ofR_add _ _)
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects hM hW))) ?_
  refine eqv_trans (Estep_alg _ _ _ _) ?_
  exact add_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm hW)))) (neg_respects (add_respects hT hT))

theorem gsc_c (K : Nat) (a b : R) :
    R.Eqv (R.ofQ (qn (4 * K)) * (R.ofQ 1 + -a) + (R.ofQ (qn (2 * K)) * (a + -b) + R.ofQ (qn (2 * K)) * (a + -b))) (R.ofQ (qn (4 * K)) * (R.ofQ 1 + -b)) :=
  RE.eqv [a, b] (e1 := .add (.mul (.const (qn (4 * K))) (.add (.const 1) (.neg (.var 0))))
      (.add (.mul (.const (qn (2 * K))) (.add (.var 0) (.neg (.var 1)))) (.mul (.const (qn (2 * K))) (.add (.var 0) (.neg (.var 1))))))
    (e2 := .mul (.const (qn (4 * K))) (.add (.const 1) (.neg (.var 1)))) fun v => by
      show Q.Eqv (qn (4 * K) * (1 + -v 0) + (qn (2 * K) * (v 0 + -v 1) + qn (2 * K) * (v 0 + -v 1))) (qn (4 * K) * (1 + -v 1))
      generalize v 0 = x; generalize v 1 = y; pring

/-- **`n1 (S_M − M W) ≤ 4K (1 − 1/(M+1))`.** -/
theorem gS_close : ∀ M, R.Le (n1 (gS p' q M + -(ofR (R.ofQ (qn M)) * gWW p' q))) (R.ofQ (qn (4 * gKc p')) * (R.ofQ 1 + -R.rpowNeg (R.ofQ (invSucc 0)) M))
  | 0 => by
    have h0 : Eqv (gS p' q 0 + -(ofR (R.ofQ (qn 0)) * gWW p' q)) (ofR (R.ofQ 0)) := by
      show Eqv (ofR (R.ofQ 0) + -(ofR (R.ofQ (qn 0)) * gWW p' q)) _
      exact eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (ofR_respects' (R.ofQ_eqv (by decide))) (eqv_refl _)))) (gs0_alg _)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (n1_respects h0) (R.eqv_trans (n1_ofR _) R.abs_zero_eqv))) (R.le_of_eqv (R.eqv_symm (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (rpow_zero_eqv _)))) ?_)))
    exact RE.eqv [] (e1 := .mul (.const (qn (4 * gKc p'))) (.add (.const 1) (.neg (.const 1)))) (e2 := .const 0) fun _ => by
      show Q.Eqv (qn (4 * gKc p') * (1 + -1)) 0
      generalize qn (4 * gKc p') = a; pring
  | M + 1 => by
    have st := E_step (gS p' q M) (esum (gcd p' q) M) (gWW p' q) (gD p' q) (gTail p' q M) M (eqv_refl _) (gD_split p' q M)
    have ih := gS_close M
    have tl := gTail_tele p' q M
    exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (gS_succ p' q M) (eqv_refl _)) st)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add ih (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_add_le _ _) (R.add_le_add tl tl)))) (R.le_of_eqv (gsc_c _ _ _))))

theorem gS_close' (M : Nat) : R.Le (n1 (gS p' q M + -(ofR (R.ofQ (qn M)) * gWW p' q))) (R.ofQ (qn (4 * gKc p'))) :=
  R.le_trans (gS_close p' q M) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.add_le_add (R.le_refl _)
    (R.neg_le_neg (R.rpow_nonneg _ M))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun _ => show Q.Eqv (1 + -0) 1 by decide))))
    (R.le_of_eqv (R.mul_one_eqv _)))

end

end C

end TDLean.PureReal
