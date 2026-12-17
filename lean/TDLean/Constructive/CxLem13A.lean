/-
  TDLean.Constructive.CxLem13A -- **A5d (Selberg): the size of `F_S` on the line `w(t) = 1 − ε + η(2 + it)`**.

  With `η = 1/(m+1)`, `0 ≤ 2ε ≤ η`, `B = B_S`, `E₀ = η_B(0, 2)`:
  * near `w = 1` (`|t| ≤ 2^{k+1}`, `2^{k+4}E₀ ≤ m + 1`): **`‖F_S(w(t))‖² ≤ 64Bη·2ᵏ`** (`F_near`), from `|U|² ≤ 4|w−1|²`;
  * anywhere: **`‖F_S(w(t))‖² ≤ 64B(m+1)`** (`F_far`), from `‖U‖ ≤ 2m + 6`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13U
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The line parameters: `w₀ = 1 − ε`, `η = 1/(m+1)`, `c = 2`. -/
abbrev w0e (ε : Q) : Q := 1 + -ε

theorem hj_line {m : Nat} {ε : Q} (hε : Q.Le (ε + ε) (invSucc m)) (hε0 : Q.Le 0 ε) :
    Q.Le (1 + invSucc m) (w0e ε + invSucc m * 2) := by
  unfold Q.Le w0e invSucc at *
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd : (0 : Int) < ε.den := Int.ofNat_lt.mpr ε.den_pos
  have hM1 : (1 : Int) ≤ (m : Int) + 1 := by omega
  generalize (ε.den : Int) = D at *
  generalize ε.num = n at *
  generalize ((m : Int) + 1) = M at *
  have hn : 0 ≤ n := by omega
  have h1 : (n * M + n * M) * D ≤ D * D := by
    have e : (n * D + n * D) * M = (n * M + n * M) * D := by iring
    have e2 : 1 * (D * D) = D * D := Int.one_mul _
    rw [← e]; rw [e2] at hε; exact hε
  have h2 : n * M + n * M ≤ D := Int.le_of_mul_le_mul_right h1 hd
  have hnM : 0 ≤ n * M := Int.mul_nonneg hn (by omega)
  have key : ((1 * D + -n * 1) * (M * 1) + 2 * (1 * D)) * (1 * M) - (1 * M + 1) * (1 * D * (M * 1)) = M * (D - n * M) := by iring
  have hpos : 0 ≤ M * (D - n * M) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem int_ineq (n D M P : Int) (hD : 0 < D) (hM : 1 ≤ M) (hP : 1 ≤ P) (hn : 0 ≤ n) (h2 : n * M + n * M ≤ D) :
    (n * M + (2 + P) * D) * M ≤ 4 * P * (D * M) := by
  have key : 4 * P * (D * M) - (n * M + (2 + P) * D) * M = M * ((3 * P - 3) * D + (D - n * M)) := by iring
  have hnM : 0 ≤ n * M := Int.mul_nonneg hn (by omega)
  have h3 : 0 ≤ (3 * P - 3) * D := Int.mul_nonneg (by omega) (by omega)
  have hpos : 0 ≤ M * ((3 * P - 3) * D + (D - n * M)) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem q_ineq {m P : Nat} (hP : 1 ≤ P) {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) :
    Q.Le (ε + invSucc m * (2 + mq P)) (invSucc m * mq (4 * P)) := by
  unfold Q.Le mq ofInt invSucc at *
  simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd : (0 : Int) < ε.den := Int.ofNat_lt.mpr ε.den_pos
  have hM1 : (1 : Int) ≤ (m : Int) + 1 := by omega
  have hP1 : (1 : Int) ≤ (P : Int) := by exact Int.ofNat_le.mpr hP
  generalize (ε.den : Int) = D at *
  generalize ε.num = n at *
  generalize ((m : Int) + 1) = M at *
  generalize (P : Int) = P' at *
  have hn : 0 ≤ n := by omega
  have h1 : (n * M + n * M) * D ≤ D * D := by
    have e : (n * D + n * D) * M = (n * M + n * M) * D := by iring
    have e2 : 1 * (D * D) = D * D := Int.one_mul _
    rw [← e]; rw [e2] at hε; exact hε
  have h2 : n * M + n * M ≤ D := Int.le_of_mul_le_mul_right h1 hd
  have := int_ineq n D M P' hd hM1 hP1 hn h2
  simp only [Int.mul_one, Int.one_mul] at *
  exact this

theorem abs_clampT_le (T : Nat) (t : R) : R.Le (R.abs (R.clampQ (-mq (T + 2)) (mq (T + 2)) t)) (R.abs t) := by
  have h0 : R.Eqv (R.clampQ (-mq (T + 2)) (mq (T + 2)) (R.ofQ 0)) (R.ofQ 0) :=
    R.clampQ_eqv (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; omega))
      (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega))
  have h := R.abs_clampQ_sub (-mq (T + 2)) (mq (T + 2)) t (R.ofQ 0)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm ?_))) (R.le_trans h (R.le_of_eqv (R.abs_respects ?_)))
  · exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects h0)) (RE.eqv [R.clampQ (-mq (T + 2)) (mq (T + 2)) t]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)
  · exact RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

theorem u_alg (ε η : Q) (p : Cx) : Eqv (ofR (R.ofQ (w0e ε)) + ofR (R.ofQ η) * p + -ofR (R.ofQ 1)) (ofR (R.ofQ (-ε)) + ofR (R.ofQ η) * p) :=
  ⟨RE.eqv [p.re, p.im] (e1 := .add (.add (.const (w0e ε)) (.add (.mul (.const η) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.const 1)))
      (e2 := .add (.const (-ε)) (.add (.mul (.const η) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun _ => by
        simp only [RE.ev]; unfold w0e; qeqA,
   RE.eqv [p.re, p.im] (e1 := .add (.add (.const 0) (.add (.mul (.const η) (.var 1)) (.mul (.const 0) (.var 0)))) (.neg (.const 0)))
      (e2 := .add (.const 0) (.add (.mul (.const η) (.var 1)) (.mul (.const 0) (.var 0)))) fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`‖w(t) − 1‖ ≤ η·2^{k+3}`** for `|t| ≤ 2^{k+1}`. -/
theorem u_norm {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (t : R) (k : Nat)
    (ht : R.Le (R.abs t) (R.ofQ (mq (2 ^ (k + 1))))) :
    R.Le (norm (wzA (w0e ε) (invSucc m) 2 T t + -ofR (R.ofQ 1))) (R.ofQ (invSucc m * mq (2 ^ (k + 3)))) := by
  refine R.le_of_eqv_of_le (norm_respects (u_alg ε (invSucc m) _)) (R.le_trans (norm_add_le _ _) ?_)
  have h1 : R.Le (norm (ofR (R.ofQ (-ε)))) (R.ofQ ε) := by
    refine R.le_of_eqv_of_le (norm_ofR _) (absQle ?_)
    unfold Q.Le Q.abs at *; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
    exact Int.le_of_eq (by rw [Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)])
  have h2 : R.Le (norm (ofR (R.ofQ (invSucc m)) * pz 2 T t)) (R.ofQ (invSucc m) * (R.ofQ 2 + R.ofQ (mq (2 ^ (k + 1))))) := by
    refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le
      (invSucc_nonneg m)))) (norm_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg m)) ?_))
    show R.Le (R.abs (R.ofQ 2) + R.abs (R.clampQ (-mq (T + 2)) (mq (T + 2)) t)) (R.ofQ 2 + R.ofQ (mq (2 ^ (k + 1))))
    exact R.add_le_add (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by decide)))) (R.le_trans (abs_clampT_le T t) ht)
  refine R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const ε) (.mul (.const (invSucc m)) (.add (.const 2) (.const (mq (2 ^ (k + 1)))))))
    (e2 := .const (ε + invSucc m * (2 + mq (2 ^ (k + 1))))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
  -- `ε + η(2 + 2^{k+1}) ≤ η·2^{k+3}`
  have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]; iring
  rw [hp]
  exact q_ineq Nat.one_le_two_pow hε0 hε

theorem E0_pos : 1 ≤ etaB 0 2 := by unfold etaB; omega

/-- The line and its half-plane membership. -/
abbrev wL (m : Nat) (ε : Q) (T : Nat) (t : R) : Cx := wzA (w0e ε) (invSucc m) 2 T t

theorem wL_half {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (t : R) :
    ZHalf m (wL m ε T t) := wzA_half (hj_line hε hε0) T t

theorem re_u_ge {m : Nat} {ε : Q} (hε : Q.Le (ε + ε) (invSucc m)) (hε0 : Q.Le 0 ε) (T : Nat) (t : R) :
    R.Le (R.ofQ (invSucc m)) (norm (wL m ε T t + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (R.le_trans (re_le_norm _) (R.le_of_eqv (norm_respects (eqv_symm (u_alg ε (invSucc m) (pz 2 T t))))))
  show R.Le (R.ofQ (invSucc m)) (R.ofQ (-ε) + (R.ofQ (invSucc m) * R.ofQ 2 + -(R.ofQ 0 * R.clampQ (-mq (T + 2)) (mq (T + 2)) t)))
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.clampQ (-mq (T + 2)) (mq (T + 2)) t] (e1 := .const (-ε + invSucc m * 2))
    (e2 := .add (.const (-ε)) (.add (.mul (.const (invSucc m)) (.const 2)) (.neg (.mul (.const 0) (.var 0))))) fun _ => by
      simp only [RE.ev]; qeqA))
  refine R.ofQ_le ?_
  unfold Q.Le invSucc at *
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd : (0 : Int) < ε.den := Int.ofNat_lt.mpr ε.den_pos
  have hM1 : (1 : Int) ≤ (m : Int) + 1 := by omega
  generalize (ε.den : Int) = D at *
  generalize ε.num = n at *
  generalize ((m : Int) + 1) = M at *
  have hn : 0 ≤ n := by omega
  have h1 : (n * M + n * M) * D ≤ D * D := by
    have e : (n * D + n * D) * M = (n * M + n * M) * D := by iring
    have e2 : 1 * (D * D) = D * D := Int.one_mul _
    rw [← e]; rw [e2] at hε; exact hε
  have h2 : n * M + n * M ≤ D := Int.le_of_mul_le_mul_right h1 hd
  have hnM : 0 ≤ n * M := Int.mul_nonneg hn (by omega)
  have key : (-n * (M * 1) + 2 * D) * M - 1 * (D * (M * 1)) = M * (D - n * M) := by iring
  have hpos : 0 ≤ M * (D - n * M) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- **Near `w = 1`: `‖F_S(w(t))‖² ≤ 64Bη·2ᵏ`.** -/
theorem F_near (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
    (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (k : Nat) (hnear : 2 ^ (k + 4) * etaB 0 2 ≤ m + 1) (t : R)
    (ht : R.Le (R.abs t) (R.ofQ (mq (2 ^ (k + 1))))) :
    R.Le (norm (alSer S (wL m ε T t) (wL_half hε0 hε T t)) * norm (alSer S (wL m ε T t) (wL_half hε0 hε T t)))
      (R.ofQ (mq 64 * BS S L * invSucc m * mq (2 ^ k))) := by
  have hw := wL_half hε0 hε T t
  have hu := u_norm hε0 hε T t k ht
  have hE := E0_pos
  -- `r E₀ ≤ 1/2`
  have hrE : Q.Le (invSucc m * mq (2 ^ (k + 3)) * mq (etaB 0 2)) (invSucc 1) := by
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast
    have e : (2 : Nat) ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [Nat.pow_succ]; iring
    rw [e] at hnear
    have h' : ((2 * 2 ^ (k + 3) * etaB 0 2 : Nat) : Int) ≤ ((m + 1 : Nat) : Int) := Int.ofNat_le.mpr hnear
    push_cast at h'
    rw [show (1 : Int) * 2 ^ (k + 3) * ((etaB 0 2 : Nat) : Int) * 2 = 2 * 2 ^ (k + 3) * ((etaB 0 2 : Nat) : Int) by iring,
      show (1 : Int) * (((m : Int) + 1) * 1 * 1) = (m : Int) + 1 by iring]
    exact h'
  have hsmall : R.Le (norm (wL m ε T t + -ofR (R.ofQ 1)) * R.ofQ (mq (etaB 0 2))) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.mul_le_mul_nonneg hu (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulA _ _)))
      (R.ofQ_le hrE))
  have hr0 : Q.Le 0 (invSucc m * mq (2 ^ (k + 3))) := Q.mul_nonneg (invSucc_nonneg m) (ofInt_nonneg _)
  have hrh : Q.Le (invSucc m * mq (2 ^ (k + 3))) (invSucc 1) := by
    refine Q.le_trans ?_ hrE
    refine Q.le_trans (Q.le_of_eqv (Q.eqv_symm (qmul_one _))) (Q.mul_le_mul_left' hr0 ?_)
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hS : R.Le (norm (wL m ε T t)) (R.ofQ (mq 2)) := by
    have e : Eqv (wL m ε T t) (ofR (R.ofQ 1) + (wL m ε T t + -ofR (R.ofQ 1))) := eqv_symm (split_algQ _ _)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))) (R.le_trans hu (R.ofQ_le hrh))) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 1))) (e2 := .const (1 + invSucc 1))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))
  have hPD : PDom m (wL m ε T t) := re_u_ge hε hε0 T t
  have hU := U_near hw hS hPD hsmall
  have hu2 : R.Le (normSq (wL m ε T t + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc m * mq (2 ^ (k + 3))) * R.ofQ (invSucc m * mq (2 ^ (k + 3)))) :=
    R.le_trans (normSq_le_sq _) (rmul_le2 hu hu (R.ofQ_le hr0) (norm_nonneg _))
  have hU2 : R.Le (normSq (muSer m (wL m ε T t) hw))
      (R.ofQ (mq 2 * (invSucc m * mq (2 ^ (k + 3)))) * R.ofQ (mq 2 * (invSucc m * mq (2 ^ (k + 3))))) := by
    refine R.le_trans hU (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hu2) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.mul (.const (invSucc m * mq (2 ^ (k + 3)))) (.const (invSucc m * mq (2 ^ (k + 3))))))
      (e2 := .mul (.const (mq 2 * (invSucc m * mq (2 ^ (k + 3))))) (.const (mq 2 * (invSucc m * mq (2 ^ (k + 3))))))
      fun _ => by simp only [RE.ev]; qeqA
  have hK : 0 < (mq 2 * (invSucc m * mq (2 ^ (k + 3)))).num := by
    show 0 < 2 * (1 * ((2 ^ (k + 3) : Nat) : Int))
    have : (0 : Int) < ((2 ^ (k + 3) : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
    omega
  refine R.le_trans (alSer_sq_le S hL hw hK hU2) (R.ofQ_le (Q.le_of_eqv ?_))
  have hp : (2 : Nat) ^ (k + 3) = 8 * 2 ^ k := by rw [show k + 3 = k + 3 from rfl, Nat.pow_add]; iring
  rw [hp]
  unfold Q.Eqv mq ofInt invSucc BS; simp only [mul_num, mul_den]; push_cast; iring

/-- **Anywhere on the line: `‖F_S(w(t))‖² ≤ 64B(m+1)`.** -/
theorem F_far (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
    (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (t : R) :
    R.Le (norm (alSer S (wL m ε T t) (wL_half hε0 hε T t)) * norm (alSer S (wL m ε T t) (wL_half hε0 hε T t)))
      (R.ofQ (mq 64 * BS S L * mq (m + 1))) := by
  have hw := wL_half hε0 hε T t
  have hUb := dLim_bd (muT_dbound hw)
  have hU2 : R.Le (normSq (muSer m (wL m ε T t) hw)) (R.ofQ (mq (2 * (m + 2) + 2)) * R.ofQ (mq (2 * (m + 2) + 2))) :=
    R.le_trans (normSq_le_sq _) (rmul_le2 hUb hUb (R.le_trans (norm_nonneg _) hUb) (norm_nonneg _))
  have hK : 0 < (mq (2 * (m + 2) + 2)).num := by show (0 : Int) < ((2 * (m + 2) + 2 : Nat) : Int); omega
  refine R.le_trans (alSer_sq_le S hL hw hK hU2) (R.ofQ_le ?_)
  have hB : Q.Le 0 (BS S L) := by
    have := RSp_pos S L
    unfold Q.Le BS; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  -- `4B(2m + 6) ≤ 64B(m+1)`
  have e1 : Q.Eqv (mq 2 * (mq 2 * BS S L * mq (2 * (m + 2) + 2))) (BS S L * mq (4 * (2 * (m + 2) + 2))) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have e2 : Q.Eqv (mq 64 * BS S L * mq (m + 1)) (BS S L * mq (64 * (m + 1))) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine Q.le_of_eqv_of_le (Q.eqv_symm e1) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hB ?_) (Q.eqv_symm e2))
  unfold Q.Le mq ofInt; simp only; push_cast; omega

end Cx

end TDLean.Constructive
