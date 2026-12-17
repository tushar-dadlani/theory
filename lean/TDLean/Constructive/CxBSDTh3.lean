/-
  TDLean.Constructive.CxBSDTh3 -- **BSD-5: Gaussian lattice terms and their dominations** (theta
  transformation of the CM form of `y² = x³ − x`, step 3).

  UNCONDITIONAL. The terms `e^{−πNy}` (`Cx.gq`), the sign `(−1)^n` (`Cx.bsgn`), the integer inequalities
  behind the dominations (`Cx.zi_sq_le`, `Cx.shear_le`), and the comparison
  `e^{−πNy} ≤ e^{−π(a+1)²y/16} e^{−π(b+1)²y/16}` for `(a+1)² + (b+1)² ≤ 16N` (`Cx.gq_le_pt2`), which turns
  every lattice term of the theta identity into a term dominated by the Jacobi series at `y/16`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Integer facts -/

theorem bsq_nn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem bcons_nn (x : Int) : 0 ≤ x * (x + 1) := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h (show 0 ≤ x + 1 by omega)
  · rcases Int.le_total x (-1) with h' | h'
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (show 0 ≤ -(x + 1) by omega)
      rwa [Int.neg_mul_neg] at this
    · rcases Int.lt_or_le x 0 with h2 | h2
      · have : x = -1 := Int.le_antisymm (by omega) h'
        subst this; decide
      · have : x = 0 := Int.le_antisymm h h2
        subst this; decide

theorem zi_spec (n : Int) : (0 ≤ n ∧ ((zi n : Nat) : Int) = n) ∨ (n < 0 ∧ ((zi n : Nat) : Int) = -n - 1) := by
  cases n with
  | ofNat m => exact Or.inl ⟨Int.natCast_nonneg m, rfl⟩
  | negSucc m => exact Or.inr ⟨Int.negSucc_lt_zero m, by
      show Int.ofNat m = -Int.negSucc m - 1; rw [Int.ofNat_eq_natCast]; omega⟩

/-- `(zi n + 1)² ≤ (2n+1)²`. -/
theorem zi_sq_le (n : Int) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ (2 * n + 1) * (2 * n + 1) := by
  have h1 := bsq_nn n
  have h2 := bcons_nn n
  have h3 := bsq_nn (n + 1)
  have hs := zi_spec n
  generalize ((zi n : Nat) : Int) = z at *
  rcases hs with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> subst hz <;> iring_nf <;> iring_nf at h1 h2 h3 <;> omega

/-- `(zi n + 1)² ≤ 2n² + 2`. -/
theorem zi_sq_le2 (n : Int) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 2 * (n * n) + 2 := by
  have h1 := bsq_nn (n - 1)
  have h2 := bsq_nn n
  have hs := zi_spec n
  generalize ((zi n : Nat) : Int) = z at *
  rcases hs with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> subst hz <;> iring_nf <;> iring_nf at h1 h2 <;> omega

/-- `(zi n + 1)² ≤ 4n²` for `n ≠ 0`. -/
theorem zi_sq_le4 {n : Int} (hn : n ≠ 0) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 4 * (n * n) := by
  have h1 := bsq_nn n
  have h2 := bcons_nn (n - 1)
  have h3 := bcons_nn n
  have hs := zi_spec n
  generalize ((zi n : Nat) : Int) = z at *
  rcases hs with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> subst hz <;> iring_nf <;> iring_nf at h1 h2 h3 <;> omega

/-- **The shear inequality**: `(zi b + 1)² + (zi d + 1)² ≤ 16((2(d+b)+1)² + (2b+1)²)`. -/
theorem shear_le (b d : Int) :
    (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) + (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1)
      ≤ 16 * ((2 * (d + b) + 1) * (2 * (d + b) + 1) + (2 * b + 1) * (2 * b + 1)) := by
  have f1 := bsq_nn (2 * d + 4 * b + 2)
  have f2 := bsq_nn (2 * (d + b) + 1)
  have f3 := bsq_nn d
  have f4 := bcons_nn b
  have g1 := zi_sq_le b
  have g2 := zi_sq_le2 d
  generalize (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) = A at *
  generalize (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1) = B at *
  iring_nf at f1 f2 f3 f4 g1 g2 ⊢; omega

/-! ## Signs -/

/-- `(−1)^n`. -/
abbrev bsgn (n : Int) : Int := 1 - 2 * (n % 2)

theorem bsg_cases (n : Int) : (n % 2 = 0 ∧ bsgn n = 1) ∨ (n % 2 = 1 ∧ bsgn n = -1) := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact Or.inl ⟨h, by simp only [bsgn, h]; decide⟩
  · exact Or.inr ⟨h, by simp only [bsgn, h]; decide⟩

theorem bsg_add (a b : Int) : bsgn (a + b) = bsgn a * bsgn b := by
  rcases bsg_cases a with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases bsg_cases b with ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
    rw [ea, eb] <;> simp only [bsgn] <;> omega

theorem bsg_neg (a : Int) : bsgn (-a) = bsgn a := by simp only [bsgn]; omega

theorem bsg_abs (a : Int) : (bsgn a).natAbs = 1 := by
  rcases bsg_cases a with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide

theorem bsg_sq (a : Int) : bsgn a * bsgn a = 1 := by
  rcases bsg_cases a with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide

/-- `|(−1)^n (2n+1)| = 2 zi n + 1`. -/
theorem bcoef_abs (n : Int) : (bsgn n * (2 * n + 1)).natAbs ≤ 2 * (zi n + 1) := by
  rw [Int.natAbs_mul, bsg_abs, Nat.one_mul]
  rcases zi_spec n with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> omega

theorem bcoef2_abs (n : Int) : (2 * n * bsgn n).natAbs ≤ 2 * (zi n + 1) := by
  rw [Int.natAbs_mul, bsg_abs, Nat.mul_one]
  rcases zi_spec n with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> omega

/-! ## Gaussian terms -/

/-- `e^{−πNy}`. -/
abbrev gq (y : R) (N : Int) : Cx := ofR (R.exp (-(R.pi * R.ofQ (ofInt N) * y)))

theorem gq_congr (y : R) {A B : Int} (h : A = B) : Eqv (gq y A) (gq y B) := by rw [h]; exact eqv_refl _

theorem gq_mul (y : R) (A B : Int) : Eqv (gq y A * gq y B) (gq y (A + B)) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
    (R.exp_respects (RE.eqv [R.pi, y]
      (e1 := .add (.neg (.mul (.mul (.var 0) (.const (ofInt A))) (.var 1)))
        (.neg (.mul (.mul (.var 0) (.const (ofInt B))) (.var 1))))
      (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt (A + B)))) (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
        push_cast; iring))))

theorem gq_zero (y : R) : Eqv (gq y 0) (ofR (R.ofQ 1)) :=
  ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [R.pi, y]
    (e1 := .neg (.mul (.mul (.var 0) (.const (ofInt 0))) (.var 1))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) R.exp_zero)

theorem bpi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

/-- `π(a+1)²(y/16) + π(b+1)²(y/16) ≤ πNy` for `(a+1)² + (b+1)² ≤ 16N`. -/
theorem gq_expo2 {y : R} (hy : R.Le (R.ofQ 0) y) {N : Int} {a b : Nat}
    (h : ((a : Int) + 1) * ((a : Int) + 1) + ((b : Int) + 1) * ((b : Int) + 1) ≤ 16 * N) :
    R.Le (R.pi * (R.ofQ (mq (a + 1)) * R.ofQ (mq (a + 1))) * (R.ofQ (invSucc 15) * y) +
      R.pi * (R.ofQ (mq (b + 1)) * R.ofQ (mq (b + 1))) * (R.ofQ (invSucc 15) * y))
      (R.pi * R.ofQ (ofInt N) * y) := by
  refine R.le_of_eqv_of_le (RE.eqv [R.pi, y]
    (e1 := .add (.mul (.mul (.var 0) (.mul (.const (mq (a + 1))) (.const (mq (a + 1))))) (.mul (.const (invSucc 15)) (.var 1)))
      (.mul (.mul (.var 0) (.mul (.const (mq (b + 1))) (.const (mq (b + 1))))) (.mul (.const (invSucc 15)) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const ((mq (a + 1) * mq (a + 1) + mq (b + 1) * mq (b + 1)) * invSucc 15)))
    fun v => by qrz) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.mul_nonneg bpi_nn hy) (R.ofQ_le ?_))
      (RE.eqv [R.pi, y] (e1 := .mul (.mul (.var 0) (.var 1)) (.const (ofInt N)))
        (e2 := .mul (.mul (.var 0) (.const (ofInt N))) (.var 1)) fun v => by qring))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf; iring_nf at h; omega

theorem gq_norm (y : R) (N : Int) : R.Eqv (norm (gq y N)) (R.exp (-(R.pi * R.ofQ (ofInt N) * y))) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))

/-- **`e^{−πNy} ≤ e^{−π(a+1)²y/16} e^{−π(b+1)²y/16}`** for `(a+1)² + (b+1)² ≤ 16N`. -/
theorem gq_le_pt2 {y : R} (hy : R.Le (R.ofQ 0) y) {N : Int} {a b : Nat}
    (h : ((a : Int) + 1) * ((a : Int) + 1) + ((b : Int) + 1) * ((b : Int) + 1) ≤ 16 * N) :
    R.Le (norm (gq y N)) (norm (pt (R.ofQ (invSucc 15) * y) a) * norm (pt (R.ofQ (invSucc 15) * y) b)) := by
  refine R.le_of_eqv_of_le (gq_norm y N) (R.le_of_le_of_eqv (R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv
    (R.neg_le_neg (gq_expo2 hy h)) (RE.eqv [R.pi * (R.ofQ (mq (a + 1)) * R.ofQ (mq (a + 1))) * (R.ofQ (invSucc 15) * y),
      R.pi * (R.ofQ (mq (b + 1)) * R.ofQ (mq (b + 1))) * (R.ofQ (invSucc 15) * y)]
      (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring)))
    (R.exp_add _ _)) (R.mul_respects (R.eqv_symm (pt_norm _ a)) (R.eqv_symm (pt_norm _ b))))

theorem pt_le_one (s : R) (hs : R.Le (R.ofQ 0) s) (m : Nat) : R.Le (norm (pt s m)) (R.ofQ 1) :=
  R.le_of_eqv_of_le (pt_norm s m) (R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg
    (R.mul_nonneg (R.mul_nonneg bpi_nn (R.mul_self_nonneg _)) hs))
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))) R.exp_zero)

theorem gq_expo1 {y : R} (hy : R.Le (R.ofQ 0) y) {N : Int} {a : Nat}
    (h : ((a : Int) + 1) * ((a : Int) + 1) ≤ 16 * N) :
    R.Le (R.pi * (R.ofQ (mq (a + 1)) * R.ofQ (mq (a + 1))) * (R.ofQ (invSucc 15) * y))
      (R.pi * R.ofQ (ofInt N) * y) := by
  refine R.le_of_eqv_of_le (RE.eqv [R.pi, y]
    (e1 := .mul (.mul (.var 0) (.mul (.const (mq (a + 1))) (.const (mq (a + 1))))) (.mul (.const (invSucc 15)) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (mq (a + 1) * mq (a + 1) * invSucc 15)))
    fun v => by qrz) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.mul_nonneg bpi_nn hy) (R.ofQ_le ?_))
      (RE.eqv [R.pi, y] (e1 := .mul (.mul (.var 0) (.var 1)) (.const (ofInt N)))
        (e2 := .mul (.mul (.var 0) (.const (ofInt N))) (.var 1)) fun v => by qring))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf; iring_nf at h; omega

/-- **`e^{−πNy} ≤ e^{−π(a+1)²y/16}`** for `(a+1)² ≤ 16N`. -/
theorem gq_le_pt {y : R} (hy : R.Le (R.ofQ 0) y) {N : Int} {a : Nat}
    (h : ((a : Int) + 1) * ((a : Int) + 1) ≤ 16 * N) :
    R.Le (norm (gq y N)) (norm (pt (R.ofQ (invSucc 15) * y) a)) :=
  R.le_of_eqv_of_le (gq_norm y N) (R.le_of_le_of_eqv (R.exp_mono (R.neg_le_neg (gq_expo1 hy h)))
    (R.eqv_symm (pt_norm _ a)))

end Cx

end TDLean.Constructive
