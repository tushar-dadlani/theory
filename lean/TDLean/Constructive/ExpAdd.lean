/-
  TDLean.Constructive.ExpAdd -- `exp (x + y) = exp x · exp y` on the constructive reals.

  The rational core is the Cauchy product of Taylor polynomials, with its combinatorics done by
  hand on a recursive finite sum `sumTo` (mathlib's `Finset` sums and `add_pow` use
  `Classical.choice`):

  * **binomial**: `(a+b)^n/n! = Σ_{i ≤ n} (a^i/i!) (b^{n−i}/(n−i)!)`, by induction, from
    `(n+1) · Σ = a · Σ + b · Σ` (shift the first half, drop the last term of the second);
  * **triangle reindexing**: `Σ_{n ≤ K} Σ_{i ≤ n} g i (n−i) = Σ_{i ≤ K} Σ_{j ≤ K−i} g i j`;
  * hence `T_K(a)T_K(b) − T_K(a+b) = Σ_{i ≤ K} (a^i/i!) (T_K(b) − T_{K−i}(b))`, and each term is
    small: for `i ≤ K/2` the bracket is a tail, otherwise the factor `a^i/i!` is.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Exp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## A recursive finite sum -/

/-- `sumTo f n = f 0 + ⋯ + f n`. -/
def sumTo (f : Nat → Q) : Nat → Q
  | 0 => f 0
  | n + 1 => sumTo f n + f (n + 1)

theorem tay_eq_sumTo (q : Q) : ∀ K, tay q K = sumTo (tm q) K
  | 0 => rfl
  | K + 1 => by
    change tay q K + tm q (K + 1) = sumTo (tm q) K + tm q (K + 1)
    rw [tay_eq_sumTo q K]

theorem sumTo_congr {f g : Nat → Q} : ∀ {n : Nat}, (∀ i, i ≤ n → Eqv (f i) (g i)) →
    Eqv (sumTo f n) (sumTo g n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => Q.add_respects (sumTo_congr fun i hi => h i (Nat.le_succ_of_le hi))
      (h _ (Nat.le_refl _))

theorem sumTo_le {f g : Nat → Q} : ∀ {n : Nat}, (∀ i, i ≤ n → Le (f i) (g i)) →
    Le (sumTo f n) (sumTo g n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => Q.add_le_add (sumTo_le fun i hi => h i (Nat.le_succ_of_le hi))
      (h _ (Nat.le_refl _))

theorem sumTo_add (f g : Nat → Q) : ∀ n,
    Eqv (sumTo (fun i => f i + g i) n) (sumTo f n + sumTo g n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.add_respects (sumTo_add f g n) (Q.eqv_refl _))
      (add_add_add_comm _ _ _ _)

theorem sumTo_sub (f g : Nat → Q) : ∀ n,
    Eqv (sumTo (fun i => f i - g i) n) (sumTo f n - sumTo g n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.add_respects (sumTo_sub f g n) (Q.eqv_refl _))
      (Q.eqv_symm (sub_add_sub _ _ _ _))

theorem mul_sumTo (c : Q) (f : Nat → Q) : ∀ n,
    Eqv (c * sumTo f n) (sumTo (fun i => c * f i) n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.mul_add _ _ _) (Q.add_respects (mul_sumTo c f n) (Q.eqv_refl _))

theorem sumTo_mul (c : Q) (f : Nat → Q) (n : Nat) :
    Eqv (sumTo f n * c) (sumTo (fun i => f i * c) n) :=
  Q.eqv_trans (Q.mul_comm _ _)
    (Q.eqv_trans (mul_sumTo c f n) (sumTo_congr fun _ _ => Q.mul_comm _ _))

theorem sumTo_shift (f : Nat → Q) : ∀ n,
    Eqv (sumTo f (n + 1)) (f 0 + sumTo (fun i => f (i + 1)) n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.add_respects (sumTo_shift f n) (Q.eqv_refl _)) (Q.add_assoc _ _ _)

theorem abs_sumTo_le (f : Nat → Q) : ∀ n,
    Le (abs (sumTo f n)) (sumTo (fun i => abs (f i)) n)
  | 0 => Q.le_refl _
  | n + 1 => Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (abs_sumTo_le f n) (Q.le_refl _))

theorem succ_mul_eqv (k : Nat) (c : Q) :
    Eqv (ofInt ((k : Nat) : Int) * c + c) (ofInt ((k + 1 : Nat) : Int) * c) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem sumTo_const_le {f : Nat → Q} {c : Q} : ∀ {n : Nat}, (∀ i, i ≤ n → Le (f i) c) →
    Le (sumTo f n) (ofInt ((n + 1 : Nat) : Int) * c)
  | 0, h => le_of_le_of_eqv (h 0 (Nat.le_refl 0)) (Q.eqv_symm (one_mul' c))
  | n + 1, h => le_of_le_of_eqv
      (Q.add_le_add (sumTo_const_le fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _)))
      (succ_mul_eqv (n + 1) c)

/-! ## The binomial identity for Taylor terms -/

theorem ofInt_succ_mul_tm (q : Q) (i : Nat) :
    Eqv (ofInt ((i + 1 : Nat) : Int) * tm q (i + 1)) (tm q i * q) := by
  change Eqv (ofInt ((i + 1 : Nat) : Int) * (tm q i * q * invSucc i)) (tm q i * q)
  unfold Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem eqv_zero_of_num {z : Q} (h : z.num = 0) : Eqv z 0 := by
  unfold Eqv; rw [h, show (0 : Q).num = 0 from rfl, Int.zero_mul, Int.zero_mul]

theorem split_pt {i k N : Nat} (h : i + k = N) (x y : Q) :
    Eqv (ofInt ((N : Nat) : Int) * (x * y))
      (ofInt ((i : Nat) : Int) * x * y + x * (ofInt ((k : Nat) : Int) * y)) := by
  subst h
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem eqv_div_succ {S Z : Q} {n : Nat} (h : Eqv (ofInt ((n + 1 : Nat) : Int) * S) Z) :
    Eqv S (Z * invSucc n) := by
  unfold Eqv at h ⊢
  simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul] at h ⊢
  push_cast at h ⊢
  calc S.num * (↑Z.den * ((n : Int) + 1)) = ((n : Int) + 1) * S.num * ↑Z.den := by iring
    _ = Z.num * (1 * ↑S.den) := h
    _ = Z.num * 1 * ↑S.den := by iring

theorem binom_lhs (P a b : Q) (n : Nat) :
    Eqv (P * (a + b) * invSucc n) ((a * P + b * P) * invSucc n) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem mul_left_comm' (a x y : Q) : Eqv (x * a * y) (a * (x * y)) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem mul_right_comm' (b x y : Q) : Eqv (x * (y * b)) (b * (x * y)) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem add_zero' (a z : Q) (hz : z.num = 0) : Eqv (a + z) a := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]
  rw [hz]; iring

theorem zero_add_eqv (a z : Q) (hz : z.num = 0) : Eqv (z + a) a :=
  Q.eqv_trans (Q.add_comm _ _) (add_zero' a z hz)

/-- **Binomial**: `(a+b)^n/n! = Σ_{i ≤ n} (a^i/i!)(b^{n−i}/(n−i)!)`. -/
theorem tm_add (a b : Q) : ∀ n, Eqv (tm (a + b) n) (sumTo (fun i => tm a i * tm b (n - i)) n)
  | 0 => (by unfold Eqv; decide : Eqv (1 : Q) (1 * 1))
  | n + 1 => by
    -- `P` is the level-`n` sum; both sides are `(a P + b P)/(n+1)`
    have ih := tm_add a b n
    refine Q.eqv_trans (Q.mul_respects (Q.mul_respects ih (Q.eqv_refl (a + b)))
      (Q.eqv_refl (invSucc n))) (Q.eqv_trans (binom_lhs _ a b n) (Q.eqv_symm (eqv_div_succ ?_)))
    -- `(n+1) Σ_{i ≤ n+1} = Σ i (·) + Σ (n+1−i) (·)`
    refine Q.eqv_trans (mul_sumTo _ _ _) ?_
    refine Q.eqv_trans (sumTo_congr fun i hi =>
      split_pt (i := i) (k := n + 1 - i) (by omega) (tm a i) (tm b (n + 1 - i))) ?_
    refine Q.eqv_trans (sumTo_add _ _ _) (Q.add_respects ?_ ?_)
    · -- first half: shift; `i · a^i/i! = a · a^{i−1}/(i−1)!`
      refine Q.eqv_trans (sumTo_shift _ n) ?_
      refine Q.eqv_trans (zero_add_eqv _ _
        (by change (0 : Int) * _ * _ = 0; rw [Int.zero_mul, Int.zero_mul])) ?_
      refine Q.eqv_trans (sumTo_congr fun i _ => ?_) (Q.eqv_symm (mul_sumTo a _ n))
      rw [show n + 1 - (i + 1) = n - i by omega]
      exact Q.eqv_trans (Q.mul_respects (ofInt_succ_mul_tm a i) (Q.eqv_refl _))
        (mul_left_comm' a _ _)
    · -- second half: drop the last term; `(k+1) b^{k+1}/(k+1)! = b · b^k/k!`
      change Eqv (sumTo _ n + tm a (n + 1) * (ofInt ((n + 1 - (n + 1) : Nat) : Int) *
        tm b (n + 1 - (n + 1)))) _
      rw [Nat.sub_self]
      refine Q.eqv_trans (add_zero' _ _
        (by change _ * ((0 : Int) * _) = 0; rw [Int.zero_mul, Int.mul_zero])) ?_
      refine Q.eqv_trans (sumTo_congr fun i hi => ?_) (Q.eqv_symm (mul_sumTo b _ n))
      rw [show n + 1 - i = n - i + 1 by omega]
      exact Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (ofInt_succ_mul_tm b (n - i)))
        (mul_right_comm' b _ _)

/-! ## Reindexing the triangle -/

theorem fubini (g : Nat → Nat → Q) : ∀ K,
    Eqv (sumTo (fun n => sumTo (fun i => g i (n - i)) n) K)
      (sumTo (fun i => sumTo (g i) (K - i)) K)
  | 0 => Q.eqv_refl _
  | K + 1 => by
    have h1 : Eqv (sumTo (fun i => sumTo (g i) (K + 1 - i)) K)
        (sumTo (fun i => sumTo (g i) (K - i) + g i (K - i + 1)) K) :=
      sumTo_congr fun i hi => by rw [show K + 1 - i = K - i + 1 by omega]; exact Q.eqv_refl _
    have h2 : Eqv (sumTo (fun i => g i (K + 1 - i)) K) (sumTo (fun i => g i (K - i + 1)) K) :=
      sumTo_congr fun i hi => by rw [show K + 1 - i = K - i + 1 by omega]; exact Q.eqv_refl _
    change Eqv (sumTo (fun n => sumTo (fun i => g i (n - i)) n) K +
        (sumTo (fun i => g i (K + 1 - i)) K + g (K + 1) (K + 1 - (K + 1))))
      (sumTo (fun i => sumTo (g i) (K + 1 - i)) K + sumTo (g (K + 1)) (K + 1 - (K + 1)))
    rw [Nat.sub_self]
    refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_symm (Q.eqv_trans h1 (sumTo_add _ _ _)))
      (Q.eqv_refl _))
    exact Q.eqv_trans (Q.add_respects (fubini g K) (Q.add_respects h2 (Q.eqv_refl _)))
      (Q.eqv_symm (Q.add_assoc _ _ _))

/-! ## The Cauchy product -/

/-- `T_K(a+b) = Σ_{i ≤ K} (a^i/i!) T_{K−i}(b)`. -/
theorem tay_add_tri (a b : Q) (K : Nat) :
    Eqv (tay (a + b) K) (sumTo (fun i => tm a i * tay b (K - i)) K) := by
  rw [tay_eq_sumTo]
  refine Q.eqv_trans (sumTo_congr fun n _ => tm_add a b n) ?_
  refine Q.eqv_trans (fubini (fun i j => tm a i * tm b j) K) ?_
  exact sumTo_congr fun i _ => by rw [tay_eq_sumTo b]; exact Q.eqv_symm (mul_sumTo _ _ _)

theorem mul_sub' (c x y : Q) : Eqv (c * x - c * y) (c * (x - y)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

/-- `T_K(a)T_K(b) − T_K(a+b) = Σ_{i ≤ K} (a^i/i!)(T_K(b) − T_{K−i}(b))`. -/
theorem tay_mul_sub (a b : Q) (K : Nat) :
    Eqv (tay a K * tay b K - tay (a + b) K)
      (sumTo (fun i => tm a i * (tay b K - tay b (K - i))) K) := by
  have e1 : Eqv (tay a K * tay b K) (sumTo (fun i => tm a i * tay b K) K) := by
    rw [tay_eq_sumTo a K]; exact sumTo_mul _ _ _
  refine Q.eqv_trans (Q.add_respects e1 (Q.neg_respects (tay_add_tri a b K))) ?_
  refine Q.eqv_trans (Q.eqv_symm (sumTo_sub _ _ _)) ?_
  exact sumTo_congr fun i _ => mul_sub' _ _ _

/-! ## Bounds -/

theorem tm_le_tay (M : Nat) : ∀ k, Le (tm (mq M) k) (tay (mq M) k)
  | 0 => Q.le_refl _
  | k + 1 => le_add_of_nonneg_left (tay_nonneg M k)

/-- From `2M` on, the terms decrease. -/
theorem tm_anti {M k : Nat} (hk : 2 * M ≤ k) : ∀ d, Le (tm (mq M) (k + d)) (tm (mq M) k)
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M _))
      (tm_half (M := M) (k := k + d) (by omega))) (tm_anti hk d)

theorem abs_tay_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) :
    ∀ K, Le (abs (tay q K)) (tay (mq M) K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (abs_tay_le hq K) (abs_tm_le hq _))

theorem abs_tay_le_Cbd {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    Le (abs (tay q K)) (ofInt (Cbd M : Int)) :=
  Q.le_trans (abs_tay_le hq K) (tay_le_Cbd M K)

theorem abs_sub_le_add (x y : Q) : Le (abs (x - y)) (abs x + abs y) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (le_of_eqv_of_le
    (Q.eqv_symm (abs_neg y)) (Q.le_refl _)))

theorem le_two_mul (c t : Q) (hc : Le 0 c) (ht : Le 0 t) : Le (c * t) ((c + c) * t) :=
  le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg hc ht)) (Q.eqv_symm (add_mul' _ _ _))

/-- Each term of the product error is at most `2C · M^h/h!`, `K = 2h`, `h ≥ 2M`. -/
theorem prod_term_le {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M))
    {h : Nat} (hh : 2 * M ≤ h) (i : Nat) (hi : i ≤ 2 * h) :
    Le (abs (tm a i * (tay b (2 * h) - tay b (2 * h - i))))
      ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) h) := by
  refine le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _)) ?_
  cases Nat.decLe i h with
  | isTrue hih =>
    -- the bracket is a tail from `2h − i ≥ h`
    obtain ⟨d, hd⟩ : ∃ d, 2 * h - i = h + d := ⟨h - i, by omega⟩
    have tail := tay_close hb (K := 2 * h - i) (L := 2 * h) (by omega) (by omega)
    rw [hd] at tail
    have t2 := Q.le_trans tail (tm_anti hh d)
    have t1 := Q.le_trans (abs_tm_le ha i) (Q.le_trans (tm_le_tay M i) (tay_le_Cbd M i))
    rw [hd]
    exact Q.le_trans (Q.mul_le_mul (abs_nonneg _) t1 (abs_nonneg _) t2)
      (le_two_mul _ _ (ofInt_nonneg _) (tm_nonneg M h))
  | isFalse hih =>
    -- the factor is a tail term from `i > h`
    obtain ⟨d, rfl⟩ : ∃ d, i = h + d := ⟨i - h, by omega⟩
    have t1 := Q.le_trans (abs_tm_le ha (h + d)) (tm_anti hh d)
    have t2 := Q.le_trans (abs_sub_le_add _ _)
      (Q.add_le_add (abs_tay_le_Cbd hb (2 * h)) (abs_tay_le_Cbd hb (2 * h - (h + d))))
    exact le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) t1 (abs_nonneg _) t2) (Q.mul_comm _ _)

/-- `e₀(M, j)`: from `e ≥ e₀` on, the product error at degree `2(2M + 2e)` is below `1/(j+1)`. -/
def pe (M j : Nat) : Nat := Nat.log2 (Abd M * (2 * Cbd M) * (j + 1) * (4 * M + 5)) + 1

/-- The degree of the product estimate: `2(2M + 2e)`. -/
def pdeg (M e : Nat) : Nat := 2 * (2 * M + 2 * e)

theorem prod_arith (K C : Nat) (t : Q) :
    Eqv (ofInt ((K + 1 : Nat) : Int) * ((ofInt (C : Int) + ofInt (C : Int)) * t))
      (ofInt (((K + 1) * (2 * C) : Nat) : Int) * t) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- The exponent count: `A · W · (j+1) ≤ 2^{2e}` with `W = (4M + 4e + 1) · 2C`. -/
theorem pe_arith {M j e : Nat} (he : pe M j ≤ e) :
    Abd M * ((2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) * (j + 1)) ≤ 2 ^ (2 * e) := by
  generalize hG : Abd M * (2 * Cbd M) * (j + 1) = G
  have h1 : G * (4 * M + 5) < 2 ^ e := by
    have := @Nat.lt_log2_self (G * (4 * M + 5))
    unfold pe at he; rw [hG] at he
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) he)
  have h2 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  have h3 : 4 * M + 4 * e + 1 ≤ (4 * M + 5) * (e + 1) := by
    have : (4 * M + 5) * (e + 1) = 4 * M * e + 4 * M + 5 * e + 5 := by iring
    omega
  calc Abd M * ((2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) * (j + 1))
      = G * (4 * M + 4 * e + 1) := by rw [← hG]; iring
    _ ≤ G * ((4 * M + 5) * (e + 1)) := Nat.mul_le_mul_left G h3
    _ = (G * (4 * M + 5)) * (e + 1) := by iring
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul (Nat.le_of_lt h1) h2
    _ = 2 ^ (2 * e) := by rw [← Nat.pow_add]; congr 1; omega

/-- **The Cauchy product estimate**: for `|a|, |b| ≤ M` and `e ≥ e₀(M, j)`, at `K = pdeg M e`,
  `|T_K(a)T_K(b) − T_K(a+b)| ≤ 1/(j+1)`. -/
theorem tay_mul_close {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M))
    {j e : Nat} (he : pe M j ≤ e) :
    Le (abs (tay a (pdeg M e) * tay b (pdeg M e) - tay (a + b) (pdeg M e))) (invSucc j) := by
  have hh : 2 * M ≤ 2 * M + 2 * e := Nat.le_add_right _ _
  unfold pdeg
  refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (tay_mul_sub a b _))) ?_
  have s := Q.le_trans (abs_sumTo_le _ _) (sumTo_const_le fun i hi => prod_term_le ha hb hh i hi)
  refine Q.le_trans (le_of_le_of_eqv s (prod_arith _ _ _)) ?_
  -- `W · t ≤ W · 1/(W(j+1))  ≤ 1/(j+1)`
  generalize hW : (2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) = W
  have hW1 : 1 ≤ W * (j + 1) := by
    rw [← hW]
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (ceilQ_pos _)))
      (Nat.succ_pos _)
  have ht : Le (tm (mq M) (2 * M + 2 * e)) (invSucc (W * (j + 1) - 1)) := by
    refine le_invSucc_of (tm_nonneg M _) (ceilQ_pos _)
      (Q.le_trans (tm_pow_le (Nat.le_refl _) (2 * e)) (Q.le_ceil _)) ?_
    have := pe_arith he
    rw [hW] at this
    rw [Nat.sub_add_cancel hW1]
    exact this
  exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (tm_nonneg M _) ht)
    (ofInt_mul_invSucc_le (by omega))

/-! ## `exp (x + y) = exp x · exp y` -/

theorem sub_split4 (a b c d e : Q) :
    Eqv (a - e) ((a - b) + ((b - c) + ((c - d) + (d - e)))) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem quarter_eqv (X : Q) : Eqv (X + (X + (X + X))) ((X + X) + (X + X)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem two_C_eqv (C m : Nat) :
    Eqv (ofInt (C : Int) * invSucc m + ofInt (C : Int) * invSucc m)
      (ofInt ((2 * C : Nat) : Int) * invSucc m) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **`exp (x + y) = exp x · exp y`**, by Bishop's criterion with `N j = 16C(j+1)`, `C` the
  Lipschitz constant for `M = bound (x+y) + bound x + bound y`. At index `m` the left side is
  `T_{K₀}(s)` with `s = x_r + y_r`, the right side `T_{K₁}(u) T_{K₂}(v)`; through a common degree
  `L = pdeg M e` the difference splits into a tail, a Lipschitz step (`s ≈ u + v`), the Cauchy
  product estimate, and two tails, each at most `1/(4j+4)`. -/
theorem R.exp_add (x y : R) : R.Eqv (R.exp (x + y)) (R.exp x * R.exp y) :=
  R.eqv_of_eventually _ _
    (fun j => 16 * Cbd (R.bound (x + y) + R.bound x + R.bound y) * (j + 1)) fun j m hm => by
    change Le (abs (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) (deg (R.bound (x + y)) m) -
      tay (x.seq (expIdx (R.bound x) (2 * (R.bound (R.exp x) + R.bound (R.exp y)) * m +
        2 * (R.bound (R.exp x) + R.bound (R.exp y)) - 1)))
        (deg (R.bound x) (2 * (R.bound (R.exp x) + R.bound (R.exp y)) * m +
          2 * (R.bound (R.exp x) + R.bound (R.exp y)) - 1)) *
      tay (y.seq (expIdx (R.bound y) (2 * (R.bound (R.exp x) + R.bound (R.exp y)) * m +
        2 * (R.bound (R.exp x) + R.bound (R.exp y)) - 1)))
        (deg (R.bound y) (2 * (R.bound (R.exp x) + R.bound (R.exp y)) * m +
          2 * (R.bound (R.exp x) + R.bound (R.exp y)) - 1)))) (invSucc j)
    dsimp only at hm
    have hB : 1 ≤ R.bound (R.exp x) + R.bound (R.exp y) := by
      have : 2 ≤ R.bound (R.exp x) := Nat.le_add_left 2 _
      omega
    have hcm := R.le_mul_idx m hB
    generalize 2 * (R.bound (R.exp x) + R.bound (R.exp y)) * m +
      2 * (R.bound (R.exp x) + R.bound (R.exp y)) - 1 = c at hcm ⊢
    -- bounds, all lifted to the common `M`
    have hs := R.bound_spec (x + y) (expIdx (R.bound (x + y)) m)
    have hu := R.bound_spec x (expIdx (R.bound x) c)
    have hv := R.bound_spec y (expIdx (R.bound y) c)
    have up : ∀ {w : Q} {k : Nat}, k ≤ R.bound (x + y) + R.bound x + R.bound y →
        Le (abs w) (mq k) → Le (abs w) (mq (R.bound (x + y) + R.bound x + R.bound y)) :=
      fun hk hw => Q.le_trans hw (ofInt_le (Int.ofNat_le.2 hk))
    have hs' := up (by omega) hs
    have hu' := up (by omega) hu
    have hv' := up (by omega) hv
    have huv : Le (abs (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c)))
        (mq (R.bound (x + y) + R.bound x + R.bound y)) := by
      have hxy : Le (ofInt ((R.bound x : Int) + (R.bound y : Int)))
          (mq (R.bound (x + y) + R.bound x + R.bound y)) := by
        refine ofInt_le ?_
        have h' := Int.ofNat_le.2 (Nat.le_add_left (R.bound x + R.bound y) (R.bound (x + y)))
        simp only [Int.natCast_add] at h' ⊢
        omega
      exact Q.le_trans (Q.abs_add_le _ _)
        (Q.le_trans (le_of_le_of_eqv (Q.add_le_add hu hv) (ofInt_add _ _)) hxy)
    have hC : 1 ≤ Cbd (R.bound (x + y) + R.bound x + R.bound y) := ceilQ_pos _
    generalize hCdef : Cbd (R.bound (x + y) + R.bound x + R.bound y) = C at hC hm
    -- the common degree
    obtain ⟨e, he⟩ : ∃ e, e = pe (R.bound (x + y) + R.bound x + R.bound y) (2 * (2 * j + 1) + 1) +
        deg (R.bound (x + y)) m + deg (R.bound x) c + deg (R.bound y) c := ⟨_, rfl⟩
    have he1 : pe (R.bound (x + y) + R.bound x + R.bound y) (2 * (2 * j + 1) + 1) ≤ e := by omega
    have hK0 : deg (R.bound (x + y)) m ≤ pdeg (R.bound (x + y) + R.bound x + R.bound y) e := by
      unfold pdeg; omega
    have hK1 : deg (R.bound x) c ≤ pdeg (R.bound (x + y) + R.bound x + R.bound y) e := by
      unfold pdeg; omega
    have hK2 : deg (R.bound y) c ≤ pdeg (R.bound (x + y) + R.bound x + R.bound y) e := by
      unfold pdeg; omega
    -- (3) the Cauchy product, at the common degree `L`
    have p3 := le_of_eqv_of_le (Q.abs_sub_comm' _ _) (tay_mul_close hu' hv' he1)
    generalize pdeg (R.bound (x + y) + R.bound x + R.bound y) e = L at hK0 hK1 hK2 p3 ⊢
    -- index arithmetic
    have hCj : j + 1 ≤ C * (j + 1) := Nat.le_mul_of_pos_left _ hC
    have e16 : 16 * C * (j + 1) = 16 * (C * (j + 1)) := by iring
    have h41 : 2 * (2 * j + 1) + 1 ≤ 2 * m + 1 := by omega
    have h4 : 4 * C * (2 * (2 * j + 1) + 1 + 1) ≤ m + 1 := by
      have : 4 * C * (2 * (2 * j + 1) + 1 + 1) = 16 * (C * (j + 1)) := by iring
      omega
    have h2 : 2 * C * (2 * (2 * j + 1) + 1 + 1) ≤ m + 1 := by
      have : 2 * C * (2 * (2 * j + 1) + 1 + 1) = 8 * (C * (j + 1)) := by iring
      omega
    have hr := le_expIdx (R.bound (x + y)) m
    have hp1 := le_expIdx (R.bound x) c
    have hp2 := le_expIdx (R.bound y) c
    -- (1) tail of the left side
    have p1 := Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hs (le_deg _ m) hK0)) (tm_deg_le _ m)) (invSucc_anti h41)
    -- (2) Lipschitz: `s ≈ u + v`
    have bx := Q.le_trans (x.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound x) c))
      (Q.add_le_add (invSucc_anti (i := m) (by omega)) (invSucc_anti (i := m) (by omega)))
    have by' := Q.le_trans (y.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound y) c))
      (Q.add_le_add (invSucc_anti (i := m) (by omega)) (invSucc_anti (i := m) (by omega)))
    have hsd : Le (abs ((x + y).seq (expIdx (R.bound (x + y)) m) -
        (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c)))) (R.err4 m) :=
      le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub _ _ _ _)))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add bx by'))
    have t2 := tay_lip hs' huv L
    rw [hCdef] at t2
    have p2 := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (abs_nonneg _) hsd)) (le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have p2' := Q.le_trans p2 (ofInt_mul_invSucc_le h4)
    -- (4) the two right-hand tails: `T_L(u)T_L(v) − T_{K₁}(u)T_{K₂}(v)`
    have hc2 : m ≤ 2 * c + 1 := by omega
    have aC := abs_tay_le_Cbd hu' L
    have dC := abs_tay_le_Cbd hv' (deg (R.bound y) c)
    rw [hCdef] at aC dC
    have tv := Q.le_trans (Q.le_trans (tay_close hv (le_deg _ c) hK2) (tm_deg_le _ c))
      (invSucc_anti hc2)
    have tu := Q.le_trans (Q.le_trans (tay_close hu (le_deg _ c) hK1) (tm_deg_le _ c))
      (invSucc_anti hc2)
    have q1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) aC (abs_nonneg _) tv)
    have q2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) dC (abs_nonneg _) tu)
    have p4 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (mul_sub_mul
        (tay (x.seq (expIdx (R.bound x) c)) L) (tay (y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) (deg (R.bound x) c))
        (tay (y.seq (expIdx (R.bound y) c)) (deg (R.bound y) c)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add q1 q2))
    have p4' := Q.le_trans (le_of_le_of_eqv p4 (two_C_eqv C m)) (ofInt_mul_invSucc_le h2)
    -- assemble: four pieces, each `≤ 1/(4j+4)`
    have tri := le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split4
        (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) (deg (R.bound (x + y)) m))
        (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) L)
        (tay (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) L * tay (y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) (deg (R.bound x) c) *
          tay (y.seq (expIdx (R.bound y) c)) (deg (R.bound y) c)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))))
    exact le_of_le_of_eqv
      (Q.le_trans tri (Q.add_le_add p1 (Q.add_le_add p2' (Q.add_le_add p3 p4'))))
      (Q.eqv_trans (quarter_eqv _) (Q.eqv_trans
        (Q.add_respects (invSucc_double _) (invSucc_double _)) (invSucc_double j)))

end TDLean.Constructive
