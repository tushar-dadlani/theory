/-
  TDLean.PureReal.ExpAdd -- **R5: `exp(x + y) = exp x · exp y`, `exp x > 0` and `exp x · exp(−x) = 1`,
  with no axioms at all** (the port of `TDLean.Constructive.ExpAdd` and the part of `ExpPos` that
  wave 5 uses).

  * `sumTo f n = f 0 + ⋯ + f n` and its algebra;
  * **the binomial identity** `(a+b)^n/n! = Σ_{i ≤ n} (a^i/i!)(b^{n−i}/(n−i)!)` (`tm_add`), the triangle
    reindexing (`fubini`), the Cauchy product `T_K(a)T_K(b) − T_K(a+b) = Σᵢ (a^i/i!)(T_K(b) − T_{K−i}(b))`;
  * **the Cauchy product estimate** (`tay_mul_close`);
  * **`R.exp_add`**: `exp(x + y) = exp x · exp y`, by Bishop's criterion;
  * lower bounds: `T_K(q) ≥ 1/(2C+1)` at the product degree, `exp x ≥ 1/(4C+2)` from an index on
    (`R.expPosBound`), **`exp x > 0`** with its witness; **`exp x · exp(−x) = 1`**.

  Changed from the original: the exponent count `pe` is linear (no `Nat.log2`), with `n < 2ⁿ`; `Nat`
  subtraction is handled by `add_sub_cancel_left'` and `succ_sub_of_le`, proved here (the library's
  versions use `propext`).

  Guards: `TDLean/Audit/PureRealWave5.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Exp

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### `Nat` subtraction, axiom-free -/

theorem add_sub_cancel_left' : ∀ i m : Nat, i + m - i = m
  | 0, m => by rw [Nat.zero_add, Nat.sub_zero]
  | i + 1, m => by rw [Nat.succ_add]; exact (Nat.succ_sub_succ (i + m) i).trans (add_sub_cancel_left' i m)

theorem succ_sub_of_le {i n : Nat} (h : i ≤ n) : n + 1 - i = n - i + 1 := by
  have w := TDLean.Factor.Pure.add_sub_of_le' h
  calc n + 1 - i = i + (n - i + 1) - i := by rw [← Nat.add_assoc, w]
    _ = n - i + 1 := add_sub_cancel_left' _ _

theorem succ_sub_succ' (n i : Nat) : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i

/-! ### A recursive finite sum -/

/-- `sumTo f n = f 0 + ⋯ + f n`. -/
def sumTo (f : Nat → Q) : Nat → Q
  | 0 => f 0
  | n + 1 => sumTo f n + f (n + 1)

theorem tay_eq_sumTo (q : Q) : ∀ K, tay q K = sumTo (tm q) K
  | 0 => rfl
  | K + 1 => by
    show tay q K + tm q (K + 1) = sumTo (tm q) K + tm q (K + 1)
    rw [tay_eq_sumTo q K]

theorem sumTo_congr {f g : Nat → Q} : ∀ {n : Nat}, (∀ i, i ≤ n → Q.Eqv (f i) (g i)) →
    Q.Eqv (sumTo f n) (sumTo g n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => Q.add_respects (sumTo_congr fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _))

theorem sumTo_add (f g : Nat → Q) : ∀ n, Q.Eqv (sumTo (fun i => f i + g i) n) (sumTo f n + sumTo g n)
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.add_respects (sumTo_add f g n) (Q.eqv_refl' _)) (Q.add_add_add_comm _ _ _ _)

theorem sumTo_sub (f g : Nat → Q) : ∀ n, Q.Eqv (sumTo (fun i => f i - g i) n) (sumTo f n - sumTo g n)
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.add_respects (sumTo_sub f g n) (Q.eqv_refl' _)) (Q.eqv_symm' (Q.sub_add_sub _ _ _ _))

theorem mul_sumTo (c : Q) (f : Nat → Q) : ∀ n, Q.Eqv (c * sumTo f n) (sumTo (fun i => c * f i) n)
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.mul_add _ _ _) (Q.add_respects (mul_sumTo c f n) (Q.eqv_refl' _))

theorem sumTo_mul (c : Q) (f : Nat → Q) (n : Nat) : Q.Eqv (sumTo f n * c) (sumTo (fun i => f i * c) n) :=
  Q.eqv_trans' (Q.mul_comm _ _) (Q.eqv_trans' (mul_sumTo c f n) (sumTo_congr fun _ _ => Q.mul_comm _ _))

theorem sumTo_shift (f : Nat → Q) : ∀ n, Q.Eqv (sumTo f (n + 1)) (f 0 + sumTo (fun i => f (i + 1)) n)
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.add_respects (sumTo_shift f n) (Q.eqv_refl' _)) (Q.add_assoc _ _ _)

theorem abs_sumTo_le (f : Nat → Q) : ∀ n, Q.Le (Q.abs (sumTo f n)) (sumTo (fun i => Q.abs (f i)) n)
  | 0 => Q.le_refl _
  | n + 1 => Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (abs_sumTo_le f n) (Q.le_refl _))

theorem sumTo_const_le {f : Nat → Q} {c : Q} : ∀ {n : Nat}, (∀ i, i ≤ n → Q.Le (f i) c) →
    Q.Le (sumTo f n) (qn (n + 1) * c)
  | 0, h => Q.le_of_le_of_eqv (h 0 (Nat.le_refl 0)) (by pring)
  | n + 1, h => Q.le_of_le_of_eqv
      (Q.add_le_add (sumTo_const_le fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _)))
      (show Q.Eqv (qn (n + 1) * c + c) (qn (n + 1 + 1) * c) by pring)

/-! ### The binomial identity for Taylor terms -/

theorem eqv_zero_of_num {z : Q} (h : Z.Eqv z.num 0) : Q.Eqv z 0 :=
  Z.eqv_trans (Z.mul_respects_left h _) (by pring)

theorem add_zero_of {a z : Q} (hz : Q.Eqv z 0) : Q.Eqv (a + z) a :=
  Q.eqv_trans' (Q.add_respects (Q.eqv_refl' a) hz) (Q.add_zero a)

/-- **Binomial**: `(a+b)^n/n! = Σ_{i ≤ n} (a^i/i!)(b^{n−i}/(n−i)!)`. -/
theorem tm_add (a b : Q) : ∀ n, Q.Eqv (tm (a + b) n) (sumTo (fun i => tm a i * tm b (n - i)) n)
  | 0 => by show Q.Eqv (tm (a + b) 0) (tm a 0 * tm b 0); pring
  | n + 1 => by
    have ih := tm_add a b n
    -- `S` is the level-`n+1` sum; `(n+1)·S = a·P + b·P` with `P` the level-`n` sum
    have key : Q.Eqv (qn (n + 1) * sumTo (fun i => tm a i * tm b (n + 1 - i)) (n + 1))
        (a * sumTo (fun i => tm a i * tm b (n - i)) n + b * sumTo (fun i => tm a i * tm b (n - i)) n) := by
      refine Q.eqv_trans' (mul_sumTo _ _ _) ?_
      refine Q.eqv_trans' (sumTo_congr (g := fun i => qn i * tm a i * tm b (n + 1 - i) +
          tm a i * (qn (n + 1 - i) * tm b (n + 1 - i))) fun i hi => ?_) ?_
      · show Q.Eqv (qn (n + 1) * (tm a i * tm b (n + 1 - i)))
          (qn i * tm a i * tm b (n + 1 - i) + tm a i * (qn (n + 1 - i) * tm b (n + 1 - i)))
        have w := TDLean.Factor.Pure.add_sub_of_le' hi
        generalize n + 1 - i = k at w ⊢
        rw [← w]
        pring
      refine Q.eqv_trans' (sumTo_add _ _ _) (Q.add_respects ?_ ?_)
      · -- first half: shift; `i · a^i/i! = a · a^{i−1}/(i−1)!`
        refine Q.eqv_trans' (sumTo_shift _ n) ?_
        refine Q.eqv_trans' (Q.eqv_trans' (Q.add_comm _ _) (add_zero_of (show Q.Eqv
          (qn 0 * tm a 0 * tm b (n + 1 - 0)) 0 by pring))) ?_
        refine Q.eqv_trans' (sumTo_congr fun i _ => ?_) (Q.eqv_symm' (mul_sumTo a _ n))
        show Q.Eqv (qn (i + 1) * tm a (i + 1) * tm b (n + 1 - (i + 1))) (a * (tm a i * tm b (n - i)))
        rw [succ_sub_succ']
        pring
      · -- second half: drop the last term; `(k+1)·b^{k+1}/(k+1)! = b · b^k/k!`
        show Q.Eqv (sumTo _ n + tm a (n + 1) * (qn (n + 1 - (n + 1)) * tm b (n + 1 - (n + 1)))) _
        rw [Nat.sub_self]
        refine Q.eqv_trans' (add_zero_of (show Q.Eqv (tm a (n + 1) * (qn 0 * tm b 0)) 0 by pring)) ?_
        refine Q.eqv_trans' (sumTo_congr fun i hi => ?_) (Q.eqv_symm' (mul_sumTo b _ n))
        show Q.Eqv (tm a i * (qn (n + 1 - i) * tm b (n + 1 - i))) (b * (tm a i * tm b (n - i)))
        rw [succ_sub_of_le hi]
        pring
    -- divide by `n + 1`
    refine Q.eqv_trans' (Q.mul_respects (Q.mul_respects ih (Q.eqv_refl' (a + b))) (Q.eqv_refl' (invSucc n))) ?_
    refine Q.eqv_trans' (show Q.Eqv (sumTo (fun i => tm a i * tm b (n - i)) n * (a + b) * invSucc n)
        ((a * sumTo (fun i => tm a i * tm b (n - i)) n + b * sumTo (fun i => tm a i * tm b (n - i)) n) *
          invSucc n) by pring) ?_
    refine Q.eqv_trans' (Q.mul_respects (Q.eqv_symm' key) (Q.eqv_refl' _)) ?_
    pring

/-! ### Reindexing the triangle -/

theorem fubini (g : Nat → Nat → Q) : ∀ K,
    Q.Eqv (sumTo (fun n => sumTo (fun i => g i (n - i)) n) K) (sumTo (fun i => sumTo (g i) (K - i)) K)
  | 0 => Q.eqv_refl' _
  | K + 1 => by
    have h1 : Q.Eqv (sumTo (fun i => sumTo (g i) (K + 1 - i)) K)
        (sumTo (fun i => sumTo (g i) (K - i) + g i (K - i + 1)) K) :=
      sumTo_congr fun i hi => by rw [succ_sub_of_le hi]; exact Q.eqv_refl' _
    have h2 : Q.Eqv (sumTo (fun i => g i (K + 1 - i)) K) (sumTo (fun i => g i (K - i + 1)) K) :=
      sumTo_congr fun i hi => by rw [succ_sub_of_le hi]; exact Q.eqv_refl' _
    show Q.Eqv (sumTo (fun n => sumTo (fun i => g i (n - i)) n) K +
        (sumTo (fun i => g i (K + 1 - i)) K + g (K + 1) (K + 1 - (K + 1))))
      (sumTo (fun i => sumTo (g i) (K + 1 - i)) K + sumTo (g (K + 1)) (K + 1 - (K + 1)))
    rw [Nat.sub_self]
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.eqv_symm' (Q.eqv_trans' h1 (sumTo_add _ _ _))) (Q.eqv_refl' _))
    exact Q.eqv_trans' (Q.add_respects (fubini g K) (Q.add_respects h2 (Q.eqv_refl' _)))
      (Q.eqv_symm' (Q.add_assoc _ _ _))

/-! ### The Cauchy product -/

/-- `T_K(a+b) = Σ_{i ≤ K} (a^i/i!) T_{K−i}(b)`. -/
theorem tay_add_tri (a b : Q) (K : Nat) :
    Q.Eqv (tay (a + b) K) (sumTo (fun i => tm a i * tay b (K - i)) K) := by
  rw [tay_eq_sumTo]
  refine Q.eqv_trans' (sumTo_congr fun n _ => tm_add a b n) ?_
  refine Q.eqv_trans' (fubini (fun i j => tm a i * tm b j) K) ?_
  exact sumTo_congr fun i _ => by rw [tay_eq_sumTo b]; exact Q.eqv_symm' (mul_sumTo _ _ _)

/-- `T_K(a)T_K(b) − T_K(a+b) = Σ_{i ≤ K} (a^i/i!)(T_K(b) − T_{K−i}(b))`. -/
theorem tay_mul_sub (a b : Q) (K : Nat) :
    Q.Eqv (tay a K * tay b K - tay (a + b) K) (sumTo (fun i => tm a i * (tay b K - tay b (K - i))) K) := by
  have e1 : Q.Eqv (tay a K * tay b K) (sumTo (fun i => tm a i * tay b K) K) := by
    rw [tay_eq_sumTo a K]; exact sumTo_mul _ _ _
  refine Q.eqv_trans' (Q.add_respects e1 (Q.neg_respects (tay_add_tri a b K))) ?_
  refine Q.eqv_trans' (Q.eqv_symm' (sumTo_sub _ _ _)) ?_
  exact sumTo_congr fun i _ => by pring

/-! ### Bounds -/

/-- From `2M` on, the terms decrease. -/
theorem tm_anti {M k : Nat} (hk : 2 * M ≤ k) : ∀ d, Q.Le (tm (qn M) (k + d)) (tm (qn M) k)
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M _))
      (tm_half (M := M) (k := k + d) (le_succ_of_le' hk d))) (tm_anti hk d)

theorem abs_sub_le_add (x y : Q) : Q.Le (Q.abs (x - y)) (Q.abs x + Q.abs y) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.abs_neg y)))

theorem le_two_mul (c t : Q) (hc : Q.Le 0 c) (ht : Q.Le 0 t) : Q.Le (c * t) ((c + c) * t) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg hc ht)) (by pring)

/-- `2h − i = h + (h − i)` for `i ≤ h`. -/
theorem two_sub_eq {h i : Nat} (hi : i ≤ h) : 2 * h - i = h + (h - i) := by
  have w := TDLean.Factor.Pure.add_sub_of_le' hi
  generalize h - i = r at w ⊢
  subst w
  rw [show 2 * (i + r) = i + (i + r + r) by nring, add_sub_cancel_left']

/-- Each term of the product error is at most `2C · M^h/h!`, `K = 2h`, `h ≥ 2M`. -/
theorem prod_term_le {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    {h : Nat} (hh : 2 * M ≤ h) (i : Nat) (hi : i ≤ 2 * h) :
    Q.Le (Q.abs (tm a i * (tay b (2 * h) - tay b (2 * h - i)))) ((qn (Cbd M) + qn (Cbd M)) * tm (qn M) h) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _)) ?_
  cases Nat.decLe i h with
  | isTrue hih =>
    -- the bracket is a tail from `2h − i ≥ h`
    have hd := two_sub_eq hih
    have tail := tay_close hb (K := 2 * h - i) (L := 2 * h)
      (by rw [hd]; exact Nat.le_trans hh (Nat.le_add_right _ _)) (Nat.sub_le _ _)
    rw [hd] at tail ⊢
    have t2 := Q.le_trans tail (tm_anti hh (h - i))
    have t1 := Q.le_trans (abs_tm_le ha i) (Q.le_trans (tm_le_tay M i) (tay_le_Cbd M i))
    exact Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) t1 (Q.abs_nonneg _) t2)
      (le_two_mul _ _ (Q.ofNat_nonneg _) (tm_nonneg M h))
  | isFalse hih =>
    -- the factor is a tail term from `i > h`
    have w := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt (Nat.lt_of_not_le hih))
    generalize i - h = d at w
    subst w
    have t1 := Q.le_trans (abs_tm_le ha (h + d)) (tm_anti hh d)
    have t2 := Q.le_trans (abs_sub_le_add _ _)
      (Q.add_le_add (abs_tay_le_Cbd hb (2 * h)) (abs_tay_le_Cbd hb (2 * h - (h + d))))
    exact Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) t1 (Q.abs_nonneg _) t2) (Q.mul_comm _ _)

/-- `e₀(M, j)`: from `e ≥ e₀` on, the product error at degree `2(2M + 2e)` is below `1/(j+1)`. -/
def pe (M j : Nat) : Nat := Abd M * (2 * Cbd M) * (j + 1) * (4 * M + 5)

/-- The degree of the product estimate: `2(2M + 2e)`. -/
def pdeg (M e : Nat) : Nat := 2 * (2 * M + 2 * e)

/-- The exponent count: `A · W · (j+1) ≤ 2^{2e}` with `W = (4M + 4e + 1) · 2C`. -/
theorem pe_arith {M j e : Nat} (he : pe M j ≤ e) :
    Abd M * ((2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) * (j + 1)) ≤ 2 ^ (2 * e) := by
  unfold pe at he
  generalize hG : Abd M * (2 * Cbd M) * (j + 1) = G at he
  have h1 : G * (4 * M + 5) ≤ 2 ^ e := Nat.le_trans he (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h3 : 4 * M + 4 * e + 1 ≤ (4 * M + 5) * (e + 1) := by
    rw [show (4 * M + 5) * (e + 1) = 4 * M + 4 * e + 1 + (4 * M * e + e + 4) by nring]
    exact Nat.le_add_right _ _
  calc Abd M * ((2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) * (j + 1))
      = G * (4 * M + 4 * e + 1) := by rw [← hG]; nring
    _ ≤ G * ((4 * M + 5) * (e + 1)) := Nat.mul_le_mul_left G h3
    _ = (G * (4 * M + 5)) * (e + 1) := by nring
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * e) := by rw [show 2 * e = e + e by nring, TDLean.Factor.Pure.pow_add']

theorem le_pdeg {d e : Nat} (M : Nat) (h : d ≤ e) : d ≤ pdeg M e :=
  Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_left e (by decide : 0 < 2))
    (Nat.le_trans (Nat.le_add_left _ (2 * M)) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))

/-- **The Cauchy product estimate**: for `|a|, |b| ≤ M` and `e ≥ e₀(M, j)`, at `K = pdeg M e`,
`|T_K(a)T_K(b) − T_K(a+b)| ≤ 1/(j+1)`. -/
theorem tay_mul_close {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    {j e : Nat} (he : pe M j ≤ e) :
    Q.Le (Q.abs (tay a (pdeg M e) * tay b (pdeg M e) - tay (a + b) (pdeg M e))) (invSucc j) := by
  have hh : 2 * M ≤ 2 * M + 2 * e := Nat.le_add_right _ _
  unfold pdeg
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (tay_mul_sub a b _))) ?_
  have s := Q.le_trans (abs_sumTo_le _ _) (sumTo_const_le fun i hi => prod_term_le ha hb hh i hi)
  refine Q.le_trans (Q.le_of_le_of_eqv s (show Q.Eqv (qn (2 * (2 * M + 2 * e) + 1) *
      ((qn (Cbd M) + qn (Cbd M)) * tm (qn M) (2 * M + 2 * e)))
      (qn ((2 * (2 * M + 2 * e) + 1) * (2 * Cbd M)) * tm (qn M) (2 * M + 2 * e)) by pring)) ?_
  have hW1 : 1 ≤ (2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) * (j + 1) :=
    Nat.le_trans (by decide : 1 ≤ 1 * (1 * 1) * 1) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (by decide : 1 ≤ 2) (Q.ceilQ_pos _)))
      (Nat.succ_le_succ (Nat.zero_le j)))
  have pa := pe_arith he
  generalize hW : (2 * (2 * M + 2 * e) + 1) * (2 * Cbd M) = W at hW1 pa ⊢
  have w := TDLean.Factor.Pure.add_sub_of_le' hW1
  generalize W * (j + 1) - 1 = J at w
  have w' : J + 1 = W * (j + 1) := by rw [Nat.add_comm]; exact w
  have ht : Q.Le (tm (qn M) (2 * M + 2 * e)) (invSucc J) :=
    le_invSucc_of (tm_nonneg M _) (Q.ceilQ_pos _)
      (Q.le_trans (tm_pow_le (Nat.le_refl _) (2 * e)) (Q.le_ceil _)) (by rw [w']; exact pa)
  exact Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (tm_nonneg M _) ht)
    (Q.ofNat_mul_invSucc_le (by rw [w']; exact Nat.le_refl _))

/-! ### `exp (x + y) = exp x · exp y` -/

/-- `a − e = (a − b) + ((b − c) + ((c − d) + (d − e)))`. -/
theorem sub_split4 (a b c d e : Q) : Q.Eqv (a - e) ((a - b) + ((b - c) + ((c - d) + (d - e)))) := by pring

theorem quarter_eqv (X : Q) : Q.Eqv (X + (X + (X + X))) ((X + X) + (X + X)) := by pring

theorem idx_bound {C j m : Nat} (hC : 1 ≤ C) (hm : 16 * C * (j + 1) ≤ m) : 2 * j + 1 ≤ m := by
  have h1 := Nat.mul_le_mul_right (j + 1) (Nat.mul_le_mul_left 16 hC)
  rw [show 16 * 1 * (j + 1) = 2 * j + 1 + (14 * j + 15) by nring] at h1
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h1) hm

/-- **`exp (x + y) = exp x · exp y`**, by Bishop's criterion with `N j = 16C(j+1)`: through a
common degree the difference splits into a tail, a Lipschitz step, the Cauchy product estimate,
and two tails, each at most `1/(4j+4)`. -/
theorem R.exp_add (x y : R) : R.Eqv (R.exp (x + y)) (R.exp x * R.exp y) :=
  R.eqv_of_eventually _ _
    (fun j => 16 * Cbd (R.bound (x + y) + R.bound x + R.bound y) * (j + 1)) fun j m hm => by
    show Q.Le (Q.abs (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) (deg (R.bound (x + y)) m) -
      tay (x.seq (expIdx (R.bound x) (R.midx (R.bound (R.exp x) + R.bound (R.exp y)) m)))
        (deg (R.bound x) (R.midx (R.bound (R.exp x) + R.bound (R.exp y)) m)) *
      tay (y.seq (expIdx (R.bound y) (R.midx (R.bound (R.exp x) + R.bound (R.exp y)) m)))
        (deg (R.bound y) (R.midx (R.bound (R.exp x) + R.bound (R.exp y)) m)))) (invSucc j)
    have hm' : 16 * Cbd (R.bound (x + y) + R.bound x + R.bound y) * (j + 1) ≤ m := hm
    have hcm := R.le_midx m (Nat.le_trans (R.one_le_bound (R.exp x)) (Nat.le_add_right _ (R.bound (R.exp y))))
    generalize R.midx (R.bound (R.exp x) + R.bound (R.exp y)) m = c at hcm
    generalize hMdef : R.bound (x + y) + R.bound x + R.bound y = M' at hm'
    have b0 : R.bound (x + y) ≤ M' := by
      rw [← hMdef]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have b1 : R.bound x ≤ M' := by
      rw [← hMdef]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have b2 : R.bound y ≤ M' := by rw [← hMdef]; exact Nat.le_add_left _ _
    have b12 : R.bound x + R.bound y ≤ M' := by
      rw [← hMdef, Nat.add_assoc]; exact Nat.le_add_left _ _
    have hs := R.bound_spec (x + y) (expIdx (R.bound (x + y)) m)
    have hu := R.bound_spec x (expIdx (R.bound x) c)
    have hv := R.bound_spec y (expIdx (R.bound y) c)
    have up : ∀ {w : Q} {k : Nat}, k ≤ M' → Q.Le (Q.abs w) (qn k) → Q.Le (Q.abs w) (qn M') :=
      fun hk hw => Q.le_trans hw (Q.ofZ_le (Z.ofNat_le hk))
    have hs' := up b0 hs
    have hu' := up b1 hu
    have hv' := up b2 hv
    have huv : Q.Le (Q.abs (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c))) (qn M') :=
      Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add hu hv)
        (show Q.Eqv (qn (R.bound x) + qn (R.bound y)) (qn (R.bound x + R.bound y)) by pring))
        (Q.ofZ_le (Z.ofNat_le b12)))
    have hC : 1 ≤ Cbd M' := Q.ceilQ_pos _
    generalize hCdef : Cbd M' = C at hC hm'
    -- the common degree
    have he1 : pe M' (2 * (2 * j + 1) + 1) ≤
        pe M' (2 * (2 * j + 1) + 1) + deg (R.bound (x + y)) m + deg (R.bound x) c + deg (R.bound y) c :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    have hK0 : deg (R.bound (x + y)) m ≤ pdeg M'
        (pe M' (2 * (2 * j + 1) + 1) + deg (R.bound (x + y)) m + deg (R.bound x) c + deg (R.bound y) c) :=
      le_pdeg M' (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
    have hK1 : deg (R.bound x) c ≤ pdeg M'
        (pe M' (2 * (2 * j + 1) + 1) + deg (R.bound (x + y)) m + deg (R.bound x) c + deg (R.bound y) c) :=
      le_pdeg M' (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have hK2 : deg (R.bound y) c ≤ pdeg M'
        (pe M' (2 * (2 * j + 1) + 1) + deg (R.bound (x + y)) m + deg (R.bound x) c + deg (R.bound y) c) :=
      le_pdeg M' (Nat.le_add_left _ _)
    -- (3) the Cauchy product, at the common degree `L`
    have p3 := Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (tay_mul_close hu' hv' he1)
    generalize pdeg M' (pe M' (2 * (2 * j + 1) + 1) + deg (R.bound (x + y)) m + deg (R.bound x) c +
      deg (R.bound y) c) = L at hK0 hK1 hK2 p3
    -- index arithmetic
    have hj := idx_bound hC hm'
    have h41 : 2 * (2 * j + 1) + 1 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hj)
    have h4 : 4 * C * (2 * (2 * j + 1) + 1 + 1) ≤ m + 1 := by
      rw [show 4 * C * (2 * (2 * j + 1) + 1 + 1) = 16 * C * (j + 1) by nring]
      exact Nat.le_succ_of_le hm'
    have h2 : 2 * C * (2 * (2 * j + 1) + 1 + 1) ≤ m + 1 := by
      rw [show 2 * C * (2 * (2 * j + 1) + 1 + 1) = 8 * C * (j + 1) by nring]
      refine Nat.le_succ_of_le (Nat.le_trans ?_ hm')
      exact Nat.mul_le_mul_right (j + 1) (Nat.mul_le_mul_right C (by decide : 8 ≤ 16))
    have hr := le_expIdx (R.bound (x + y)) m
    have hp1 := le_expIdx (R.bound x) c
    have hp2 := le_expIdx (R.bound y) c
    have hc2 : m ≤ 2 * c + 1 := Nat.le_trans hcm (RE.le_two_succ c)
    -- (1) tail of the left side
    have p1 := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hs (le_deg _ m) hK0)) (tm_deg_le _ m)) (Q.invSucc_anti h41)
    -- (2) Lipschitz: `s ≈ u + v`
    have i1 : m ≤ 2 * expIdx (R.bound (x + y)) m + 1 := Nat.le_trans hr (RE.le_two_succ _)
    have bx := Q.le_trans (x.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound x) c))
      (Q.add_le_add (Q.invSucc_anti i1) (Q.invSucc_anti (Nat.le_trans hcm hp1)))
    have by' := Q.le_trans (y.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound y) c))
      (Q.add_le_add (Q.invSucc_anti i1) (Q.invSucc_anti (Nat.le_trans hcm hp2)))
    have hsd : Q.Le (Q.abs ((x + y).seq (expIdx (R.bound (x + y)) m) -
        (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c)))) (R.err4 m) :=
      Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _)))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add bx by'))
    have t2 := tay_lip hs' huv L
    rw [hCdef] at t2
    have p2 := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.abs_nonneg _) hsd)) (Q.le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have p2' := Q.le_trans p2 (Q.ofNat_mul_invSucc_le h4)
    -- (4) the two right-hand tails
    have aC := abs_tay_le_Cbd hu' L
    have dC := abs_tay_le_Cbd hv' (deg (R.bound y) c)
    rw [hCdef] at aC dC
    have tv := Q.le_trans (Q.le_trans (tay_close hv (le_deg _ c) hK2) (tm_deg_le _ c)) (Q.invSucc_anti hc2)
    have tu := Q.le_trans (Q.le_trans (tay_close hu (le_deg _ c) hK1) (tm_deg_le _ c)) (Q.invSucc_anti hc2)
    have q1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) aC (Q.abs_nonneg _) tv)
    have q2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) dC (Q.abs_nonneg _) tu)
    have p4 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.mul_sub_mul
        (tay (x.seq (expIdx (R.bound x) c)) L) (tay (y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) (deg (R.bound x) c))
        (tay (y.seq (expIdx (R.bound y) c)) (deg (R.bound y) c)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add q1 q2))
    have p4' := Q.le_trans (Q.le_of_le_of_eqv p4
      (show Q.Eqv (qn C * invSucc m + qn C * invSucc m) (qn (2 * C) * invSucc m) by pring))
      (Q.ofNat_mul_invSucc_le h2)
    -- assemble: four pieces, each `≤ 1/(4j+4)`
    have tri := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (sub_split4
        (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) (deg (R.bound (x + y)) m))
        (tay ((x + y).seq (expIdx (R.bound (x + y)) m)) L)
        (tay (x.seq (expIdx (R.bound x) c) + y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) L * tay (y.seq (expIdx (R.bound y) c)) L)
        (tay (x.seq (expIdx (R.bound x) c)) (deg (R.bound x) c) *
          tay (y.seq (expIdx (R.bound y) c)) (deg (R.bound y) c)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))))
    exact Q.le_of_le_of_eqv
      (Q.le_trans tri (Q.add_le_add p1 (Q.add_le_add p2' (Q.add_le_add p3 p4'))))
      (Q.eqv_trans' (quarter_eqv _)
        (Q.eqv_trans' (Q.add_respects (Q.invSucc_double _) (Q.invSucc_double _)) (Q.invSucc_double j)))

/-! ### Lower bounds, positivity, and `exp x · exp (−x) = 1` -/

theorem tm_nonneg_of {q : Q} (hq : Q.Le 0 q) : ∀ k, Q.Le 0 (tm q k)
  | 0 => Q.one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg_of hq k) hq) (Q.invSucc_nonneg k)

/-- For `q ≥ 0`, `T_K(q) ≥ 1`. -/
theorem one_le_tay {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le 1 (tay q K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (one_le_tay hq K) (Q.le_add_of_nonneg_right (tm_nonneg_of hq _))

theorem tm_respects {q q' : Q} (h : Q.Eqv q q') : ∀ k, Q.Eqv (tm q k) (tm q' k)
  | 0 => Q.eqv_refl' _
  | k + 1 => Q.mul_respects (Q.mul_respects (tm_respects h k) h) (Q.eqv_refl' _)

theorem tay_respects {q q' : Q} (h : Q.Eqv q q') : ∀ K, Q.Eqv (tay q K) (tay q' K)
  | 0 => Q.eqv_refl' _
  | K + 1 => Q.add_respects (tay_respects h K) (tm_respects h _)

theorem neg_nonneg_of_not {q : Q} (h : ¬ Q.Le 0 q) : Q.Le 0 (-q) :=
  Z.le_respects (by pring) (by pring) (Z.le_of_lt' (Q.lt_of_not_le h)) |> fun h' =>
    Z.le_of_sum (X := 0 * q.den) (Y := -q.num * 1) (A := q.num * 1) (B := 0 * q.den) h' (by pring)

theorem abs_neg_le {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) : Q.Le (Q.abs (-q)) (qn M) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg q)) hq

/-- `1 ≤ w ≤ C` and `t · w ≥ 1/2` give `t ≥ 1/(2C+1)`. -/
theorem lower_of_mul {t w : Q} {C : Nat} (hw : Q.Le 1 w) (hwC : Q.Le w (qn C))
    (hP : Q.Le (invSucc 1) (t * w)) : Q.Le (invSucc (2 * C)) t := by
  have hw0 : Q.Le 0 w := Q.le_trans Q.one_nonneg hw
  match Q.decLe 0 t with
  | isFalse ht =>
    exfalso
    have h1 : Z.Lt t.num 0 := Z.lt_respects (by pring) (by pring) (Q.lt_of_not_le ht)
    have hwn : Z.Lt 0 w.num :=
      Z.lt_of_lt_of_le (Z.lt_respects (Z.eqv_refl 0) (show Z.Eqv w.den (1 * w.den) by pring) w.pos)
        (Z.le_respects (Z.eqv_refl _) (show Z.Eqv (w.num * 1) w.num by pring) hw)
    have hn : Q.Lt (t * w) 0 :=
      Z.lt_respects (by pring) (by pring) (Z.mul_lt_mul_pos_right h1 hwn)
    exact Q.lt_irrefl _ (Q.lt_trans (Q.lt_of_lt_of_le (Q.invSucc_pos 1) hP) hn)
  | isTrue ht =>
    have h2 := Q.le_trans hP (Q.mul_le_mul ht (Q.le_refl t) hw0 hwC)
    exact Z.le_of_sum (Z.add_le_add h2 (Q.num_nonneg_of_le ht)) (by pring)

/-- **At the product degree, `T_K(q) ≥ 1/(2C+1)`** for `|q| ≤ M`. -/
theorem tay_lower {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) {e : Nat} (he : pe M 1 ≤ e) :
    Q.Le (invSucc (2 * Cbd M)) (tay q (pdeg M e)) :=
  match Q.decLe 0 q with
  | isTrue h => Q.le_trans (Q.invSucc_le_one _) (one_le_tay h _)
  | isFalse h => by
    have hn := neg_nonneg_of_not h
    have pc := tay_mul_close hq (abs_neg_le hq) he
    have hz : Q.Eqv (tay (q + -q) (pdeg M e)) 1 :=
      Q.eqv_trans' (tay_respects (Q.add_neg_self q) _) (tay_zero _)
    have s := Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) pc)
    have s' : Q.Le (invSucc 1 + invSucc 1) (tay q (pdeg M e) * tay (-q) (pdeg M e) + invSucc 1) :=
      Q.le_of_eqv_of_le (Q.eqv_trans' hz (by pring)) s
    exact lower_of_mul (one_le_tay hn _)
      (Q.le_trans (Q.le_abs_self _) (abs_tay_le_Cbd (abs_neg_le hq) _))
      (Q.le_of_add_le_add_right s')

/-- **`exp x` is bounded below**: `(exp x)ₘ ≥ 1/(4C+2)` from `m = 2C` on, `C = Cbd (bound x)`. -/
def R.expPosBound (x : R) : R.PosBound (R.exp x) where
  K := 2 * Cbd (R.bound x)
  c := 2 * (2 * Cbd (R.bound x)) + 1
  bound m hm := by
    show Q.Le _ (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hL : deg (R.bound x) m ≤ pdeg (R.bound x) (pe (R.bound x) 1 + deg (R.bound x) m) :=
      le_pdeg _ (Nat.le_add_left _ _)
    have low := tay_lower hu (Nat.le_add_right (pe (R.bound x) 1) (deg (R.bound x) m))
    have tail := Q.le_trans (Q.le_trans (tay_close hu (le_deg _ m) hL) (tm_deg_le _ m))
      (Q.invSucc_anti (i := 2 * (2 * Cbd (R.bound x)) + 1) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm)))
    exact Q.le_of_add_le_add_right (Q.le_trans (Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.invSucc_double _)) low) (Q.le_add_of_abs_sub_le tail))

theorem invSucc_lt {c n : Nat} (h : c < n) : Q.Lt (invSucc n) (invSucc c) :=
  Z.lt_respects (by pring) (by pring)
    (show Z.Lt (Z.ofNat (c + 1)) (Z.ofNat (n + 1)) from by
      show c + 1 + 0 < n + 1 + 0
      exact Nat.succ_lt_succ h)

/-- A lower bound gives a positivity witness, at index `K + c + 1`. -/
def R.PosBound.toPos {x : R} (hx : R.PosBound x) : R.Pos x where
  n := hx.K + hx.c + 1
  witness := Q.lt_of_lt_of_le (invSucc_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _)))
    (hx.bound _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))

/-- **`exp x > 0`**, with its witness. -/
def R.exp_pos (x : R) : R.Pos (R.exp x) := (R.expPosBound x).toPos

/-- **`exp x · exp (−x) = 1`**. -/
theorem R.exp_mul_exp_neg (x : R) : R.Eqv (R.exp x * R.exp (-x)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add x (-x))) (R.eqv_trans (R.exp_respects (R.add_neg x)) R.exp_zero)

end TDLean.PureReal
