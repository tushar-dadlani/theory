/-
  TDLean.Constructive.Pyth -- `sin² x + cos² x = 1`.

  With the weights `re n = Re(iⁿ)` and `im n = Im(iⁿ)`, `cosT q K = Σ_{n ≤ 2K+1} re n · qⁿ/n!` and
  `sinT q K = Σ_{n ≤ 2K+1} im n · qⁿ/n!`. The coefficient of `qⁿ` in `C² + S²`, by
  `re i re j + im i im j = re(i+j) (−1)ʲ` (sixteen residue cases), is
  `re n · Σⱼ (q^{n−j}/(n−j)!)((−q)ʲ/j!) = re n · (q + (−q))ⁿ/n!`, which is `0` for `n ≥ 1`
  (the binomial `tm_add`). So the triangle part of `C² + S²` is exactly `1`, and the rest is the
  product error of `exp(x + y)`, for any coefficients dominated by `Mⁿ/n!`. On the reals, `sin x`
  and `cos x` read `x` at the same index, and `RE.approx` reduces the identity to one reading.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Trig
import TDLean.Constructive.RAlg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The weights `Re(iⁿ)`, `Im(iⁿ)` -/

def reR : Nat → Q
  | 0 => 1
  | 2 => -1
  | _ => 0

def imR : Nat → Q
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- `Re(iⁿ)`. -/
def re (n : Nat) : Q := reR (n % 4)
/-- `Im(iⁿ)`. -/
def im (n : Nat) : Q := imR (n % 4)
/-- `(−1)ⁿ`. -/
def sg (n : Nat) : Q := if n % 2 = 0 then 1 else -1

/-- **The coefficient identity** `Re(iⁱ)Re(iʲ) + Im(iⁱ)Im(iʲ) = Re(i^{i+j}) (−1)ʲ`. -/
theorem re_im_mul (i j : Nat) : Eqv (re i * re j + im i * im j) (re (i + j) * sg j) := by
  unfold re im sg
  have hij : (i + j) % 4 = (i % 4 + j % 4) % 4 := Nat.add_mod _ _ _
  have hj2 : j % 2 = j % 4 % 2 := by omega
  rw [hij, hj2]
  have hi : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = a at hi ⊢
  generalize j % 4 = b at hj ⊢
  match a, b, hi, hj with
  | 0, 0, _, _ => unfold Eqv; decide
  | 0, 1, _, _ => unfold Eqv; decide
  | 0, 2, _, _ => unfold Eqv; decide
  | 0, 3, _, _ => unfold Eqv; decide
  | 1, 0, _, _ => unfold Eqv; decide
  | 1, 1, _, _ => unfold Eqv; decide
  | 1, 2, _, _ => unfold Eqv; decide
  | 1, 3, _, _ => unfold Eqv; decide
  | 2, 0, _, _ => unfold Eqv; decide
  | 2, 1, _, _ => unfold Eqv; decide
  | 2, 2, _, _ => unfold Eqv; decide
  | 2, 3, _, _ => unfold Eqv; decide
  | 3, 0, _, _ => unfold Eqv; decide
  | 3, 1, _, _ => unfold Eqv; decide
  | 3, 2, _, _ => unfold Eqv; decide
  | 3, 3, _, _ => unfold Eqv; decide

theorem mod4_even (k : Nat) : (2 * k) % 4 = 2 * (k % 2) := by omega
theorem mod4_odd (k : Nat) : (2 * k + 1) % 4 = 2 * (k % 2) + 1 := by omega

theorem k2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by omega

theorem neg_one_mul (t : Q) : Eqv (-1 * t) (-t) := by
  unfold Eqv; simp only [mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring

theorem zero_mul_q (t : Q) : Eqv (0 * t) 0 :=
  eqv_zero_of_num (by change (0 : Int) * t.num = 0; rw [Int.zero_mul])

theorem re_even (k : Nat) (t : Q) : Eqv (re (2 * k) * t) (sgn k t) := by
  unfold re sgn; rw [mod4_even]
  rcases k2_cases k with h | h
  · rw [h, if_pos rfl]; exact one_mul' t
  · rw [h, if_neg (by decide)]; exact neg_one_mul t

theorem re_odd (k : Nat) (t : Q) : Eqv (re (2 * k + 1) * t) 0 := by
  unfold re; rw [mod4_odd]
  rcases k2_cases k with h | h <;> rw [h] <;> exact zero_mul_q t

theorem im_even (k : Nat) (t : Q) : Eqv (im (2 * k) * t) 0 := by
  unfold im; rw [mod4_even]
  rcases k2_cases k with h | h <;> rw [h] <;> exact zero_mul_q t

theorem im_odd (k : Nat) (t : Q) : Eqv (im (2 * k + 1) * t) (sgn k t) := by
  unfold im sgn; rw [mod4_odd]
  rcases k2_cases k with h | h
  · rw [h, if_pos rfl]; exact one_mul' t
  · rw [h, if_neg (by decide)]; exact neg_one_mul t

theorem add0 (a : Q) : Eqv (a + 0) a := add_zero' a 0 rfl

/-! ## `cosT`, `sinT` as weighted sums of the `exp` terms -/

theorem cosT_sum (q : Q) : ∀ K, Eqv (cosT q K) (sumTo (fun n => re n * tm q n) (2 * K + 1))
  | 0 => Q.eqv_symm (Q.eqv_trans (Q.add_respects (re_even 0 (tm q 0)) (re_odd 0 (tm q 1)))
      (add0 _))
  | K + 1 => by
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by iring]
    change Eqv (cosT q K + sgn (K + 1) (tm q (2 * (K + 1))))
      ((sumTo _ (2 * K + 1) + re (2 * K + 1 + 1) * tm q (2 * K + 1 + 1)) +
        re (2 * K + 1 + 1 + 1) * tm q (2 * K + 1 + 1 + 1))
    rw [show 2 * K + 1 + 1 = 2 * (K + 1) by iring]
    exact Q.eqv_symm (Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (re_odd (K + 1) _))
      (Q.eqv_trans (add0 _) (Q.add_respects (Q.eqv_symm (cosT_sum q K)) (re_even (K + 1) _))))

theorem sinT_sum (q : Q) : ∀ K, Eqv (sinT q K) (sumTo (fun n => im n * tm q n) (2 * K + 1))
  | 0 => Q.eqv_symm (Q.eqv_trans (Q.add_respects (im_even 0 (tm q 0)) (im_odd 0 (tm q 1)))
      (Q.eqv_trans (zero_add_eqv _ _ rfl) (Q.eqv_refl _)))
  | K + 1 => by
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by iring]
    change Eqv (sinT q K + sgn (K + 1) (tm q (2 * (K + 1) + 1)))
      ((sumTo _ (2 * K + 1) + im (2 * K + 1 + 1) * tm q (2 * K + 1 + 1)) +
        im (2 * K + 1 + 1 + 1) * tm q (2 * K + 1 + 1 + 1))
    rw [show 2 * K + 1 + 1 = 2 * (K + 1) by iring]
    exact Q.eqv_symm (Q.eqv_trans (Q.add_respects (Q.add_respects (Q.eqv_refl _)
      (im_even (K + 1) _)) (im_odd (K + 1) _)) (Q.add_respects (Q.eqv_trans (add0 _)
        (Q.eqv_symm (sinT_sum q K))) (Q.eqv_refl _)))

/-! ## The triangle part of `C² + S²` is `1` -/

theorem tm_neg_sg (q : Q) (j : Nat) : Eqv (sg j * tm q j) (tm (-q) j) := by
  rcases k2_cases j with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    unfold sg; rw [if_pos h]
    exact Q.eqv_trans (one_mul' _) (Q.eqv_symm (tm_neg q k).1)
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    unfold sg; rw [if_neg (by omega)]
    exact Q.eqv_trans (neg_one_mul _) (Q.eqv_symm (tm_neg q k).2)

theorem mul0 (a : Q) : Eqv (a * 0) 0 :=
  eqv_zero_of_num (by change a.num * (0 : Int) = 0; rw [Int.mul_zero])

theorem sumTo_re_tm0 : ∀ N, Eqv (sumTo (fun n => re n * tm 0 n) N) 1
  | 0 => re_even 0 _
  | N + 1 => Q.eqv_trans (Q.add_respects (sumTo_re_tm0 N)
      (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (tm_zero N)) (mul0 _))) (add0 _)

theorem pt_alg (a b c d t u : Q) :
    Eqv (a * t * (b * u) + c * t * (d * u)) ((a * b + c * d) * (t * u)) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem pt_alg2 (r s t u : Q) : Eqv ((r * s) * (t * u)) (r * (t * (s * u))) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- The `n`-th diagonal of `C² + S²`: `re n · (q + (−q))ⁿ/n!`. -/
theorem diag_eqv (q : Q) (n : Nat) :
    Eqv (sumTo (fun i => re i * tm q i * (re (n - i) * tm q (n - i)) +
        im i * tm q i * (im (n - i) * tm q (n - i))) n) (re n * tm 0 n) := by
  refine Q.eqv_trans (sumTo_congr (g := fun i => re n * (tm q i * tm (-q) (n - i)))
    fun i hi => ?_) ?_
  · refine Q.eqv_trans (pt_alg _ _ _ _ _ _) (Q.eqv_trans (Q.mul_respects (re_im_mul i (n - i))
      (Q.eqv_refl _)) ?_)
    rw [show i + (n - i) = n by omega]
    exact Q.eqv_trans (pt_alg2 _ _ _ _) (Q.mul_respects (Q.eqv_refl _)
      (Q.mul_respects (Q.eqv_refl _) (tm_neg_sg q (n - i))))
  · refine Q.eqv_trans (Q.eqv_symm (mul_sumTo _ _ n)) (Q.mul_respects (Q.eqv_refl _) ?_)
    exact Q.eqv_trans (Q.eqv_symm (tm_add q (-q) n)) (tm_respects (add_neg_self q) n)

/-- **The triangle part of `C² + S²` is `1`.** -/
theorem tri_eq_one (q : Q) (N : Nat) :
    Eqv (sumTo (fun n => sumTo (fun i => re i * tm q i * (re (n - i) * tm q (n - i)) +
        im i * tm q i * (im (n - i) * tm q (n - i))) n) N) 1 :=
  Q.eqv_trans (sumTo_congr fun n _ => diag_eqv q n) (sumTo_re_tm0 N)

/-! ## The product error, for coefficients dominated by `Mⁿ/n!` -/

section Dom
variable {y : Nat → Q} {M : Nat}

theorem dom_abs_sub_le (hy : ∀ j, Le (abs (y j)) (tm (mq M) j)) (m : Nat) :
    ∀ d, Le (abs (sumTo y (m + d) - sumTo y m) + tay (mq M) m) (tay (mq M) (m + d))
  | 0 => le_of_le_of_eqv (Q.add_le_add (abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _))
      (Q.zero_add' _)
  | d + 1 => by
    change Le (abs ((sumTo y (m + d) + y (m + d + 1)) - sumTo y m) + tay (mq M) m)
      (tay (mq M) (m + d) + tm (mq M) (m + d + 1))
    have s1 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (add_sgn_sub (sumTo y (m + d))
      (sumTo y m) (y (m + d + 1))))) (Q.abs_add_le _ _)
    exact Q.le_trans (le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (Q.swap3 _ _ _))
      (Q.add_le_add (dom_abs_sub_le hy m d) (hy _))

theorem dom_close (hy : ∀ j, Le (abs (y j)) (tm (mq M) j)) {m L : Nat} (hm : 2 * M ≤ m)
    (hmL : m ≤ L) : Le (abs (sumTo y L - sumTo y m)) (tm (mq M) m) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = m + d := ⟨L - m, by omega⟩
  have a := dom_abs_sub_le hy m d
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M (m + d))) (tay_tail hm d)
  exact le_of_add_le_add_right (le_of_le_of_eqv (Q.le_trans a b) (Q.add_comm _ _))

theorem dom_abs_le (hy : ∀ j, Le (abs (y j)) (tm (mq M) j)) (K : Nat) :
    Le (abs (sumTo y K)) (ofInt (Cbd M : Int)) := by
  refine Q.le_trans (abs_sumTo_le _ K) (Q.le_trans (sumTo_le fun i _ => hy i) ?_)
  rw [← tay_eq_sumTo]; exact tay_le_Cbd M K

end Dom

theorem dom_mul_sub (x y : Nat → Q) (K : Nat) :
    Eqv (sumTo x K * sumTo y K - sumTo (fun n => sumTo (fun i => x i * y (n - i)) n) K)
      (sumTo (fun i => x i * (sumTo y K - sumTo y (K - i))) K) := by
  have e1 : Eqv (sumTo x K * sumTo y K) (sumTo (fun i => x i * sumTo y K) K) := sumTo_mul _ _ _
  have e2 : Eqv (sumTo (fun n => sumTo (fun i => x i * y (n - i)) n) K)
      (sumTo (fun i => x i * sumTo y (K - i)) K) :=
    Q.eqv_trans (fubini (fun i j => x i * y j) K)
      (sumTo_congr fun i _ => Q.eqv_symm (mul_sumTo _ _ _))
  refine Q.eqv_trans (Q.add_respects e1 (Q.neg_respects e2)) ?_
  refine Q.eqv_trans (Q.eqv_symm (sumTo_sub _ _ _)) ?_
  exact sumTo_congr fun i _ => mul_sub' _ _ _

theorem dom_term_le {x y : Nat → Q} {M : Nat} (hx : ∀ i, Le (abs (x i)) (tm (mq M) i))
    (hy : ∀ j, Le (abs (y j)) (tm (mq M) j)) {h K : Nat} (hh : 2 * M ≤ h) (hK : 2 * h ≤ K)
    (i : Nat) (hi : i ≤ K) :
    Le (abs (x i * (sumTo y K - sumTo y (K - i))))
      ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) h) := by
  refine le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _)) ?_
  cases Nat.decLe i h with
  | isTrue hih =>
    obtain ⟨d, hd⟩ : ∃ d, K - i = h + d := ⟨K - i - h, by omega⟩
    have tail := dom_close hy (m := K - i) (L := K) (by omega) (by omega)
    rw [hd] at tail
    have t2 := Q.le_trans tail (tm_anti hh d)
    have t1 := Q.le_trans (hx i) (Q.le_trans (tm_le_tay M i) (tay_le_Cbd M i))
    rw [hd]
    exact Q.le_trans (Q.mul_le_mul (abs_nonneg _) t1 (abs_nonneg _) t2)
      (le_two_mul _ _ (ofInt_nonneg _) (tm_nonneg M h))
  | isFalse hih =>
    obtain ⟨d, rfl⟩ : ∃ d, i = h + d := ⟨i - h, by omega⟩
    have t1 := Q.le_trans (hx (h + d)) (tm_anti hh d)
    have t2 := Q.le_trans (abs_sub_le_add _ _) (Q.add_le_add (dom_abs_le hy K)
      (dom_abs_le hy (K - (h + d))))
    exact le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) t1 (abs_nonneg _) t2) (Q.mul_comm _ _)

/-- **The product error**: `|Σx · Σy − Σ_{n} Σ_{i ≤ n} xᵢ y_{n−i}| ≤ (K+1) · 2C · M^h/h!`. -/
theorem dom_prod_err {x y : Nat → Q} {M : Nat} (hx : ∀ i, Le (abs (x i)) (tm (mq M) i))
    (hy : ∀ j, Le (abs (y j)) (tm (mq M) j)) {h K : Nat} (hh : 2 * M ≤ h) (hK : 2 * h ≤ K) :
    Le (abs (sumTo x K * sumTo y K - sumTo (fun n => sumTo (fun i => x i * y (n - i)) n) K))
      (ofInt ((K + 1 : Nat) : Int) * ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) h)) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_respects (dom_mul_sub x y K)))
    (Q.le_trans (abs_sumTo_le _ K) (sumTo_const_le fun i hi => dom_term_le hx hy hh hK i hi))

/-! ## `cosT² + sinT² ≈ 1` on the rationals -/

theorem abs_reR_le : ∀ a, a < 4 → Le (abs (reR a)) 1
  | 0, _ => by unfold Le; decide
  | 1, _ => by unfold Le; decide
  | 2, _ => by unfold Le; decide
  | 3, _ => by unfold Le; decide
  | _ + 4, h => absurd h (by omega)

theorem abs_imR_le : ∀ a, a < 4 → Le (abs (imR a)) 1
  | 0, _ => by unfold Le; decide
  | 1, _ => by unfold Le; decide
  | 2, _ => by unfold Le; decide
  | 3, _ => by unfold Le; decide
  | _ + 4, h => absurd h (by omega)

theorem weighted_le {w t : Q} {M : Nat} {n : Nat} (hw : Le (abs w) 1)
    (ht : Le (abs t) (tm (mq M) n)) : Le (abs (w * t)) (tm (mq M) n) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _)) (le_of_le_of_eqv
    (Q.mul_le_mul (abs_nonneg _) hw (abs_nonneg _) ht) (one_mul' _))

theorem pyth_rearr (c s P1 P2 T1 T2 : Q) (h1 : Eqv (c * c) P1) (h2 : Eqv (s * s) P2) :
    Eqv (c * c + s * s - 1) ((P1 - T1) + ((P2 - T2) + ((T1 + T2) - 1))) := by
  refine Q.eqv_trans (Q.add_respects (Q.add_respects h1 h2) (Q.eqv_refl _)) ?_
  generalize (1 : Q) = o
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Q.neg, Int.natCast_mul]; iring

/-- **`cosT² + sinT² = 1` up to the product errors**, for `2M ≤ h`, `2h ≤ 2K + 1`. -/
theorem pyth_rat {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {h K : Nat} (hh : 2 * M ≤ h)
    (hK : 2 * h ≤ 2 * K + 1) :
    Le (abs (cosT q K * cosT q K + sinT q K * sinT q K - 1))
      (ofInt ((2 * K + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) h) +
        ofInt ((2 * K + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) h)) := by
  have hx : ∀ n, Le (abs (re n * tm q n)) (tm (mq M) n) := fun n =>
    weighted_le (abs_reR_le _ (Nat.mod_lt _ (by decide))) (abs_tm_le hq n)
  have hy : ∀ n, Le (abs (im n * tm q n)) (tm (mq M) n) := fun n =>
    weighted_le (abs_imR_le _ (Nat.mod_lt _ (by decide))) (abs_tm_le hq n)
  have E1 := dom_prod_err hx hx hh hK
  have E2 := dom_prod_err hy hy hh hK
  have eT : Eqv (sumTo (fun n => sumTo (fun i => re i * tm q i * (re (n - i) * tm q (n - i))) n)
        (2 * K + 1) +
      sumTo (fun n => sumTo (fun i => im i * tm q i * (im (n - i) * tm q (n - i))) n)
        (2 * K + 1)) 1 :=
    Q.eqv_trans (Q.eqv_symm (sumTo_add _ _ _)) (Q.eqv_trans (sumTo_congr fun n _ =>
      Q.eqv_symm (sumTo_add _ _ _)) (tri_eq_one q _))
  have z : Le (abs ((sumTo (fun n => sumTo (fun i => re i * tm q i * (re (n - i) *
      tm q (n - i))) n) (2 * K + 1) + sumTo (fun n => sumTo (fun i => im i * tm q i *
        (im (n - i) * tm q (n - i))) n) (2 * K + 1)) - 1)) 0 :=
    le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_symm eT) (Q.eqv_refl _)))
      (abs_sub_self_le (Q.le_refl 0))
  have e0 := pyth_rearr (cosT q K) (sinT q K) _ _
    (sumTo (fun n => sumTo (fun i => re i * tm q i * (re (n - i) * tm q (n - i))) n) (2 * K + 1))
    (sumTo (fun n => sumTo (fun i => im i * tm q i * (im (n - i) * tm q (n - i))) n) (2 * K + 1))
    (Q.mul_respects (cosT_sum q K) (cosT_sum q K)) (Q.mul_respects (sinT_sum q K) (sinT_sum q K))
  refine le_of_eqv_of_le (Q.eqv_symm (abs_respects e0)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.le_trans (Q.add_le_add E1 (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add E2 z)))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (add0 _)))))

/-- The degree parameter for `|cosT² + sinT² − 1| ≤ 1/(j+1)`. -/
def pyE (M j : Nat) : Nat := Nat.log2 (Abd M * (2 * Cbd M) * (j + 1) * (8 * M + 12)) + 1

theorem pyE_arith {M j e : Nat} (he : pyE M j ≤ e) :
    Abd M * (2 * (2 * (2 * M + 2 * e) + 1 + 1) * (2 * Cbd M) * (j + 1)) ≤ 2 ^ (2 * e) := by
  generalize hG : Abd M * (2 * Cbd M) * (j + 1) = G
  have h1 : G * (8 * M + 12) < 2 ^ e := by
    have := @Nat.lt_log2_self (G * (8 * M + 12))
    unfold pyE at he; rw [hG] at he
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) he)
  have h2 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  have h3 : 8 * M + 8 * e + 4 ≤ (8 * M + 12) * (e + 1) := by
    have : (8 * M + 12) * (e + 1) = 8 * M * e + 8 * M + 12 * e + 12 := by iring
    omega
  calc Abd M * (2 * (2 * (2 * M + 2 * e) + 1 + 1) * (2 * Cbd M) * (j + 1))
      = G * (8 * M + 8 * e + 4) := by rw [← hG]; iring
    _ ≤ G * ((8 * M + 12) * (e + 1)) := Nat.mul_le_mul_left G h3
    _ = (G * (8 * M + 12)) * (e + 1) := by iring
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul (Nat.le_of_lt h1) h2
    _ = 2 ^ (2 * e) := by rw [← Nat.pow_add]; congr 1; omega

theorem two_err_W (K C : Nat) (t : Q) :
    Eqv (ofInt ((2 * K + 1 + 1 : Nat) : Int) * ((ofInt (C : Int) + ofInt (C : Int)) * t) +
        ofInt ((2 * K + 1 + 1 : Nat) : Int) * ((ofInt (C : Int) + ofInt (C : Int)) * t))
      (ofInt ((2 * (2 * K + 1 + 1) * (2 * C) : Nat) : Int) * t) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **`cosT² + sinT² ≈ 1` within `1/(j+1)`**, at the degree `K = 2M + 2e`, `e ≥ pyE M j`. -/
theorem pyth_small {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {j e : Nat} (he : pyE M j ≤ e) :
    Le (abs (cosT q (2 * M + 2 * e) * cosT q (2 * M + 2 * e) +
      sinT q (2 * M + 2 * e) * sinT q (2 * M + 2 * e) - 1)) (invSucc j) := by
  have p := pyth_rat hq (h := 2 * M + 2 * e) (K := 2 * M + 2 * e) (Nat.le_add_right _ _) (by omega)
  refine Q.le_trans (le_of_le_of_eqv p (two_err_W _ _ _)) ?_
  generalize hW : 2 * (2 * (2 * M + 2 * e) + 1 + 1) * (2 * Cbd M) = W
  have hW1 : 1 ≤ W * (j + 1) := by
    rw [← hW]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (ceilQ_pos _)))
      (Nat.succ_pos _)
  have ht : Le (tm (mq M) (2 * M + 2 * e)) (invSucc (W * (j + 1) - 1)) := by
    refine le_invSucc_of (tm_nonneg M _) (ceilQ_pos _)
      (Q.le_trans (tm_pow_le (Nat.le_refl _) (2 * e)) (Q.le_ceil _)) ?_
    have := pyE_arith he
    rw [hW] at this
    rw [Nat.sub_add_cancel hW1]
    exact this
  exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (tm_nonneg M _) ht)
    (ofInt_mul_invSucc_le (by omega))

/-! ## `sin² x + cos² x = 1` on the reals -/

theorem abs_cosT_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    Le (abs (cosT q K)) (ofInt (Cbd M : Int)) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_respects (cosT_sum q K))) (dom_abs_le (fun n =>
    weighted_le (abs_reR_le _ (Nat.mod_lt _ (by decide))) (abs_tm_le hq n)) _)

theorem abs_sinT_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    Le (abs (sinT q K)) (ofInt (Cbd M : Int)) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_respects (sinT_sum q K))) (dom_abs_le (fun n =>
    weighted_le (abs_imR_le _ (Nat.mod_lt _ (by decide))) (abs_tm_le hq n)) _)

theorem sq_sub_eqv (a b : Q) : Eqv (a * a - b * b) ((a - b) * (a + b)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

/-- `|a² − b²| ≤ t (C + C)` from `|a − b| ≤ t`, `|a|, |b| ≤ C`. -/
theorem sq_sub_le {a b t : Q} {C : Nat} (h : Le (abs (a - b)) t) (ha : Le (abs a) (ofInt (C : Int)))
    (hb : Le (abs b) (ofInt (C : Int))) :
    Le (abs (a * a - b * b)) (t * (ofInt (C : Int) + ofInt (C : Int))) :=
  le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (sq_sub_eqv a b)) (abs_mul _ _)))
    (Q.mul_le_mul (abs_nonneg _) h (abs_nonneg _) (Q.le_trans (Q.abs_add_le _ _)
      (Q.add_le_add ha hb)))

theorem pyth_split (s c S C : Q) :
    Eqv (s * s + c * c - 1) ((s * s - S * S) + ((c * c - C * C) + ((C * C + S * S) - 1))) := by
  generalize (1 : Q) = o
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

/-- The expression `v₀² + v₁²`. -/
def pythE : RE := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))

/-- **`sin² x + cos² x = 1`**, by Bishop's criterion: at index `m`, `RE.approx` reduces the
  expression to one reading `sinT(u)_K² + cosT(u)_K²`; two tails move it to the degree
  `L = 2M + 2e` of `pyth_small`. -/
theorem R.pyth (x : R) : R.Eqv (R.sin x * R.sin x + R.cos x * R.cos x) (R.ofQ 1) :=
  R.eqv_of_eventually _ _ (fun j => (pythE.err (RE.envB [R.sin x, R.cos x]) +
    4 * Cbd (R.bound x) + 1) * (j + 1)) fun j m hm => by
    dsimp only at hm
    have ap := RE.approx (RE.env_bound [R.sin x, R.cos x]) pythE m
    change Q.Le (Q.abs ((R.sin x * R.sin x + R.cos x * R.cos x).seq m -
      (sinT (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) *
          sinT (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) +
        cosT (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) *
          cosT (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))))
      (ofInt ((pythE.err (RE.envB [R.sin x, R.cos x]) : Nat) : Int) * invSucc m) at ap
    change Q.Le (Q.abs ((R.sin x * R.sin x + R.cos x * R.cos x).seq m - 1)) (invSucc j)
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    generalize x.seq (expIdx (R.bound x) m) = u at hu ap
    generalize hMd : R.bound x = M at hu ap hm ⊢
    generalize (R.sin x * R.sin x + R.cos x * R.cos x).seq m = X at ap ⊢
    generalize pythE.err (RE.envB [R.sin x, R.cos x]) = E at ap hm
    -- the far degree `L = 2M + 2e`, with `e = pyE M m + deg M m`
    have hL : deg M m ≤ 2 * M + 2 * (pyE M m + deg M m) := by omega
    have ts := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (sin_tail hu (le_deg M m) hL)) (tm_deg_le M m)) (invSucc_anti (show m ≤ 2 * m + 1 by omega))
    have tc := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (cos_tail hu (le_deg M m) hL)) (tm_deg_le M m)) (invSucc_anti (show m ≤ 2 * m + 1 by omega))
    have qs := sq_sub_le ts (abs_sinT_le hu _) (abs_sinT_le hu _)
    have qc := sq_sub_le tc (abs_cosT_le hu _) (abs_cosT_le hu _)
    have py := pyth_small hu (j := m) (e := pyE M m + deg M m) (by omega)
    have key := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (pyth_split
      (sinT u (deg M m)) (cosT u (deg M m)) (sinT u (2 * M + 2 * (pyE M m + deg M m)))
      (cosT u (2 * M + 2 * (pyE M m + deg M m))))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add qs (Q.le_trans (Q.abs_add_le _ _)
        (Q.add_le_add qc py))))
    have tri := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split X
      (sinT u (deg M m) * sinT u (deg M m) + cosT u (deg M m) * cosT u (deg M m)) 1)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ap key))
    refine Q.le_trans tri (Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le
      (S := E + 4 * Cbd M + 1) (p := m) (m := j) (by omega)))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring)

end TDLean.Constructive
