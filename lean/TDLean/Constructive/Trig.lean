/-
  TDLean.Constructive.Trig -- `sin` and `cos` on the constructive reals.

  The Taylor sums `cosT q K = Σ_{k ≤ K} (−1)^k q^{2k}/(2k)!` and
  `sinT q K = Σ_{k ≤ K} (−1)^k q^{2k+1}/(2k+1)!` are built from the terms `tm q n = q^n/n!` of
  `exp`, so their bounds come from `exp`'s:

  * tail: `|cosT_L − cosT_K| + T_{2K}(M) ≤ T_{2L}(M)`, hence `≤ M^{2K}/(2K)! ≤ M^K/K!`;
  * Lipschitz: `|cosT_K(a) − cosT_K(b)| ≤ T_{2K}(M) |a − b| ≤ C |a − b|`;

  so both are `Series`, and **`R.cos`**, **`R.sin`** are functions on the reals respecting
  equality; `cos 0 = 1`, `sin 0 = 0`, `cos (−x) = cos x`, `sin (−x) = −sin x`. Nothing here uses
  `Classical.choice`.
-/
import TDLean.Constructive.Series
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Signs -/

/-- `(−1)^k t`. -/
def sgn (k : Nat) (t : Q) : Q := if k % 2 = 0 then t else -t

theorem abs_sgn (k : Nat) (t : Q) : Eqv (abs (sgn k t)) (abs t) := by
  unfold sgn; split
  · exact Q.eqv_refl _
  · exact abs_neg t

theorem sgn_sub (k : Nat) (s t : Q) : Eqv (sgn k s - sgn k t) (sgn k (s - t)) := by
  unfold sgn; split
  · exact Q.eqv_refl _
  · unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem sgn_respects (k : Nat) {s t : Q} (h : Eqv s t) : Eqv (sgn k s) (sgn k t) := by
  unfold sgn; split
  · exact h
  · exact Q.neg_respects h

/-! ## The Taylor sums -/

/-- `Σ_{k ≤ K} (−1)^k q^{2k}/(2k)!`. -/
def cosT (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => cosT q K + sgn (K + 1) (tm q (2 * (K + 1)))

/-- `Σ_{k ≤ K} (−1)^k q^{2k+1}/(2k+1)!`. -/
def sinT (q : Q) : Nat → Q
  | 0 => tm q 1
  | K + 1 => sinT q K + sgn (K + 1) (tm q (2 * (K + 1) + 1))

theorem add_sgn_sub (a b s : Q) : Eqv (a + s - b) ((a - b) + s) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- The two extra `exp` terms: `T_{n+2}(M) = T_n(M) + t_{n+1} + t_{n+2}`. -/
theorem tay_two (M n : Nat) (h : Le 0 (tm (mq M) (n + 1))) :
    Le (tay (mq M) n + tm (mq M) (n + 2)) (tay (mq M) (n + 2)) := by
  change Le _ ((tay (mq M) n + tm (mq M) (n + 1)) + tm (mq M) (n + 2))
  exact Q.add_le_add (Q.le_add_of_nonneg_right h) (Q.le_refl _)

/-- **The `cos` tail**, additive form: `|cosT_{K+d} − cosT_K| + T_{2K}(M) ≤ T_{2(K+d)}(M)`. -/
theorem cos_abs_sub_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    ∀ d, Le (abs (cosT q (K + d) - cosT q K) + tay (mq M) (2 * K)) (tay (mq M) (2 * (K + d)))
  | 0 => le_of_le_of_eqv (Q.add_le_add (abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _))
      (Q.zero_add' _)
  | d + 1 => by
    change Le (abs ((cosT q (K + d) + sgn (K + d + 1) (tm q (2 * (K + d + 1)))) - cosT q K) +
      tay (mq M) (2 * K)) (tay (mq M) (2 * (K + d + 1)))
    have s1 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (add_sgn_sub (cosT q (K + d)) (cosT q K)
      (sgn (K + d + 1) (tm q (2 * (K + d + 1))))))) (Q.abs_add_le _ _)
    have t := le_of_eqv_of_le (Q.eqv_symm (abs_sgn (K + d + 1) _)) (abs_tm_le hq (2 * (K + d + 1)))
    have e : 2 * (K + d + 1) = 2 * (K + d) + 2 := by iring
    rw [e] at t ⊢
    refine Q.le_trans (le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (Q.swap3 _ _ _))
      (Q.le_trans (Q.add_le_add (cos_abs_sub_le hq K d) t) (tay_two M _ (tm_nonneg M _)))

/-- **The `sin` tail**, additive form. -/
theorem sin_abs_sub_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    ∀ d, Le (abs (sinT q (K + d) - sinT q K) + tay (mq M) (2 * K + 1))
      (tay (mq M) (2 * (K + d) + 1))
  | 0 => le_of_le_of_eqv (Q.add_le_add (abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _))
      (Q.zero_add' _)
  | d + 1 => by
    change Le (abs ((sinT q (K + d) + sgn (K + d + 1) (tm q (2 * (K + d + 1) + 1))) - sinT q K) +
      tay (mq M) (2 * K + 1)) (tay (mq M) (2 * (K + d + 1) + 1))
    have s1 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (add_sgn_sub (sinT q (K + d)) (sinT q K)
      (sgn (K + d + 1) (tm q (2 * (K + d + 1) + 1)))))) (Q.abs_add_le _ _)
    have t := le_of_eqv_of_le (Q.eqv_symm (abs_sgn (K + d + 1) _))
      (abs_tm_le hq (2 * (K + d + 1) + 1))
    have e : 2 * (K + d + 1) + 1 = 2 * (K + d) + 1 + 2 := by iring
    rw [e] at t ⊢
    refine Q.le_trans (le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (Q.swap3 _ _ _))
      (Q.le_trans (Q.add_le_add (sin_abs_sub_le hq K d) t) (tay_two M _ (tm_nonneg M _)))

/-- From the additive form to the tail bound `≤ M^K/K!`, for `2M ≤ K ≤ L`. -/
theorem tail_of_abs {D T K' : Q} {M K : Nat} (h : Le (D + T) K')
    (hK' : Le K' (T + tm (mq M) K)) : Le D (tm (mq M) K) :=
  le_of_add_le_add_right (le_of_le_of_eqv (Q.le_trans h hK') (Q.add_comm _ _))

theorem cos_tail {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {K L : Nat} (hK : 2 * M ≤ K)
    (hKL : K ≤ L) : Le (abs (cosT q L - cosT q K)) (tm (mq M) K) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = K + d := ⟨L - K, by omega⟩
  have a := cos_abs_sub_le hq K d
  obtain ⟨d', hd'⟩ : ∃ d', 2 * (K + d) = 2 * K + d' := ⟨2 * d, by iring⟩
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M (2 * K + d')))
    (tay_tail (M := M) (K := 2 * K) (by omega) d')
  rw [← hd'] at b
  have c := tail_of_abs (M := M) (K := 2 * K) a b
  obtain ⟨e, he⟩ : ∃ e, 2 * K = K + e := ⟨K, by iring⟩
  rw [he] at c
  exact Q.le_trans c (tm_anti hK e)

theorem sin_tail {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {K L : Nat} (hK : 2 * M ≤ K)
    (hKL : K ≤ L) : Le (abs (sinT q L - sinT q K)) (tm (mq M) K) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = K + d := ⟨L - K, by omega⟩
  have a := sin_abs_sub_le hq K d
  obtain ⟨d', hd'⟩ : ∃ d', 2 * (K + d) + 1 = (2 * K + 1) + d' := ⟨2 * d, by iring⟩
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M ((2 * K + 1) + d')))
    (tay_tail (M := M) (K := 2 * K + 1) (by omega) d')
  rw [← hd'] at b
  have c := tail_of_abs (M := M) (K := 2 * K + 1) a b
  obtain ⟨e, he⟩ : ∃ e, 2 * K + 1 = K + e := ⟨K + 1, by iring⟩
  rw [he] at c
  exact Q.le_trans c (tm_anti hK e)

/-! ## Lipschitz bounds -/

theorem cos_lip_tay {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) :
    ∀ K, Le (abs (cosT a K - cosT b K)) (tay (mq M) (2 * K) * abs (a - b))
  | 0 => abs_sub_self_le (Q.mul_nonneg (tay_nonneg M 0) (abs_nonneg _))
  | K + 1 => by
    change Le (abs ((cosT a K + sgn (K + 1) (tm a (2 * (K + 1)))) -
      (cosT b K + sgn (K + 1) (tm b (2 * (K + 1)))))) _
    have s := le_of_eqv_of_le (Q.eqv_symm (abs_respects (Q.sub_step (cosT a K) (cosT b K)
      (sgn (K + 1) (tm a (2 * (K + 1)))) (sgn (K + 1) (tm b (2 * (K + 1))))))) (Q.abs_add_le _ _)
    have t : Le (abs (sgn (K + 1) (tm a (2 * (K + 1))) - sgn (K + 1) (tm b (2 * (K + 1)))))
        (tm (mq M) (2 * K + 1) * abs (a - b)) := by
      refine le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (sgn_sub _ _ _))
        (abs_sgn _ _))) ?_
      have := abs_tm_sub ha hb (2 * K + 1)
      rwa [show 2 * K + 1 + 1 = 2 * (K + 1) by iring] at this
    have δ0 := abs_nonneg (a - b)
    refine Q.le_trans s (Q.le_trans (Q.add_le_add (cos_lip_tay ha hb K) t) ?_)
    rw [show 2 * (K + 1) = 2 * K + 2 by iring]
    refine le_of_le_of_eqv (Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (tm_nonneg M
      (2 * K + 2)) δ0)) (Q.le_refl _)) ?_
    change Eqv _ (((tay (mq M) (2 * K) + tm (mq M) (2 * K + 1)) + tm (mq M) (2 * K + 2)) *
      abs (a - b))
    exact Q.eqv_trans (Q.add_respects (Q.eqv_symm (add_mul' _ _ _)) (Q.eqv_refl _))
      (Q.eqv_symm (add_mul' _ _ _))

theorem sin_lip_tay {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) :
    ∀ K, Le (abs (sinT a K - sinT b K)) (tay (mq M) (2 * K + 1) * abs (a - b))
  | 0 => Q.le_trans (abs_tm_sub ha hb 0) (Q.mul_le_mul (tm_nonneg M 0) (tm_le_tay M 0 |>
      fun h => Q.le_trans h (Q.le_add_of_nonneg_right (tm_nonneg M 1))) (abs_nonneg _)
      (Q.le_refl _))
  | K + 1 => by
    change Le (abs ((sinT a K + sgn (K + 1) (tm a (2 * (K + 1) + 1))) -
      (sinT b K + sgn (K + 1) (tm b (2 * (K + 1) + 1))))) _
    have s := le_of_eqv_of_le (Q.eqv_symm (abs_respects (Q.sub_step (sinT a K) (sinT b K)
      (sgn (K + 1) (tm a (2 * (K + 1) + 1))) (sgn (K + 1) (tm b (2 * (K + 1) + 1))))))
      (Q.abs_add_le _ _)
    have t : Le (abs (sgn (K + 1) (tm a (2 * (K + 1) + 1)) - sgn (K + 1) (tm b (2 * (K + 1) + 1))))
        (tm (mq M) (2 * K + 2) * abs (a - b)) := by
      refine le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (sgn_sub _ _ _))
        (abs_sgn _ _))) ?_
      have := abs_tm_sub ha hb (2 * K + 2)
      rwa [show 2 * K + 2 + 1 = 2 * (K + 1) + 1 by iring] at this
    have δ0 := abs_nonneg (a - b)
    refine Q.le_trans s (Q.le_trans (Q.add_le_add (sin_lip_tay ha hb K) t) ?_)
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 2 by iring]
    refine le_of_le_of_eqv (Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (tm_nonneg M
      (2 * K + 1 + 2)) δ0)) (Q.le_refl _)) ?_
    change Eqv _ (((tay (mq M) (2 * K + 1) + tm (mq M) (2 * K + 1 + 1)) +
      tm (mq M) (2 * K + 1 + 2)) * abs (a - b))
    exact Q.eqv_trans (Q.add_respects (Q.eqv_symm (add_mul' _ _ _)) (Q.eqv_refl _))
      (Q.eqv_symm (add_mul' _ _ _))

/-! ## `cos` and `sin` -/

def cosSeries : Series :=
  ⟨cosT, fun hq _ _ hK hKL => cos_tail hq hK hKL, fun {_ _ M} ha hb K =>
    Q.le_trans (cos_lip_tay ha hb K)
      (Q.mul_le_mul (tay_nonneg M _) (tay_le_Cbd M _) (abs_nonneg _) (Q.le_refl _))⟩

def sinSeries : Series :=
  ⟨sinT, fun hq _ _ hK hKL => sin_tail hq hK hKL, fun {_ _ M} ha hb K =>
    Q.le_trans (sin_lip_tay ha hb K)
      (Q.mul_le_mul (tay_nonneg M _) (tay_le_Cbd M _) (abs_nonneg _) (Q.le_refl _))⟩

/-- **`cos`** on the reals. -/
def R.cos (x : R) : R := R.ofSeries cosSeries x

/-- **`sin`** on the reals. -/
def R.sin (x : R) : R := R.ofSeries sinSeries x

theorem R.cos_respects {x x' : R} (h : R.Eqv x x') : R.Eqv (R.cos x) (R.cos x') :=
  R.ofSeries_respects cosSeries h

theorem R.sin_respects {x x' : R} (h : R.Eqv x x') : R.Eqv (R.sin x) (R.sin x') :=
  R.ofSeries_respects sinSeries h

/-! ## Values at `0`, and parity -/

theorem sgn_zero (k : Nat) {z : Q} (h : Eqv z 0) : Eqv (sgn k z) 0 := by
  unfold sgn; split
  · exact h
  · exact Q.eqv_trans (Q.neg_respects h) (by unfold Eqv; decide)

theorem cosT_zero : ∀ K, Eqv (cosT 0 K) 1
  | 0 => Q.eqv_refl _
  | K + 1 => by
    change Eqv (cosT 0 K + sgn (K + 1) (tm 0 (2 * (K + 1)))) 1
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by iring]
    exact Q.eqv_trans (Q.add_respects (cosT_zero K) (sgn_zero _ (tm_zero _)))
      (by unfold Eqv; decide)

theorem sinT_zero : ∀ K, Eqv (sinT 0 K) 0
  | 0 => tm_zero 0
  | K + 1 => by
    change Eqv (sinT 0 K + sgn (K + 1) (tm 0 (2 * (K + 1) + 1))) 0
    exact Q.eqv_trans (Q.add_respects (sinT_zero K) (sgn_zero _ (tm_zero _)))
      (by unfold Eqv; decide)

/-- **`cos 0 = 1`**. -/
theorem R.cos_zero : R.Eqv (R.cos (R.ofQ 0)) (R.ofQ 1) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (cosT_zero _)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **`sin 0 = 0`**. -/
theorem R.sin_zero : R.Eqv (R.sin (R.ofQ 0)) (R.ofQ 0) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (sinT_zero _)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- `(−q)^{2k}/(2k)! = q^{2k}/(2k)!` and `(−q)^{2k+1}/(2k+1)! = −q^{2k+1}/(2k+1)!`. -/
theorem tm_neg (q : Q) : ∀ k, Eqv (tm (-q) (2 * k)) (tm q (2 * k)) ∧
    Eqv (tm (-q) (2 * k + 1)) (-tm q (2 * k + 1))
  | 0 => ⟨Q.eqv_refl _, by
      change Eqv (1 * -q * invSucc 0) (-(1 * q * invSucc 0))
      unfold Eqv; simp only [mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]
      iring⟩
  | k + 1 => by
    obtain ⟨_, h2⟩ := tm_neg q k
    have e1 : Eqv (tm (-q) (2 * (k + 1))) (tm q (2 * (k + 1))) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by iring]
      change Eqv (tm (-q) (2 * k + 1) * -q * invSucc (2 * k + 1))
        (tm q (2 * k + 1) * q * invSucc (2 * k + 1))
      refine Q.eqv_trans (Q.mul_respects (Q.mul_respects h2 (Q.eqv_refl _)) (Q.eqv_refl _)) ?_
      generalize tm q (2 * k + 1) = t
      unfold Eqv; simp only [mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]; iring
    refine ⟨e1, ?_⟩
    change Eqv (tm (-q) (2 * (k + 1)) * -q * invSucc (2 * (k + 1)))
      (-(tm q (2 * (k + 1)) * q * invSucc (2 * (k + 1))))
    refine Q.eqv_trans (Q.mul_respects (Q.mul_respects e1 (Q.eqv_refl _)) (Q.eqv_refl _)) ?_
    generalize tm q (2 * (k + 1)) = t
    unfold Eqv; simp only [mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem sgn_neg (k : Nat) (t : Q) : Eqv (sgn k (-t)) (-(sgn k t)) := by
  unfold sgn; split
  · exact Q.eqv_refl _
  · unfold Eqv; simp only [neg_num, neg_den]

theorem cosT_neg (q : Q) : ∀ K, Eqv (cosT (-q) K) (cosT q K)
  | 0 => Q.eqv_refl _
  | K + 1 => Q.add_respects (cosT_neg q K) (sgn_respects _ (tm_neg q (K + 1)).1)

theorem sinT_neg (q : Q) : ∀ K, Eqv (sinT (-q) K) (-(sinT q K))
  | 0 => (tm_neg q 0).2
  | K + 1 => by
    change Eqv (sinT (-q) K + sgn (K + 1) (tm (-q) (2 * (K + 1) + 1)))
      (-(sinT q K + sgn (K + 1) (tm q (2 * (K + 1) + 1))))
    refine Q.eqv_trans (Q.add_respects (sinT_neg q K) (Q.eqv_trans (sgn_respects _
      (tm_neg q (K + 1)).2) (sgn_neg _ _))) ?_
    unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem R.bound_neg (x : R) : R.bound (-x) = R.bound x := by
  unfold R.bound
  change ((-(x.seq 0).num).natAbs + (x.seq 0).den - 1) / (x.seq 0).den + 2 = _
  rw [Int.natAbs_neg]

/-- **`cos (−x) = cos x`**. -/
theorem R.cos_neg (x : R) : R.Eqv (R.cos (-x)) (R.cos x) := fun n => by
  change Q.Le (Q.abs (cosT (-x.seq (expIdx (R.bound (-x)) n)) (deg (R.bound (-x)) n) -
    cosT (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n))) _
  rw [R.bound_neg]
  exact Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (cosT_neg _ _))
    (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **`sin (−x) = −sin x`**. -/
theorem R.sin_neg (x : R) : R.Eqv (R.sin (-x)) (-R.sin x) := fun n => by
  change Q.Le (Q.abs (sinT (-x.seq (expIdx (R.bound (-x)) n)) (deg (R.bound (-x)) n) -
    -sinT (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n))) _
  rw [R.bound_neg]
  exact Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (sinT_neg _ _))
    (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-! ## Fast evaluation -/

def cosTN (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => Q.norm (cosTN q K + sgn (K + 1) (tmN q (2 * (K + 1))))

def sinTN (q : Q) : Nat → Q
  | 0 => tmN q 1
  | K + 1 => Q.norm (sinTN q K + sgn (K + 1) (tmN q (2 * (K + 1) + 1)))

theorem cosTN_eqv (q : Q) : ∀ K, Eqv (cosTN q K) (cosT q K)
  | 0 => Q.eqv_refl _
  | K + 1 => Q.eqv_trans (Q.norm_eqv _) (Q.add_respects (cosTN_eqv q K)
      (sgn_respects _ (tmN_eqv q _)))

theorem sinTN_eqv (q : Q) : ∀ K, Eqv (sinTN q K) (sinT q K)
  | 0 => tmN_eqv q 1
  | K + 1 => Q.eqv_trans (Q.norm_eqv _) (Q.add_respects (sinTN_eqv q K)
      (sgn_respects _ (tmN_eqv q _)))

theorem cosN_pt (x : R) (n : Nat) :
    Eqv (cosTN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)) ((R.cos x).seq n) :=
  Q.eqv_trans (cosTN_eqv _ _) (cosT_respects (Q.norm_eqv _) _)
where
  cosT_respects {q q' : Q} (h : Eqv q q') : ∀ K, Eqv (cosT q K) (cosT q' K)
    | 0 => Q.eqv_refl _
    | K + 1 => Q.add_respects (cosT_respects h K) (sgn_respects _ (tm_respects h _))

theorem sinN_pt (x : R) (n : Nat) :
    Eqv (sinTN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)) ((R.sin x).seq n) :=
  Q.eqv_trans (sinTN_eqv _ _) (sinT_respects (Q.norm_eqv _) _)
where
  sinT_respects {q q' : Q} (h : Eqv q q') : ∀ K, Eqv (sinT q K) (sinT q' K)
    | 0 => tm_respects h 1
    | K + 1 => Q.add_respects (sinT_respects h K) (sgn_respects _ (tm_respects h _))

/-- `cos`, evaluated through normalised sums; `R.cosN x = R.cos x`. -/
def R.cosN (x : R) : R where
  seq n := cosTN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)
  reg m n := Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (cosN_pt x m))
    (Q.neg_respects (Q.eqv_symm (cosN_pt x n))))) ((R.cos x).reg m n)

/-- `sin`, evaluated through normalised sums; `R.sinN x = R.sin x`. -/
def R.sinN (x : R) : R where
  seq n := sinTN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)
  reg m n := Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (sinN_pt x m))
    (Q.neg_respects (Q.eqv_symm (sinN_pt x n))))) ((R.sin x).reg m n)

theorem R.cosN_eqv (x : R) : R.Eqv (R.cosN x) (R.cos x) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (cosN_pt x n)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.sinN_eqv (x : R) : R.Eqv (R.sinN x) (R.sin x) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (sinN_pt x n)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

end TDLean.Constructive
