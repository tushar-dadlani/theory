/-
  TDLean.PureReal.Exp -- **R5: `exp` on the reals with no axioms at all** (the port of
  `TDLean.Constructive.Exp`).

  * Taylor terms `tm q k = q^k/k!` and sums `tay q K`; `|tm q k| ≤ M^k/k!` for `|q| ≤ M`;
  * **the tail bound** `|T_L(q) − T_K(q)| ≤ M^K/K!` for `2M ≤ K ≤ L`; from `2M` on the terms halve,
    so `2^d · M^{2M+d}/(2M+d)! ≤ M^{2M}/(2M)!`;
  * **the Lipschitz bound** `|T_K(a) − T_K(b)| ≤ C|a − b|` for `|a|, |b| ≤ M`, every `K`;
  * **`R.exp`**: `(exp x)ₙ = T_{K n}(x_{p n})`, degree and index computed from `bound x`;
    `R.exp_respects`, `R.exp_zero`, and `R.exp_bounded` (`|y| ≤ M` gives `|exp y| ≤ C`).

  Changed from the original, each to avoid a `Nat` division or `Nat.log2` lemma (they use `propext`):
  the ceiling of `|a|` is `|num a| + 1`, and the degree is `2M + A(2n+2)` (not `2M + log₂(A(2n+2)) + 1`),
  with `n < 2ⁿ` in place of `n < 2^{log₂ n + 1}`.

  Guards: `TDLean/Audit/PureRealWave5.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Complete

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace Q

theorem le_abs_self (a : Q) : Le a (abs a) := Z.mul_le_mul_nonneg_right (Z.le_absZ _) a.dnn

theorem abs_of_nonneg {a : Q} (h : Le 0 a) : Eqv (abs a) a :=
  Z.mul_respects_left (Z.absZ_of_nonneg (num_nonneg_of_le h)) _

theorem one_nonneg : Le 0 (1 : Q) := ofNat_nonneg 1

/-- The ceiling `|num a| + 1`, as data. -/
def ceilQ (a : Q) : Nat := Z.natAbs a.num + 1

theorem ceilQ_pos (a : Q) : 1 ≤ ceilQ a := Nat.le_add_left 1 _

theorem le_ceil (a : Q) : Le a (qn (ceilQ a)) :=
  le_trans (le_abs_self a) (le_trans (abs_le_absnum a)
    (ofZ_le (Z.ofNat_le (Nat.le_succ _))))

end Q

/-! ### Taylor terms and sums -/

/-- `tm q k = q^k/k!`, recursively. -/
def tm (q : Q) : Nat → Q
  | 0 => 1
  | k + 1 => tm q k * q * invSucc k

/-- `tay q K = Σ_{k ≤ K} q^k/k!`. -/
def tay (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => tay q K + tm q (K + 1)

theorem tm_nonneg (M : Nat) : ∀ k, Q.Le 0 (tm (qn M) k)
  | 0 => Q.one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg M k) (Q.ofNat_nonneg M)) (Q.invSucc_nonneg k)

theorem tay_nonneg (M : Nat) : ∀ K, Q.Le 0 (tay (qn M) K)
  | 0 => Q.one_nonneg
  | K + 1 => Q.add_nonneg (tay_nonneg M K) (tm_nonneg M (K + 1))

/-- `|q^k/k!| ≤ M^k/k!` for `|q| ≤ M`. -/
theorem abs_tm_le {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) : ∀ k, Q.Le (Q.abs (tm q k)) (tm (qn M) k)
  | 0 => Q.le_of_eqv (Q.abs_of_nonneg Q.one_nonneg)
  | k + 1 => by
    have e : Q.Eqv (Q.abs (tm q k * q * invSucc k)) (Q.abs (tm q k) * Q.abs q * invSucc k) :=
      Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_mul _ _) (Q.abs_of_nonneg (Q.invSucc_nonneg k)))
    exact Q.le_of_eqv_of_le (Q.eqv_symm' e)
      (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))
        (Q.mul_le_mul (Q.abs_nonneg _) (abs_tm_le hq k) (Q.abs_nonneg _) hq)
        (Q.invSucc_nonneg k) (Q.le_refl _))

/-! ### The tail bound -/

/-- From `2M ≤ k + 1` on the terms halve: `2 · t · M/(k+1) ≤ t`. -/
theorem half_step {t : Q} (ht : Q.Le 0 t) {M k : Nat} (h : 2 * M ≤ k + 1) :
    Q.Le (t * qn M * invSucc k + t * qn M * invSucc k) t := by
  have h1 : Q.Le (qn (2 * M) * invSucc k) (invSucc 0) :=
    Q.ofNat_mul_invSucc_le (by rw [Nat.zero_add, Nat.mul_one]; exact h)
  have h2 := Q.mul_le_mul ht (Q.le_refl t) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg k)) h1
  exact Q.le_of_eqv_of_le (show Q.Eqv (t * (qn (2 * M) * invSucc k)) _ by pring)
    (Q.le_of_le_of_eqv h2 (by pring))

theorem tm_half {M k : Nat} (h : 2 * M ≤ k + 1) : Q.Le (tm (qn M) (k + 1) + tm (qn M) (k + 1)) (tm (qn M) k) :=
  half_step (tm_nonneg M k) h

theorem le_succ_of_le' {a b : Nat} (h : a ≤ b) (d : Nat) : a ≤ b + d + 1 :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_right b d) (Nat.le_succ _))

/-- The telescoping tail: `T_{K+d} + t_{K+d} ≤ T_K + t_K` for `K ≥ 2M`. -/
theorem tay_tail {M K : Nat} (hK : 2 * M ≤ K) :
    ∀ d, Q.Le (tay (qn M) (K + d) + tm (qn M) (K + d)) (tay (qn M) K + tm (qn M) K)
  | 0 => Q.le_refl _
  | d + 1 => by
    have h := tm_half (M := M) (k := K + d) (le_succ_of_le' hK d)
    have s := Q.add_le_add (Q.le_refl (tay (qn M) (K + d))) h
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.add_assoc _ _ _)) s) (tay_tail hK d)

/-- `|T_{K+d}(q) − T_K(q)| + T_K(M) ≤ T_{K+d}(M)` for `|q| ≤ M`. -/
theorem abs_tay_sub_le {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) (K : Nat) :
    ∀ d, Q.Le (Q.abs (tay q (K + d) - tay q K) + tay (qn M) K) (tay (qn M) (K + d))
  | 0 => Q.le_of_le_of_eqv (Q.add_le_add (Q.abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _)) (Q.zero_add _)
  | d + 1 => by
    have e : Q.Eqv (tay q (K + d) + tm q (K + d + 1) - tay q K)
        ((tay q (K + d) - tay q K) + tm q (K + d + 1)) := by pring
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e)) (Q.abs_add_le _ _)
    exact Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (by pring))
      (Q.add_le_add (abs_tay_sub_le hq K d) (abs_tm_le hq (K + d + 1)))

/-- **The tail bound**: `|T_L(q) − T_K(q)| ≤ M^K/K!` for `2M ≤ K ≤ L` and `|q| ≤ M`. -/
theorem tay_close {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) {K L : Nat} (hK : 2 * M ≤ K)
    (hKL : K ≤ L) : Q.Le (Q.abs (tay q L - tay q K)) (tm (qn M) K) := by
  have w := TDLean.Factor.Pure.add_sub_of_le' hKL
  generalize L - K = d at w
  subst w
  have a := abs_tay_sub_le hq K d
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M (K + d))) (tay_tail hK d)
  exact Q.le_of_add_le_add_right (Q.le_of_le_of_eqv (Q.le_trans a b) (Q.add_comm _ _))

/-! ### The terms become small -/

/-- From `K ≥ 2M` on, `2^d · t_{K+d} ≤ t_K`. -/
theorem tm_pow_le {M K : Nat} (hK : 2 * M ≤ K) :
    ∀ d, Q.Le (qn (2 ^ d) * tm (qn M) (K + d)) (tm (qn M) K)
  | 0 => Q.le_of_eqv (show Q.Eqv (qn (2 ^ 0) * tm (qn M) (K + 0)) (tm (qn M) K) by
      rw [Nat.pow_zero, Nat.add_zero]; pring)
  | d + 1 => Q.le_of_eqv_of_le (show Q.Eqv (qn (2 ^ d) * (tm (qn M) (K + d + 1) + tm (qn M) (K + d + 1)))
        (qn (2 ^ (d + 1)) * tm (qn M) (K + d + 1)) by rw [Nat.pow_succ]; pring)
      (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
        (Q.add_nonneg (tm_nonneg M _) (tm_nonneg M _)) (tm_half (M := M) (k := K + d) (le_succ_of_le' hK d)))
        (tm_pow_le hK d))

/-- `S · x ≤ A` and `A(j+1) ≤ S` give `x ≤ 1/(j+1)`, for `x ≥ 0`, `A ≥ 1`. -/
theorem le_invSucc_of {x : Q} (hx0 : Q.Le 0 x) {S A j : Nat} (hA : 1 ≤ A)
    (hx : Q.Le (qn S * x) (qn A)) (h : A * (j + 1) ≤ S) : Q.Le x (invSucc j) := by
  have ha := Q.num_nonneg_of_le hx0
  have hx' : Z.Le (Z.ofNat S * x.num * 1) (Z.ofNat A * (1 * x.den)) := hx
  have s1 := Z.mul_le_mul_nonneg_left (Z.ofNat_le h) ha
  have hA' : Z.Lt 0 (Z.ofNat A) := Z.lt_of_lt_of_le Z.one_pos (Z.ofNat_le hA)
  show Z.Le (x.num * Z.ofNat (j + 1)) (1 * x.den)
  refine Z.le_of_mul_le_mul_right (c := Z.ofNat A) ?_ hA'
  exact Z.le_trans (Z.le_of_eqv (by pring)) (Z.le_trans s1 (Z.le_trans (Z.le_of_eqv (by pring))
    (Z.le_trans hx' (Z.le_of_eqv (by pring)))))

/-- `A = ⌈M^{2M}/(2M)!⌉`. -/
def Abd (M : Nat) : Nat := Q.ceilQ (tm (qn M) (2 * M))

/-- `C = ⌈T_{2M}(M) + M^{2M}/(2M)!⌉`, the Lipschitz constant on `|q| ≤ M`. -/
def Cbd (M : Nat) : Nat := Q.ceilQ (tay (qn M) (2 * M) + tm (qn M) (2 * M))

/-- The degree used at precision `n`: `2M + A(2n+2)`. -/
def deg (M n : Nat) : Nat := 2 * M + Abd M * (2 * n + 1 + 1)

theorem le_deg (M n : Nat) : 2 * M ≤ deg M n := Nat.le_add_right _ _

/-- **At the chosen degree the term is small**: `M^K/K! ≤ 1/(2n+2)`. -/
theorem tm_deg_le (M n : Nat) : Q.Le (tm (qn M) (deg M n)) (invSucc (2 * n + 1)) :=
  le_invSucc_of (tm_nonneg M _) (Q.ceilQ_pos _)
    (Q.le_trans (tm_pow_le (Nat.le_refl _) _) (Q.le_ceil _)) (Nat.le_of_lt Nat.lt_two_pow_self)

/-! ### The Lipschitz bound -/

/-- `|a^{k+1}/(k+1)! − b^{k+1}/(k+1)!| ≤ (M^k/k!)|a − b|` for `|a|, |b| ≤ M`. -/
theorem abs_tm_sub {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    ∀ k, Q.Le (Q.abs (tm a (k + 1) - tm b (k + 1))) (tm (qn M) k * Q.abs (a - b))
  | 0 => Q.le_of_le_of_eqv (Q.le_of_eqv (Q.abs_respects (show Q.Eqv (tm a (0 + 1) - tm b (0 + 1)) (a - b) by
      pring))) (show Q.Eqv (Q.abs (a - b)) (tm (qn M) 0 * Q.abs (a - b)) by pring)
  | k + 1 => by
    have e := Q.eqv_trans' (Q.abs_respects (show Q.Eqv (tm a (k + 1 + 1) - tm b (k + 1 + 1))
        ((tm a (k + 1) * (a - b) + b * (tm a (k + 1) - tm b (k + 1))) * invSucc (k + 1)) by pring))
      (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl' _) (Q.abs_of_nonneg (Q.invSucc_nonneg _))))
    have p1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul (tm a (k + 1)) (a - b)))
      (Q.mul_le_mul (Q.abs_nonneg _) (abs_tm_le ha (k + 1)) (Q.abs_nonneg _) (Q.le_refl _))
    have p2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) hb (Q.abs_nonneg _) (abs_tm_sub ha hb k))
    have inner := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add p1 p2)
    exact Q.le_of_eqv_of_le (Q.eqv_symm' e)
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) inner (Q.invSucc_nonneg _) (Q.le_refl _))
        (by pring))

theorem abs_tay_sub_lip {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    ∀ K, Q.Le (Q.abs (tay a (K + 1) - tay b (K + 1))) (tay (qn M) K * Q.abs (a - b))
  | 0 => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (show Q.Eqv (tay a (0 + 1) - tay b (0 + 1))
      (tm a (0 + 1) - tm b (0 + 1)) by pring))) (abs_tm_sub ha hb 0)
  | K + 1 => by
    have s := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (show Q.Eqv (tay a (K + 1 + 1) - tay b (K + 1 + 1))
      ((tay a (K + 1) - tay b (K + 1)) + (tm a (K + 2) - tm b (K + 2))) by pring))) (Q.abs_add_le _ _)
    exact Q.le_trans s (Q.le_of_le_of_eqv
      (Q.add_le_add (abs_tay_sub_lip ha hb K) (abs_tm_sub ha hb (K + 1))) (by pring))

theorem tay_mono (M K : Nat) : ∀ d, Q.Le (tay (qn M) K) (tay (qn M) (K + d))
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (tay_mono M K d) (Q.le_add_of_nonneg_right (tm_nonneg M _))

/-- Every `T_K(M)` is below the Lipschitz constant `C`. -/
theorem tay_le_Cbd (M K : Nat) : Q.Le (tay (qn M) K) (qn (Cbd M)) := by
  refine Q.le_trans ?_ (Q.le_ceil _)
  cases Nat.decLe K (2 * M) with
  | isTrue h =>
    have w := TDLean.Factor.Pure.add_sub_of_le' h
    generalize 2 * M - K = d at w
    have := tay_mono M K d
    rw [w] at this
    exact Q.le_trans this (Q.le_add_of_nonneg_right (tm_nonneg M _))
  | isFalse h =>
    have w := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt (Nat.lt_of_not_le h))
    generalize K - 2 * M = d at w
    subst w
    exact Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M _)) (tay_tail (Nat.le_refl _) d)

/-- **The Lipschitz bound**: `|T_K(a) − T_K(b)| ≤ C|a − b|` for `|a|, |b| ≤ M`, every `K`. -/
theorem tay_lip {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    ∀ K, Q.Le (Q.abs (tay a K - tay b K)) (qn (Cbd M) * Q.abs (a - b))
  | 0 => Q.abs_sub_self_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.abs_nonneg _))
  | K + 1 => Q.le_trans (abs_tay_sub_lip ha hb K)
      (Q.mul_le_mul (tay_nonneg M K) (tay_le_Cbd M K) (Q.abs_nonneg _) (Q.le_refl _))

theorem tm_le_tay (M : Nat) : ∀ k, Q.Le (tm (qn M) k) (tay (qn M) k)
  | 0 => Q.le_refl _
  | k + 1 => Q.le_add_of_nonneg_left (tay_nonneg M k)

theorem abs_tay_le {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) : ∀ K, Q.Le (Q.abs (tay q K)) (tay (qn M) K)
  | 0 => Q.le_of_eqv (Q.abs_of_nonneg Q.one_nonneg)
  | K + 1 => Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (abs_tay_le hq K) (abs_tm_le hq _))

theorem abs_tay_le_Cbd {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) (K : Nat) :
    Q.Le (Q.abs (tay q K)) (qn (Cbd M)) :=
  Q.le_trans (abs_tay_le hq K) (tay_le_Cbd M K)

/-! ### `exp` on the reals -/

/-- The index at which `exp x` reads `x`: `C(2n+2)`. -/
def expIdx (M n : Nat) : Nat := Cbd M * (2 * n + 1 + 1)

theorem le_expIdx (M n : Nat) : n ≤ expIdx M n := by
  have h := Nat.mul_le_mul_right (2 * n + 1 + 1) (Q.ceilQ_pos (tay (qn M) (2 * M) + tm (qn M) (2 * M)))
  rw [Nat.one_mul] at h
  exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
    (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))) h

/-- At the chosen index the Lipschitz error is small: `C/(p+1) ≤ 1/(2n+2)`. -/
theorem lip_idx (M n : Nat) : Q.Le (qn (Cbd M) * invSucc (expIdx M n)) (invSucc (2 * n + 1)) :=
  Q.ofNat_mul_invSucc_le (Nat.le_succ _)

/-- **`exp`** on the reals: `(exp x)ₙ = T_{K n}(x_{p n})`, `M = bound x`, `K n = deg M n`,
`p n = C(2n+2)`. -/
def R.exp (x : R) : R where
  seq n := tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)
  reg m n := by
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hv := R.bound_spec x (expIdx (R.bound x) n)
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x) n))))
      (tm_deg_le _ m)
    have t2 := Q.le_trans (tay_lip hu hv (deg (R.bound x) m + deg (R.bound x) n))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.abs_nonneg _) (x.reg _ _))
        (Q.mul_add _ _ _))
    have t2' := Q.le_trans t2 (Q.add_le_add (lip_idx _ m) (lip_idx _ n))
    have t3 := Q.le_trans
      (tay_close hv (le_deg _ n) (Nat.le_add_left (deg (R.bound x) n) (deg (R.bound x) m)))
      (tm_deg_le _ n)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x) n))
        (tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) m + deg (R.bound x) n))
        (tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2' t3)))
      (Q.eqv_trans' (by pring) (Q.add_respects (Q.invSucc_double m) (Q.invSucc_double n)))

theorem err4_eqv (C m : Nat) : Q.Eqv (qn C * R.err4 m) (qn (4 * C) * invSucc m) := by
  unfold R.err4; pring

/-- **`exp` respects equality**, by Bishop's criterion with `N j = 8C(j+1)`. -/
theorem R.exp_respects {x x' : R} (hx : R.Eqv x x') : R.Eqv (R.exp x) (R.exp x') :=
  R.eqv_of_eventually _ _ (fun j => 8 * Cbd (R.bound x + R.bound x') * (j + 1)) fun j m hm => by
    show Q.Le (Q.abs (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) -
      tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m))) (invSucc j)
    have hm' : 8 * Cbd (R.bound x + R.bound x') * (j + 1) ≤ m := hm
    have hC : 1 ≤ Cbd (R.bound x + R.bound x') := Q.ceilQ_pos _
    generalize hCdef : Cbd (R.bound x + R.bound x') = C at hC hm'
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hu' := R.bound_spec x' (expIdx (R.bound x') m)
    have hu2 : Q.Le (Q.abs (x.seq (expIdx (R.bound x) m))) (qn (R.bound x + R.bound x')) :=
      Q.le_trans hu (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
    have hu2' : Q.Le (Q.abs (x'.seq (expIdx (R.bound x') m))) (qn (R.bound x + R.bound x')) :=
      Q.le_trans hu' (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x') m))))
      (tm_deg_le _ m)
    have t3 := Q.le_trans
      (tay_close hu' (le_deg _ m) (Nat.le_add_left (deg (R.bound x') m) (deg (R.bound x) m)))
      (tm_deg_le _ m)
    have h8 : 4 * C * (2 * j + 1 + 1) ≤ m + 1 := by
      rw [show 4 * C * (2 * j + 1 + 1) = 8 * C * (j + 1) by nring]
      exact Nat.le_succ_of_le hm'
    have hm2 : 2 * j + 1 ≤ m := by
      have h1 : 2 * j + 1 ≤ 8 * C * (j + 1) := by
        have := Nat.mul_le_mul_right (j + 1) (Nat.mul_le_mul_left 8 hC)
        rw [show 8 * 1 * (j + 1) = 2 * j + 1 + (6 * j + 7) by nring] at this
        exact Nat.le_trans (Nat.le_add_right _ _) this
      exact Nat.le_trans h1 hm'
    have t2 := tay_lip hu2 hu2' (deg (R.bound x) m + deg (R.bound x') m)
    rw [hCdef] at t2
    have t2b := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.abs_nonneg _) (R.cross_close hx (le_expIdx _ m) (le_expIdx _ m))))
      (Q.le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have t2c := Q.le_trans t2b (Q.ofNat_mul_invSucc_le h8)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2c t3)))
      (Q.eqv_trans' (show Q.Eqv (invSucc (2 * m + 1) + (invSucc (2 * j + 1) + invSucc (2 * m + 1)))
        ((invSucc (2 * m + 1) + invSucc (2 * m + 1)) + invSucc (2 * j + 1)) by pring)
        (Q.add_respects (Q.invSucc_double m) (Q.eqv_refl' _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tot (Q.add_le_add (Q.invSucc_anti hm2) (Q.le_refl _)))
      (Q.invSucc_double j)

/-! ### `exp 0 = 1`, and boundedness -/

theorem tay_zero : ∀ K, Q.Eqv (tay 0 K) 1
  | 0 => Q.eqv_refl' _
  | K + 1 => Q.eqv_trans' (Q.add_respects (tay_zero K) (show Q.Eqv (tm 0 (K + 1)) 0 by pring)) (by pring)

/-- **`exp 0 = 1`**. -/
theorem R.exp_zero : R.Eqv (R.exp (R.ofQ 0)) (R.ofQ 1) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm' (tay_zero _)) (Q.eqv_refl' _)))
    (Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- A reading of `y` with `|y| ≤ M` is at most `M + 2`. -/
theorem read_le {y : R} {M : Nat} (hy : R.Le (R.abs y) (R.ofQ (qn M))) (k : Nat) :
    Q.Le (Q.abs (y.seq k)) (qn (M + 2)) :=
  Q.le_trans (hy k) (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (qn M))
    (Q.add_le_add (Q.invSucc_le_one k) (Q.invSucc_le_one k))) (by pring))

/-- **`exp` is bounded** on `[−M, M]` by `C = Cbd (M + 2)`. -/
theorem R.exp_bounded (M : Nat) :
    ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (R.exp y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  fun _ hy n => Q.le_trans (abs_tay_le_Cbd (read_le hy _) _)
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

end TDLean.PureReal
