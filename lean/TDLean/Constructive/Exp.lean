/-
  TDLean.Constructive.Exp -- `exp` as a function on the constructive reals.

  Fifth rung of the constructive ladder. `exp` is not uniformly continuous on all of `ℚ`, so it
  does not fit `UCFun`; instead its moduli are computed from the bound `M = R.bound x` that every
  real carries. On `|q| ≤ M`, the Taylor polynomials `T_K(q) = Σ_{k ≤ K} q^k/k!` satisfy

  * a **tail bound**: for `L ≥ K ≥ 2M`, `|T_L(q) − T_K(q)| ≤ M^K/K!`, and `M^{2M+d}/(2M+d)! ≤ A/2^d`
    (the terms halve from `2M` on), with `A = ⌈M^{2M}/(2M)!⌉`;
  * a **Lipschitz bound**: `|T_K(a) − T_K(b)| ≤ C |a − b|`, uniformly in `K`, with
    `C = ⌈T_{2M}(M) + M^{2M}/(2M)!⌉`.

  Then `(exp x)ₙ = T_{K n}(x_{p n})` with the degree `K n = 2M + log₂(A(2n+2)) + 1` and the index
  `p n = C(2n+2)`, both data. Regularity, and `exp` respecting equality of reals, follow by
  splitting at a common degree. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.E
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Rational bookkeeping -/

namespace Q

theorem mul_nonneg {a b : Q} (ha : Le 0 a) (hb : Le 0 b) : Le 0 (a * b) := by
  have h1 := num_nonneg_of_le ha
  have h2 := num_nonneg_of_le hb
  unfold Le; change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ a.num * b.num * 1
  rw [Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg h1 h2

theorem le_abs_self (a : Q) : Le a (abs a) := by
  unfold Le; change a.num * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  exact Int.mul_le_mul_of_nonneg_right Int.le_natAbs (Int.natCast_nonneg _)

theorem abs_sub_comm' (a b : Q) : Eqv (abs (a - b)) (abs (b - a)) :=
  Q.eqv_trans (abs_respects (sub_comm a b)) (abs_neg _)

theorem zero_add' (a : Q) : Eqv (0 + a) a := by
  have h0 : (0 : Q).num = 0 := rfl
  have h1 : (0 : Q).den = 1 := rfl
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul, h0, h1]; first | iring | (push_cast; iring)

theorem swap3 (a b c : Q) : Eqv ((a + b) + c) ((a + c) + b) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem sub_step (a b c d : Q) : Eqv ((a + c) - (b + d)) ((a - b) + (c - d)) := sub_add_sub a c b d

/-- `x ≤ ⌈x⌉` for the ceiling `⌊|x|⌋ + 1`. -/
theorem le_ceil (a : Q) : Le a (ofInt ((a.num.natAbs / a.den + 1 : Nat) : Int)) :=
  Q.le_trans (le_abs_self a) (abs_le_floor_succ a)

end Q

/-! ## Taylor terms and polynomials -/

/-- `tm q k = q^k / k!`, recursively: `tm q (k+1) = tm q k · q · 1/(k+1)`. -/
def tm (q : Q) : Nat → Q
  | 0 => 1
  | k + 1 => tm q k * q * invSucc k

/-- `tay q K = Σ_{k ≤ K} q^k/k!`. -/
def tay (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => tay q K + tm q (K + 1)

/-- The bound `M` as a rational. -/
abbrev mq (M : Nat) : Q := ofInt (M : Int)

theorem one_nonneg : Le 0 (1 : Q) := by unfold Le; decide

theorem tm_nonneg (M : Nat) : ∀ k, Le 0 (tm (mq M) k)
  | 0 => one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg M k) (ofInt_nonneg M)) (invSucc_nonneg k)

theorem tay_nonneg (M : Nat) : ∀ K, Le 0 (tay (mq M) K)
  | 0 => one_nonneg
  | K + 1 => add_nonneg (tay_nonneg M K) (tm_nonneg M (K + 1))

theorem abs_invSucc (k : Nat) : Eqv (abs (invSucc k)) (invSucc k) := Q.eqv_refl _

theorem abs_one : Eqv (abs (1 : Q)) 1 := Q.eqv_refl _

/-- `|q^k/k!| ≤ M^k/k!` for `|q| ≤ M`. -/
theorem abs_tm_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) :
    ∀ k, Le (abs (tm q k)) (tm (mq M) k)
  | 0 => le_of_eqv_of_le (Q.eqv_symm abs_one) (Q.le_refl _)
  | k + 1 => by
    have e : Eqv (abs (tm q k * q * invSucc k)) (abs (tm q k) * abs q * invSucc k) :=
      Q.eqv_trans (abs_mul _ _) (Q.mul_respects (abs_mul _ _) (abs_invSucc k))
    exact le_of_eqv_of_le (Q.eqv_symm e)
      (Q.mul_le_mul (Q.mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Q.mul_le_mul (abs_nonneg _) (abs_tm_le hq k) (abs_nonneg _) hq)
        (invSucc_nonneg k) (Q.le_refl _))

/-! ## The tail bound -/

/-- From `2M ≤ k + 1` on the terms halve: `2 · tm (k+1) ≤ tm k`. -/
theorem half_step {t : Q} (ht : Le 0 t) {M k : Nat} (h : 2 * M ≤ k + 1) :
    Le (t * mq M * invSucc k + t * mq M * invSucc k) t := by
  have ha := num_nonneg_of_le ht
  unfold Le; simp only [add_num, add_den, mul_num, mul_den]
  simp only [mq, ofInt, invSucc, Int.natCast_mul]
  generalize t.num = a at ha ⊢
  generalize hb : (t.den : Int) = b
  have hb0 : 0 ≤ b := by rw [← hb]; exact Int.natCast_nonneg _
  have h' := Int.ofNat_le.2 h
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at h' ⊢
  have X : 0 ≤ a * b * b * ((k : Int) + 1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb0) hb0) (by omega)
  have s := Int.mul_le_mul_of_nonneg_left h' X
  calc (a * (M : Int) * 1 * (b * 1 * ((k : Int) + 1)) + a * M * 1 * (b * 1 * (k + 1))) * b
      = a * b * b * ((k : Int) + 1) * (2 * M) := by iring
    _ ≤ a * b * b * ((k : Int) + 1) * ((k : Int) + 1) := s
    _ = a * (b * 1 * ((k : Int) + 1) * (b * 1 * (k + 1))) := by iring

theorem tm_half {M k : Nat} (h : 2 * M ≤ k + 1) :
    Le (tm (mq M) (k + 1) + tm (mq M) (k + 1)) (tm (mq M) k) :=
  half_step (tm_nonneg M k) h

/-- The telescoping tail (additive form): `T_{K+d} + t_{K+d} ≤ T_K + t_K` for `K ≥ 2M`. -/
theorem tay_tail {M K : Nat} (hK : 2 * M ≤ K) :
    ∀ d, Le (tay (mq M) (K + d) + tm (mq M) (K + d)) (tay (mq M) K + tm (mq M) K)
  | 0 => Q.le_refl _
  | d + 1 => by
    have h := tm_half (M := M) (k := K + d) (by omega)
    have s := Q.add_le_add (Q.le_refl (tay (mq M) (K + d))) h
    exact Q.le_trans (le_of_eqv_of_le (Q.eqv_symm (Q.add_assoc _ _ _)) s) (tay_tail hK d)

/-- `|T_{K+d}(q) − T_K(q)| + T_K(M) ≤ T_{K+d}(M)` for `|q| ≤ M`. -/
theorem abs_tay_sub_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) (K : Nat) :
    ∀ d, Le (abs (tay q (K + d) - tay q K) + tay (mq M) K) (tay (mq M) (K + d))
  | 0 => le_of_le_of_eqv
      (Q.add_le_add (abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _)) (Q.zero_add' _)
  | d + 1 => by
    -- `T_{K+d+1}(q) − T_K(q) = (T_{K+d}(q) − T_K(q)) + t_{K+d+1}(q)`
    have e : Eqv (tay q (K + d) + tm q (K + d + 1) - tay q K)
        ((tay q (K + d) - tay q K) + tm q (K + d + 1)) := by
      unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
    have s1 := le_of_eqv_of_le (Q.eqv_symm (abs_respects e)) (Q.abs_add_le _ _)
    exact Q.le_trans (le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (Q.swap3 _ _ _))
      (Q.add_le_add (abs_tay_sub_le hq K d) (abs_tm_le hq (K + d + 1)))

/-- **The tail bound**: `|T_L(q) − T_K(q)| ≤ M^K/K!` for `2M ≤ K ≤ L` and `|q| ≤ M`. -/
theorem tay_close {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {K L : Nat} (hK : 2 * M ≤ K)
    (hKL : K ≤ L) : Le (abs (tay q L - tay q K)) (tm (mq M) K) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = K + d := ⟨L - K, by omega⟩
  have a := abs_tay_sub_le hq K d
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M (K + d))) (tay_tail hK d)
  exact le_of_add_le_add_right (le_of_le_of_eqv (Q.le_trans a b) (Q.add_comm _ _))

/-! ## The terms become small -/

theorem one_mul' (a : Q) : Eqv (ofInt 1 * a) a := by
  unfold Eqv; simp only [mul_num, mul_den, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem pow2_succ_mul (d : Nat) (x : Q) :
    Eqv (ofInt ((2 ^ (d + 1) : Nat) : Int) * x) (ofInt ((2 ^ d : Nat) : Int) * (x + x)) := by
  rw [Nat.pow_succ]
  unfold Eqv; simp only [mul_num, mul_den, add_num, add_den, ofInt,
    Int.natCast_mul, Int.cast_ofNat_Int]
  generalize ((2 ^ d : Nat) : Int) = P
  first | iring | (push_cast; iring)

/-- From `K ≥ 2M` on, `2^d · t_{K+d} ≤ t_K`. -/
theorem tm_pow_le {M K : Nat} (hK : 2 * M ≤ K) :
    ∀ d, Le (ofInt ((2 ^ d : Nat) : Int) * tm (mq M) (K + d)) (tm (mq M) K)
  | 0 => le_of_eqv_of_le (Q.eqv_symm (one_mul' _)) (Q.le_refl _)
  | d + 1 => le_of_eqv_of_le (Q.eqv_symm (pow2_succ_mul d _))
      (Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
        (add_nonneg (tm_nonneg M _) (tm_nonneg M _)) (tm_half (M := M) (k := K + d) (by omega)))
        (tm_pow_le hK d))

/-- `S · x ≤ A` and `A(j+1) ≤ S` give `x ≤ 1/(j+1)`, for `x ≥ 0`, `A ≥ 1`. -/
theorem le_invSucc_of {x : Q} (hx0 : Le 0 x) {S A j : Nat} (hA : 1 ≤ A)
    (hx : Le (ofInt (S : Int) * x) (ofInt (A : Int))) (h : A * (j + 1) ≤ S) :
    Le x (invSucc j) := by
  have ha := num_nonneg_of_le hx0
  unfold Le at hx ⊢
  change (S : Int) * x.num * 1 ≤ (A : Int) * ((1 * x.den : Nat) : Int) at hx
  change x.num * ((j + 1 : Nat) : Int) ≤ 1 * (x.den : Int)
  have h' := Int.ofNat_le.2 h
  have hA' := Int.ofNat_le.2 hA
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h' hA' hx ⊢
  generalize x.num = a at ha hx ⊢
  generalize (x.den : Int) = b at hx ⊢
  generalize (S : Int) = S' at h' hx
  generalize (A : Int) = A' at h' hA' hx
  have s1 := Int.mul_le_mul_of_nonneg_left h' ha
  have s2 : A' * (a * ((j : Int) + 1)) ≤ A' * (1 * b) := by
    calc A' * (a * ((j : Int) + 1)) = a * (A' * ((j : Int) + 1)) := by iring
      _ ≤ a * S' := s1
      _ = S' * a * 1 := by iring
      _ ≤ A' * (1 * b) := hx
  exact Int.le_of_mul_le_mul_left s2 (by omega)

/-- The ceiling `⌊|a|⌋ + 1`, as data. -/
def ceilQ (a : Q) : Nat := a.num.natAbs / a.den + 1

theorem ceilQ_pos (a : Q) : 1 ≤ ceilQ a := Nat.le_add_left 1 _

/-- `A = ⌈M^{2M}/(2M)!⌉`. -/
def Abd (M : Nat) : Nat := ceilQ (tm (mq M) (2 * M))

/-- `C = ⌈T_{2M}(M) + M^{2M}/(2M)!⌉`, the Lipschitz constant on `|q| ≤ M`. -/
def Cbd (M : Nat) : Nat := ceilQ (tay (mq M) (2 * M) + tm (mq M) (2 * M))

/-- The degree used at precision `n`: `2M + log₂(A(2n+2)) + 1`. -/
def deg (M n : Nat) : Nat := 2 * M + (Nat.log2 (Abd M * (2 * n + 1 + 1)) + 1)

theorem le_deg (M n : Nat) : 2 * M ≤ deg M n := Nat.le_add_right _ _

/-- **At the chosen degree the term is small**: `M^K/K! ≤ 1/(2n+2)`. -/
theorem tm_deg_le (M n : Nat) : Le (tm (mq M) (deg M n)) (invSucc (2 * n + 1)) :=
  le_invSucc_of (tm_nonneg M _) (ceilQ_pos _)
    (Q.le_trans (tm_pow_le (Nat.le_refl _) _) (Q.le_ceil _)) (Nat.le_of_lt Nat.lt_log2_self)

/-! ## The Lipschitz bound -/

theorem one_mul_sub_eqv (a b : Q) : Eqv (1 * a * invSucc 0 - 1 * b * invSucc 0) (a - b) := by
  have h0 : (1 : Q).num = 1 := rfl
  have h1 : (1 : Q).den = 1 := rfl
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul, h0, h1, invSucc]; first | iring | (push_cast; iring)

theorem mul_step_eqv (s t a b I : Q) :
    Eqv (s * a * I - t * b * I) ((s * (a - b) + b * (s - t)) * I) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

theorem lip_eqv (t0 δ : Q) (M k : Nat) :
    Eqv ((t0 * mq M * invSucc k * δ + mq M * (t0 * δ)) * invSucc (k + 1))
      (t0 * mq M * invSucc k * δ) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
  simp only [mq, ofInt, invSucc]
  simp only [Int.natCast_add, Int.natCast_one]; iring

/-- `|a^{k+1}/(k+1)! − b^{k+1}/(k+1)!| ≤ (M^k/k!) |a − b|` for `|a|, |b| ≤ M`. -/
theorem abs_tm_sub {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) :
    ∀ k, Le (abs (tm a (k + 1) - tm b (k + 1))) (tm (mq M) k * abs (a - b))
  | 0 => le_of_le_of_eqv (le_of_eqv_of_le (Q.eqv_symm (abs_respects (one_mul_sub_eqv a b)))
      (Q.le_refl _)) (Q.eqv_symm (one_mul' _))
  | k + 1 => by
    have e := Q.eqv_trans (abs_respects (mul_step_eqv (tm a (k + 1)) (tm b (k + 1)) a b
      (invSucc (k + 1)))) (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _)
        (abs_invSucc _)))
    have p1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul (tm a (k + 1)) (a - b)))
      (Q.mul_le_mul (abs_nonneg _) (abs_tm_le ha (k + 1)) (abs_nonneg _) (Q.le_refl _))
    have p2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) hb (abs_nonneg _) (abs_tm_sub ha hb k))
    have inner := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add p1 p2)
    exact le_of_eqv_of_le (Q.eqv_symm e)
      (le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) inner (invSucc_nonneg _) (Q.le_refl _))
        (lip_eqv _ _ M k))

theorem add_sub_add_left (c x y : Q) : Eqv ((c + x) - (c + y)) (x - y) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem add_mul' (x y z : Q) : Eqv ((x + y) * z) (x * z + y * z) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem abs_tay_sub_lip {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) :
    ∀ K, Le (abs (tay a (K + 1) - tay b (K + 1))) (tay (mq M) K * abs (a - b))
  | 0 => le_of_eqv_of_le (Q.eqv_symm (abs_respects (add_sub_add_left 1 _ _))) (abs_tm_sub ha hb 0)
  | K + 1 => by
    have s := le_of_eqv_of_le (Q.eqv_symm (abs_respects (Q.sub_step (tay a (K + 1))
      (tay b (K + 1)) (tm a (K + 2)) (tm b (K + 2))))) (Q.abs_add_le _ _)
    exact Q.le_trans s (le_of_le_of_eqv
      (Q.add_le_add (abs_tay_sub_lip ha hb K) (abs_tm_sub ha hb (K + 1)))
      (Q.eqv_symm (add_mul' _ _ _)))

theorem tay_mono (M K : Nat) : ∀ d, Le (tay (mq M) K) (tay (mq M) (K + d))
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (tay_mono M K d) (Q.le_add_of_nonneg_right (tm_nonneg M _))

/-- Every `T_K(M)` is below the Lipschitz constant `C`. -/
theorem tay_le_Cbd (M K : Nat) : Le (tay (mq M) K) (ofInt (Cbd M : Int)) := by
  refine Q.le_trans ?_ (Q.le_ceil _)
  cases Nat.decLe K (2 * M) with
  | isTrue h =>
    obtain ⟨d, hd⟩ : ∃ d, 2 * M = K + d := ⟨2 * M - K, by omega⟩
    have := tay_mono M K d
    rw [← hd] at this
    exact Q.le_trans this (Q.le_add_of_nonneg_right (tm_nonneg M _))
  | isFalse h =>
    obtain ⟨d, rfl⟩ : ∃ d, K = 2 * M + d := ⟨K - 2 * M, by omega⟩
    exact Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M _)) (tay_tail (Nat.le_refl _) d)

/-- **The Lipschitz bound**: `|T_K(a) − T_K(b)| ≤ C |a − b|` for `|a|, |b| ≤ M`, every `K`. -/
theorem tay_lip {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) :
    ∀ K, Le (abs (tay a K - tay b K)) (ofInt (Cbd M : Int) * abs (a - b))
  | 0 => abs_sub_self_le (Q.mul_nonneg (ofInt_nonneg _) (abs_nonneg _))
  | K + 1 => Q.le_trans (abs_tay_sub_lip ha hb K)
      (Q.mul_le_mul (tay_nonneg M K) (tay_le_Cbd M K) (abs_nonneg _) (Q.le_refl _))

/-! ## `exp` on the reals -/

/-- The index at which `exp x` reads `x`: `C(2n+2)`. -/
def expIdx (M n : Nat) : Nat := Cbd M * (2 * n + 1 + 1)

theorem le_expIdx (M n : Nat) : n ≤ expIdx M n := by
  have := Nat.le_mul_of_pos_left (2 * n + 1 + 1)
    (ceilQ_pos (tay (mq M) (2 * M) + tm (mq M) (2 * M)))
  unfold expIdx Cbd; omega

/-- At the chosen index the Lipschitz error is small: `C/(p+1) ≤ 1/(2n+2)`. -/
theorem lip_idx (M n : Nat) :
    Le (ofInt (Cbd M : Int) * invSucc (expIdx M n)) (invSucc (2 * n + 1)) :=
  ofInt_mul_invSucc_le (Nat.le_succ _)

theorem rearr_reg (X Y Z W : Q) : Eqv (X + ((Y + Z) + W)) ((X + Y) + (Z + W)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem rearr_resp (X Y Z : Q) : Eqv (X + (Y + Z)) ((X + Z) + Y) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem err4_eqv (C m : Nat) :
    Eqv (ofInt (C : Int) * R.err4 m) (ofInt ((4 * C : Nat) : Int) * invSucc m) := by
  unfold Eqv R.err4; simp only [add_num, add_den, mul_num, mul_den]
  simp only [ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **`exp`** as a function on the reals: `(exp x)ₙ = T_{K n}(x_{p n})`, with `M = bound x`, the
  degree `K n = deg M n` and the index `p n = C(2n+2)` computed. -/
def R.exp (x : R) : R where
  seq n := tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)
  reg m n := by
    -- split at the common degree `L = K m + K n`: tail, Lipschitz, tail
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hv := R.bound_spec x (expIdx (R.bound x) n)
    have t1 := Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x) n))))
      (tm_deg_le _ m)
    have t2 := Q.le_trans (tay_lip hu hv (deg (R.bound x) m + deg (R.bound x) n))
      (le_of_le_of_eqv (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) (x.reg _ _))
        (Q.mul_add _ _ _))
    have t2' := Q.le_trans t2 (Q.add_le_add (lip_idx _ m) (lip_idx _ n))
    have t3 := Q.le_trans
      (tay_close hv (le_deg _ n) (Nat.le_add_left (deg (R.bound x) n) (deg (R.bound x) m)))
      (tm_deg_le _ n)
    have tri := le_of_eqv_of_le
      (Q.eqv_symm (abs_respects (sub_split3
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x) n))
        (tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) m + deg (R.bound x) n))
        (tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2' t3)))
      (Q.eqv_trans (rearr_reg _ _ _ _) (Q.add_respects (invSucc_double m) (invSucc_double n)))

/-- **`exp` respects equality of reals**, by Bishop's criterion with `N j = 8C(j+1)`, where `C` is
  the Lipschitz constant for the common bound `bound x + bound x'`. -/
theorem R.exp_respects {x x' : R} (hx : R.Eqv x x') : R.Eqv (R.exp x) (R.exp x') :=
  R.eqv_of_eventually _ _ (fun j => 8 * Cbd (R.bound x + R.bound x') * (j + 1)) fun j m hm => by
    change Le (abs (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) -
      tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m))) (invSucc j)
    dsimp only at hm
    have hC : 1 ≤ Cbd (R.bound x + R.bound x') := ceilQ_pos _
    generalize hCdef : Cbd (R.bound x + R.bound x') = C at hC hm
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hu' := R.bound_spec x' (expIdx (R.bound x') m)
    have hu2 : Le (abs (x.seq (expIdx (R.bound x) m))) (mq (R.bound x + R.bound x')) :=
      Q.le_trans hu (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
    have hu2' : Le (abs (x'.seq (expIdx (R.bound x') m))) (mq (R.bound x + R.bound x')) :=
      Q.le_trans hu' (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))
    have t1 := Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x') m))))
      (tm_deg_le _ m)
    have t3 := Q.le_trans
      (tay_close hu' (le_deg _ m) (Nat.le_add_left (deg (R.bound x') m) (deg (R.bound x) m)))
      (tm_deg_le _ m)
    have h8 : 4 * C * (2 * j + 1 + 1) ≤ m + 1 := by
      have e : 4 * C * (2 * j + 1 + 1) = 8 * C * (j + 1) := by iring
      omega
    have hm2 : 2 * j + 1 ≤ m := by
      have := Nat.le_mul_of_pos_left (j + 1) hC
      have e : 8 * C * (j + 1) = 8 * (C * (j + 1)) := by iring
      omega
    have t2 := tay_lip hu2 hu2' (deg (R.bound x) m + deg (R.bound x') m)
    rw [hCdef] at t2
    have t2b := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (abs_nonneg _) (R.cross_close hx (le_expIdx _ m) (le_expIdx _ m))))
      (le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have t2c := Q.le_trans t2b (ofInt_mul_invSucc_le h8)
    have tri := le_of_eqv_of_le
      (Q.eqv_symm (abs_respects (sub_split3
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tay (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2c t3)))
      (Q.eqv_trans (rearr_resp _ _ _) (Q.add_respects (invSucc_double m) (Q.eqv_refl _)))
    exact le_of_le_of_eqv (Q.le_trans tot (Q.add_le_add (invSucc_anti hm2) (Q.le_refl _)))
      (invSucc_double j)

/-! ## Values: `exp 0 = 1` and `exp 1 = e` -/

theorem sub_respects_right {a b b' : Q} (h : Eqv b b') : Eqv (a - b) (a - b') :=
  Q.add_respects (Q.eqv_refl a) (Q.neg_respects h)

theorem tm_zero (k : Nat) : Eqv (tm 0 (k + 1)) 0 := by
  have h0 : (0 : Q).num = 0 := rfl
  unfold Eqv; simp only [tm, mul_num, h0, Int.mul_zero, Int.zero_mul]

theorem tay_zero : ∀ K, Eqv (tay 0 K) 1
  | 0 => Q.eqv_refl _
  | K + 1 => Q.eqv_trans (Q.add_respects (tay_zero K) (tm_zero K)) (by unfold Eqv; decide)

/-- **`exp 0 = 1`**. -/
theorem R.exp_zero : R.Eqv (R.exp (R.ofQ 0)) (R.ofQ 1) := fun n =>
  le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_symm (tay_zero _)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- `M^{2M+d}/(2M+d)! ≤ 1/(j+1)` once `d ≥ A(j+1)`. -/
theorem tm_small {M j d : Nat} (h : Abd M * (j + 1) ≤ d) :
    Le (tm (mq M) (2 * M + d)) (invSucc j) :=
  le_invSucc_of (tm_nonneg M _) (ceilQ_pos _)
    (Q.le_trans (tm_pow_le (Nat.le_refl _) d) (Q.le_ceil _))
    (Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self))

theorem tm_one_eqv : ∀ k, Eqv (tm 1 k) (term k)
  | 0 => Q.eqv_refl _
  | k + 1 => by
    refine Q.eqv_trans (Q.mul_respects (Q.mul_respects (tm_one_eqv k) (Q.eqv_refl 1))
      (Q.eqv_refl (invSucc k))) ?_
    have hf : fact (k + 1) = (k + 1) * fact k := rfl
    have h1 : (1 : Q).num = 1 := rfl
    have h1' : (1 : Q).den = 1 := rfl
    unfold Eqv; simp only [term, invSucc, mul_num, mul_den, h1, h1', hf, Int.natCast_mul,
      Int.natCast_add, Int.natCast_one]; iring

theorem partialE_eqv : ∀ i, Eqv (partialE i) (tay 1 i)
  | 0 => Q.eqv_refl _
  | i + 1 => Q.add_respects (partialE_eqv i) (Q.eqv_symm (tm_one_eqv (i + 1)))

theorem bound_one : R.bound (R.ofQ 1) = 3 := rfl

/-- **`exp 1 = e`**: the function `exp`, at the real `1`, agrees with `e = Σ 1/t!` built by
  completeness. Through the far degree `K + L`, both tails are small (`M = 3`). -/
theorem R.exp_one : R.Eqv (R.exp (R.ofQ 1)) e :=
  R.eqv_of_eventually _ _ (fun j => Abd 3 * (2 * j + 1 + 1) + 4) fun j m hm => by
    change Le (abs (tay 1 (deg (R.bound (R.ofQ 1)) m) - partialE (2 * m + 1 + 1))) (invSucc j)
    dsimp only at hm
    have h1 : Le (abs (1 : Q)) (mq 3) := by unfold Le; decide
    rw [bound_one]
    -- `L = 2m + 2 = 6 + d` with `d ≥ A(2j+2)`
    obtain ⟨d, hd⟩ : ∃ d, 2 * m + 1 + 1 = 2 * 3 + d := ⟨2 * m + 2 - 6, by omega⟩
    have hdA : Abd 3 * (2 * j + 1 + 1) ≤ d := by omega
    have hmj : 2 * j + 1 ≤ 2 * m + 1 := by
      have : 2 * j + 1 + 1 ≤ Abd 3 * (2 * j + 1 + 1) := Nat.le_mul_of_pos_left _ (ceilQ_pos _)
      omega
    have t1 := Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close h1 (le_deg 3 m) (Nat.le_add_right (deg 3 m) (2 * m + 1 + 1)))) (tm_deg_le 3 m))
      (invSucc_anti hmj)
    rw [hd] at t1
    have t2 := tay_close h1 (by omega) (Nat.le_add_left (2 * m + 1 + 1) (deg 3 m))
    rw [hd] at t2
    have t2' := Q.le_trans t2 (tm_small hdA)
    rw [hd]
    have e1 := abs_respects (sub_respects_right (a := tay 1 (deg 3 m)) (partialE_eqv (2 * 3 + d)))
    have tri := le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split (tay 1 (deg 3 m))
      (tay 1 (deg 3 m + (2 * 3 + d))) (tay 1 (2 * 3 + d))))) (Q.abs_add_le _ _)
    exact le_of_eqv_of_le (Q.eqv_symm e1)
      (le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 t2')) (invSucc_double j))

end TDLean.Constructive
