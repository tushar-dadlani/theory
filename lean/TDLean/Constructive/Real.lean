/-
  TDLean.Constructive.Real -- Bishop-style reals: rational sequences with an explicit rate.

  Second rung of the constructive ladder. A real is a sequence of rationals `x n` (`n` meaning
  precision `1/(n+1)`) together with the PROOF OF ITS RATE as part of the data:

      |x m − x n| ≤ 1/(m+1) + 1/(n+1)        (Bishop's regular sequences)

  so a real never hides a limit that would have to be chosen. Two reals are equal when
  `|x n − y n| ≤ 2/(n+1)` for every `n`. Nothing here uses `Classical.choice`
  (guards in `TDLean/Audit/ConstructiveWave1.lean`).

  First inhabitant: `sqrt2`, the sequence `isqrt(2(n+1)²) / (n+1)`, with `isqrt` the integer
  square root by binary search, proved against its specification `k² ≤ n < (k+1)²` (mathlib's
  `Nat.sqrt` is choice-free as a definition, but its correctness lemmas are not). Regularity
      reduces, by squaring, to the
  two integer facts `k_m (n+1) < (k_n + 1)(m+1)` and the symmetric one.
-/
import TDLean.Core.Ring
import TDLean.Constructive.Rat

namespace TDLean.Constructive

open Q

/-! ## Integer square root, with its specification -/

/-- Binary search for the integer square root on `[lo, hi)`. -/
def isqrtAux (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then isqrtAux n ((lo + hi) / 2) hi
    else isqrtAux n lo ((lo + hi) / 2)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- The integer square root, by binary search (logarithmic, so it can actually be run). -/
def isqrt (n : Nat) : Nat := isqrtAux n 0 (n + 1)

/-- The search keeps `lo² ≤ n < hi²`, and stops at `hi = lo + 1`. -/
theorem isqrtAux_spec (n : Nat) : ∀ lo hi, lo * lo ≤ n → n < hi * hi →
    isqrtAux n lo hi * isqrtAux n lo hi ≤ n ∧ n < (isqrtAux n lo hi + 1) * (isqrtAux n lo hi + 1)
        := by
  intro lo hi
  induction lo, hi using isqrtAux.induct n with
  | case1 lo hi h hmid ih =>
    intro h1 h2; rw [isqrtAux, dif_pos h, if_pos hmid]; exact ih hmid h2
  | case2 lo hi h hmid ih =>
    intro h1 h2; rw [isqrtAux, dif_pos h, if_neg hmid]; exact ih h1 (Nat.lt_of_not_le hmid)
  | case3 lo hi h =>
    intro h1 h2; rw [isqrtAux, dif_neg h]
    -- `lo² ≤ n < hi²` forces `lo < hi`, and `¬ (lo + 1 < hi)` then gives `hi = lo + 1`
    have hlt : lo < hi := by
      cases Nat.decLt lo hi with
      | isTrue h' => exact h'
      | isFalse h' =>
        exfalso
        have := Nat.mul_self_le_mul_self (Nat.le_of_not_lt h'); omega
    have hhi : hi = lo + 1 := by omega
    subst hhi; exact ⟨h1, h2⟩

/-- `isqrt n` is the largest `k` with `k² ≤ n`. -/
theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) :=
  isqrtAux_spec n 0 (n + 1) (Nat.zero_le _) (by
    have : n < (n + 1) * (n + 1) := by
      have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by iring
      rw [e]; omega
    exact this)

/-- Uniqueness: any `k` with `k² ≤ n < (k+1)²` is `isqrt n` (so values can be certified
  without running the search). -/
theorem isqrt_eq_of {n k : Nat} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) : isqrt n = k := by
  have ⟨s1, s2⟩ := isqrt_spec n
  generalize isqrt n = r at s1 s2
  -- `r ≤ k`: else `(k+1)² ≤ r² ≤ n`; `k ≤ r`: else `(r+1)² ≤ k² ≤ n`
  have hrk : r ≤ k := by
    cases Nat.decLe r k with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      have h' : k + 1 ≤ r := Nat.lt_of_not_le h
      have := Nat.mul_self_le_mul_self h'; omega
  have hkr : k ≤ r := by
    cases Nat.decLe k r with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      have h' : r + 1 ≤ k := Nat.lt_of_not_le h
      have := Nat.mul_self_le_mul_self h'; omega
  omega

/-! ## Reals -/

/-- A Bishop real: a regular sequence of rationals. -/
structure R where
  seq : Nat → Q
  reg : ∀ m n, Le (abs (seq m - seq n)) (invSucc m + invSucc n)

namespace R

/-- Equality of reals: `|x n − y n| ≤ 2/(n+1)`. -/
def Eqv (x y : R) : Prop := ∀ n, Le (abs (x.seq n - y.seq n)) (invSucc n + invSucc n)

theorem eqv_refl (x : R) : Eqv x x := fun n =>
  abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))

theorem eqv_symm {x y : R} (h : Eqv x y) : Eqv y x := fun n =>
  le_of_eqv_of_le
    (Q.eqv_symm (Q.eqv_trans (abs_respects (sub_comm (y.seq n) (x.seq n))) (abs_neg _))) (h n)

/-- **Transitivity** (Bishop): through any index `j`, `|xₙ − zₙ| ≤ 2/(n+1) + 6/(j+1)`; this for
    every
  `j` gives `2/(n+1)` (`Q.le_of_forall_le_add_frac`, whose witness `j` is computed). -/
theorem eqv_trans {x y z : R} (h₁ : Eqv x y) (h₂ : Eqv y z) : Eqv x z := fun n => by
  apply le_of_forall_le_add_frac
  intro j
  have t := telescope (x.seq n) (x.seq j) (y.seq j) (z.seq j) (z.seq n)
  have s1 : Le (abs (((x.seq n - x.seq j) + (x.seq j - y.seq j)) +
      ((y.seq j - z.seq j) + (z.seq j - z.seq n))))
      ((abs (x.seq n - x.seq j) + abs (x.seq j - y.seq j)) +
        (abs (y.seq j - z.seq j) + abs (z.seq j - z.seq n))) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.abs_add_le _ _) (Q.abs_add_le _ _))
  have s2 : Le ((abs (x.seq n - x.seq j) + abs (x.seq j - y.seq j)) +
      (abs (y.seq j - z.seq j) + abs (z.seq j - z.seq n)))
      (((invSucc n + invSucc j) + (invSucc j + invSucc j)) +
        ((invSucc j + invSucc j) + (invSucc j + invSucc n))) :=
    Q.add_le_add (Q.add_le_add (x.reg n j) (h₁ j)) (Q.add_le_add (h₂ j) (z.reg j n))
  have s0 : Le (abs (x.seq n - z.seq n))
      ((abs (x.seq n - x.seq j) + abs (x.seq j - y.seq j)) +
        (abs (y.seq j - z.seq j) + abs (z.seq j - z.seq n))) :=
    le_of_eqv_of_le (Q.eqv_symm (abs_respects t)) s1
  exact le_of_le_of_eqv (Q.le_trans s0 s2) (six_bound n j)

/-- A rational as a constant sequence. -/
def ofQ (q : Q) : R :=
  ⟨fun _ => q, fun m n => abs_sub_self_le (add_nonneg (invSucc_nonneg m) (invSucc_nonneg n))⟩

/-- Addition: read both inputs at precision `1/(2n+2)`, so the two errors add up to `1/(n+1)`. -/
def add (x y : R) : R where
  seq n := x.seq (2 * n + 1) + y.seq (2 * n + 1)
  reg m n :=
    let a := x.seq (2 * m + 1); let b := y.seq (2 * m + 1)
    let c := x.seq (2 * n + 1); let d := y.seq (2 * n + 1)
    -- |(a+b) − (c+d)| = |(a−c) + (b−d)| ≤ |a−c| + |b−d| ≤ (·) + (·) = 1/(m+1) + 1/(n+1)
    le_of_le_of_eqv
      (le_of_le_of_eqv
        (Q.le_trans
          (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub a b c d))) (Q.abs_add_le _ _))
          (Q.add_le_add (x.reg (2 * m + 1) (2 * n + 1)) (y.reg (2 * m + 1) (2 * n + 1))))
        (add_add_add_comm _ _ _ _))
      (add_respects (invSucc_double m) (invSucc_double n))

/-- Negation, pointwise. -/
def neg (x : R) : R where
  seq n := -x.seq n
  reg m n :=
    le_of_eqv_of_le
      (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg (x.seq m) (x.seq n))) (abs_neg _)))
      (x.reg m n)

/-- `|a| ≤ ⌈|a|⌉`, the ceiling `(|num| + den − 1)/den` as data. -/
theorem abs_le_ceilN (a : Q) :
    Le (abs a) (ofInt (((a.num.natAbs + a.den - 1) / a.den : Nat) : Int)) := by
  unfold Le
  change ((a.num.natAbs : Nat) : Int) * ((1 : Nat) : Int) ≤
    (((a.num.natAbs + a.den - 1) / a.den : Nat) : Int) * ((a.den : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, ← Int.natCast_mul]
  apply Int.ofNat_le.2
  have h := Nat.div_add_mod (a.num.natAbs + a.den - 1) a.den
  have hr := Nat.mod_lt (a.num.natAbs + a.den - 1) a.den_pos
  have hd := a.den_pos
  rw [Nat.mul_comm] at h
  omega

/-- A bound carried as data: `|xₙ| ≤ ⌈|x₀|⌉ + 2` for every `n`. -/
def bound (x : R) : Nat := ((x.seq 0).num.natAbs + (x.seq 0).den - 1) / (x.seq 0).den + 2

theorem two_le_bound (x : R) : 2 ≤ bound x := Nat.le_add_left 2 _

theorem bound_spec (x : R) (n : Nat) : Le (abs (x.seq n)) (ofInt (bound x)) := by
  -- |xₙ| ≤ |x₀| + |xₙ − x₀| ≤ ⌈|x₀|⌉ + (1 + 1)
  have h1 : Le (abs (x.seq n)) (abs (x.seq 0) + abs (x.seq n - x.seq 0)) :=
    le_of_eqv_of_le (Q.eqv_symm (abs_respects (eq_add_sub (x.seq n) (x.seq 0)))) (Q.abs_add_le _ _)
  have h2 : Le (abs (x.seq n - x.seq 0)) (1 + 1) :=
    Q.le_trans (x.reg n 0) (Q.add_le_add (invSucc_le_one n) (invSucc_le_one 0))
  have h3 := Q.add_le_add (abs_le_ceilN (x.seq 0)) h2
  refine le_of_le_of_eqv (Q.le_trans h1 h3) ?_
  unfold Q.Eqv bound
  -- name `⌈|x₀|⌉` first: `push_cast` would otherwise turn `↑(natAbs _)` into the lattice `|·|`,
  -- which brings in `Classical.choice`
  generalize ((x.seq 0).num.natAbs + (x.seq 0).den - 1) / (x.seq 0).den = c
  simp only [add_num, add_den, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  first | iring | (push_cast; iring)

/-- Multiplication: with `B = bound x + bound y`, read both inputs at index `2B(n+1) − 1`, where
  their errors are `1/(2B(n+1))`; the product's error is then `B · (that) · 2`. -/
def mul (x y : R) : R where
  seq n := x.seq (2 * (bound x + bound y) * n + 2 * (bound x + bound y) - 1) *
    y.seq (2 * (bound x + bound y) * n + 2 * (bound x + bound y) - 1)
  reg m n := by
    generalize hB : bound x + bound y = B
    have hx' : bound x ≤ B := by rw [← hB]; exact Nat.le_add_right _ _
    have hy' : bound y ≤ B := by rw [← hB]; exact Nat.le_add_left _ _
    have hxB : ∀ k, Le (abs (x.seq k)) (ofInt B) := fun k =>
      Q.le_trans (bound_spec x k) (ofInt_le (Int.ofNat_le.2 hx'))
    have hyB : ∀ k, Le (abs (y.seq k)) (ofInt B) := fun k =>
      Q.le_trans (bound_spec y k) (ofInt_le (Int.ofNat_le.2 hy'))
    have hB1 : 1 ≤ B := by have : 2 ≤ bound x := Nat.le_add_left 2 _; omega
    -- |x_a y_a − x_b y_b| = |x_a (y_a − y_b) + y_b (x_a − x_b)| ≤ B(1/(a+1) + 1/(b+1)) · 2
    let a := 2 * B * m + 2 * B - 1
    let b := 2 * B * n + 2 * B - 1
    have e1 := abs_respects (mul_sub_mul (x.seq a) (y.seq a) (x.seq b) (y.seq b))
    have t1 := Q.abs_add_le (x.seq a * (y.seq a - y.seq b)) (y.seq b * (x.seq a - x.seq b))
    have p1 : Le (abs (x.seq a * (y.seq a - y.seq b))) (ofInt B * (invSucc a + invSucc b)) :=
      le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
        (Q.mul_le_mul (abs_nonneg _) (hxB a) (abs_nonneg _) (y.reg a b))
    have p2 : Le (abs (y.seq b * (x.seq a - x.seq b))) (ofInt B * (invSucc a + invSucc b)) :=
      le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
        (Q.mul_le_mul (abs_nonneg _) (hyB b) (abs_nonneg _) (x.reg a b))
    exact le_of_le_of_eqv (Q.le_trans (le_of_eqv_of_le (Q.eqv_symm e1) t1) (Q.add_le_add p1 p2))
      (mul_bound_arith B m n hB1)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Mul R := ⟨mul⟩

/-- Addition respects equality of reals: at index `p = 2n+1` the four errors `1/(p+1)` add to
  `2/(n+1)` exactly. -/
theorem add_respects {x x' y y' : R} (hx : Eqv x x') (hy : Eqv y y') : Eqv (x + y) (x' + y') :=
  fun n => le_of_le_of_eqv
    (Q.le_trans
      (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub (x.seq (2 * n + 1)) (y.seq (2 * n +
          1))
        (x'.seq (2 * n + 1)) (y'.seq (2 * n + 1))))) (Q.abs_add_le _ _))
      (Q.add_le_add (hx (2 * n + 1)) (hy (2 * n + 1))))
    (Q.add_respects (invSucc_double n) (invSucc_double n))

theorem neg_respects {x x' : R} (hx : Eqv x x') : Eqv (-x) (-x') := fun n =>
  le_of_eqv_of_le
    (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg (x.seq n) (x'.seq n))) (abs_neg _)))
    (hx n)

end R

/-! ## √2 -/

/-- `isqrt(2(n+1)²) / (n+1)`, within `1/(n+1)` of `√2`. -/
def sqrt2Seq (n : Nat) : Q := ⟨(isqrt (2 * (n + 1) * (n + 1)) : Int), n + 1, Nat.succ_pos n⟩

/-- The key integer fact: `k_m · N < (k_n + 1) · M`, where `M = m+1`, `N = n+1`,
  `k_m = isqrt(2M²)`. Squaring would otherwise give `2N²M² < 2M²N²`. -/
theorem sqrt2_cross (m n : Nat) :
    isqrt (2 * (m + 1) * (m + 1)) * (n + 1) < (isqrt (2 * (n + 1) * (n + 1)) + 1) * (m + 1) := by
  have hm := (isqrt_spec (2 * (m + 1) * (m + 1))).1
  have hn := (isqrt_spec (2 * (n + 1) * (n + 1))).2
  generalize isqrt (2 * (m + 1) * (m + 1)) = a at hm ⊢
  generalize isqrt (2 * (n + 1) * (n + 1)) = b at hn ⊢
  cases Nat.decLt (a * (n + 1)) ((b + 1) * (m + 1)) with
  | isTrue h => exact h
  | isFalse h =>
    exfalso
    have hle : (b + 1) * (m + 1) ≤ a * (n + 1) := Nat.le_of_not_lt h
    have sq := Nat.mul_self_le_mul_self hle
    -- ((b+1)M)² ≤ (aN)², but (b+1)²M² > 2N²M² ≥ a²N²
    have h1 : 2 * (n + 1) * (n + 1) * ((m + 1) * (m + 1)) <
        (b + 1) * (b + 1) * ((m + 1) * (m + 1)) :=
      Nat.mul_lt_mul_of_pos_right hn (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
    have h2 : a * a * ((n + 1) * (n + 1)) ≤ 2 * (m + 1) * (m + 1) * ((n + 1) * (n + 1)) :=
      Nat.mul_le_mul_right _ hm
    have e1 : (b + 1) * (m + 1) * ((b + 1) * (m + 1)) = (b + 1) * (b + 1) * ((m + 1) * (m + 1)) :=
        by
      iring
    have e2 : a * (n + 1) * (a * (n + 1)) = a * a * ((n + 1) * (n + 1)) := by iring
    have e3 : 2 * (n + 1) * (n + 1) * ((m + 1) * (m + 1)) =
        2 * (m + 1) * (m + 1) * ((n + 1) * (n + 1)) := by iring
    rw [e1, e2] at sq
    omega

theorem sqrt2_reg (m n : Nat) :
    Le (abs (sqrt2Seq m - sqrt2Seq n)) (invSucc m + invSucc n) := by
  have c1 := sqrt2_cross m n
  have c2 := sqrt2_cross n m
  unfold Le
  -- `|a/M − b/N| ≤ 1/M + 1/N` is `|aN − bM| · MN ≤ (N + M) · MN`
  change ((((isqrt (2 * (m + 1) * (m + 1)) : Int) * ((n + 1 : Nat) : Int) +
      -(isqrt (2 * (n + 1) * (n + 1)) : Int) * ((m + 1 : Nat) : Int)).natAbs : Int) *
      (((m + 1) * (n + 1) : Nat) : Int)) ≤
    (1 * ((n + 1 : Nat) : Int) + 1 * ((m + 1 : Nat) : Int)) * (((m + 1) * (n + 1) : Nat) : Int)
  generalize isqrt (2 * (m + 1) * (m + 1)) = a at c1 c2 ⊢
  generalize isqrt (2 * (n + 1) * (n + 1)) = b at c1 c2 ⊢
  apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  -- the cross inequalities in `ℤ`, with `M = ((m+1 : ℕ) : ℤ)` and `N = ((n+1 : ℕ) : ℤ)` kept atomic
  have c1' : (a : Int) * ((n + 1 : Nat) : Int) <
      (b : Int) * ((m + 1 : Nat) : Int) + ((m + 1 : Nat) : Int) := by
    have h := Int.ofNat_lt.2 c1
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add b 1] at h
    have e : ((b : Int) + ((1 : Nat) : Int)) * ((m + 1 : Nat) : Int) =
        b * ((m + 1 : Nat) : Int) + ((m + 1 : Nat) : Int) := by push_cast; iring
    rw [e] at h; exact h
  have c2' : (b : Int) * ((m + 1 : Nat) : Int) <
      (a : Int) * ((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) := by
    have h := Int.ofNat_lt.2 c2
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add a 1] at h
    have e : ((a : Int) + ((1 : Nat) : Int)) * ((n + 1 : Nat) : Int) =
        a * ((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) := by push_cast; iring
    rw [e] at h; exact h
  rw [Int.neg_mul]
  generalize (a : Int) * ((n + 1 : Nat) : Int) = P at c1' c2' ⊢
  generalize (b : Int) * ((m + 1 : Nat) : Int) = P' at c1' c2' ⊢
  cases Int.natAbs_eq (P + -P') with
  | inl h => rw [h] at *; omega
  | inr h => omega

/-- `√2` as a constructive real. -/
def sqrt2 : R := ⟨sqrt2Seq, sqrt2_reg⟩

/-! ## Positivity, with the witness as data -/

/-- `x > 0`: an index `n` with `xₙ > 1/(n+1)`, stored (a structure, not an `∃`), so the witness
  can be computed with. -/
structure R.Pos (x : R) where
  n : Nat
  witness : Lt (invSucc n) (x.seq n)

/-- `√2 > 0`, witnessed at `n = 1`: `x₁ = isqrt 8 / 2 = 1 > 1/2`. -/
def sqrt2_pos : R.Pos sqrt2 where
  n := 1
  witness := by
    have h : isqrt (2 * (1 + 1) * (1 + 1)) = 2 := isqrt_eq_of (by decide) (by decide)
    unfold Lt
    change (1 : Int) * ((1 + 1 : Nat) : Int) < ((isqrt (2 * (1 + 1) * (1 + 1)) : Nat) : Int) * ((1
        + 1 : Nat) : Int)
    rw [h]; decide

/-- `bound sqrt2 = ⌊|x₀|⌋ + 3 = isqrt 2 + 3 = 4`. -/
theorem sqrt2_bound : R.bound sqrt2 = 3 := by
  have h : isqrt (2 * (0 + 1) * (0 + 1)) = 1 := isqrt_eq_of (by decide) (by decide)
  unfold R.bound
  change (((isqrt (2 * (0 + 1) * (0 + 1)) : Int)).natAbs + (0 + 1) - 1) / (0 + 1) + 2 = 3
  rw [h]; rfl

/-- **`√2 · √2 = 2`** as reals. The product reads index `a` with `a + 1 = A = 12(n+1)`; with
  `k = isqrt(2A²)`: `|k² − 2A²| = 2A² − k² < 2k + 1 ≤ 4A + 1`, well inside `2/(n+1)`. -/
theorem sqrt2_mul_self : R.Eqv (sqrt2 * sqrt2) (R.ofQ 2) := by
  intro n
  have hb := sqrt2_bound
  unfold Le
  change (((isqrt (2 * (2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound
      sqrt2)
      - 1 + 1) * (2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2)
      - 1 + 1)) : Int) * (isqrt (2 * (2 * (R.bound sqrt2 + R.bound sqrt2) * n +
      2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1) * (2 * (R.bound sqrt2 + R.bound sqrt2) * n +
      2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1)) : Int) * ((1 : Nat) : Int) +
      -2 * (((2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2) - 1 +
          1) *
        (2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1) :
          Nat) : Int)).natAbs : Int) * (((n + 1) * (n + 1) : Nat) : Int) ≤
    (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) *
      ((((2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1) *
        (2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1)) *
            1 :
          Nat) : Int)
  have hA : 2 * (R.bound sqrt2 + R.bound sqrt2) * n + 2 * (R.bound sqrt2 + R.bound sqrt2) - 1 + 1 =
      12 * (n + 1) := by rw [hb]; omega
  rw [hA]
  have spec := isqrt_spec (2 * (12 * (n + 1)) * (12 * (n + 1)))
  generalize isqrt (2 * (12 * (n + 1)) * (12 * (n + 1))) = k at spec ⊢
  obtain ⟨s1, s2⟩ := spec
  -- `k ≤ 2A`: otherwise `(2A+1)² ≤ k² ≤ 2A²`
  have hk : k ≤ 2 * (12 * (n + 1)) := by
    cases Nat.decLe k (2 * (12 * (n + 1))) with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      have h' : 2 * (12 * (n + 1)) + 1 ≤ k := Nat.lt_of_not_le h
      have := Nat.mul_self_le_mul_self h'
      have e : (2 * (12 * (n + 1)) + 1) * (2 * (12 * (n + 1)) + 1) =
          4 * (12 * (n + 1) * (12 * (n + 1))) + 4 * (12 * (n + 1)) + 1 := by iring
      have e2 : 2 * (12 * (n + 1)) * (12 * (n + 1)) = 2 * (12 * (n + 1) * (12 * (n + 1))) := by iring
      omega
  -- the error `t = 2A² − k²` satisfies `t < 2k + 1`
  have e3 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by iring
  -- cast arithmetic only: `push_cast` would rewrite `↑(natAbs _)` to the lattice `|·|` (choice)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int]
  generalize hN : ((n : Int) + 1) = N
  have hN0 : 0 ≤ N := by omega
  -- casts by `Int.ofNat_le`/`Int.ofNat_lt` (`exact_mod_cast` goes through choice-using
  -- order lemmas)
  have hK : (k : Int) ≤ 24 * N := by
    have := Int.ofNat_le.2 (show k ≤ 24 * (n + 1) by omega)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at this
    rw [← hN]; exact this
  have hlo : (k : Int) * k ≤ 2 * (12 * N) * (12 * N) := by
    have := Int.ofNat_le.2 s1
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at this
    rw [← hN]; exact this
  have hhi : 2 * (12 * N) * (12 * N) < (k : Int) * k + 2 * k + 1 := by
    rw [e3] at s2
    have := Int.ofNat_lt.2 s2
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at this
    rw [← hN]; exact this
  have e4 : (k : Int) * k * 1 + -2 * (12 * N * (12 * N)) = (k : Int) * k - 2 * (12 * N) * (12 * N)
      := by
    iring
  rw [e4]
  generalize hP : (k : Int) * k = P at hlo hhi ⊢
  generalize hQ : 2 * (12 * N) * (12 * N) = Q at hlo hhi ⊢
  -- `|P − Q| = Q − P ≤ 2k ≤ 64N`, and `64N · N² ≤ 2N · (16N)²`
  have ht : ((P - Q).natAbs : Int) ≤ 48 * N := by
    cases Int.natAbs_eq (P - Q) with
    | inl h => omega
    | inr h => omega
  have hNN : 0 ≤ N * N := Int.mul_nonneg hN0 hN0
  calc ((P - Q).natAbs : Int) * (N * N) ≤ 48 * N * (N * N) :=
        Int.mul_le_mul_of_nonneg_right ht hNN
    _ ≤ (1 * N + 1 * N) * (12 * N * (12 * N) * 1) := by
        have : (1 * N + 1 * N) * (12 * N * (12 * N) * 1) = 288 * N * (N * N) := by iring
        rw [this]
        exact Int.mul_le_mul_of_nonneg_right (by omega) hNN

/-! ## Bishop's criterion -/

/-- **Equality from eventual closeness**, with the index function `N` as data: if from `N j` on
  `|xₘ − yₘ| ≤ 1/(j+1)`, then `x = y`. Through the far index `m = N j + n + j`. -/
theorem R.eqv_of_eventually (x y : R) (N : Nat → Nat)
    (h : ∀ j m, N j ≤ m → Le (abs (x.seq m - y.seq m)) (invSucc j)) : R.Eqv x y := fun n =>
  le_of_forall_le_add_frac fun j => by
    have hm1 : n ≤ N j + n + j := by omega
    have hm2 : j ≤ N j + n + j := by omega
    have a1 := Q.le_trans (x.reg n (N j + n + j)) (Q.add_le_add (Q.le_refl _) (invSucc_anti hm2))
    have a2 := h j (N j + n + j) (by omega)
    have a3 := Q.le_trans (y.reg (N j + n + j) n) (Q.add_le_add (invSucc_anti hm2) (Q.le_refl _))
    have tri := le_of_eqv_of_le
      (Q.eqv_symm (abs_respects (sub_split3 (x.seq n) (x.seq (N j + n + j)) (y.seq (N j + n + j))
        (y.seq n))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := Q.le_trans tri (Q.add_le_add a1 (Q.add_le_add a2 a3))
    exact Q.le_trans (le_of_le_of_eqv tot (crit_bound_eqv n j))
      (Q.add_le_add (Q.le_refl _) (frac_le_frac (by decide) j))

/-! ## Reciprocal, from a lower bound carried as data -/

/-- `x` is bounded below by `1/(c+1)` from index `K` on (the data a reciprocal needs). -/
structure R.PosBound (x : R) where
  K : Nat
  c : Nat
  bound : ∀ m, K ≤ m → Le (invSucc c) (x.seq m)

/-- The index at which `1/x` reads `x`: `K + (c+1)²(n+1)`. -/
def R.PosBound.idx {x : R} (hx : R.PosBound x) (n : Nat) : Nat :=
  hx.K + (hx.c + 1) * (hx.c + 1) * (n + 1)

/-- **The reciprocal** `1/x`: `|1/x_p − 1/x_q| ≤ (c+1)² |x_p − x_q|`, and `p` is chosen so that
  `(c+1)²/(p+1) ≤ 1/(n+1)`. -/
def R.inv (x : R) (hx : R.PosBound x) : R where
  seq n := Q.inv (x.seq (hx.idx n)) (num_pos_of_ge (hx.bound _ (Nat.le_add_right _ _)))
  reg m n := by
    have ha := hx.bound (hx.idx m) (Nat.le_add_right _ _)
    have hb := hx.bound (hx.idx n) (Nat.le_add_right _ _)
    have h1 := inv_sub_le ha hb
    have h2 : Le (ofInt (((hx.c + 1) * (hx.c + 1) : Nat) : Int) * abs (x.seq (hx.idx m) - x.seq
        (hx.idx n)))
        (ofInt (((hx.c + 1) * (hx.c + 1) : Nat) : Int) * (invSucc (hx.idx m) + invSucc (hx.idx
            n))) :=
      Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) (x.reg _ _)
    have hm : (hx.c + 1) * (hx.c + 1) * (m + 1) ≤ hx.idx m + 1 := by unfold R.PosBound.idx; omega
    have hn : (hx.c + 1) * (hx.c + 1) * (n + 1) ≤ hx.idx n + 1 := by unfold R.PosBound.idx; omega
    have h3 := le_of_eqv_of_le (Q.eqv_symm (Q.mul_add _ _ _))
      (Q.add_le_add (ofInt_mul_invSucc_le hm) (ofInt_mul_invSucc_le hn))
    exact Q.le_trans h1 (Q.le_trans h2 h3)

/-- The witness index's margin gives a lower bound: with `xₙ = a/b > 1/(n+1)` and `q = b(n+1)`,
  `xₙ ≥ 1/(2q) + 1/(n+1) + 1/(2q)`. -/
theorem R.Pos.margin {x : R} (hp : R.Pos x) :
    Le (invSucc (2 * ((x.seq hp.n).den * (hp.n + 1)) - 1) +
      (invSucc hp.n + invSucc (2 * ((x.seq hp.n).den * (hp.n + 1)) - 1))) (x.seq hp.n) := by
  have hw := hp.witness
  unfold Lt at hw
  have hq : 1 ≤ (x.seq hp.n).den * (hp.n + 1) :=
    Nat.mul_pos (x.seq hp.n).den_pos (Nat.succ_pos _)
  have hc : 2 * ((x.seq hp.n).den * (hp.n + 1)) - 1 + 1 = 2 * ((x.seq hp.n).den * (hp.n + 1)) := by
    omega
  unfold Le; simp only [add_num, add_den]
  dsimp only [invSucc]
  rw [hc]
  have hw' : (1 : Int) * ((x.seq hp.n).den : Int) < (x.seq hp.n).num * ((hp.n + 1 : Nat) : Int) :=
      hw
  generalize (x.seq hp.n).num = a at hw' ⊢
  generalize hB : ((x.seq hp.n).den : Int) = B at hw' ⊢
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int, hB] at hw' ⊢
  generalize hN : ((hp.n : Int) + 1) = N at hw' ⊢
  have hB0 : 0 ≤ B := by rw [← hB]; exact Int.natCast_nonneg _
  have hN0 : 0 ≤ N := by omega
  -- `B(2N + 2BN) = 2BN(1 + B) ≤ 2BN · aN`
  have key : 1 + B ≤ a * N := by omega
  have h2BN : 0 ≤ 2 * B * N := Int.mul_nonneg (Int.mul_nonneg (by decide) hB0) hN0
  have s := Int.mul_le_mul_of_nonneg_left key h2BN
  have hC : 0 ≤ 2 * (B * N) := by have := Int.mul_nonneg hB0 hN0; omega
  have s2 := Int.mul_le_mul_of_nonneg_left s hC
  have e1 : (1 * (N * (2 * (B * N))) + (1 * (2 * (B * N)) + 1 * N) * (2 * (B * N))) * B =
      2 * (B * N) * (2 * B * N * (1 + B)) := by iring
  have e2 : a * (2 * (B * N) * (N * (2 * (B * N)))) = 2 * (B * N) * (2 * B * N * (a * N)) := by iring
  rw [e1, e2]; exact s2

/-- **From a positivity witness to a lower bound**: from index `c = 2q − 1` on (`q = b(n+1)`),
  `xₘ ≥ xₙ − 1/(n+1) − 1/(m+1) ≥ 1/(c+1)`. -/
def R.Pos.toPosBound {x : R} (hp : R.Pos x) : R.PosBound x where
  K := 2 * ((x.seq hp.n).den * (hp.n + 1)) - 1
  c := 2 * ((x.seq hp.n).den * (hp.n + 1)) - 1
  bound m hm := by
    have h1 := le_add_of_abs_sub_le (x.reg hp.n m)
    have h2 := Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add (Q.le_refl _) (invSucc_anti
        hm)))
      hp.margin
    exact le_of_add_le_add_right (Q.le_trans h2 h1)

/-- **`x · (1/x) = 1`**, by Bishop's criterion with `N j = 2(c+1)(j+1)`: at the product's index
  `a`, `|x_a / x_{p(a)} − 1| = |x_a − x_{p(a)}| · |1/x_{p(a)}| ≤ (2/(a+1)) (c+1) ≤ 1/(j+1)`. -/
theorem R.mul_inv (x : R) (hx : R.PosBound x) : R.Eqv (x * R.inv x hx) (R.ofQ 1) :=
  R.eqv_of_eventually _ _ (fun j => 2 * (hx.c + 1) * (j + 1)) fun j m hm => by
    change Le (abs (x.seq (2 * (R.bound x + R.bound (R.inv x hx)) * m +
        2 * (R.bound x + R.bound (R.inv x hx)) - 1) *
      (R.inv x hx).seq (2 * (R.bound x + R.bound (R.inv x hx)) * m +
        2 * (R.bound x + R.bound (R.inv x hx)) - 1) - 1)) (invSucc j)
    have hB1 : 1 ≤ R.bound x + R.bound (R.inv x hx) := by
      have : 2 ≤ R.bound x := Nat.le_add_left 2 _
      omega
    generalize R.bound x + R.bound (R.inv x hx) = B at hB1 ⊢
    -- `a` is the product's index, `p(a) = hx.idx a ≥ a` the reciprocal's
    dsimp only at hm
    have hBm : m ≤ 2 * B * m := Nat.le_mul_of_pos_left m (show 0 < 2 * B by omega)
    have ha : 2 * (hx.c + 1) * (j + 1) ≤ 2 * B * m + 2 * B - 1 + 1 := by
      generalize 2 * B * m = T at hBm ⊢
      generalize 2 * (hx.c + 1) * (j + 1) = C at hm ⊢
      omega
    have hpa : 2 * B * m + 2 * B - 1 ≤ hx.idx (2 * B * m + 2 * B - 1) := by
      unfold R.PosBound.idx
      have := Nat.le_mul_of_pos_left (2 * B * m + 2 * B - 1 + 1)
        (Nat.mul_pos (Nat.succ_pos hx.c) (Nat.succ_pos hx.c))
      generalize (hx.c + 1) * (hx.c + 1) * (2 * B * m + 2 * B - 1 + 1) = P at this ⊢
      omega
    have hb := hx.bound (hx.idx (2 * B * m + 2 * B - 1)) (Nat.le_add_right _ _)
    have e1 := abs_respects (mul_inv_sub_one (x.seq (2 * B * m + 2 * B - 1))
      (x.seq (hx.idx (2 * B * m + 2 * B - 1))) (num_pos_of_ge hb))
    have e2 := abs_mul (x.seq (2 * B * m + 2 * B - 1) - x.seq (hx.idx (2 * B * m + 2 * B - 1)))
      (Q.inv (x.seq (hx.idx (2 * B * m + 2 * B - 1))) (num_pos_of_ge hb))
    have b1 := Q.mul_le_mul (abs_nonneg _)
      (x.reg (2 * B * m + 2 * B - 1) (hx.idx (2 * B * m + 2 * B - 1))) (abs_nonneg _) (abs_inv_le
          hb)
    exact le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans e1 e2)) (Q.le_trans b1 (two_err_le hpa ha))

/-! ## Multiplication respects equality -/

/-- Four errors `1/(m+1)`. -/
def R.err4 (m : Nat) : Q := (invSucc m + invSucc m) + (invSucc m + invSucc m)

/-- **Cross-index closeness**: if `x = x'`, then `|x_a − x'_b| ≤ 4/(m+1)` for `a, b ≥ m`
  (through `x_b`: `|x_a − x_b| ≤ 1/(a+1) + 1/(b+1)` and `|x_b − x'_b| ≤ 2/(b+1)`). -/
theorem R.cross_close {x x' : R} (hx : R.Eqv x x') {a b m : Nat} (ha : m ≤ a) (hb : m ≤ b) :
    Le (abs (x.seq a - x'.seq b)) (R.err4 m) :=
  Q.le_trans
    (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split (x.seq a) (x.seq b) (x'.seq b))))
      (Q.abs_add_le _ _))
    (Q.add_le_add
      (Q.le_trans (x.reg a b) (Q.add_le_add (invSucc_anti ha) (invSucc_anti hb)))
      (Q.le_trans (hx b) (Q.add_le_add (invSucc_anti hb) (invSucc_anti hb))))

/-- The bookkeeping: `C · 4/(m+1) + C · 4/(m+1) = 8C · 1/(m+1)`. -/
theorem R.err8_eqv (C m : Nat) :
    Q.Eqv (ofInt (C : Int) * R.err4 m + ofInt (C : Int) * R.err4 m)
      (ofInt ((8 * C : Nat) : Int) * invSucc m) := by
  unfold Q.Eqv R.err4; simp only [add_num, add_den, mul_num, mul_den]
  simp only [ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- The product's read index `2B(m+1) − 1` is at least `m`. -/
theorem R.le_mul_idx {B : Nat} (m : Nat) (hB : 1 ≤ B) : m ≤ 2 * B * m + 2 * B - 1 := by
  have := Nat.le_mul_of_pos_left m (show 0 < 2 * B by omega)
  generalize 2 * B * m = T at this ⊢
  omega

/-- **Multiplication respects equality of reals**: by Bishop's criterion with `N j = 8C(j+1)`,
  `C = bound x + bound y'`. With `a`, `a'` the two products' read indices (both `≥ m`),
  `|x_a y_a − x'_{a'} y'_{a'}| ≤ |x_a| |y_a − y'_{a'}| + |y'_{a'}| |x_a − x'_{a'}| ≤ 8C/(m+1)`. -/
theorem R.mul_respects {x x' y y' : R} (hx : R.Eqv x x') (hy : R.Eqv y y') :
    R.Eqv (x * y) (x' * y') :=
  R.eqv_of_eventually _ _ (fun j => 8 * (R.bound x + R.bound y') * (j + 1)) fun j m hm => by
    change Le (abs (x.seq (2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1) *
        y.seq (2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1) -
      x'.seq (2 * (R.bound x' + R.bound y') * m + 2 * (R.bound x' + R.bound y') - 1) *
        y'.seq (2 * (R.bound x' + R.bound y') * m + 2 * (R.bound x' + R.bound y') - 1)))
      (invSucc j)
    have hB : 1 ≤ R.bound x + R.bound y := by
      have : 2 ≤ R.bound x := Nat.le_add_left 2 _
      omega
    have hB' : 1 ≤ R.bound x' + R.bound y' := by
      have : 2 ≤ R.bound x' := Nat.le_add_left 2 _
      omega
    have ha := R.le_mul_idx m hB
    have ha' := R.le_mul_idx m hB'
    generalize 2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1 = a at ha ⊢
    generalize 2 * (R.bound x' + R.bound y') * m + 2 * (R.bound x' + R.bound y') - 1 = a' at ha' ⊢
    have hC : ∀ {u v : Nat}, u ≤ u + v ∧ v ≤ u + v := fun {u v} =>
      ⟨Nat.le_add_right u v, Nat.le_add_left v u⟩
    have bx : Le (abs (x.seq a)) (ofInt ((R.bound x + R.bound y' : Nat) : Int)) :=
      Q.le_trans (R.bound_spec x a) (ofInt_le (Int.ofNat_le.2 hC.1))
    have by' : Le (abs (y'.seq a')) (ofInt ((R.bound x + R.bound y' : Nat) : Int)) :=
      Q.le_trans (R.bound_spec y' a') (ofInt_le (Int.ofNat_le.2 hC.2))
    have e1 := abs_respects (mul_sub_mul (x.seq a) (y.seq a) (x'.seq a') (y'.seq a'))
    have t1 := Q.abs_add_le (x.seq a * (y.seq a - y'.seq a')) (y'.seq a' * (x.seq a - x'.seq a'))
    have p1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) bx (abs_nonneg _) (R.cross_close hy ha ha'))
    have p2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) by' (abs_nonneg _) (R.cross_close hx ha ha'))
    have tot := le_of_le_of_eqv (Q.le_trans (le_of_eqv_of_le (Q.eqv_symm e1) t1)
      (Q.add_le_add p1 p2)) (R.err8_eqv _ m)
    exact Q.le_trans tot (ofInt_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-- Every approximation of `√2` is `≥ 1`: `isqrt(2(m+1)²) ≥ m + 1`. -/
def sqrt2_posBound : R.PosBound sqrt2 where
  K := 0
  c := 0
  bound m _ := by
    have ⟨_, s2⟩ := isqrt_spec (2 * (m + 1) * (m + 1))
    have hk : m + 1 ≤ isqrt (2 * (m + 1) * (m + 1)) := by
      cases Nat.decLe (m + 1) (isqrt (2 * (m + 1) * (m + 1))) with
      | isTrue h => exact h
      | isFalse h =>
        exfalso
        have h' : isqrt (2 * (m + 1) * (m + 1)) + 1 ≤ m + 1 := Nat.lt_of_not_le h
        have := Nat.mul_self_le_mul_self h'
        have e : 2 * (m + 1) * (m + 1) = (m + 1) * (m + 1) + (m + 1) * (m + 1) := by iring
        omega
    unfold Le
    change (1 : Int) * ((m + 1 : Nat) : Int) ≤ ((isqrt (2 * (m + 1) * (m + 1)) : Nat) : Int) * ((0
        + 1 : Nat) : Int)
    rw [Int.one_mul, Nat.zero_add, Int.natCast_one, Int.mul_one]
    exact Int.ofNat_le.2 hk

/-- `1/√2`. -/
def invSqrt2 : R := R.inv sqrt2 sqrt2_posBound

end TDLean.Constructive
