import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lemma A: valuations of odd-order points on `y² = x³ − x`

This is "Lemma A" of `docs/l4_scoping.md` §7.3.

Let `F` be a field containing `i` (`i² = −1`) with `2 ≠ 0` (e.g. `F ⊇ ℚ(i)`), and let `v` be a
(ℤ-valued) valuation on `F` with `v(2) > 0`. Let `P ≠ O` be a point of odd order on
`E : y² = x³ − x`, `x = x(P)`. Then

    v(x) = 0,   v(x² − 1) = v(2),   2·v(x² + 1) = 3·v(2),

and more finely `2·v(x ∓ 1) = v(2)`, `4·v(x ∓ i) = 3·v(2)`, and
`v(2(1+i)(x² − 1)/(x² + 1)) = v(2)` (the `μ₄`-orbit sum of §7.3).

## Formulation

* **No group law.** The doubling map on `x`-coordinates is `D(x) = (x² + 1)² / (4x(x² − 1))`.
  "Odd order" enters only through its consequence that `x` has a **periodic doubling orbit**
  (`LemnOrbit`): a sequence `x₀ = x`, `x_{j+1} = D(x_j)` with `x_k = x₀` for some `k ≥ 1` and
  `x_j(x_j² − 1) ≠ 0` for all `j` (no 2-torsion on the orbit). For odd order `n`, `2` is a unit mod
  `n`, so `2^k ≡ 1 (mod n)` for some `k ≥ 1` and `x(2^k P) = x(P)`. The step is stated without
  division: `x_{j+1} · 4x_j(x_j² − 1) = (x_j² + 1)²`.
* **The `(1+i)`-map** `M(x) = (x² − 1)/(2ix)` commutes with `D` (`lemn_comm_step`), so it carries a
  periodic orbit to a periodic orbit (`LemnOrbit.mapM`).
* **Field data, hand-rolled** (`LemnField`): a commutative ring with `i`, `i² = −1`, `2 ≠ 0` and an
  explicit inverse function on nonzero elements. (Mathlib's `Field` instance chain pulls in
  `Classical.choice` as soon as `⁻¹` or `/` is used, so it is avoided.)
* **Valuation, hand-rolled** (`LemnVal`): `v : F → ℤ`, multiplicative and ultrametric on nonzero
  elements, `v 1 = 0`. Half-integral statements are stated after clearing denominators.

## Proof (paper proof of §7.3)

If `v(x) < 0` then `v(D x) = v(x) − 2v(2)`; a strict decrease along a periodic orbit is absurd.
If `v(x) > 0` then `v(D x) = −2v(2) − v(x) < 0`, impossible by the first case. So `v(x_j) = 0` on
every periodic orbit; applied to the `M`-image orbit, `v(x² − 1) = v(2)`; then `v(D x) = 0` gives
`2v(x² + 1) = 3v(2)`.

## Status

Choice-free (`[propext, Quot.sound]`). Once Hecke's formula (route Z1) is formalised,
`lemnA_mu4_sum` gives (I2), i.e. `v₂(S_p) ≥ 4`; it is **not yet connected to `S_p`**.
-/

namespace LemniscateOddTorsion

variable {F : Type*} [CommRing F]

/-- Field data: `i² = −1`, `2 ≠ 0`, and an explicit inverse on nonzero elements. -/
structure LemnField (F : Type*) [CommRing F] where
  i : F
  inv : F → F
  hi : i ^ 2 = -1
  hinv : ∀ a : F, a ≠ 0 → a * inv a = 1
  h2 : (2 : F) ≠ 0

/-- A ℤ-valued non-archimedean valuation on the nonzero elements of `F`. -/
structure LemnVal (F : Type*) [CommRing F] where
  v : F → ℤ
  map_mul : ∀ a b : F, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  map_add : ∀ a b : F, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → ∀ c : ℤ, c ≤ v a → c ≤ v b → c ≤ v (a + b)
  map_one : v 1 = 0

/-- A periodic doubling orbit on `y² = x³ − x` avoiding 2-torsion:
`x_{j+1} = (x_j² + 1)² / (4x_j(x_j² − 1))`, `x_k = x_0`, `k ≥ 1`. -/
structure LemnOrbit (F : Type*) [CommRing F] where
  xs : ℕ → F
  k : ℕ
  hk : 1 ≤ k
  step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2
  per : xs k = xs 0
  ne0 : ∀ j, xs j ≠ 0
  ne1 : ∀ j, xs j ^ 2 - 1 ≠ 0

section field

variable (K : LemnField F)
include K

theorem LemnField.mul_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply hb
  have e : b = K.inv a * (a * b) := by
    rw [← mul_assoc, mul_comm (K.inv a) a, K.hinv a ha, one_mul]
  rw [e, h, mul_zero]

theorem LemnField.sq_ne {a : F} (ha : a ≠ 0) : a ^ 2 ≠ 0 := by
  rw [pow_two]; exact K.mul_ne ha ha

theorem LemnField.cancel {a x y : F} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  have e : ∀ z : F, z = z * a * K.inv a := fun z => by rw [mul_assoc, K.hinv a ha, mul_one]
  rw [e x, e y, h]

theorem LemnField.one_ne : (1 : F) ≠ 0 := by
  intro h; apply K.h2
  have : (2 : F) = 2 * 1 := by ring
  rw [this, h, mul_zero]

theorem LemnField.four_ne : (4 : F) ≠ 0 := by
  have : (4 : F) = 2 * 2 := by ring
  rw [this]; exact K.mul_ne K.h2 K.h2

theorem LemnField.i_ne : K.i ≠ 0 := by
  intro h
  have hi := K.hi
  rw [h, zero_pow (Nat.succ_ne_zero 1)] at hi
  exact K.one_ne (neg_eq_zero.mp hi.symm)

theorem LemnField.two_i_ne : 2 * K.i ≠ 0 := K.mul_ne K.h2 K.i_ne

theorem LemnField.one_add_i_ne : (1 + K.i : F) ≠ 0 := by
  intro h
  apply K.h2
  have : (2 : F) = (1 + K.i) * (1 - K.i) := by linear_combination K.hi
  rw [this, h, zero_mul]

end field

section valuation

variable (w : LemnVal F)

theorem LemnVal.v_neg_one (h1 : (1 : F) ≠ 0) : w.v (-1) = 0 := by
  have h := w.map_mul (-1) (-1) (neg_ne_zero.mpr h1) (neg_ne_zero.mpr h1)
  rw [neg_one_mul, neg_neg, w.map_one] at h
  omega

theorem LemnVal.v_neg (h1 : (1 : F) ≠ 0) (a : F) (ha : a ≠ 0) : w.v (-a) = w.v a := by
  have h := w.map_mul (-1) a (neg_ne_zero.mpr h1) ha
  rw [neg_one_mul, w.v_neg_one h1] at h
  omega

theorem LemnVal.v_pow2 (a : F) (ha : a ≠ 0) : w.v (a ^ 2) = 2 * w.v a := by
  rw [pow_two, w.map_mul a a ha ha]; ring

/-- Strict triangle inequality. -/
theorem LemnVal.v_add_eq (h1 : (1 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (hlt : w.v a < w.v b) : w.v (a + b) = w.v a := by
  have h1' := w.map_add a b ha hb hab (w.v a) (Int.le_refl _) (Int.le_of_lt hlt)
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
  have h2 := w.map_add (a + b) (-b) hab hnb (by rw [add_neg_cancel_right]; exact ha)
    (min (w.v (a + b)) (w.v b)) (Int.min_le_left _ _)
    (by rw [w.v_neg h1 b hb]; exact Int.min_le_right _ _)
  rw [add_neg_cancel_right] at h2
  omega

/-- Balancing: if `a = b + d`, `v a + v b = s` and `s ≤ 2 v d`, then `v a = v b`. -/
theorem LemnVal.balance (h1 : (1 : F) ≠ 0) (a b d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hsum : a = b + d) (s : ℤ) (hab : w.v a + w.v b = s) (hst : s ≤ 2 * w.v d) :
    w.v a = w.v b := by
  rcases Int.lt_trichotomy (w.v a) (w.v b) with h | h | h
  · have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    have hd' : d = a + -b := by rw [hsum]; ring
    have hd'' : a + -b ≠ 0 := by rw [← hd']; exact hd
    have e := w.v_add_eq h1 a (-b) ha hnb hd'' (by rw [w.v_neg h1 b hb]; exact h)
    rw [← hd'] at e
    omega
  · exact h
  · rcases Int.lt_trichotomy (w.v b) (w.v d) with h' | h' | h'
    · have hbd : b + d ≠ 0 := by rw [← hsum]; exact ha
      have e := w.v_add_eq h1 b d hb hd hbd h'
      rw [← hsum] at e
      omega
    · exact (show False by omega).elim
    · exact (show False by omega).elim

end valuation

section steps

variable (K : LemnField F) (w : LemnVal F)
include K

theorem LemnVal.v_four : w.v 4 = 2 * w.v 2 := by
  have : (4 : F) = 2 * 2 := by ring
  rw [this, w.map_mul 2 2 K.h2 K.h2]; ring

theorem LemnVal.v_i : w.v K.i = 0 := by
  have h := w.v_pow2 K.i K.i_ne
  rw [K.hi, w.v_neg_one K.one_ne] at h
  omega

theorem LemnVal.v_two_i : w.v (2 * K.i) = w.v 2 := by
  rw [w.map_mul _ _ K.h2 K.i_ne, w.v_i K]; ring

/-- `x² + 1 ≠ 0` along a doubling step (else `D(x) = 0`). -/
theorem step_ne2 {x x' : F} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx' : x' ≠ 0)
    (h : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) : x ^ 2 + 1 ≠ 0 := by
  intro h0
  apply K.mul_ne hx' (K.mul_ne (K.mul_ne K.four_ne hx) hx1)
  rw [h, h0, zero_pow (Nat.succ_ne_zero 1)]

/-- `v(D x)` in terms of `v(x)`, `v(x²+1)`, `v(x²−1)`. -/
theorem LemnVal.v_step {x x' : F} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx' : x' ≠ 0)
    (h : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) :
    w.v x' = 2 * w.v (x ^ 2 + 1) - (2 * w.v 2 + w.v x + w.v (x ^ 2 - 1)) := by
  have hx2 := step_ne2 K hx hx1 hx' h
  have e := congrArg w.v h
  rw [w.map_mul _ _ hx' (K.mul_ne (K.mul_ne K.four_ne hx) hx1),
    w.map_mul _ _ (K.mul_ne K.four_ne hx) hx1, w.map_mul _ _ K.four_ne hx, w.v_four K,
    w.v_pow2 _ hx2] at e
  omega

/-- Step 2: `v(x) < 0 ⇒ v(D x) = v(x) − 2v(2)`. -/
theorem LemnVal.v_step_neg {x x' : F} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx' : x' ≠ 0)
    (h : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) (hv : w.v x < 0) :
    w.v x' = w.v x - 2 * w.v 2 := by
  have h1 := K.one_ne
  have hx2 := step_ne2 K hx hx1 hx' h
  have hxx : x ^ 2 ≠ 0 := K.sq_ne hx
  have hsq := w.v_pow2 x hx
  have e1 : w.v (x ^ 2 + 1) = 2 * w.v x :=
    (w.v_add_eq h1 _ _ hxx h1 hx2 (by rw [hsq, w.map_one]; omega)).trans hsq
  have e2 : w.v (x ^ 2 - 1) = 2 * w.v x := by
    have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr h1
    rw [sub_eq_add_neg] at hx1 ⊢
    exact (w.v_add_eq h1 _ _ hxx hn hx1 (by rw [hsq, w.v_neg_one h1]; omega)).trans hsq
  rw [w.v_step K hx hx1 hx' h, e1, e2]; ring

/-- Step 3: `v(x) > 0 ⇒ v(D x) = −2v(2) − v(x)`. -/
theorem LemnVal.v_step_pos {x x' : F} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hx' : x' ≠ 0)
    (h : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) (hv : 0 < w.v x) :
    w.v x' = -(2 * w.v 2) - w.v x := by
  have h1 := K.one_ne
  have hx2 := step_ne2 K hx hx1 hx' h
  have hxx : x ^ 2 ≠ 0 := K.sq_ne hx
  have hsq := w.v_pow2 x hx
  have e1 : w.v (x ^ 2 + 1) = 0 := by
    have hx2' : 1 + x ^ 2 ≠ 0 := by rw [add_comm]; exact hx2
    rw [add_comm, ← w.map_one]
    exact w.v_add_eq h1 _ _ h1 hxx hx2' (by rw [hsq, w.map_one]; omega)
  have e2 : w.v (x ^ 2 - 1) = 0 := by
    have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr h1
    have hx1' : -1 + x ^ 2 ≠ 0 := by rw [← sub_eq_neg_add]; exact hx1
    rw [sub_eq_neg_add, ← w.v_neg_one h1]
    exact w.v_add_eq h1 _ _ hn hxx hx1' (by rw [hsq, w.v_neg_one h1]; omega)
  rw [w.v_step K hx hx1 hx' h, e1, e2]; ring

end steps

section algebra

variable (K : LemnField F)
include K

/-- **`D ∘ M = M ∘ D`**, division-free: if `y = M(x)`, `x' = D(x)`, `y' = M(x')`, then
`y' = D(y)`. (The `x`-maps of `[2]` and `[1+i]` commute.) -/
theorem lemn_comm_step {x x' y y' : F} (hx : x ≠ 0)
    (hy : y * (2 * K.i * x) = x ^ 2 - 1)
    (hxx : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2)
    (hyy : y' * (2 * K.i * x') = x' ^ 2 - 1) :
    y' * (4 * y * (y ^ 2 - 1)) = (y ^ 2 + 1) ^ 2 := by
  have hi := K.hi
  have hq : 2 * K.i * x ≠ 0 := K.mul_ne K.two_i_ne hx
  -- homogeneous form of `y' = M(x')` with `x' = N/Q`
  have hh : y' * (2 * K.i * (x ^ 2 + 1) ^ 2 * (4 * x * (x ^ 2 - 1)))
      = ((x ^ 2 + 1) ^ 2) ^ 2 - (4 * x * (x ^ 2 - 1)) ^ 2 := by
    linear_combination (4 * x * (x ^ 2 - 1)) ^ 2 * hyy
      + ((x ^ 2 + 1) ^ 2 + x' * (4 * x * (x ^ 2 - 1))
        - 2 * K.i * y' * (4 * x * (x ^ 2 - 1))) * hxx
  -- homogeneous form of `D` at `p/q`, `p = x² − 1`, `q = 2ix`
  have hp : y' * (4 * (x ^ 2 - 1) * (2 * K.i * x) * ((x ^ 2 - 1) ^ 2 - (2 * K.i * x) ^ 2))
      = ((x ^ 2 - 1) ^ 2 + (2 * K.i * x) ^ 2) ^ 2 := by
    linear_combination hh + (-32 * K.i * x ^ 3 * (x ^ 2 - 1) * y'
      - 4 * x ^ 2 * (2 * (x ^ 2 - 1) ^ 2 + 4 * K.i ^ 2 * x ^ 2 - 4 * x ^ 2)) * hi
  rw [← hy] at hp
  apply K.cancel (K.sq_ne (K.sq_ne hq))
  linear_combination hp

end algebra

section orbit

variable (K : LemnField F) (O : LemnOrbit F)
include K

theorem LemnOrbit.ne2 (j : ℕ) : O.xs j ^ 2 + 1 ≠ 0 :=
  step_ne2 K (O.ne0 j) (O.ne1 j) (O.ne0 (j + 1)) (O.step j)

theorem LemnOrbit.periodic (j : ℕ) : O.xs (j + O.k) = O.xs j := by
  induction j with
  | zero => rw [Nat.zero_add, O.per]
  | succ n ih =>
    have h := O.step (n + O.k)
    rw [ih, ← O.step n, Nat.add_right_comm] at h
    exact K.cancel (K.mul_ne (K.mul_ne K.four_ne (O.ne0 n)) (O.ne1 n)) h

theorem LemnOrbit.v_neg_decr (w : LemnVal F) (hv2 : 0 < w.v 2) (j : ℕ)
    (hj : w.v (O.xs j) < 0) (n : ℕ) : w.v (O.xs (j + n)) + n ≤ w.v (O.xs j) := by
  induction n with
  | zero => rw [Nat.add_zero]; omega
  | succ n ih =>
    have hneg : w.v (O.xs (j + n)) < 0 := by omega
    have e := w.v_step_neg K (O.ne0 _) (O.ne1 _) (O.ne0 _) (O.step (j + n)) hneg
    rw [← Nat.add_assoc, e]
    omega

/-- Steps 2–3: every point of a periodic doubling orbit is a unit. -/
theorem LemnOrbit.v_eq_zero (w : LemnVal F) (hv2 : 0 < w.v 2) (j : ℕ) :
    w.v (O.xs j) = 0 := by
  have noneg : ∀ m, ¬ w.v (O.xs m) < 0 := by
    intro m hm
    have h := O.v_neg_decr K w hv2 m hm O.k
    rw [O.periodic K] at h
    have hk := O.hk
    omega
  rcases Int.lt_trichotomy (w.v (O.xs j)) 0 with h | h | h
  · exact absurd h (noneg j)
  · exact h
  · have e := w.v_step_pos K (O.ne0 j) (O.ne1 j) (O.ne0 (j + 1)) (O.step j) h
    exact absurd (show w.v (O.xs (j + 1)) < 0 by omega) (noneg (j + 1))

/-- `M(x_j) = (x_j² − 1)/(2i x_j)`. -/
def LemnOrbit.ys (j : ℕ) : F := (O.xs j ^ 2 - 1) * K.inv (2 * K.i * O.xs j)

theorem LemnOrbit.ys_spec (j : ℕ) : O.ys K j * (2 * K.i * O.xs j) = O.xs j ^ 2 - 1 := by
  unfold LemnOrbit.ys
  rw [mul_assoc, mul_comm (K.inv _), K.hinv _ (K.mul_ne K.two_i_ne (O.ne0 j)), mul_one]

/-- The image of a periodic doubling orbit under the `(1+i)`-map is again one. -/
def LemnOrbit.mapM : LemnOrbit F where
  xs := O.ys K
  k := O.k
  hk := O.hk
  step j := lemn_comm_step K (O.ne0 j) (O.ys_spec K j) (O.step j) (O.ys_spec K (j + 1))
  per := by unfold LemnOrbit.ys; rw [O.per]
  ne0 j := by
    intro h
    apply O.ne1 j
    rw [← O.ys_spec K j, h, zero_mul]
  ne1 j := by
    intro h
    apply K.sq_ne (O.ne2 K j)
    have hi := K.hi
    have e : (O.ys K j ^ 2 - 1) * (2 * K.i * O.xs j) ^ 2 = (O.xs j ^ 2 + 1) ^ 2 := by
      linear_combination (O.ys K j * (2 * K.i * O.xs j) + (O.xs j ^ 2 - 1)) * O.ys_spec K j
        + (-4 * O.xs j ^ 2) * hi
    rw [← e, h, zero_mul]

end orbit

section main

variable (K : LemnField F) (O : LemnOrbit F) (w : LemnVal F)
include K

/-- **Lemma A**, part 1: `v(x) = 0` on a periodic doubling orbit. -/
theorem lemnA_v_x (hv2 : 0 < w.v 2) (j : ℕ) : w.v (O.xs j) = 0 :=
  O.v_eq_zero K w hv2 j

/-- **Lemma A**, part 2: `v(x² − 1) = v(2)`. -/
theorem lemnA_v_sq_sub (hv2 : 0 < w.v 2) (j : ℕ) : w.v (O.xs j ^ 2 - 1) = w.v 2 := by
  have h := (O.mapM K).v_eq_zero K w hv2 j
  have hx := O.v_eq_zero K w hv2 j
  change w.v (O.ys K j) = 0 at h
  have e := congrArg w.v (O.ys_spec K j)
  have hy0 : O.ys K j ≠ 0 := (O.mapM K).ne0 j
  rw [w.map_mul _ _ hy0 (K.mul_ne K.two_i_ne (O.ne0 j)), w.map_mul _ _ K.two_i_ne (O.ne0 j),
    w.v_two_i K, h, hx] at e
  omega

/-- **Lemma A**, part 3: `2·v(x² + 1) = 3·v(2)`. -/
theorem lemnA_v_sq_add (hv2 : 0 < w.v 2) (j : ℕ) :
    2 * w.v (O.xs j ^ 2 + 1) = 3 * w.v 2 := by
  have h := w.v_step K (O.ne0 j) (O.ne1 j) (O.ne0 (j + 1)) (O.step j)
  rw [O.v_eq_zero K w hv2 (j + 1), O.v_eq_zero K w hv2 j, lemnA_v_sq_sub K O w hv2 j] at h
  omega

/-- Finer: `2·v(x − 1) = v(2)` and `2·v(x + 1) = v(2)`. -/
theorem lemnA_v_sub_one (hv2 : 0 < w.v 2) (j : ℕ) :
    2 * w.v (O.xs j - 1) = w.v 2 ∧ 2 * w.v (O.xs j + 1) = w.v 2 := by
  have hx1 := O.ne1 j
  have hf : O.xs j ^ 2 - 1 = (O.xs j + 1) * (O.xs j - 1) := by ring
  have ha : O.xs j + 1 ≠ 0 := fun h => hx1 (by rw [hf, h, zero_mul])
  have hb : O.xs j - 1 ≠ 0 := fun h => hx1 (by rw [hf, h, mul_zero])
  have hm := lemnA_v_sq_sub K O w hv2 j
  rw [hf, w.map_mul _ _ ha hb] at hm
  have e := w.balance K.one_ne (O.xs j + 1) (O.xs j - 1) 2 ha hb K.h2 (by ring) _ hm
    (by omega)
  constructor <;> omega

/-- Finer: `4·v(x − i) = 3·v(2)` and `4·v(x + i) = 3·v(2)`. -/
theorem lemnA_v_sub_i (hv2 : 0 < w.v 2) (j : ℕ) :
    4 * w.v (O.xs j - K.i) = 3 * w.v 2 ∧ 4 * w.v (O.xs j + K.i) = 3 * w.v 2 := by
  have hx2 := O.ne2 K j
  have hi := K.hi
  have hf : O.xs j ^ 2 + 1 = (O.xs j + K.i) * (O.xs j - K.i) := by linear_combination hi
  have ha : O.xs j + K.i ≠ 0 := fun h => hx2 (by rw [hf, h, zero_mul])
  have hb : O.xs j - K.i ≠ 0 := fun h => hx2 (by rw [hf, h, mul_zero])
  have hm := lemnA_v_sq_add K O w hv2 j
  rw [hf, w.map_mul _ _ ha hb] at hm
  have e := w.balance K.one_ne (O.xs j + K.i) (O.xs j - K.i) (2 * K.i) ha hb K.two_i_ne
    (by ring) _ rfl (by rw [w.v_two_i K]; omega)
  constructor <;> omega

/-- `2·v(1 + i) = v(2)`. -/
theorem LemnVal.v_one_add_i : 2 * w.v (1 + K.i) = w.v 2 := by
  have hi := K.hi
  have e : (1 + K.i) ^ 2 = 2 * K.i := by linear_combination hi
  have h := w.v_pow2 (1 + K.i) K.one_add_i_ne
  rw [e, w.v_two_i K] at h
  omega

theorem LemnVal.v_inv {a : F} (ha : a ≠ 0) : w.v (K.inv a) = - w.v a := by
  have hia : K.inv a ≠ 0 := by
    intro h; apply K.one_ne; rw [← K.hinv a ha, h, mul_zero]
  have e := congrArg w.v (K.hinv a ha)
  rw [w.map_mul _ _ ha hia, w.map_one] at e
  omega

/-- **Corollary** (the `μ₄`-orbit sum of §7.3 has exact valuation `v(2)`):
`v(2(1+i)(x² − 1)/(x² + 1)) = v(2)`. -/
theorem lemnA_mu4_sum (hv2 : 0 < w.v 2) (j : ℕ) :
    w.v (2 * (1 + K.i) * (O.xs j ^ 2 - 1) * K.inv (O.xs j ^ 2 + 1)) = w.v 2 := by
  have h1i := K.one_add_i_ne
  have hinv0 : K.inv (O.xs j ^ 2 + 1) ≠ 0 := by
    intro h; apply K.one_ne; rw [← K.hinv _ (O.ne2 K j), h, mul_zero]
  rw [w.map_mul _ _ (K.mul_ne (K.mul_ne K.h2 h1i) (O.ne1 j)) hinv0,
    w.map_mul _ _ (K.mul_ne K.h2 h1i) (O.ne1 j), w.map_mul _ _ K.h2 h1i,
    lemnA_v_sq_sub K O w hv2 j, w.v_inv K (O.ne2 K j)]
  have a := lemnA_v_sq_add K O w hv2 j
  have b := w.v_one_add_i K
  omega

end main

/-- info: 'LemniscateOddTorsion.lemn_comm_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemn_comm_step
/-- info: 'LemniscateOddTorsion.lemnA_v_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_v_x
/-- info: 'LemniscateOddTorsion.lemnA_v_sq_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_v_sq_sub
/-- info: 'LemniscateOddTorsion.lemnA_v_sq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_v_sq_add
/-- info: 'LemniscateOddTorsion.lemnA_v_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_v_sub_one
/-- info: 'LemniscateOddTorsion.lemnA_v_sub_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_v_sub_i
/-- info: 'LemniscateOddTorsion.lemnA_mu4_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemnA_mu4_sum

end LemniscateOddTorsion
