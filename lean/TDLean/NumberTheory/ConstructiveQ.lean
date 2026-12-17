import TDLean.NumberTheory.CoqCover2
import TDLean.NumberTheory.CoqCover3
import TDLean.NumberTheory.CyclicDistance
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): NumberTheory

Counterparts over `TDLean.Core.QRat` of the A3 rows of `NumberTheory`: `CoqCover2.QInt`
(`QInterval.v`), `CoqCover3.BinSearch` (`BinarySearchOfMath.v`), `CoqCover3.IEEE`
(`tdfloat_ieee_resolution.v`) and `CyclicDistance.one_tenth_not_dyadic`. Each `…_constructive`
is within `[propext, Quot.sound]`; each `…_of_constructive` recovers the original statement
through `TDLean.NumberTheory.QRatBridge` (and uses choice, as the original does).

Two A-proof rows, `QInt.q_interval_equiv` and `QInt.q_interval_eq`, have statements that use
only core `Rat`'s order (which is choice-free); they are re-proved over `ℚ` with core's
`Rat.not_le` (`…_constructive`, same statement).

`ieee_add_not_associative` is proved by contradiction in the original. The counterpart finds the
witness: with `e = fl (1/10) − 1/10` and `N = e.den`, only the `2N` instances
`(0, 1/10, k·e − 1/10)` and `(k·e, 0, 0)`, `k < N`, are used; their equalities are decidable, so
either one fails (a witness) or all hold and `fl` is `e`-periodic on `0, e, …, N·e = e.num`,
which contradicts `fl (e.num) = e.num ≠ 0 = fl 0`.
-/

set_option linter.unnecessarySimpa false

namespace TDLean.NumberTheory.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-! ## `CoqCover2.QInt` -/

section QInt

open TDLean.NumberTheory.CoqCover2.QInt

/-- `q_in_interval` over `QRat`. -/
abbrev q_in_intervalQ (q : QRat) : Prop := 0 < q ∧ q ≤ 1

theorem q_interval_table_constructive :
    q_in_intervalQ (1 / 2) ∧ q_in_intervalQ (1 / 3) ∧ q_in_intervalQ 1 ∧
    ¬ q_in_intervalQ 0 ∧ ¬ q_in_intervalQ (3 / 2) := by
  decide

/-- `Q_midpoint` over `QRat`. -/
def Q_midpointQ (q1 q2 : QRat) : QRat := (q1 + q2) / 2

theorem Q_midpoint_between_constructive (q1 q2 : QRat) (h : q1 < q2) :
    q1 < Q_midpointQ q1 q2 ∧ Q_midpointQ q1 q2 < q2 := by
  unfold Q_midpointQ
  have hx : 0 < (q2 - q1) / 2 := QRat.div_pos (QRat.sub_pos.2 h) (by decide)
  have e1 : (q1 + q2) / 2 = q1 + (q2 - q1) / 2 := by qring
  have e2 : q2 = (q1 + q2) / 2 + (q2 - q1) / 2 := by qring
  constructor
  · rw [e1]; have := QRat.add_lt_add_left hx q1; rwa [QRat.add_zero] at this
  · conv => rhs; rw [e2]
    have := QRat.add_lt_add_left hx ((q1 + q2) / 2); rwa [QRat.add_zero] at this

theorem Q_midpoint_pos_constructive (q1 q2 : QRat) (h1 : 0 < q1) (h2 : 0 < q2) :
    0 < Q_midpointQ q1 q2 := by
  unfold Q_midpointQ
  have := QRat.add_lt_add h1 h2
  rw [QRat.add_zero] at this
  exact QRat.div_pos this (by decide)

theorem Q_midpoint_le_1_constructive (q1 q2 : QRat) (h1 : q1 ≤ 1) (h2 : q2 ≤ 1) :
    Q_midpointQ q1 q2 ≤ 1 := by
  unfold Q_midpointQ
  have h := QRat.mul_le_mul_of_nonneg_right (QRat.add_le_add h1 h2)
    (show (0 : QRat) ≤ 2⁻¹ by decide)
  rw [show (1 + 1 : QRat) * 2⁻¹ = 1 by decide] at h
  exact h

theorem q_density_constructive (q1 q2 : QRat) (h1 : q_in_intervalQ q1)
    (h2 : q_in_intervalQ q2) (h : q1 < q2) :
    q_in_intervalQ (Q_midpointQ q1 q2) ∧ q1 < Q_midpointQ q1 q2 ∧ Q_midpointQ q1 q2 < q2 :=
  ⟨⟨Q_midpoint_pos_constructive q1 q2 h1.1 h2.1, Q_midpoint_le_1_constructive q1 q2 h1.2 h2.2⟩,
    Q_midpoint_between_constructive q1 q2 h⟩

/-- Same statement as `q_interval_equiv`, choice-free (core `Rat.not_le`). -/
theorem q_interval_equiv_constructive (q : ℚ) : q_in_interval q ↔ q_interval_neg q :=
  ⟨fun h => ⟨Rat.not_le.2 h.1, h.2⟩, fun h => ⟨Rat.not_le.1 h.1, h.2⟩⟩

/-- Same statement as `q_interval_eq`, choice-free. -/
theorem q_interval_eq_constructive : q_in_interval = q_interval_neg :=
  funext fun q => propext (q_interval_equiv_constructive q)

theorem q_in_interval_ofRat (q : ℚ) : q_in_interval q ↔ q_in_intervalQ (ofRat q) := by
  unfold q_in_interval q_in_intervalQ
  rw [← ofRat_lt, ← ofRat_le, ofRat_zero, ofRat_one]

theorem Q_midpoint_ofRat (q1 q2 : ℚ) :
    Q_midpoint q1 q2 = toRat (Q_midpointQ (ofRat q1) (ofRat q2)) := by
  unfold Q_midpoint Q_midpointQ; simp

theorem q_interval_table_of_constructive :
    q_in_interval (1 / 2) ∧ q_in_interval (1 / 3) ∧ q_in_interval 1 ∧
    ¬ q_in_interval 0 ∧ ¬ q_in_interval (3 / 2) := by
  have h := q_interval_table_constructive
  simp only [q_in_interval_ofRat, ofRat_div, ofRat_one, ofRat_ofNat, ofRat_zero]
  exact h

theorem Q_midpoint_between_of_constructive (q1 q2 : ℚ) (h : q1 < q2) :
    q1 < Q_midpoint q1 q2 ∧ Q_midpoint q1 q2 < q2 := by
  have h' := Q_midpoint_between_constructive _ _ (ofRat_lt.2 h)
  rw [Q_midpoint_ofRat]
  exact ⟨by simpa using toRat_lt.2 h'.1, by simpa using toRat_lt.2 h'.2⟩

theorem Q_midpoint_pos_of_constructive (q1 q2 : ℚ) (h1 : 0 < q1) (h2 : 0 < q2) :
    0 < Q_midpoint q1 q2 := by
  have h' := Q_midpoint_pos_constructive _ _ (by simpa using ofRat_lt.2 h1)
    (by simpa using ofRat_lt.2 h2)
  rw [Q_midpoint_ofRat]; simpa using toRat_lt.2 h'

theorem Q_midpoint_le_1_of_constructive (q1 q2 : ℚ) (h1 : q1 ≤ 1) (h2 : q2 ≤ 1) :
    Q_midpoint q1 q2 ≤ 1 := by
  have h' := Q_midpoint_le_1_constructive _ _ (by simpa using ofRat_le.2 h1)
    (by simpa using ofRat_le.2 h2)
  rw [Q_midpoint_ofRat]; simpa using toRat_le.2 h'

theorem q_density_of_constructive (q1 q2 : ℚ) (h1 : q_in_interval q1) (h2 : q_in_interval q2)
    (h : q1 < q2) :
    q_in_interval (Q_midpoint q1 q2) ∧ q1 < Q_midpoint q1 q2 ∧ Q_midpoint q1 q2 < q2 := by
  have h' := q_density_constructive _ _ ((q_in_interval_ofRat q1).1 h1)
    ((q_in_interval_ofRat q2).1 h2) (ofRat_lt.2 h)
  rw [Q_midpoint_ofRat, q_in_interval_ofRat, ofRat_toRat]
  exact ⟨h'.1, by simpa using toRat_lt.2 h'.2.1, by simpa using toRat_lt.2 h'.2.2⟩

end QInt

/-! ## `CoqCover3.BinSearch` -/

section BinSearch

open TDLean.NumberTheory.CoqCover3.BinSearch

/-- `Interval` over `QRat`. -/
structure QIntervalQ where
  lo : QRat
  hi : QRat
  deriving DecidableEq

/-- `mid`. -/
def midQ (i : QIntervalQ) : QRat := (i.lo + i.hi) / 2

/-- `width`. -/
def widthQ (i : QIntervalQ) : QRat := i.hi - i.lo

/-- `unit_I`. -/
def unitIQ : QIntervalQ := ⟨0, 1⟩

/-- `bisect`. -/
def bisectQ (i : QIntervalQ) : Direction → QIntervalQ
  | .goLeft => ⟨i.lo, midQ i⟩
  | .goRight => ⟨midQ i, i.hi⟩

/-- `bisect_n`. -/
def bisectNQ : QIntervalQ → List Direction → QIntervalQ
  | i, [] => i
  | i, d :: rest => bisectNQ (bisectQ i d) rest

/-- `pow2_Q`. -/
def pow2QQ : ℕ → QRat
  | 0 => 1
  | n + 1 => 2 * pow2QQ n

theorem unit_midpoint_is_half_constructive : midQ unitIQ = 1 / 2 := by decide

theorem unit_width_constructive : widthQ unitIQ = 1 := by decide

theorem bisect_halves_width_constructive (i : QIntervalQ) (d : Direction) :
    widthQ (bisectQ i d) = widthQ i / 2 := by
  cases d <;> simp only [bisectQ, widthQ, midQ] <;> qring

theorem pow2_Q_pos_constructive (n : ℕ) : 0 < pow2QQ n := by
  induction n with
  | zero => show (0 : QRat) < 1; decide
  | succ k ih => show (0 : QRat) < 2 * pow2QQ k; exact QRat.mul_pos (by decide) ih

theorem pow2QQ_ne_zero (n : ℕ) : pow2QQ n ≠ 0 := QRat.ne_of_gt (pow2_Q_pos_constructive n)

theorem bisect_n_width_constructive (path : List Direction) :
    ∀ i, widthQ (bisectNQ i path) = widthQ i / pow2QQ path.length := by
  induction path with
  | nil =>
    intro i
    show widthQ i = widthQ i * (1 : QRat)⁻¹
    rw [show (1 : QRat)⁻¹ = 1 by decide, QRat.mul_one]
  | cons d rest ih =>
    intro i
    rw [show bisectNQ i (d :: rest) = bisectNQ (bisectQ i d) rest from rfl, ih,
      bisect_halves_width_constructive, List.length_cons,
      show pow2QQ (rest.length + 1) = 2 * pow2QQ rest.length from rfl, QRat.div_div]

theorem unit_bisection_width_constructive (path : List Direction) :
    widthQ (bisectNQ unitIQ path) = 1 / pow2QQ path.length := by
  rw [bisect_n_width_constructive, unit_width_constructive]

theorem binary_search_of_mathematics_constructive :
    widthQ unitIQ = 1 ∧ midQ unitIQ = 1 / 2 ∧ (∀ i d, widthQ (bisectQ i d) = widthQ i / 2) ∧
      ∀ path, widthQ (bisectNQ unitIQ path) = 1 / pow2QQ path.length :=
  ⟨unit_width_constructive, unit_midpoint_is_half_constructive,
    bisect_halves_width_constructive, unit_bisection_width_constructive⟩

theorem natCast_two_mul (a : ℕ) : ((2 * a : ℕ) : QRat) = 2 * (a : QRat) := QRat.natCast_mul 2 a

theorem natCast_two_mul_add_one (a : ℕ) : ((2 * a + 1 : ℕ) : QRat) = 2 * (a : QRat) + 1 := by
  rw [QRat.natCast_add, natCast_two_mul]; rfl

theorem bisectN_dyadic_constructive (path : List Direction) : ∀ a m : ℕ, ∃ k n : ℕ,
    bisectNQ ⟨(a : QRat) / pow2QQ m, ((a : QRat) + 1) / pow2QQ m⟩ path =
      ⟨(k : QRat) / pow2QQ n, ((k : QRat) + 1) / pow2QQ n⟩ := by
  induction path with
  | nil => intro a m; exact ⟨a, m, rfl⟩
  | cons d rest ih =>
    intro a m
    cases d with
    | goLeft =>
      obtain ⟨k, n, h⟩ := ih (2 * a) (m + 1)
      refine ⟨k, n, ?_⟩
      rw [← h]
      show bisectNQ (bisectQ _ .goLeft) rest = _
      congr 1
      simp only [bisectQ, midQ, QIntervalQ.mk.injEq]
      rw [show pow2QQ (m + 1) = 2 * pow2QQ m from rfl, natCast_two_mul]
      simp only [QRat.div_def, QRat.mul_inv]
      constructor <;> qring
    | goRight =>
      obtain ⟨k, n, h⟩ := ih (2 * a + 1) (m + 1)
      refine ⟨k, n, ?_⟩
      rw [← h]
      show bisectNQ (bisectQ _ .goRight) rest = _
      congr 1
      simp only [bisectQ, midQ, QIntervalQ.mk.injEq]
      rw [show pow2QQ (m + 1) = 2 * pow2QQ m from rfl, natCast_two_mul_add_one]
      simp only [QRat.div_def, QRat.mul_inv]
      constructor <;> qring

theorem midpoint_is_dyadic_constructive (path : List Direction) :
    ∃ k n : ℕ, midQ (bisectNQ unitIQ path) = (k : QRat) / pow2QQ n := by
  obtain ⟨k, n, h⟩ := bisectN_dyadic_constructive path 0 0
  have hu : unitIQ = ⟨((0 : ℕ) : QRat) / pow2QQ 0, (((0 : ℕ) : QRat) + 1) / pow2QQ 0⟩ := by
    decide
  refine ⟨2 * k + 1, n + 1, ?_⟩
  rw [hu, h]
  rw [show pow2QQ (n + 1) = 2 * pow2QQ n from rfl, natCast_two_mul_add_one]
  simp only [midQ, QRat.div_def, QRat.mul_inv]
  qring

/-! ### Bridges -/

/-- The classical interval of a `QRat` interval. -/
def toQInterval (i : QIntervalQ) : QInterval := ⟨toRat i.lo, toRat i.hi⟩

/-- The `QRat` interval of a classical interval. -/
def ofQInterval (i : QInterval) : QIntervalQ := ⟨ofRat i.lo, ofRat i.hi⟩

theorem toQInterval_ofQInterval (i : QInterval) : toQInterval (ofQInterval i) = i := rfl

theorem mid_ofQ (i : QIntervalQ) : mid (toQInterval i) = toRat (midQ i) := by
  simp [mid, midQ, toQInterval]

theorem width_ofQ (i : QIntervalQ) : width (toQInterval i) = toRat (widthQ i) := by
  simp [width, widthQ, toQInterval]

theorem bisect_ofQ (i : QIntervalQ) (d : Direction) :
    bisect (toQInterval i) d = toQInterval (bisectQ i d) := by
  cases d
  · show (⟨(toQInterval i).lo, mid (toQInterval i)⟩ : QInterval) = ⟨toRat i.lo, toRat (midQ i)⟩
    rw [mid_ofQ]; rfl
  · show (⟨mid (toQInterval i), (toQInterval i).hi⟩ : QInterval) = ⟨toRat (midQ i), toRat i.hi⟩
    rw [mid_ofQ]; rfl

theorem bisectN_ofQ (path : List Direction) :
    ∀ i, bisectN (toQInterval i) path = toQInterval (bisectNQ i path) := by
  induction path with
  | nil => intro i; rfl
  | cons d rest ih => intro i; rw [bisectN, bisect_ofQ, ih]; rfl

theorem pow2Q_ofQ (n : ℕ) : pow2Q n = toRat (pow2QQ n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow2Q, pow2QQ, toRat_mul, ← ih]; simp

theorem unitI_ofQ : unitI = toQInterval unitIQ := by simp [unitI, unitIQ, toQInterval]

theorem unit_midpoint_is_half_of_constructive : mid unitI = 1 / 2 := by
  rw [unitI_ofQ, mid_ofQ, unit_midpoint_is_half_constructive]; simp

theorem unit_width_of_constructive : width unitI = 1 := by
  rw [unitI_ofQ, width_ofQ, unit_width_constructive]; simp

theorem bisect_halves_width_of_constructive (i : QInterval) (d : Direction) :
    width (bisect i d) = width i / 2 := by
  rw [← toQInterval_ofQInterval i, bisect_ofQ, width_ofQ, width_ofQ,
    bisect_halves_width_constructive]
  simp

theorem pow2_Q_pos_of_constructive (n : ℕ) : 0 < pow2Q n := by
  rw [pow2Q_ofQ]; simpa using toRat_lt.2 (pow2_Q_pos_constructive n)

theorem bisect_n_width_of_constructive (path : List Direction) :
    ∀ i, width (bisectN i path) = width i / pow2Q path.length := by
  intro i
  rw [← toQInterval_ofQInterval i, bisectN_ofQ, width_ofQ, width_ofQ, pow2Q_ofQ,
    bisect_n_width_constructive, toRat_div]

theorem unit_bisection_width_of_constructive (path : List Direction) :
    width (bisectN unitI path) = 1 / pow2Q path.length := by
  rw [unitI_ofQ, bisectN_ofQ, width_ofQ, pow2Q_ofQ, unit_bisection_width_constructive,
    toRat_div, toRat_one]

theorem binary_search_of_mathematics_of_constructive :
    width unitI = 1 ∧ mid unitI = 1 / 2 ∧ (∀ i d, width (bisect i d) = width i / 2) ∧
      ∀ path, width (bisectN unitI path) = 1 / pow2Q path.length :=
  ⟨unit_width_of_constructive, unit_midpoint_is_half_of_constructive,
    bisect_halves_width_of_constructive, unit_bisection_width_of_constructive⟩

theorem bisectN_dyadic_of_constructive (path : List Direction) : ∀ a m : ℕ, ∃ k n : ℕ,
    bisectN ⟨(a : ℚ) / pow2Q m, ((a : ℚ) + 1) / pow2Q m⟩ path =
      ⟨(k : ℚ) / pow2Q n, ((k : ℚ) + 1) / pow2Q n⟩ := by
  intro a m
  obtain ⟨k, n, h⟩ := bisectN_dyadic_constructive path a m
  refine ⟨k, n, ?_⟩
  have e : ∀ a m : ℕ, (⟨(a : ℚ) / pow2Q m, ((a : ℚ) + 1) / pow2Q m⟩ : QInterval) =
      toQInterval ⟨(a : QRat) / pow2QQ m, ((a : QRat) + 1) / pow2QQ m⟩ := by
    intro a m; simp [toQInterval, pow2Q_ofQ]
  rw [e, e, bisectN_ofQ, h]

theorem midpoint_is_dyadic_of_constructive (path : List Direction) :
    ∃ k n : ℕ, mid (bisectN unitI path) = (k : ℚ) / pow2Q n := by
  obtain ⟨k, n, h⟩ := midpoint_is_dyadic_constructive path
  refine ⟨k, n, ?_⟩
  rw [unitI_ofQ, bisectN_ofQ, mid_ofQ, h, pow2Q_ofQ]; simp

end BinSearch

/-! ## `CoqCover3.IEEE` -/

section IEEE

theorem Q_addition_associative_constructive (a b c : QRat) : a + b + c = a + (b + c) :=
  QRat.add_assoc a b c

theorem Q_multiplication_associative_constructive (a b c : QRat) : a * b * c = a * (b * c) :=
  QRat.mul_assoc a b c

theorem Q_addition_commutative_constructive (a b : QRat) : a + b = b + a := QRat.add_comm a b

theorem tdfloat_distributive_constructive (a b c : QRat) : a * (b + c) = a * b + a * c :=
  QRat.mul_add a b c

theorem tdfloat_all_groupings_equal_constructive (a b c : QRat) :
    a + b + c = a + (b + c) ∧ a + b + c = a + c + b :=
  ⟨QRat.add_assoc a b c, QRat.add_right_comm a b c⟩

theorem decimal_sums_constructive :
    (1 / 10 : QRat) + 2 / 10 = 3 / 10 ∧ ((1 / 10 : QRat) + 2 / 10) + 3 / 10 = 6 / 10 ∧
      (1 / 10 : QRat) + (2 / 10 + 3 / 10) = 6 / 10 ∧
      ((1 / 10 : QRat) + 2 / 10) + 3 / 10 = 1 / 10 + (2 / 10 + 3 / 10) := by
  decide

theorem ieee_vs_tdfloat_structural_difference_constructive (fl : QRat → QRat) :
    (∀ a b c : QRat, fl (fl (a + b) + c) = fl (fl (a + b) + c)) ∧
      ∀ a b c : QRat, a + b + c = a + (b + c) :=
  ⟨fun _ _ _ => rfl, QRat.add_assoc⟩

/-- `IsDyadic` over `QRat`. -/
def IsDyadicQ (x : QRat) : Prop := ∃ (p : ℤ) (n : ℕ), x = QRat.ofInt p / 2 ^ n

theorem isDyadicQ_ofInt (z : ℤ) : IsDyadicQ (QRat.ofInt z) :=
  ⟨z, 0, by rw [QRat.pow_zero, QRat.div_def, show (1 : QRat)⁻¹ = 1 by decide, QRat.mul_one]⟩

theorem den_mul_eq_num (q : QRat) : (q.den : QRat) * q = QRat.ofInt q.num := by
  rw [QRat.mul_def, QRat.Frac.norm_eq_iff]
  simp only [QRat.Frac.R, QRat.Frac.mul, QRat.toFrac, QRat.natCast_num, QRat.natCast_den,
    QRat.ofInt_num, QRat.ofInt_den, Int.natCast_mul, Int.natCast_one]
  iring

/-- Bounded search: a decidable property holds below `N`, or fails somewhere below `N`. -/
theorem forall_lt_or_exists_not (P : ℕ → Prop) [DecidablePred P] :
    ∀ N : ℕ, (∀ k, k < N → P k) ∨ ∃ k, k < N ∧ ¬ P k
  | 0 => Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => by
    rcases forall_lt_or_exists_not P N with h | ⟨k, hk, hP⟩
    · by_cases hN : P N
      · exact Or.inl fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h k) (fun e => e ▸ hN)
      · exact Or.inr ⟨N, Nat.lt_succ_self N, hN⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hP⟩

theorem ieee_add_not_associative_constructive (fl : QRat → QRat)
    (hD : ∀ x, IsDyadicQ x → fl x = x) (h10 : fl (1 / 10) ≠ 1 / 10) :
    ∃ a b c : QRat, fl (fl (a + b) + c) ≠ fl (a + fl (b + c)) := by
  let A : QRat → QRat → QRat → Prop := fun a b c => fl (fl (a + b) + c) = fl (a + fl (b + c))
  let e : QRat := fl (1 / 10) - 1 / 10
  let P : ℕ → Prop := fun k =>
    A 0 (1 / 10) ((k : QRat) * e - 1 / 10) ∧ A ((k : QRat) * e) 0 0
  have hP : DecidablePred P := fun k => instDecidableAnd
  rcases forall_lt_or_exists_not P e.den with hall | ⟨k, _, hk⟩
  · exfalso
    have h0 : fl 0 = 0 := hD 0 (isDyadicQ_ofInt 0)
    -- `fl ((k + 1) e) = fl (k e)` for `k < N`
    have step : ∀ k, k < e.den → fl (((k + 1 : ℕ) : QRat) * e) = fl ((k : QRat) * e) := by
      intro k hk
      obtain ⟨h1, h2⟩ := hall k hk
      have h1' : fl (fl (1 / 10) + ((k : QRat) * e - 1 / 10)) =
          fl (fl ((k : QRat) * e)) := by
        have := h1
        simp only [A, QRat.zero_add] at this
        rwa [show (1 / 10 : QRat) + ((k : QRat) * e - 1 / 10) = (k : QRat) * e by qring] at this
      have h2' : fl (fl ((k : QRat) * e)) = fl ((k : QRat) * e) := by
        have := h2
        simp only [A, QRat.add_zero, h0] at this
        exact this
      rw [show ((k + 1 : ℕ) : QRat) * e = fl (1 / 10) + ((k : QRat) * e - 1 / 10) by
        rw [QRat.natCast_succ]; simp only [e]; qring, h1', h2']
    have iter : ∀ k, k ≤ e.den → fl ((k : QRat) * e) = 0 := by
      intro k
      induction k with
      | zero => intro _; rw [show ((0 : ℕ) : QRat) * e = 0 from QRat.zero_mul e, h0]
      | succ k ih => intro hk; rw [step k hk, ih (Nat.le_of_succ_le hk)]
    have hN := iter e.den (Nat.le_refl _)
    rw [den_mul_eq_num, hD _ (isDyadicQ_ofInt _)] at hN
    have he : e = 0 := QRat.eq_zero_iff_num.2 (QRat.ofInt_inj.1 hN)
    exact h10 (by
      have := congrArg (· + 1 / 10) he
      simp only [e, QRat.sub_add_cancel, QRat.zero_add] at this
      exact this)
  · by_cases h1 : A 0 (1 / 10) ((k : QRat) * e - 1 / 10)
    · exact ⟨(k : QRat) * e, 0, 0, fun h => hk ⟨h1, h⟩⟩
    · exact ⟨0, 1 / 10, (k : QRat) * e - 1 / 10, h1⟩

theorem Q_addition_associative_of_constructive (a b c : ℚ) : a + b + c = a + (b + c) := by
  have h := Q_addition_associative_constructive (ofRat a) (ofRat b) (ofRat c)
  simpa using congrArg toRat h

theorem Q_multiplication_associative_of_constructive (a b c : ℚ) : a * b * c = a * (b * c) := by
  have h := Q_multiplication_associative_constructive (ofRat a) (ofRat b) (ofRat c)
  simpa using congrArg toRat h

theorem Q_addition_commutative_of_constructive (a b : ℚ) : a + b = b + a := by
  have h := Q_addition_commutative_constructive (ofRat a) (ofRat b)
  simpa using congrArg toRat h

theorem tdfloat_distributive_of_constructive (a b c : ℚ) : a * (b + c) = a * b + a * c := by
  have h := tdfloat_distributive_constructive (ofRat a) (ofRat b) (ofRat c)
  simpa using congrArg toRat h

theorem tdfloat_all_groupings_equal_of_constructive (a b c : ℚ) :
    a + b + c = a + (b + c) ∧ a + b + c = a + c + b := by
  have h := tdfloat_all_groupings_equal_constructive (ofRat a) (ofRat b) (ofRat c)
  exact ⟨by simpa using congrArg toRat h.1, by simpa using congrArg toRat h.2⟩

theorem decimal_sums_of_constructive :
    (1 / 10 : ℚ) + 2 / 10 = 3 / 10 ∧ ((1 / 10 : ℚ) + 2 / 10) + 3 / 10 = 6 / 10 ∧
      (1 / 10 : ℚ) + (2 / 10 + 3 / 10) = 6 / 10 ∧
      ((1 / 10 : ℚ) + 2 / 10) + 3 / 10 = 1 / 10 + (2 / 10 + 3 / 10) := by
  have h := decimal_sums_constructive; qrat_transfer h

theorem ieee_vs_tdfloat_structural_difference_of_constructive (fl : ℚ → ℚ) :
    (∀ a b c : ℚ, fl (fl (a + b) + c) = fl (fl (a + b) + c)) ∧
      ∀ a b c : ℚ, a + b + c = a + (b + c) :=
  ⟨fun _ _ _ => rfl, Q_addition_associative_of_constructive⟩

theorem isDyadic_ofRat (x : ℚ) :
    TDLean.NumberTheory.CyclicDistance.IsDyadic x ↔ IsDyadicQ (ofRat x) := by
  constructor
  · rintro ⟨p, n, h⟩
    refine ⟨p, n, ?_⟩
    rw [h]; simp [QRat.intCast_def]
  · rintro ⟨p, n, h⟩
    refine ⟨p, n, ?_⟩
    have := congrArg toRat h
    simpa using this

theorem ieee_add_not_associative_of_constructive (fl : ℚ → ℚ)
    (hD : ∀ x, TDLean.NumberTheory.CyclicDistance.IsDyadic x → fl x = x)
    (h10 : fl (1 / 10) ≠ 1 / 10) :
    ∃ a b c : ℚ, fl (fl (a + b) + c) ≠ fl (a + fl (b + c)) := by
  let flQ : QRat → QRat := fun x => ofRat (fl (toRat x))
  have hDQ : ∀ x, IsDyadicQ x → flQ x = x := by
    intro x hx
    have := hD (toRat x) ((isDyadic_ofRat _).2 (by simpa using hx))
    simp only [flQ, this, ofRat_toRat]
  have h10Q : flQ (1 / 10) ≠ 1 / 10 := by
    intro h
    apply h10
    have := congrArg toRat h
    simpa [flQ] using this
  obtain ⟨a, b, c, h⟩ := ieee_add_not_associative_constructive flQ hDQ h10Q
  refine ⟨toRat a, toRat b, toRat c, fun e => h ?_⟩
  simp only [flQ, toRat_add, toRat_ofRat]
  rw [e]

end IEEE

/-! ## `CyclicDistance.one_tenth_not_dyadic` -/

theorem two_pow_mod_five (n : ℕ) : 2 ^ n % 5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have : 2 ^ k % 5 < 5 := Nat.mod_lt _ (by decide)
    generalize 2 ^ k % 5 = r at ih this ⊢
    match r, this with
    | 0, _ => exact absurd rfl ih
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide

theorem one_tenth_not_dyadic_constructive : ¬ IsDyadicQ (1 / 10) := by
  rintro ⟨p, n, h⟩
  have hP : (2 : QRat) ^ n ≠ 0 := QRat.pow_ne_zero (by decide) n
  rw [QRat.eq_div_iff hP] at h
  have h2 : (2 : QRat) ^ n = QRat.ofInt (10 * p) := by
    rw [QRat.ofInt_mul, ← h]
    show (2 : QRat) ^ n = 10 * (1 / 10 * 2 ^ n)
    generalize (2 : QRat) ^ n = X
    qring
  rw [show (2 : QRat) = QRat.ofInt 2 from rfl, ← QRat.ofInt_pow, QRat.ofInt_inj] at h2
  have hm := two_pow_mod_five n
  have hc : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := Int.natCast_pow 2 n
  rw [← hc] at h2
  generalize 2 ^ n = m at hm h2
  omega

theorem one_tenth_not_dyadic_of_constructive :
    ¬ TDLean.NumberTheory.CyclicDistance.IsDyadic (1 / 10) := fun h =>
  one_tenth_not_dyadic_constructive (by simpa using (isDyadic_ofRat _).1 h)

end TDLean.NumberTheory.ConstructiveQ
