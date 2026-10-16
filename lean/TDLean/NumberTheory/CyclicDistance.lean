/-
  TDLean.NumberTheory.CyclicDistance -- the cyclic distance on ℤ/m, and two false Rocq lemmas.

  ORACLE: number-systems/OneCompositionalRing.v, number-systems/MetricInvariantRings.v,
          number-systems/tdfloat_ieee_resolution.v

  `cyclic_dist m a b = min(|a − b|, m − |a − b|)` (truncated `nat` subtraction), defined
  identically in both files. Both Admit translation invariance:
  `cyclic_dist m ((a+k) mod m) ((b+k) mod m) = cyclic_dist m a b` for all `a, b, k` and
  `m > 0` (`OneCompositionalRing.v:232 cyclic_dist_shift_invariant`,
  `MetricInvariantRings.v:80 cyclic_dist_rotation_invariant`), and both capstones
  (`ONE_RING_PRIME_METRIC`, `METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE`) rest on it.

  **False for unreduced inputs**: `m = 2, a = 0, b = 3, k = 0` gives `1` on the left and `0`
  on the right, since `2 − 3 = 0` in `nat` (`cyclic_dist_shift_invariant_false`). True when
  `a, b < m` (`cyclic_dist_shift_invariant`), and in general after reducing `a, b` mod `m`
  (`cyclic_dist_shift_invariant_mod`). The proof identifies `cyclic_dist` with the distance
  `min(x.val, (−x).val)` of `x = a − b` in `ZMod m`, where invariance is `(a+k) − (b+k) = a − b`.

  Also `tdfloat_ieee_resolution.v:176 one_tenth_not_dyadic` (the file's summary: "proved modulo
  1 admit"), here complete.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.NumberTheory.CyclicDistance

/-- ORACLE: OneCompositionalRing.v : cyclic_dist (= MetricInvariantRings.v : cyclic_dist),
  verbatim. -/
def cyclicDist (m a b : ℕ) : ℕ :=
  let lo := if a ≤ b then a else b
  let hi := if a ≤ b then b else a
  let d := hi - lo
  if d ≤ m - d then d else m - d

/-- ORACLE: OneCompositionalRing.v : cyclic_dist_shift_invariant (=
  MetricInvariantRings.v : cyclic_dist_rotation_invariant) -- Admitted there, and false. -/
theorem cyclic_dist_shift_invariant_false :
    ¬ ∀ m k a b, m > 0 → cyclicDist m ((a + k) % m) ((b + k) % m) = cyclicDist m a b :=
  fun h => by have := h 2 0 0 3 (by decide); revert this; decide

/-- The distance of `x` from `0` in `ZMod m`. -/
def zdist {m : ℕ} (x : ZMod m) : ℕ := min x.val (-x).val

theorem zdist_neg {m : ℕ} (x : ZMod m) : zdist (-x) = zdist x := by
  rw [zdist, zdist, neg_neg, Nat.min_comm]

theorem zdist_natCast {m d : ℕ} [NeZero m] (hd : d < m) :
    zdist (d : ZMod m) = if d ≤ m - d then d else m - d := by
  have hv : (d : ZMod m).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  rw [zdist, ZMod.neg_val, hv]
  cases d with
  | zero => rw [Nat.cast_zero, if_pos rfl, if_pos (Nat.zero_le _), Nat.min_self]
  | succ d =>
    have hne : ((d + 1 : ℕ) : ZMod m) ≠ 0 := fun h => by
      have := congrArg ZMod.val h; rw [hv, ZMod.val_zero] at this; exact Nat.succ_ne_zero d this
    rw [if_neg hne, Nat.min_def]

/-- On reduced inputs the Rocq formula is the `ZMod m` distance of `a − b`. -/
theorem cyclicDist_eq_zdist {m a b : ℕ} [NeZero m] (ha : a < m) (hb : b < m) :
    cyclicDist m a b = zdist ((a : ZMod m) - (b : ZMod m)) := by
  unfold cyclicDist
  by_cases hab : a ≤ b
  · simp only [if_pos hab]
    rw [show (a : ZMod m) - (b : ZMod m) = -((b - a : ℕ) : ZMod m) by
        rw [Nat.cast_sub hab]; ring,
      zdist_neg, zdist_natCast (by omega)]
  · simp only [if_neg hab]
    rw [show (a : ZMod m) - (b : ZMod m) = ((a - b : ℕ) : ZMod m) by rw [Nat.cast_sub (by omega)],
      zdist_natCast (by omega)]

/-- ORACLE: OneCompositionalRing.v : cyclic_dist_shift_invariant, corrected to reduced
  inputs `a, b < m` (all that its uses in `ONE_RING_PRIME_METRIC` need). -/
theorem cyclic_dist_shift_invariant {m : ℕ} (k a b : ℕ) (hm : 0 < m) (ha : a < m) (hb : b < m) :
    cyclicDist m ((a + k) % m) ((b + k) % m) = cyclicDist m a b := by
  haveI : NeZero m := ⟨by omega⟩
  rw [cyclicDist_eq_zdist (Nat.mod_lt _ hm) (Nat.mod_lt _ hm), cyclicDist_eq_zdist ha hb,
    ZMod.natCast_mod, ZMod.natCast_mod]
  push_cast; ring_nf

/-- The general form: shifting is invariant once the inputs are reduced mod `m`. -/
theorem cyclic_dist_shift_invariant_mod {m : ℕ} (k a b : ℕ) (hm : 0 < m) :
    cyclicDist m ((a + k) % m) ((b + k) % m) = cyclicDist m (a % m) (b % m) := by
  have h := cyclic_dist_shift_invariant k (a % m) (b % m) hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  rwa [Nat.add_mod (a % m), Nat.add_mod (b % m), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
    ← Nat.add_mod] at h

/-! ## `tdfloat_ieee_resolution.v`: 1/10 is not dyadic -/

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : is_dyadic (over `ℚ`, with `=` for `==`). -/
def IsDyadic (x : ℚ) : Prop := ∃ (p : ℤ) (n : ℕ), x = p / 2 ^ n

/-- ORACLE: tdfloat_ieee_resolution.v : one_tenth_not_dyadic -- "proved modulo 1 admit" there.
  `2ⁿ = 10p` is impossible because `2` is a unit mod `5`. -/
theorem one_tenth_not_dyadic : ¬ IsDyadic (1 / 10) := by
  rintro ⟨p, n, h⟩
  have h2 : ((2 : ℤ) ^ n : ℚ) = ((10 * p : ℤ) : ℚ) := by
    push_cast; field_simp at h; linarith
  have h3 : (2 : ℤ) ^ n = 10 * p := by exact_mod_cast h2
  have h4 := congrArg (Int.cast : ℤ → ZMod 5) h3
  push_cast at h4
  rw [show (10 : ZMod 5) = 0 by decide, zero_mul] at h4
  haveI : Fact (1 < 5) := ⟨by norm_num⟩
  have hu : IsUnit (2 : ZMod 5) := IsUnit.of_mul_eq_one (b := (3 : ZMod 5)) (by decide)
  exact (hu.pow n).ne_zero h4

end TDLean.NumberTheory.CyclicDistance
