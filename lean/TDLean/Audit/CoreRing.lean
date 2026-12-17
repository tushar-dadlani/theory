/-
  TDLean.Audit.CoreRing -- axiom guards for `TDLean.Core.Ring` (`iring`, `iring_nf`, `ilinear_combination`):
  the soundness lemmas, and representative identities proved by the tactics, from one-liners to
  the largest identities of `TDLean/Constructive/Rat.lean` (five rationals cross-multiplied,
  `telescope`; the index bookkeeping of `mul_bound_arith`).

  Every proof is within `[propext]` (Lean core's `Int` ring lemmas use `propext`; nothing uses
  `Quot.sound` or `Classical.choice`), and nothing here imports Mathlib.

  Elaboration time (2026-12-14, this machine): this whole file about 1.4 s including the import;
  `TDLean.Constructive.Rat` (82 `iring` calls) in 5.8 s and 1.1 GB, against 5.1 s and 2.1 GB with
  Mathlib's `ring`. Most of the time is the kernel evaluating the normal forms.
-/
import TDLean.Core.Ring

namespace TDLean.Audit.CoreRing

open TDLean.IR

/-! ## Representative identities -/

theorem comm_add_mul (x y : Int) : x * y + 1 = 1 + y * x := by iring

theorem square (x y : Int) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by iring

theorem diff_squares (x y z : Int) : (x - y) * (x + y) - z = x * x - (y * y + z) := by iring

theorem neg_mul_lit (x : Int) : -x * 3 = -(x * 3) := by iring

theorem sub_self' (x : Int) : x - x = 0 := by iring

theorem pow_lit : (2 : Int) ^ 10 = 1024 := by iring

theorem nat_square (a b : Nat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by iring

theorem nat_succ_sq (n : Nat) : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by iring

/-- Casts are atoms. -/
theorem cast_atom (a b : Nat) : ((a + b : Nat) : Int) * 3 = 3 * ((a + b : Nat) : Int) := by iring

theorem quartic (x y z w : Int) :
    (x + y + z + w) ^ 4 = (x + y + z + w) ^ 2 * (w + z + y + x) ^ 2 := by iring

theorem lin_comb (x y : Int) (h : x = 2 * y) (h2 : y = 3) : x * x = 36 := by
  ilinear_combination (x + 2 * y) * h + 4 * (y + 3) * h2

/-- An abbreviation under a cast is an atom, and is unfolded only when that is needed. -/
abbrev K5 : Nat := 2 + 3

theorem cast_abbrev (x : Int) : ((K5 : Nat) : Int) * x = 5 * x := by iring

/-- `iring_nf` normalises a hypothesis and the goal with shared atoms. -/
theorem nf_hyp (a b : Int) (h : (a + 1) * (b + 1) = 5) : b + a * b + 1 + a = 5 := by
  iring_nf at h ⊢; exact h

theorem nf_le (a : Int) (h : 0 ≤ (a - 1) * (a + 1)) : 0 ≤ a * a - 1 := by
  iring_nf at h ⊢; exact h

/-! ## Stress: identities of the size used in `Constructive/Rat.lean` -/

/-- A rational as in `Constructive.Rat`: numerator in `ℤ`, denominator in `ℕ`. -/
structure QQ where
  num : Int
  den : Nat

/-- `Q.telescope` after unfolding: `a − e = ((a − b) + (b − c)) + ((c − d) + (d − e))`. -/
theorem telescope_int (a b c d e : QQ) :
    (a.num * e.den + -e.num * a.den) *
      ((a.den * b.den * (b.den * c.den)) * ((c.den * d.den) * (d.den * e.den)) : Int) =
    (((a.num * b.den + -b.num * a.den) * (b.den * c.den) +
        (b.num * c.den + -c.num * b.den) * (a.den * b.den)) * ((c.den * d.den) * (d.den * e.den)) +
      ((c.num * d.den + -d.num * c.den) * (d.den * e.den) +
        (d.num * e.den + -e.num * d.den) * (c.den * d.den)) * ((a.den * b.den) * (b.den * c.den))) *
      (a.den * e.den) := by
  iring

/-- `Q.mul_bound_arith` after unfolding, with `M = 2B(m+1)`, `N = 2B(n+1)`. -/
theorem mul_bound_int (B m n : Int) :
    (B * (1 * (2 * B * (n + 1)) + 1 * (2 * B * (m + 1))) * (1 * (2 * B * (m + 1) * (2 * B * (n + 1)))) +
        B * (1 * (2 * B * (n + 1)) + 1 * (2 * B * (m + 1))) *
          (1 * (2 * B * (m + 1) * (2 * B * (n + 1))))) * ((m + 1) * (n + 1)) =
      (1 * (n + 1) + 1 * (m + 1)) *
        (1 * (2 * B * (m + 1) * (2 * B * (n + 1))) * (1 * (2 * B * (m + 1) * (2 * B * (n + 1))))) := by
  iring

/-! ## A non-identity is rejected -/

/-- error: iring: not a ring identity (the normal forms differ)
  x * y = x + y -/
#guard_msgs (whitespace := lax) in
example (x y : Int) : x * y = x + y := by iring

end TDLean.Audit.CoreRing

/-! ## Axiom guards -/

/-- info: 'TDLean.IR.Ex.denote_toPoly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.IR.Ex.denote_toPoly

/-- info: 'TDLean.IR.eq_of_toPoly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.IR.eq_of_toPoly

/-- info: 'TDLean.IR.neq_of_toPoly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.IR.neq_of_toPoly

/-- info: 'TDLean.IR.lc_close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.IR.lc_close

/-- info: 'TDLean.Audit.CoreRing.comm_add_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.comm_add_mul

/-- info: 'TDLean.Audit.CoreRing.square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.square

/-- info: 'TDLean.Audit.CoreRing.diff_squares' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.diff_squares

/-- info: 'TDLean.Audit.CoreRing.neg_mul_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.neg_mul_lit

/-- info: 'TDLean.Audit.CoreRing.sub_self'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.sub_self'

/-- info: 'TDLean.Audit.CoreRing.pow_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.pow_lit

/-- info: 'TDLean.Audit.CoreRing.nat_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.nat_square

/-- info: 'TDLean.Audit.CoreRing.nat_succ_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.nat_succ_sq

/-- info: 'TDLean.Audit.CoreRing.cast_atom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.cast_atom

/-- info: 'TDLean.Audit.CoreRing.quartic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.quartic

/-- info: 'TDLean.Audit.CoreRing.lin_comb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.lin_comb

/-- info: 'TDLean.Audit.CoreRing.telescope_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.telescope_int

/-- info: 'TDLean.Audit.CoreRing.mul_bound_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.mul_bound_int

/-- info: 'TDLean.Audit.CoreRing.cast_abbrev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.cast_abbrev

/-- info: 'TDLean.Audit.CoreRing.nf_hyp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.nf_hyp

/-- info: 'TDLean.Audit.CoreRing.nf_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.CoreRing.nf_le
