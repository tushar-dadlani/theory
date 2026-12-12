/-
  TDLean.Complexity.TriadicCost -- the three Admitted lemmas of `TriadicComplexity.v`, all false.

  ORACLE: complexity-sat/TriadicComplexity.v (field3, op_cost, dominant_phase, algo_A, algo_B)

  `TriadicComplexity.v` ("ZERO Admitted") Admits three statements about its hand-made cost
  tables. All three are false; the true versions are below. The file's proved headlines
  (`bigO_is_underspecified`, `algo_A_B_incomparable`, …) say only that `(n, 1, 1) ≠ (1, n, 1)`
  and that two table entries differ: true and trivial, and nothing about Big-O.
-/
import Mathlib.Order.Basic

namespace TDLean.Complexity.TriadicComplexity

/-- ORACLE: TriadicComplexity.v : Sym3. -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

open Sym3

/-- ORACLE: TriadicComplexity.v : field3, verbatim. -/
def field3 : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

/-- ORACLE: TriadicComplexity.v : TriadicCost. -/
structure TriadicCost where
  tcI : ℕ → ℕ
  tcN : ℕ → ℕ
  tcF : ℕ → ℕ

/-- ORACLE: TriadicComplexity.v : algo_A. -/
def algoA : TriadicCost := ⟨fun n => n, fun _ => 1, fun _ => 1⟩
/-- ORACLE: TriadicComplexity.v : algo_B. -/
def algoB : TriadicCost := ⟨fun _ => 1, fun n => n, fun _ => 1⟩

/-- ORACLE: TriadicComplexity.v : OpKind. -/
inductive OpKind | read | bit | rotate
  deriving DecidableEq, Repr

/-- ORACLE: TriadicComplexity.v : native_axis. -/
def nativeAxis : OpKind → Sym3
  | .read => I
  | .bit => N
  | .rotate => F

/-- ORACLE: TriadicComplexity.v : op_cost. -/
def opCost (op : OpKind) (ax : Sym3) (n : ℕ) : ℕ :=
  match field3 (nativeAxis op) ax with
  | I => 1
  | N => Nat.log2 n
  | F => n

/-- ORACLE: TriadicComplexity.v : dominant_phase, verbatim. -/
def dominantPhase (tc : TriadicCost) (n : ℕ) : Sym3 :=
  if tc.tcF n ≤ min (tc.tcI n) (tc.tcN n) then F
  else if tc.tcN n ≤ tc.tcI n then N
  else I

/-- ORACLE: TriadicComplexity.v : op_native_cost_is_constant -- Admitted there, and **false**:
  `field3 F F = F`, so the rotation's native cost is `n` (`n = 2` gives `2`). -/
theorem op_native_cost_is_constant_false :
    ¬ ∀ op n, opCost op (nativeAxis op) n = 1 :=
  fun h => absurd (h .rotate 2) (by decide)

/-- The true version: native cost is `1` for `read` and `bit`, and `n` for `rotate`. -/
theorem op_native_cost (n : ℕ) :
    opCost .read I n = 1 ∧ opCost .bit N n = 1 ∧ opCost .rotate F n = n :=
  ⟨rfl, rfl, rfl⟩

/-- `dominant_phase` of both algorithms is `F` at every `n ≥ 1`: the `F` cost `1` is at most the
  minimum of the other two. -/
theorem dominantPhase_A (n : ℕ) (hn : 1 ≤ n) : dominantPhase algoA n = F := by
  simp [dominantPhase, algoA, hn]

theorem dominantPhase_B (n : ℕ) (hn : 1 ≤ n) : dominantPhase algoB n = F := by
  simp [dominantPhase, algoB, hn]

/-- ORACLE: TriadicComplexity.v : algo_A_is_I_phase -- Admitted there, and **false** at every
  `n > 1` (`dominantPhase_A`). -/
theorem algo_A_is_I_phase_false : ¬ ∀ n, n > 1 → dominantPhase algoA n = I :=
  fun h => absurd ((h 2 (by decide)).symm.trans (dominantPhase_A 2 (by decide))) (by decide)

/-- ORACLE: TriadicComplexity.v : algo_B_is_N_phase -- Admitted there, and **false**. -/
theorem algo_B_is_N_phase_false : ¬ ∀ n, n > 1 → dominantPhase algoB n = N :=
  fun h => absurd ((h 2 (by decide)).symm.trans (dominantPhase_B 2 (by decide))) (by decide)

end TDLean.Complexity.TriadicComplexity
