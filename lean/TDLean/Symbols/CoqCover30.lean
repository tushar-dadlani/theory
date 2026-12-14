/-
  TDLean.Symbols.CoqCover30 -- the unnamed results of `03-symbol-triangle/set3sym.v`.

  Every one of them is a table fact about `Sym3 = {F, I, N}` (reused from
  `TDLean.Symbols.Triangle`) or about literal lists and numbers (`angle`, `step_den`, the
  seven `Vec3` Fano points), checked here by `decide`. Verdict TABLE for all 22; the
  master conjunction `set3_is_triangle` is restated as one more `decide`.

  Honest reading: `angle`, `step_den`, the Fano point lists are definitions by literal
  tables; "equilateral" is `45 - 0 = 90 - 45` in ℕ, and the "Bezout-Fano bridge" is
  `3 + 4 = 7`. Nothing geometric is constructed.

  Tier: L1 (no axioms beyond propext / Classical.choice / Quot.sound).
-/
import TDLean.Symbols.Triangle
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover30

open TDLean.Symbols.Triangle Sym3

/-- `set3sym.v : angle`, verbatim. -/
def angle : Sym3 → ℕ | F => 0 | I => 45 | N => 90

/-- `set3sym.v : step_den`, verbatim. -/
def step_den : Sym3 → ℕ | F => 1 | I => 2 | N => 3

/-- `set3sym.v : Vec3`, verbatim. -/
structure Vec3 where
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  deriving DecidableEq

def FP_F_in : Vec3 := ⟨0, 0, 1⟩
def FP_I_in : Vec3 := ⟨1, 0, 0⟩
def FP_N_in : Vec3 := ⟨0, 1, 0⟩
def FP_Map : Vec3 := ⟨1, 1, 1⟩
def FP_I_out : Vec3 := ⟨1, 1, 0⟩
def FP_N_out : Vec3 := ⟨0, 1, 1⟩
def FP_F_out : Vec3 := ⟨1, 0, 1⟩

def all_fano : List Vec3 := [FP_F_in, FP_I_in, FP_N_in, FP_Map, FP_I_out, FP_N_out, FP_F_out]
def fano_triangle : List Vec3 := [FP_F_in, FP_I_in, FP_N_in]
def fano_midpoints : List Vec3 := [FP_I_out, FP_N_out, FP_F_out]
def fano_center : List Vec3 := [FP_Map]
def vertices : List Sym3 := [F, I, N]

/-- The whole of `set3sym.v` minus `set3_period_6` (ported in `Triangle`), as one table check.
  ORACLE: 03-symbol-triangle/set3sym.v : set3_three_symbols set3_total set3_three_axes set3_axes_separated set3_three_steps set3_steps_decreasing set3_classification_0 set3_classification_1 set3_classification_2 set3_classification_3 set3_classification_4 set3_classification_5 set3_triangle_vertices set3_equilateral set3_fano_seven set3_triangle_three set3_midpoints_three set3_center_one set3_fano_decomposition set3_infinity_point_is_map set3_bezout_fano set3_is_triangle -/
theorem set3_table :
    (F ≠ I ∧ I ≠ N ∧ F ≠ N) ∧
    (∀ s : Sym3, s = F ∨ s = I ∨ s = N) ∧
    (angle F = 0 ∧ angle I = 45 ∧ angle N = 90) ∧
    (angle I - angle F = 45 ∧ angle N - angle I = 45) ∧
    (step_den F = 1 ∧ step_den I = 2 ∧ step_den N = 3) ∧
    (step_den F < step_den I ∧ step_den I < step_den N) ∧
    (classify 0 = F ∧ classify 1 = N ∧ classify 2 = I ∧
      classify 3 = F ∧ classify 4 = I ∧ classify 5 = N) ∧
    vertices.length = 3 ∧
    angle I - angle F = angle N - angle I ∧
    all_fano.length = 7 ∧ fano_triangle.length = 3 ∧ fano_midpoints.length = 3 ∧
    fano_center.length = 1 ∧
    fano_triangle.length + fano_midpoints.length + fano_center.length = 7 ∧
    (FP_Map.v1 = 1 ∧ FP_Map.v2 = 1 ∧ FP_Map.v3 = 1) ∧
    (3 + 4 = 7 ∧ fano_triangle.length = 3 ∧ 1 + fano_midpoints.length = 4) := by
  decide

end TDLean.Symbols.CoqCover30
