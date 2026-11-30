/-
  TDLean.Constructive.CxBSD17Four2 -- **BSD rank 2, `y² = x³ − 17x`: the transform mod 17 of `Re χ̄`** (kernel table
  check), choice-free.

  For every `k, l < 17` the fibre sums `f(t) = Σ_{v,v'<17, 13(kv + lv') ≡ t} q(v,v')` of `q = Rr17` are
  constant on `t ≠ 0` and `f(0) − f(1) = Rh17 RhRow17 k l` (`Cx.rhR17_all`, one `decide +kernel` per row `k`).

  Nothing here uses `Classical.choice`.
-/

import TDLean.Constructive.CxBSD17Four1

namespace TDLean.Constructive

namespace Cx

theorem rhR17_0 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 0 l := by decide +kernel

theorem rhR17_1 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 1 l := by decide +kernel

theorem rhR17_2 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 2 l := by decide +kernel

theorem rhR17_3 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 3 l := by decide +kernel

theorem rhR17_4 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 4 l := by decide +kernel

theorem rhR17_5 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 5 l := by decide +kernel

theorem rhR17_6 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 6 l := by decide +kernel

theorem rhR17_7 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 7 l := by decide +kernel

theorem rhR17_8 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 8 l := by decide +kernel

theorem rhR17_9 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 9 l := by decide +kernel

theorem rhR17_10 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 10 l := by decide +kernel

theorem rhR17_11 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 11 l := by decide +kernel

theorem rhR17_12 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 12 l := by decide +kernel

theorem rhR17_13 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 13 l := by decide +kernel

theorem rhR17_14 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 14 l := by decide +kernel

theorem rhR17_15 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 15 l := by decide +kernel

theorem rhR17_16 : ∀ l, l < 17 → RhOK17 Rr17 RhRow17 16 l := by decide +kernel

/-- **The table check for all `k, l < 17`.** -/
theorem rhR17_all : ∀ k, k < 17 → ∀ l, l < 17 → RhOK17 Rr17 RhRow17 k l
  | 0, _ => rhR17_0
  | 1, _ => rhR17_1
  | 2, _ => rhR17_2
  | 3, _ => rhR17_3
  | 4, _ => rhR17_4
  | 5, _ => rhR17_5
  | 6, _ => rhR17_6
  | 7, _ => rhR17_7
  | 8, _ => rhR17_8
  | 9, _ => rhR17_9
  | 10, _ => rhR17_10
  | 11, _ => rhR17_11
  | 12, _ => rhR17_12
  | 13, _ => rhR17_13
  | 14, _ => rhR17_14
  | 15, _ => rhR17_15
  | 16, _ => rhR17_16
  | _ + 17, h => absurd h (by omega)

end Cx

end TDLean.Constructive
