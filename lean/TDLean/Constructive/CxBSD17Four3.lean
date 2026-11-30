/-
  TDLean.Constructive.CxBSD17Four3 -- **BSD rank 2, `y² = x³ − 17x`: the transform mod 17 of `Im χ̄`** (kernel table
  check), choice-free.

  For every `k, l < 17` the fibre sums `f(t) = Σ_{v,v'<17, 13(kv + lv') ≡ t} q(v,v')` of `q = qRi17` are
  constant on `t ≠ 0` and `f(0) − f(1) = Rh17 RhiRow17 k l` (`Cx.rhI17_all`, one `decide +kernel` per row `k`).

  Nothing here uses `Classical.choice`.
-/

import TDLean.Constructive.CxBSD17Four1

namespace TDLean.Constructive

namespace Cx

theorem rhI17_0 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 0 l := by decide +kernel

theorem rhI17_1 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 1 l := by decide +kernel

theorem rhI17_2 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 2 l := by decide +kernel

theorem rhI17_3 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 3 l := by decide +kernel

theorem rhI17_4 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 4 l := by decide +kernel

theorem rhI17_5 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 5 l := by decide +kernel

theorem rhI17_6 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 6 l := by decide +kernel

theorem rhI17_7 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 7 l := by decide +kernel

theorem rhI17_8 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 8 l := by decide +kernel

theorem rhI17_9 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 9 l := by decide +kernel

theorem rhI17_10 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 10 l := by decide +kernel

theorem rhI17_11 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 11 l := by decide +kernel

theorem rhI17_12 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 12 l := by decide +kernel

theorem rhI17_13 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 13 l := by decide +kernel

theorem rhI17_14 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 14 l := by decide +kernel

theorem rhI17_15 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 15 l := by decide +kernel

theorem rhI17_16 : ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 16 l := by decide +kernel

/-- **The table check for all `k, l < 17`.** -/
theorem rhI17_all : ∀ k, k < 17 → ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 k l
  | 0, _ => rhI17_0
  | 1, _ => rhI17_1
  | 2, _ => rhI17_2
  | 3, _ => rhI17_3
  | 4, _ => rhI17_4
  | 5, _ => rhI17_5
  | 6, _ => rhI17_6
  | 7, _ => rhI17_7
  | 8, _ => rhI17_8
  | 9, _ => rhI17_9
  | 10, _ => rhI17_10
  | 11, _ => rhI17_11
  | 12, _ => rhI17_12
  | 13, _ => rhI17_13
  | 14, _ => rhI17_14
  | 15, _ => rhI17_15
  | 16, _ => rhI17_16
  | _ + 17, h => absurd h (by omega)

end Cx

end TDLean.Constructive
