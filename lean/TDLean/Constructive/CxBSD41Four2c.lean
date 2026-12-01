/-
  TDLean.Constructive.CxBSD41Four2c -- **BSD rank 2, `y² = x³ − 1681x`: kernel checks of the fibre sums of
  `C41(v, w) = χ₄₁(v² + w²)` along the directions `(1, l)`, `28 ≤ l < 41`, and `(0, 1)`, `(0, 0)`**, choice-free.

  Each `RhOK41 C41 k l` says: the sums of `C41` over the lines `31(kv + lw) ≡ t (mod 41)` are constant for
  `t ≠ 0`, with jump `41·χ₄₁(k² + l²)` at `t = 0`. Checked by `decide +kernel`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four1

namespace TDLean.Constructive

namespace Cx

theorem rh41_d28 : RhOK41 C41 1 28 := by decide +kernel

theorem rh41_d29 : RhOK41 C41 1 29 := by decide +kernel

theorem rh41_d30 : RhOK41 C41 1 30 := by decide +kernel

theorem rh41_d31 : RhOK41 C41 1 31 := by decide +kernel

theorem rh41_d32 : RhOK41 C41 1 32 := by decide +kernel

theorem rh41_d33 : RhOK41 C41 1 33 := by decide +kernel

theorem rh41_d34 : RhOK41 C41 1 34 := by decide +kernel

theorem rh41_d35 : RhOK41 C41 1 35 := by decide +kernel

theorem rh41_d36 : RhOK41 C41 1 36 := by decide +kernel

theorem rh41_d37 : RhOK41 C41 1 37 := by decide +kernel

theorem rh41_d38 : RhOK41 C41 1 38 := by decide +kernel

theorem rh41_d39 : RhOK41 C41 1 39 := by decide +kernel

theorem rh41_d40 : RhOK41 C41 1 40 := by decide +kernel

theorem rh41_d01 : RhOK41 C41 0 1 := by decide +kernel

theorem rh41_d00 : RhOK41 C41 0 0 := by decide +kernel

end Cx

end TDLean.Constructive
