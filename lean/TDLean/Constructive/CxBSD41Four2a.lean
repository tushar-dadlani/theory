/-
  TDLean.Constructive.CxBSD41Four2a -- **BSD rank 2, `y² = x³ − 1681x`: kernel checks of the fibre sums of
  `C41(v, w) = χ₄₁(v² + w²)` along the directions `(1, l)`, `0 ≤ l < 14`**, choice-free.

  Each `RhOK41 C41 k l` says: the sums of `C41` over the lines `31(kv + lw) ≡ t (mod 41)` are constant for
  `t ≠ 0`, with jump `41·χ₄₁(k² + l²)` at `t = 0`. Checked by `decide +kernel`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four1

namespace TDLean.Constructive

namespace Cx

theorem rh41_d0 : RhOK41 C41 1 0 := by decide +kernel

theorem rh41_d1 : RhOK41 C41 1 1 := by decide +kernel

theorem rh41_d2 : RhOK41 C41 1 2 := by decide +kernel

theorem rh41_d3 : RhOK41 C41 1 3 := by decide +kernel

theorem rh41_d4 : RhOK41 C41 1 4 := by decide +kernel

theorem rh41_d5 : RhOK41 C41 1 5 := by decide +kernel

theorem rh41_d6 : RhOK41 C41 1 6 := by decide +kernel

theorem rh41_d7 : RhOK41 C41 1 7 := by decide +kernel

theorem rh41_d8 : RhOK41 C41 1 8 := by decide +kernel

theorem rh41_d9 : RhOK41 C41 1 9 := by decide +kernel

theorem rh41_d10 : RhOK41 C41 1 10 := by decide +kernel

theorem rh41_d11 : RhOK41 C41 1 11 := by decide +kernel

theorem rh41_d12 : RhOK41 C41 1 12 := by decide +kernel

theorem rh41_d13 : RhOK41 C41 1 13 := by decide +kernel

end Cx

end TDLean.Constructive
