/-
  TDLean.Constructive.CxBSD41Four2b -- **BSD rank 2, `y² = x³ − 1681x`: kernel checks of the fibre sums of
  `C41(v, w) = χ₄₁(v² + w²)` along the directions `(1, l)`, `14 ≤ l < 28`**, choice-free.

  Each `RhOK41 C41 k l` says: the sums of `C41` over the lines `31(kv + lw) ≡ t (mod 41)` are constant for
  `t ≠ 0`, with jump `41·χ₄₁(k² + l²)` at `t = 0`. Checked by `decide +kernel`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four1

namespace TDLean.Constructive

namespace Cx

theorem rh41_d14 : RhOK41 C41 1 14 := by decide +kernel

theorem rh41_d15 : RhOK41 C41 1 15 := by decide +kernel

theorem rh41_d16 : RhOK41 C41 1 16 := by decide +kernel

theorem rh41_d17 : RhOK41 C41 1 17 := by decide +kernel

theorem rh41_d18 : RhOK41 C41 1 18 := by decide +kernel

theorem rh41_d19 : RhOK41 C41 1 19 := by decide +kernel

theorem rh41_d20 : RhOK41 C41 1 20 := by decide +kernel

theorem rh41_d21 : RhOK41 C41 1 21 := by decide +kernel

theorem rh41_d22 : RhOK41 C41 1 22 := by decide +kernel

theorem rh41_d23 : RhOK41 C41 1 23 := by decide +kernel

theorem rh41_d24 : RhOK41 C41 1 24 := by decide +kernel

theorem rh41_d25 : RhOK41 C41 1 25 := by decide +kernel

theorem rh41_d26 : RhOK41 C41 1 26 := by decide +kernel

theorem rh41_d27 : RhOK41 C41 1 27 := by decide +kernel

end Cx

end TDLean.Constructive
