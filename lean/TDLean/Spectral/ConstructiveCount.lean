import TDLean.Spectral.SelfPowerFixedCount
import TDLean.NumberTheory.ZModChoiceFree
import TDLean.Core.FiniteBridge

/-!
# Spectral: constructive counterpart of `SelfPowerFixedCount.nfix_eq_card_zmod` (step 4)

`nfix_eq_card_zmod` counts over `Finset.Icc 1 (p − 1)` (choice, through mathlib's
`LocallyFiniteOrder ℕ`). The counterpart counts over the core interval `Icc 1 (p − 1)`
(`TDLean.Core.FiniteRange.countIcc`), with the same predicate `(x : ZMod p) ^ x = x`; its proof
replaces `ZMod.natCast_eq_natCast_iff'` (choice) by `ZModChoiceFree.natCast_eq_natCast_iff'`.
-/

namespace TDLean.Spectral.ConstructiveCount

open TDLean.Core.Finite TDLean.Spectral.SelfPowerFixedCount TDLean.Spectral.FpField

/-- `selfpow_cast_eq_self_iff`, choice-free. -/
theorem selfpow_eq_self_iff_cast (p x : ℕ) (hx : x < p) :
    selfpow p x = x ↔ (x : ZMod p) ^ x = x := by
  rw [← Nat.cast_pow, NumberTheory.ZModChoiceFree.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
  exact Iff.rfl

/-- `nfix_eq_card_zmod`, with the core interval count. -/
theorem nfix_eq_card_zmod_constructive (p : ℕ) :
    nfix p = countIcc 1 (p - 1) (fun x : ℕ => (x : ZMod p) ^ x = x) := by
  unfold nfix fixed_pts countIcc Icc
  rw [Nat.add_sub_cancel]
  refine length_filter_congr fun x hx => ?_
  have hx' := mem_range'_iff'.1 hx
  have hxp : x < p := by omega
  cases h : decide ((x : ZMod p) ^ x = x) with
  | true =>
    exact beq_iff_eq.2 ((selfpow_eq_self_iff_cast p x hxp).2 (of_decide_eq_true h))
  | false =>
    cases hb : (selfpow p x == x) with
    | false => rfl
    | true =>
      exact absurd ((selfpow_eq_self_iff_cast p x hxp).1 (beq_iff_eq.1 hb))
        (of_decide_eq_false h)

theorem nfix_eq_card_zmod_of_constructive (p : ℕ) :
    nfix p = ((Finset.Icc 1 (p - 1)).filter fun x : ℕ => (x : ZMod p) ^ x = x).card := by
  rw [← countIcc_eq_card_filter_Icc]; exact nfix_eq_card_zmod_constructive p

end TDLean.Spectral.ConstructiveCount
