/-
  TDLean.Constructive.CxStirConst1000 -- **`2.5064 ≤ C ≤ 2.5073`**: the constant of Stirling's formula (`= √(2π) = 2.50663…`)
  from `Γ(1001) = 1000!` (W589). The datum: `log(1001²) ∈ [13.8175095586, 13.8175095587]` (a bracket of width `10⁻¹⁰`: the
  enclosure's tail term is `≈ 10⁻¹²`); the kernel evaluates two exponential enclosures at `X/16 ≈ 369.5` (about `770` Taylor
  steps each; the recursion overflows the kernel stack beyond about 1000 steps), raised to the 16th power by four squarings,
  against `1000!/c₁` and `1000!/c₂` (`1000!` has 2568 digits). The remainder bound `|Re ρ(M+1)| ≤ rhoBd M ≈ 1/(12M)` is what
  limits the precision.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirConst

namespace TDLean.Constructive

open Q

namespace Cx

/-- `M = 1000`, the bracket `log(1001²) ∈ [13.8175095586, 13.8175095587]`, and `C ∈ [2.5064, 2.5073]`. -/
def stirD1000 : StirD :=
  ⟨1000, ⟨138175095586, 10000000000, by decide⟩, ⟨138175095587, 10000000000, by decide⟩,
    ⟨25064, 10000, by decide⟩, ⟨25073, 10000, by decide⟩⟩

set_option maxRecDepth 100000 in
theorem stirD1000_ok : stOK stirD1000 = true := by decide +kernel

/-- **`2.5064 ≤ C ≤ 2.5073`** for the Stirling constant `C = stirC` (`Γ(w) = C e^{φ(w) + ρ(w)}`). -/
theorem stir_bracket :
    R.Le (R.ofQ ⟨25064, 10000, by decide⟩) cStir ∧ R.Le cStir (R.ofQ ⟨25073, 10000, by decide⟩) :=
  stir_box stirD1000 stirD1000_ok

end Cx

end TDLean.Constructive
