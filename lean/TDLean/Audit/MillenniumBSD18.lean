/-
  TDLean.Audit.MillenniumBSD18 -- axiom guards for the lone zero `L(E₄₁, 1) = 0` of the rank-2
  curve `E₄₁ : y² = x³ − 1681x` (the `χ₄₁`-twist of `32a2`, conductor `53792`).

  * `Millennium/BSD41Kappa` (choice-free): the cusp values `κ(4a/n)` of the Eichler integral of
    `32a2` by the Euclidean recursion, and Birch's sum `S₄₁ = Σ (a/41) κ(4a/41) = 0` (`S₁₇ = 16`).
  * `Millennium/BSD41Eichler` (classical): the Eichler integral `E` of `32a2` on `ℍ`, `E′ = f`,
    `E(τ + 1/4) = i E(τ)`, `E(−1/(32τ)) = −E(τ) + Φ`, `E → 0` at `i∞`.
  * `Millennium/BSD41Cusp` (classical): `E(p/q + it) → κ(4p/q) Φ` as `t → 0⁺`.
  * `Millennium/BSD41Birch` (classical): Birch's decomposition and
    `∫_ε^T Ψ₄₁ → 0` (`ε → 0⁺`, `T → ∞`).
  * `Millennium/BSD41Lambda` (classical): `Ψ₄₁ = Σ (n/41) aₙ(32a2) e^{−2πny}`, and, given the theta
    functional equation of `E₄₁`, `∫₀^U eᵘ Ψ₄₁(eᵘ/√N) du → 0` (the tower's `I(1)`, `Λ(1) = 2 I(1)`).
-/
import TDLean.Millennium.BSD41Lambda

/-! ### Kernel arithmetic, choice-free -/

/-- info: 'TDLean.Millennium.BSD.K41.S41_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.K41.S41_eq

/-- info: 'TDLean.Millennium.BSD.K41.S17_eq41' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.K41.S17_eq41

/-- info: 'TDLean.Millennium.BSD.K41.kappa41_list' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.K41.kappa41_list

/-! ### Analysis, classical -/

/-- info: 'TDLean.Millennium.BSD.E41.E41_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.E41_shift

/-- info: 'TDLean.Millennium.BSD.E41.f41_fricke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.f41_fricke

/-- info: 'TDLean.Millennium.BSD.E41.E41_fricke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.E41_fricke

/-- info: 'TDLean.Millennium.BSD.E41.cusp41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.cusp41

/-- info: 'TDLean.Millennium.BSD.E41.birch_pt41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.birch_pt41

/-- info: 'TDLean.Millennium.BSD.E41.integral_Psi41_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.integral_Psi41_tendsto_zero

/-- info: 'TDLean.Millennium.BSD.E41.Psi41_eq_nsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.Psi41_eq_nsum

/-- info: 'TDLean.Millennium.BSD.E41.half_integral_tendsto_zero41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41.half_integral_tendsto_zero41
