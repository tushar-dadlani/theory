import TDLean.Audit.BridgeBSD41
import TDLean.Millennium.BSD41Cx

/-!
# BSD for `y² = x³ − 1681x` (rank 2): the Clay rank statement holds (classical)

**`BSD_E41 : ∃ W, IsMinimalModel W E41 ∧ BSDAt W E41`**, unconditionally. The bridge
`BridgeBSD41.BSD_W41_of` gets its hypotheses from the choice-free tower:

* `Λ′ = LamTwo' 40` is the derivative of `Λ = Lam41` on `Ball 2` (`MCx.Lam41_hasDeriv`);
* `Λ″ = LamTwo'' 40` is the derivative of `Λ′` on `Ball 2` (`MCx.LamTwo'_hasDeriv`);
* the certificate `Re Λ″(1) ≥ 1` (`MCx.Lam41''_one_pos`).

With `Λ(1) = 0` (theta functional equation, `BridgeBSD41Zero`) and `Λ′(1) = 0` (symmetry),
`L(E, s)` vanishes to order exactly `2` at `s = 1`, and `rank E(ℚ) = 2` (`E41_rank`).
-/

namespace TDLean.Audit.BridgeBSD41

open TDLean.Constructive TDLean.Millennium.BSD

/-- **BSD at `y² = x³ − 1681x`**: entire continuation, order of vanishing `2` at `s = 1`, rank `2`. -/
theorem BSD_W41 : BSDAt CF.W41 E41 := by
  obtain ⟨ω₁, hd₁⟩ := MCx.Lam41_hasDeriv MCx.c41 MCx.c41_bd 2
  obtain ⟨ω₂, hd₂⟩ := MCx.LamTwo'_hasDeriv 40 MCx.c41 MCx.c41_bd 2
  exact BSD_W41_of (k := 0) hd₁ hd₂ (by norm_num) MCx.Lam41''_one_pos

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 1681x`** (rank part, the Clay
statement, instantiated at a curve of rank 2). -/
theorem BSD_E41 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E41 ∧ BSDAt W E41 :=
  ⟨CF.W41, W41_eq ▸ W41_minimal, BSD_W41⟩

end TDLean.Audit.BridgeBSD41

/-- info: 'TDLean.Audit.BridgeBSD41.BSD_E41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.BSD_E41
