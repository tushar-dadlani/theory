import TDLean.Audit.BridgeBSD800
import TDLean.Millennium.BSD800Cx

/-!
# BSD for `y² = x³ − 25x` (Cremona 800, rank 1): the Clay rank statement holds (classical)

**`BSD_E800 : ∃ W, IsMinimalModel W E800 ∧ BSDAt W E800`**, unconditionally. The bridge
`BridgeBSD800.BSD_W800_of_re` gets its hypotheses from the choice-free tower:

* the derivative `Λ′ = Lam800'` of `Λ = Lam800` on `Ball 2` (`MCx.Lam800_hasDeriv`);
* the certificate `Re Λ′(1) ≥ 1` (`MCx.Lam800'_one_ge`).

Together with `Λ(1) = 0` (root number −1), `L(E, s)` vanishes to order exactly `1` at `s = 1`, and
`rank E(ℚ) = 1` (`E800_rank`, explicit Mordell–Weil with generator `(−4, 6)`).
-/

namespace TDLean.Audit.BridgeBSD800

open TDLean.Constructive TDLean.Millennium.BSD

/-- **BSD at `y² = x³ − 25x`**: entire continuation, order of vanishing `1` at `s = 1`, rank `1`. -/
theorem BSD_W800 : BSDAt CF.W800 E800 := by
  obtain ⟨ω, hd⟩ := MCx.Lam800_hasDeriv MCx.c800 MCx.c800_bd 2
  exact BSD_W800_of_re (k := 0) hd MCx.oneB_ball2 TDLean.Audit.BridgeBSDCx.toC_oneB (by norm_num)
    MCx.Lam800'_one_ge

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 25x`** (rank part, the Clay
statement, instantiated at Cremona 800, a curve of rank 1). -/
theorem BSD_E800 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E800 ∧ BSDAt W E800 :=
  ⟨CF.W800, W800_minimal, BSD_W800⟩

/-- info: 'TDLean.Audit.BridgeBSD800.BSD_E800' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BSD_E800

end TDLean.Audit.BridgeBSD800
