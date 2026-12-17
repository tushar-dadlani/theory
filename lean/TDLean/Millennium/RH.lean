import TDLean.Constructive.CxRH
import Mathlib.Tactic.Ring

/-!
# The Riemann hypothesis

The Clay statement (E. Bombieri, *Problems of the millennium: the Riemann hypothesis*): every
nontrivial zero of `ζ` has real part `1/2`.

This repository already states it, twice, and proves the two statements equivalent:

* `TDLean.Constructive.Cx.RiemannHypothesis` (`Constructive/CxRH.lean`), in the constructive
  (apartness) form, over a choice-free construction of ℝ and ℂ; every RH result of the
  Constructive tower is proved against this definition;
* mathlib's `RiemannHypothesis` (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`):
  `∀ s, ζ s = 0 → s ∉ {−2, −4, …} → s ≠ 1 → s.re = 1/2`;
* `TDLean.Audit.BridgeCx.cx_rh_iff_mathlib` : the two are equivalent (Audit only, since
  mathlib's zeta modules are banned elsewhere by the from-scratch rule, `LEDGER.md` §1).

So `RH` below is the Millennium problem, with the bridge as the proof that it is the standard
statement. Status: open; verified to height 308 (`docs/rh_status.md`).
-/

namespace TDLean.Millennium

/-- **The Riemann hypothesis**, as stated in the Constructive tower. Equivalent to mathlib's
`RiemannHypothesis` by `TDLean.Audit.BridgeCx.cx_rh_iff_mathlib`. -/
abbrev RH : Prop := TDLean.Constructive.Cx.RiemannHypothesis

end TDLean.Millennium
