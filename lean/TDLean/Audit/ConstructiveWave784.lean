/-
  TDLean.Audit.ConstructiveWave784 -- axiom guards for: every zero of ξ up to height 308 is a listed zero and is simple (W784): from the exact count
  `286` on `[−95/2, 48] × [−154, 154]` (`Cx.count_exact_W308`, W739) and the `286` located zeros, with the
  generic statements of W783 -- `Cx.zeros_listed_308` (every zero in the rectangle is equal to a listed zero),
  `Cx.zeros_window_308` (`Re w = 1/4` and the height in one of the `286` certified windows), `Cx.simple_308`
  (one positive rational `q` with `‖ξ′(w)‖ ≥ q` at every zero in the rectangle). One rectangle; nothing above
  height `308`; the Riemann hypothesis is open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSimple308

/-! ### W784

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.count_W308_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_W308_mq

/-- info: 'TDLean.Constructive.Cx.zeros_listed_308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_listed_308

/-- info: 'TDLean.Constructive.Cx.zeros_window_308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_window_308

/-- info: 'TDLean.Constructive.Cx.simple_308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_308
