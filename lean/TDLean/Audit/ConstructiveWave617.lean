/-
  TDLean.Audit.ConstructiveWave617 -- axiom guards for: The Gamma factor of xi as a holomorphic function on a rectangle (W617).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamFac

/-! ### The Gamma factor of xi as a holomorphic function on a rectangle (W617)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.GamP_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamP_hasDeriv

/-- info: 'TDLean.Constructive.Cx.GFd_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GFd_hasDeriv

/-- info: 'TDLean.Constructive.Cx.GmT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GmT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.GmT_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GmT_ucs

/-- info: 'TDLean.Constructive.Cx.GmTD_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GmTD_ucs

/-- info: 'TDLean.Constructive.Cx.gfHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gfHolo

