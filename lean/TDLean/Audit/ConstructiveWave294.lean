/-
  TDLean.Audit.ConstructiveWave294 -- axiom guards for: Constructive ladder -- W294a: parts for Landau at a zero of zeta (model = G, |G| lower bound, root cases).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFParts

/-! ### Constructive ladder -- W294a: parts for Landau at a zero of zeta (model = G, |G| lower bound, root cases)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ge_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_alg

/-- info: 'TDLean.Constructive.Cx.G_eq_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_eq_E

/-- info: 'TDLean.Constructive.Cx.R.le_of_sq_ge_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_sq_ge_q

/-- info: 'TDLean.Constructive.Cx.G_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_low

/-- info: 'TDLean.Constructive.Cx.cu_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cu_alg

/-- info: 'TDLean.Constructive.Cx.root_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_case

