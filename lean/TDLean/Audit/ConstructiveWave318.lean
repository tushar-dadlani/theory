/-
  TDLean.Audit.ConstructiveWave318 -- axiom guards for: Constructive ladder -- W318: explicit formula EF7d-c, the test function X^{s+1}/(s(s+1)) near the left edge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFGm

/-! ### Constructive ladder -- W318: explicit formula EF7d-c, the test function X^{s+1}/(s(s+1)) near the left edge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gm_holoR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_holoR

/-- info: 'TDLean.Constructive.Cx.k0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k0_eq

/-- info: 'TDLean.Constructive.Cx.k1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k1_eq

/-- info: 'TDLean.Constructive.Cx.gm_gz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_gz

/-- info: 'TDLean.Constructive.Cx.gm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_one

/-- info: 'TDLean.Constructive.Cx.gm_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_conj
