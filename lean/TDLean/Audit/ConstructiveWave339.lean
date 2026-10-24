/-
  TDLean.Audit.ConstructiveWave339 -- axiom guards for: Constructive ladder -- W339: EF10h, the pigeonhole zeta line with Landau's bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLowL

/-! ### Constructive ladder -- W339: EF10h, the pigeonhole zeta line with Landau's bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_lowL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lowL

/-- info: 'TDLean.Constructive.Cx.hdomL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdomL

/-- info: 'TDLean.Constructive.Cx.hdom_okF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdom_okF
