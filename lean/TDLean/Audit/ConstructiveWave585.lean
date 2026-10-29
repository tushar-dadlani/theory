/-
  TDLean.Audit.ConstructiveWave585 -- axiom guards for: Constructive W585: Riemann–Siegel RS1, rotating a half-line integral.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSRotate

/-! ### Constructive W585: Riemann–Siegel RS1, rotating a half-line integral

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rHS_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_bd

/-- info: 'TDLean.Constructive.Cx.rpow2_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow2_small

/-- info: 'TDLean.Constructive.Cx.rside_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rside_small

/-- info: 'TDLean.Constructive.Cx.rHS_bottom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_bottom

/-- info: 'TDLean.Constructive.Cx.rHS_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_top

/-- info: 'TDLean.Constructive.Cx.hint_rotate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hint_rotate

