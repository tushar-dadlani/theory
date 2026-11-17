/-
  TDLean.Audit.ConstructiveWave911 -- axiom guards for: the contour symmetry and weighted argument principle for any admissible weight (gwindh_sym, gwindh_W); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGWSym

/-! ### W911

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.adW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW

/-- info: 'TDLean.Constructive.Cx.adW'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW'

/-- info: 'TDLean.Constructive.Cx.adWEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adWEnt

/-- info: 'TDLean.Constructive.Cx.adW_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_line

/-- info: 'TDLean.Constructive.Cx.adW_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_refl

/-- info: 'TDLean.Constructive.Cx.gwFh_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwFh_odd

/-- info: 'TDLean.Constructive.Cx.gwindh_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwindh_sym

/-- info: 'TDLean.Constructive.Cx.gwindh_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwindh_W
