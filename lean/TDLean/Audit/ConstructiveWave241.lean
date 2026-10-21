/-
  TDLean.Audit.ConstructiveWave241 -- axiom guards for: Constructive ladder --
  zeta bounded below on a well-chosen line at every height

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaT

/-- info: 'TDLean.Constructive.Cx.cle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cle

/-- info: 'TDLean.Constructive.Cx.σc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.σc

/-- info: 'TDLean.Constructive.Cx.τc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.τc

/-- info: 'TDLean.Constructive.Cx.cfc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cfc

/-- info: 'TDLean.Constructive.Cx.y0c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y0c

/-- info: 'TDLean.Constructive.Cx.m0c_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m0c_pos

/-- info: 'TDLean.Constructive.Cx.zKc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKc

/-- info: 'TDLean.Constructive.Cx.zKc_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKc_pos

/-- info: 'TDLean.Constructive.Cx.zeta_lowT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lowT
