/-
  TDLean.Audit.ConstructiveWave1189 -- axiom guards for: Davenport–Heilbronn control: CxDHCoef; Move 19 (a function known to violate its own RH; says nothing about ζ)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDHCoef

/-! ### W1189

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dh_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_sub

/-- info: 'TDLean.Constructive.Cx.dhSubB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSubB

/-- info: 'TDLean.Constructive.Cx.dh_subB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_subB

/-- info: 'TDLean.Constructive.Cx.dh_sqrt_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_sqrt_in

/-- info: 'TDLean.Constructive.Cx.dhPB5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPB5

/-- info: 'TDLean.Constructive.Cx.dhS5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhS5

/-- info: 'TDLean.Constructive.Cx.dhS5I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhS5I

/-- info: 'TDLean.Constructive.Cx.dhS5_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhS5_in

/-- info: 'TDLean.Constructive.Cx.dhY5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhY5

/-- info: 'TDLean.Constructive.Cx.dhY5_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhY5_in

/-- info: 'TDLean.Constructive.Cx.dhPBY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPBY

/-- info: 'TDLean.Constructive.Cx.dhW5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhW5

/-- info: 'TDLean.Constructive.Cx.dhW5I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhW5I

/-- info: 'TDLean.Constructive.Cx.dhW5_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhW5_in

/-- info: 'TDLean.Constructive.Cx.dhK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhK

/-- info: 'TDLean.Constructive.Cx.dhKI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhKI

/-- info: 'TDLean.Constructive.Cx.dhK_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhK_in

/-- info: 'TDLean.Constructive.Cx.dhK_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhK_alg

/-- info: 'TDLean.Constructive.Cx.dhAr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhAr

/-- info: 'TDLean.Constructive.Cx.dhA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhA

/-- info: 'TDLean.Constructive.Cx.dhAIr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhAIr

/-- info: 'TDLean.Constructive.Cx.dhAI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhAI

/-- info: 'TDLean.Constructive.Cx.dhAr_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhAr_in

/-- info: 'TDLean.Constructive.Cx.dhA_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhA_in

/-- info: 'TDLean.Constructive.Cx.dhDS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhDS

/-- info: 'TDLean.Constructive.Cx.cDH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cDH

/-- info: 'TDLean.Constructive.Cx.cDH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cDH_eq

/-- info: 'TDLean.Constructive.Cx.dhDSI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhDSI

/-- info: 'TDLean.Constructive.Cx.dhDS_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhDS_in

/-- info: 'TDLean.Constructive.Cx.cStepI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cStepI

/-- info: 'TDLean.Constructive.Cx.cDH_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cDH_step

/-- info: 'TDLean.Constructive.Cx.cOKB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cOKB

/-- info: 'TDLean.Constructive.Cx.cDH_tab_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cDH_tab_aux

/-- info: 'TDLean.Constructive.Cx.cDH_tab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cDH_tab
