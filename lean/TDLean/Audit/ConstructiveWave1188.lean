/-
  TDLean.Audit.ConstructiveWave1188 -- axiom guards for: Davenport–Heilbronn control: CxDHConst; Move 19 (a function known to violate its own RH; says nothing about ζ)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDHConst

/-! ### W1188

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dhT3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhT3

/-- info: 'TDLean.Constructive.Cx.dh3_crude_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh3_crude_nat

/-- info: 'TDLean.Constructive.Cx.dh3_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh3_nonneg

/-- info: 'TDLean.Constructive.Cx.dh3_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh3_crude

/-- info: 'TDLean.Constructive.Cx.dhS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhS3

/-- info: 'TDLean.Constructive.Cx.dhur3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhur3

/-- info: 'TDLean.Constructive.Cx.dsT3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsT3

/-- info: 'TDLean.Constructive.Cx.ds3_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds3_term

/-- info: 'TDLean.Constructive.Cx.ds3_crude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds3_crude

/-- info: 'TDLean.Constructive.Cx.dsS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsS3

/-- info: 'TDLean.Constructive.Cx.dhDig3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhDig3

/-- info: 'TDLean.Constructive.Cx.dhpUZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpUZ3

/-- info: 'TDLean.Constructive.Cx.dhcUZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ3

/-- info: 'TDLean.Constructive.Cx.dhcUZ3_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ3_step

/-- info: 'TDLean.Constructive.Cx.dhcUZ3_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ3_nn

/-- info: 'TDLean.Constructive.Cx.dhpLZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpLZ3

/-- info: 'TDLean.Constructive.Cx.dhcLZ3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ3

/-- info: 'TDLean.Constructive.Cx.dhcLZ3_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ3_step

/-- info: 'TDLean.Constructive.Cx.dhcLZ3_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ3_small

/-- info: 'TDLean.Constructive.Cx.dhur3_1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhur3_1_in

/-- info: 'TDLean.Constructive.Cx.dhpUZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpUZ4

/-- info: 'TDLean.Constructive.Cx.dhcUZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ4

/-- info: 'TDLean.Constructive.Cx.dhcUZ4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ4_step

/-- info: 'TDLean.Constructive.Cx.dhcUZ4_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUZ4_nn

/-- info: 'TDLean.Constructive.Cx.dhpLZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpLZ4

/-- info: 'TDLean.Constructive.Cx.dhcLZ4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ4

/-- info: 'TDLean.Constructive.Cx.dhcLZ4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ4_step

/-- info: 'TDLean.Constructive.Cx.dhcLZ4_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLZ4_small

/-- info: 'TDLean.Constructive.Cx.dhur3_2_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhur3_2_in

/-- info: 'TDLean.Constructive.Cx.dhpUS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpUS

/-- info: 'TDLean.Constructive.Cx.dhcUS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUS

/-- info: 'TDLean.Constructive.Cx.dhcUS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUS_step

/-- info: 'TDLean.Constructive.Cx.dhcUS_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcUS_nn

/-- info: 'TDLean.Constructive.Cx.dhpLS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhpLS

/-- info: 'TDLean.Constructive.Cx.dhcLS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLS

/-- info: 'TDLean.Constructive.Cx.dhcLS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLS_step

/-- info: 'TDLean.Constructive.Cx.dhcLS_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhcLS_small

/-- info: 'TDLean.Constructive.Cx.dsS3_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsS3_in

/-- info: 'TDLean.Constructive.Cx.dhDig3_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhDig3_in
