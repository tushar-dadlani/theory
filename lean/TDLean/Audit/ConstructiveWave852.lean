/-
  TDLean.Audit.ConstructiveWave852 -- axiom guards for: Paley 13: the chunked trace run, palP = 1/Z (pal_zeta); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaPal13

/-! ### W852

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.palZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.palZ

/-- info: 'TDLean.Constructive.Cx.tz_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_step

/-- info: 'TDLean.Constructive.Cx.pal_seg0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg0

/-- info: 'TDLean.Constructive.Cx.pal_seg1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg1

/-- info: 'TDLean.Constructive.Cx.pal_seg2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg2

/-- info: 'TDLean.Constructive.Cx.pal_seg3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg3

/-- info: 'TDLean.Constructive.Cx.pal_seg4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg4

/-- info: 'TDLean.Constructive.Cx.pal_seg5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg5

/-- info: 'TDLean.Constructive.Cx.pal_seg6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg6

/-- info: 'TDLean.Constructive.Cx.pal_seg7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg7

/-- info: 'TDLean.Constructive.Cx.pal_seg8' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg8

/-- info: 'TDLean.Constructive.Cx.pal_seg9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg9

/-- info: 'TDLean.Constructive.Cx.pal_seg10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg10

/-- info: 'TDLean.Constructive.Cx.pal_seg11' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg11

/-- info: 'TDLean.Constructive.Cx.pal_seg12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_seg12

/-- info: 'TDLean.Constructive.Cx.pal_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_len

/-- info: 'TDLean.Constructive.Cx.pal_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_run

/-- info: 'TDLean.Constructive.Cx.pal_len_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_len_le

/-- info: 'TDLean.Constructive.Cx.pal_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pal_zeta
