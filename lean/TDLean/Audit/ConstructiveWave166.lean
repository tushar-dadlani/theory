/-
  TDLean.Audit.ConstructiveWave166 -- axiom guards for: Constructive ladder --
  Kneser's dominant scale by pigeonhole

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKnSel

/-- info: 'TDLean.Constructive.R.pw_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_add

/-- info: 'TDLean.Constructive.R.pw_ge_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_ge_one

/-- info: 'TDLean.Constructive.R.pw_ge_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_ge_base

/-- info: 'TDLean.Constructive.Cx.close_contra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.close_contra

/-- info: 'TDLean.Constructive.Cx.lead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lead

/-- info: 'TDLean.Constructive.Cx.lead_range' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lead_range

/-- info: 'TDLean.Constructive.Cx.lead_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lead_max

/-- info: 'TDLean.Constructive.Cx.findIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.findIdx

/-- info: 'TDLean.Constructive.Cx.findIdx_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.findIdx_some

/-- info: 'TDLean.Constructive.Cx.findIdx_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.findIdx_none

/-- info: 'TDLean.Constructive.Cx.ofQ_mul2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_mul2

/-- info: 'TDLean.Constructive.Cx.leadS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.leadS

/-- info: 'TDLean.Constructive.Cx.badP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.badP

/-- info: 'TDLean.Constructive.Cx.witS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.witS

/-- info: 'TDLean.Constructive.Cx.goodP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.goodP

/-- info: 'TDLean.Constructive.Cx.goodScale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.goodScale

/-- info: 'TDLean.Constructive.Cx.leadS_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.leadS_range

/-- info: 'TDLean.Constructive.Cx.leadS_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.leadS_max

/-- info: 'TDLean.Constructive.Cx.pcode' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcode

/-- info: 'TDLean.Constructive.Cx.pcode_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcode_lt

/-- info: 'TDLean.Constructive.Cx.pcode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcode_inj

/-- info: 'TDLean.Constructive.Cx.qle_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qle_R

/-- info: 'TDLean.Constructive.Cx.close_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.close_pair

/-- info: 'TDLean.Constructive.Cx.bad_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bad_facts

/-- info: 'TDLean.Constructive.Cx.qpos_mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpos_mul_inv

/-- info: 'TDLean.Constructive.Cx.no_repeat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_repeat

/-- info: 'TDLean.Constructive.Cx.goodScale_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.goodScale_ne_none

/-- info: 'TDLean.Constructive.Cx.goodScale_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.goodScale_spec
