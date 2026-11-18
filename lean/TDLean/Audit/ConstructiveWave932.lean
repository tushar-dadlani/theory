/-
  TDLean.Audit.ConstructiveWave932 -- axiom guards for: the half-translate weight is cos(z/2) times the hat weight; the three-function weight in closed form (spH_SH_cos, admF3_eq); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecHalf

/-! ### W932

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cosH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosH

/-- info: 'TDLean.Constructive.Cx.shh_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_3

/-- info: 'TDLean.Constructive.Cx.shh_m3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_m3

/-- info: 'TDLean.Constructive.Cx.shh_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_5

/-- info: 'TDLean.Constructive.Cx.shh_m5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_m5

/-- info: 'TDLean.Constructive.Cx.shh_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_2

/-- info: 'TDLean.Constructive.Cx.shh_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_m2

/-- info: 'TDLean.Constructive.Cx.shh_uv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shh_uv

/-- info: 'TDLean.Constructive.Cx.cosH_pq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosH_pq

/-- info: 'TDLean.Constructive.Cx.hatP_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hatP_resp

/-- info: 'TDLean.Constructive.Cx.spH_SH_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_SH_cos

/-- info: 'TDLean.Constructive.Cx.cosHP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHP

/-- info: 'TDLean.Constructive.Cx.cosHPEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHPEnt

/-- info: 'TDLean.Constructive.Cx.cosHP_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHP_eqv

/-- info: 'TDLean.Constructive.Cx.cosHHEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHHEnt

/-- info: 'TDLean.Constructive.Cx.spH_SH_cos4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_SH_cos4

/-- info: 'TDLean.Constructive.Cx.spH_SH_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_SH_div

/-- info: 'TDLean.Constructive.Cx.spH_SH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_SH_eq

/-- info: 'TDLean.Constructive.Cx.spH_SH_eq0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_SH_eq0

/-- info: 'TDLean.Constructive.Cx.shH3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shH3_alg

/-- info: 'TDLean.Constructive.Cx.admF3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF3_eq

/-- info: 'TDLean.Constructive.Cx.admF3_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF3_closed

/-- info: 'TDLean.Constructive.Cx.adW_admF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_admF3
