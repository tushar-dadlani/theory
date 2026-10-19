/-
  TDLean.Audit.ConstructiveWave180 -- axiom guards for: Constructive ladder --
  Rouché's theorem for rectangles by a homotopy

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRouche

/-- info: 'TDLean.Constructive.Cx.rh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh1

/-- info: 'TDLean.Constructive.Cx.rh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh2

/-- info: 'TDLean.Constructive.Cx.rh0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh0

/-- info: 'TDLean.Constructive.Cx.rh1one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh1one

/-- info: 'TDLean.Constructive.Cx.rhrev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhrev

/-- info: 'TDLean.Constructive.Cx.mq_addR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_addR

/-- info: 'TDLean.Constructive.Cx.bd_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_sub

/-- info: 'TDLean.Constructive.Cx.bd_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_hom

/-- info: 'TDLean.Constructive.Cx.HoloR.hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.hom

/-- info: 'TDLean.Constructive.Cx.hom_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hom_pt

/-- info: 'TDLean.Constructive.Cx.rint_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sub_le

/-- info: 'TDLean.Constructive.Cx.rou_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rou_small

/-- info: 'TDLean.Constructive.Cx.sk_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sk_le

/-- info: 'TDLean.Constructive.Cx.sk_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sk_step

/-- info: 'TDLean.Constructive.Cx.low_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_hom

/-- info: 'TDLean.Constructive.Cx.hom_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hom_low

/-- info: 'TDLean.Constructive.Cx.rou_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rou_chain

/-- info: 'TDLean.Constructive.Cx.rouche' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rouche
