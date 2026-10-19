/-
  TDLean.Audit.ConstructiveWave181 -- axiom guards for: Constructive ladder --
  Rouché counting roots: the derivative of a polynomial, polynomials as HoloR, root counting

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRouchePoly

/-- info: 'TDLean.Constructive.Cx.pdD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdD

/-- info: 'TDLean.Constructive.Cx.pdD0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdD0

/-- info: 'TDLean.Constructive.Cx.zh_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh_sub

/-- info: 'TDLean.Constructive.Cx.Dc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dc

/-- info: 'TDLean.Constructive.Cx.Dc_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dc_nonneg

/-- info: 'TDLean.Constructive.Cx.peval_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_D

/-- info: 'TDLean.Constructive.Cx.ucs_of_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_of_lip

/-- info: 'TDLean.Constructive.Cx.in_ballR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_ballR

/-- info: 'TDLean.Constructive.Cx.le_bound_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_bound_mq

/-- info: 'TDLean.Constructive.Cx.polyHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polyHolo

/-- info: 'TDLean.Constructive.Cx.poly_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_count

/-- info: 'TDLean.Constructive.Cx.le_add_left'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_left'

/-- info: 'TDLean.Constructive.Cx.norm_one_mq1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_one_mq1

/-- info: 'TDLean.Constructive.Cx.rou_lowG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rou_lowG

/-- info: 'TDLean.Constructive.Cx.rou_lowF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rou_lowF

/-- info: 'TDLean.Constructive.Cx.rouche_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rouche_count
