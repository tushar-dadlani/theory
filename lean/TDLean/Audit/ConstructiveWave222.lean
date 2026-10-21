/-
  TDLean.Audit.ConstructiveWave222 -- axiom guards for: Constructive ladder --
  Jensen's inequality on circles

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJensenCirc

/-- info: 'TDLean.Constructive.Cx.jc_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_ab

/-- info: 'TDLean.Constructive.Cx.jc_bl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_bl

/-- info: 'TDLean.Constructive.Cx.jc_blid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_blid

/-- info: 'TDLean.Constructive.Cx.jc_nsofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_nsofR

/-- info: 'TDLean.Constructive.Cx.jc_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_sum

/-- info: 'TDLean.Constructive.Cx.jc_nsneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_nsneg

/-- info: 'TDLean.Constructive.Cx.jc_bl0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_bl0

/-- info: 'TDLean.Constructive.Cx.jc_0add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_0add

/-- info: 'TDLean.Constructive.Cx.jc_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jc_m1

/-- info: 'TDLean.Constructive.Cx.pmulAB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pmulAB

/-- info: 'TDLean.Constructive.Cx.peval_pmulAB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pmulAB

/-- info: 'TDLean.Constructive.Cx.pmulAB_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pmulAB_length

/-- info: 'TDLean.Constructive.Cx.blP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blP

/-- info: 'TDLean.Constructive.Cx.blList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blList

/-- info: 'TDLean.Constructive.Cx.peval_blList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_blList

/-- info: 'TDLean.Constructive.Cx.blList_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blList_length

/-- info: 'TDLean.Constructive.Cx.plin_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plin_length

/-- info: 'TDLean.Constructive.Cx.sublist_splitL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sublist_splitL

/-- info: 'TDLean.Constructive.Cx.mean_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mean_val

/-- info: 'TDLean.Constructive.Cx.ns_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_sum_le

/-- info: 'TDLean.Constructive.Cx.normSq_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_nn

/-- info: 'TDLean.Constructive.Cx.normSq_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ee

/-- info: 'TDLean.Constructive.Cx.ns_ωpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_ωpt

/-- info: 'TDLean.Constructive.Cx.blP_circle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blP_circle

/-- info: 'TDLean.Constructive.Cx.blP_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blP_zero

/-- info: 'TDLean.Constructive.Cx.prodLin_zero_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_zero_le

/-- info: 'TDLean.Constructive.Cx.jensen_circ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_circ

/-- info: 'TDLean.Constructive.Cx.jensen_circ_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_circ_count
