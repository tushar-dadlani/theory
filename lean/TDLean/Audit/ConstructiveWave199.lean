/-
  TDLean.Audit.ConstructiveWave199 -- axiom guards for: Constructive ladder --
  Backlund pieces at any height and centre

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBacklund2

/-- info: 'TDLean.Constructive.Cx.box_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_hi

/-- info: 'TDLean.Constructive.Cx.box_im_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_im_one

/-- info: 'TDLean.Constructive.Cx.mq_le_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_le_succ

/-- info: 'TDLean.Constructive.Cx.mq_add_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_add_one_le

/-- info: 'TDLean.Constructive.Cx.seg_box2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_box2

/-- info: 'TDLean.Constructive.Cx.zrect_bd2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrect_bd2

/-- info: 'TDLean.Constructive.Cx.backlund_piece2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.backlund_piece2

/-- info: 'TDLean.Constructive.Cx.xc_ok2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_ok2

/-- info: 'TDLean.Constructive.Cx.xc_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_end
