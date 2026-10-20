/-
  TDLean.Audit.ConstructiveWave202 -- axiom guards for: Constructive ladder --
  main term of N(T) from Im Delta L

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMainTerm

/-- info: 'TDLean.Constructive.Cx.im_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_shape

/-- info: 'TDLean.Constructive.Cx.log_im_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_im_bd

/-- info: 'TDLean.Constructive.Cx.diff_im_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diff_im_bd

/-- info: 'TDLean.Constructive.Cx.quarter_shift_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_shift_bd

/-- info: 'TDLean.Constructive.Cx.Lxi_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_conj

/-- info: 'TDLean.Constructive.Cx.rot_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_shape

/-- info: 'TDLean.Constructive.Cx.Lxi_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_rot
