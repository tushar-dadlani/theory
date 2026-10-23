/-
  TDLean.Audit.ConstructiveWave305 -- axiom guards for: Constructive ladder -- W305: explicit formula EF1-EF3, residue sums over model roots read as rational points.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBox
import TDLean.Constructive.CxEFLocal
import TDLean.Constructive.CxEFRoots

/-! ### Constructive ladder -- W305: explicit formula EF1-EF3, residue sums over model roots read as rational points

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.far_of_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_of_out

/-- info: 'TDLean.Constructive.Cx.cif_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cif_pt

/-- info: 'TDLean.Constructive.Cx.cauchy_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_pt

/-- info: 'TDLean.Constructive.Cx.rint_kSum_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_kSum_in

/-- info: 'TDLean.Constructive.Cx.rint_kSum_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_kSum_out

/-- info: 'TDLean.Constructive.Cx.rint_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_res

/-- info: 'TDLean.Constructive.Cx.norm_qa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_qa

/-- info: 'TDLean.Constructive.Cx.wkn_kern_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_kern_close

/-- info: 'TDLean.Constructive.Cx.wsum_kSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_kSum

/-- info: 'TDLean.Constructive.Cx.kSum_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kSum_filter

/-- info: 'TDLean.Constructive.Cx.inB_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inB_spec

/-- info: 'TDLean.Constructive.Cx.inB_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inB_of

/-- info: 'TDLean.Constructive.Cx.out_of_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_of_not

/-- info: 'TDLean.Constructive.Cx.rqa_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rqa_bd

/-- info: 'TDLean.Constructive.Cx.box_formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_formula

