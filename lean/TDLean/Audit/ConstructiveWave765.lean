/-
  TDLean.Audit.ConstructiveWave765 -- axiom guards for: certified sign samples of Ξ (a finite list of rational
  heights with three-valued signs); the V sign changes of a sample are V separated sign changes of Ξ, so V ≤ N
  given height data (`Cx.SSample.slist`, `Cx.SSample.le_count`); a lower bound for zeros on the line, not progress
  on RH

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSignVar

/-! ### W765

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WSg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WSg

/-- info: 'TDLean.Constructive.Cx.SgAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SgAt

/-- info: 'TDLean.Constructive.Cx.svG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.svG

/-- info: 'TDLean.Constructive.Cx.sv_dbl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_dbl

/-- info: 'TDLean.Constructive.Cx.sv_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_step

/-- info: 'TDLean.Constructive.Cx.sv_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_le_add

/-- info: 'TDLean.Constructive.Cx.sv_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_pos

/-- info: 'TDLean.Constructive.Cx.sv_le_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_le_of_pos

/-- info: 'TDLean.Constructive.Cx.sv_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_half

/-- info: 'TDLean.Constructive.Cx.sv_abs_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_abs_step

/-- info: 'TDLean.Constructive.Cx.sv_abs_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_abs_succ

/-- info: 'TDLean.Constructive.Cx.sv_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_keep

/-- info: 'TDLean.Constructive.Cx.sv_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_shift

/-- info: 'TDLean.Constructive.Cx.sv_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_uc

/-- info: 'TDLean.Constructive.Cx.SPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt

/-- info: 'TDLean.Constructive.Cx.SOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SOk

/-- info: 'TDLean.Constructive.Cx.SWf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SWf

/-- info: 'TDLean.Constructive.Cx.SOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SOk.mono

/-- info: 'TDLean.Constructive.Cx.SOk.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SOk.wf

/-- info: 'TDLean.Constructive.Cx.SWf.ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SWf.ok

/-- info: 'TDLean.Constructive.Cx.SOk.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SOk.sub

/-- info: 'TDLean.Constructive.Cx.SPt.wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt.wpos

/-- info: 'TDLean.Constructive.Cx.SPt.wneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt.wneg

/-- info: 'TDLean.Constructive.Cx.SPt.npos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt.npos

/-- info: 'TDLean.Constructive.Cx.SPt.nneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt.nneg

/-- info: 'TDLean.Constructive.Cx.SPt.nlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SPt.nlo

/-- info: 'TDLean.Constructive.Cx.SAbove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove

/-- info: 'TDLean.Constructive.Cx.SAbove.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove.nil

/-- info: 'TDLean.Constructive.Cx.SAbove.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove.mono

/-- info: 'TDLean.Constructive.Cx.SAbove.consS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove.consS

/-- info: 'TDLean.Constructive.Cx.SAbove.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove.cons

/-- info: 'TDLean.Constructive.Cx.SAbove.toSList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SAbove.toSList

/-- info: 'TDLean.Constructive.Cx.svBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.svBuild

/-- info: 'TDLean.Constructive.Cx.svTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.svTop

/-- info: 'TDLean.Constructive.Cx.SSample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample

/-- info: 'TDLean.Constructive.Cx.SSample.signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.signs

/-- info: 'TDLean.Constructive.Cx.SSample.slist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.slist

/-- info: 'TDLean.Constructive.Cx.SSample.le_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.le_count

/-- info: 'TDLean.Constructive.Cx.SSample.deficit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.deficit

/-- info: 'TDLean.Constructive.Cx.SSample.deficit_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.deficit_add

/-- info: 'TDLean.Constructive.Cx.SSample.deficit_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.deficit_zero

/-- info: 'TDLean.Constructive.Cx.sv_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_online

/-- info: 'TDLean.Constructive.Cx.sv_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_halts

/-- info: 'TDLean.Constructive.Cx.sv_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sv_simple

/-- info: 'TDLean.Constructive.Cx.SSample.online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.online

/-- info: 'TDLean.Constructive.Cx.SSample.halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.halts

/-- info: 'TDLean.Constructive.Cx.SSample.simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.simple

/-- info: 'TDLean.Constructive.Cx.SSample.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.sub

/-- info: 'TDLean.Constructive.Cx.SSample.sub_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.sub_V
