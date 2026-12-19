/-
  TDLean.Audit.ConstructiveWave1144 -- axiom guards for: the generation-4 checker with a sinc channel (fk_allZ); Move 16 H2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddFk

/-! ### W1144

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fk_wenc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wenc0

/-- info: 'TDLean.Constructive.Cx.fk_sqL_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_sqL_pos

/-- info: 'TDLean.Constructive.Cx.fk_w0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_w0

/-- info: 'TDLean.Constructive.Cx.fzA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzA

/-- info: 'TDLean.Constructive.Cx.fzB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzB

/-- info: 'TDLean.Constructive.Cx.fzR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzR

/-- info: 'TDLean.Constructive.Cx.fzNear' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzNear

/-- info: 'TDLean.Constructive.Cx.fz_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_near

/-- info: 'TDLean.Constructive.Cx.FzPar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FzPar

/-- info: 'TDLean.Constructive.Cx.fzw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzw

/-- info: 'TDLean.Constructive.Cx.fzOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzOK

/-- info: 'TDLean.Constructive.Cx.fz_w1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_w1

/-- info: 'TDLean.Constructive.Cx.fz_w2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_w2

/-- info: 'TDLean.Constructive.Cx.fzZs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzZs

/-- info: 'TDLean.Constructive.Cx.fzBx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzBx

/-- info: 'TDLean.Constructive.Cx.fkLBIZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkLBIZ

/-- info: 'TDLean.Constructive.Cx.fkChkIZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkIZ

/-- info: 'TDLean.Constructive.Cx.fz_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_piece

/-- info: 'TDLean.Constructive.Cx.FkGoalZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkGoalZ

/-- info: 'TDLean.Constructive.Cx.fk_intZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_intZ

/-- info: 'TDLean.Constructive.Cx.fkChkLZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkLZ

/-- info: 'TDLean.Constructive.Cx.FkHypZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkHypZ

/-- info: 'TDLean.Constructive.Cx.fk_chkLZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chkLZ

/-- info: 'TDLean.Constructive.Cx.fkChunksZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChunksZ

/-- info: 'TDLean.Constructive.Cx.fkChkBZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkBZ

/-- info: 'TDLean.Constructive.Cx.fkChkCZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkCZ

/-- info: 'TDLean.Constructive.Cx.fk_chunksZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chunksZ

/-- info: 'TDLean.Constructive.Cx.fk_covBZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_covBZ

/-- info: 'TDLean.Constructive.Cx.fzMin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzMin

/-- info: 'TDLean.Constructive.Cx.fzS0OK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzS0OK

/-- info: 'TDLean.Constructive.Cx.fz_s0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_s0

/-- info: 'TDLean.Constructive.Cx.fzDn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzDn

/-- info: 'TDLean.Constructive.Cx.fzDt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fzDt

/-- info: 'TDLean.Constructive.Cx.fz_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_shift

/-- info: 'TDLean.Constructive.Cx.fk_allZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_allZ
