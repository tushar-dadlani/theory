/-
  TDLean.Audit.ConstructiveWave941 -- axiom guards for: covering the real line by checked intervals and tails (px_cover, px_zero, px_tail, px_all); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiCover

/-! ### W941

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pxChkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxChkL

/-- info: 'TDLean.Constructive.Cx.pxLast' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxLast

/-- info: 'TDLean.Constructive.Cx.px_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_cover

/-- info: 'TDLean.Constructive.Cx.pxh_uS_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_uS_abs

/-- info: 'TDLean.Constructive.Cx.pxh_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_abs_le

/-- info: 'TDLean.Constructive.Cx.pxDel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxDel

/-- info: 'TDLean.Constructive.Cx.pxChk0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxChk0

/-- info: 'TDLean.Constructive.Cx.px_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_zero

/-- info: 'TDLean.Constructive.Cx.pxh_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_mono

/-- info: 'TDLean.Constructive.Cx.pxh_wmono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_wmono

/-- info: 'TDLean.Constructive.Cx.pxRh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxRh

/-- info: 'TDLean.Constructive.Cx.pxRb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxRb

/-- info: 'TDLean.Constructive.Cx.pxXT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXT

/-- info: 'TDLean.Constructive.Cx.pxXTOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXTOK

/-- info: 'TDLean.Constructive.Cx.pxTailLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxTailLB

/-- info: 'TDLean.Constructive.Cx.pxTailOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxTailOK

/-- info: 'TDLean.Constructive.Cx.pxh_ext_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_ext_tail

/-- info: 'TDLean.Constructive.Cx.pxh_xt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxh_xt

/-- info: 'TDLean.Constructive.Cx.px_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_tail

/-- info: 'TDLean.Constructive.Cx.px_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_all
