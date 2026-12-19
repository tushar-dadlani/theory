/-
  TDLean.Audit.ConstructiveWave940 -- axiom guards for: a reflective interval checker for the certificate function (px_core, px_int); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiChk

/-! ### W940

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pxWH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxWH

/-- info: 'TDLean.Constructive.Cx.pxWL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxWL

/-- info: 'TDLean.Constructive.Cx.px_wb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_wb

/-- info: 'TDLean.Constructive.Cx.px_wdsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_wdsq

/-- info: 'TDLean.Constructive.Cx.px_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_w

/-- info: 'TDLean.Constructive.Cx.px_wbU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_wbU

/-- info: 'TDLean.Constructive.Cx.px_wU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_wU

/-- info: 'TDLean.Constructive.Cx.pxWsLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxWsLB

/-- info: 'TDLean.Constructive.Cx.pxWsOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxWsOK

/-- info: 'TDLean.Constructive.Cx.px_ws_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_ws_term

/-- info: 'TDLean.Constructive.Cx.px_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_ws

/-- info: 'TDLean.Constructive.Cx.pxXa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXa

/-- info: 'TDLean.Constructive.Cx.pxXaOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXaOK

/-- info: 'TDLean.Constructive.Cx.pxXsLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXsLB

/-- info: 'TDLean.Constructive.Cx.pxXsOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxXsOK

/-- info: 'TDLean.Constructive.Cx.px_xa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_xa

/-- info: 'TDLean.Constructive.Cx.px_xs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_xs

/-- info: 'TDLean.Constructive.Cx.pxPole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxPole

/-- info: 'TDLean.Constructive.Cx.pxPoleOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxPoleOK

/-- info: 'TDLean.Constructive.Cx.px_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_pole

/-- info: 'TDLean.Constructive.Cx.pxLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxLB

/-- info: 'TDLean.Constructive.Cx.pxOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxOK

/-- info: 'TDLean.Constructive.Cx.px_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_core

/-- info: 'TDLean.Constructive.Cx.PxPar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PxPar

/-- info: 'TDLean.Constructive.Cx.PxGood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PxGood

/-- info: 'TDLean.Constructive.Cx.pxTh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxTh

/-- info: 'TDLean.Constructive.Cx.pxRad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxRad

/-- info: 'TDLean.Constructive.Cx.pxCL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxCL

/-- info: 'TDLean.Constructive.Cx.pxCH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxCH

/-- info: 'TDLean.Constructive.Cx.pxSL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxSL

/-- info: 'TDLean.Constructive.Cx.pxSH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxSH

/-- info: 'TDLean.Constructive.Cx.pxLBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxLBI

/-- info: 'TDLean.Constructive.Cx.pxChkI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pxChkI

/-- info: 'TDLean.Constructive.Cx.px_lipdiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_lipdiff

/-- info: 'TDLean.Constructive.Cx.px_absarg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_absarg

/-- info: 'TDLean.Constructive.Cx.px_absth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_absth

/-- info: 'TDLean.Constructive.Cx.px_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_cos

/-- info: 'TDLean.Constructive.Cx.px_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.px_int
