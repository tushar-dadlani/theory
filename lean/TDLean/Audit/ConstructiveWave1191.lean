/-
  TDLean.Audit.ConstructiveWave1191 -- axiom guards for: Davenport–Heilbronn control: CxDHPair; Move 19 (a function known to violate its own RH; says nothing about ζ)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDHPair

/-! ### W1191

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pTDH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pTDH

/-- info: 'TDLean.Constructive.Cx.dhPS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPS

/-- info: 'TDLean.Constructive.Cx.dhW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhW

/-- info: 'TDLean.Constructive.Cx.dhD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhD

/-- info: 'TDLean.Constructive.Cx.cosL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosL

/-- info: 'TDLean.Constructive.Cx.dh_qnn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_qnn

/-- info: 'TDLean.Constructive.Cx.cosL_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosL_pos

/-- info: 'TDLean.Constructive.Cx.cosL_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosL_abs

/-- info: 'TDLean.Constructive.Cx.dhCutN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhCutN

/-- info: 'TDLean.Constructive.Cx.dhqN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhqN

/-- info: 'TDLean.Constructive.Cx.DHV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DHV

/-- info: 'TDLean.Constructive.Cx.dhRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRow

/-- info: 'TDLean.Constructive.Cx.dhP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP

/-- info: 'TDLean.Constructive.Cx.dhT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhT

/-- info: 'TDLean.Constructive.Cx.dhRow_transl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRow_transl

/-- info: 'TDLean.Constructive.Cx.dhP_transl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_transl

/-- info: 'TDLean.Constructive.Cx.dhP_nil_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_nil_r

/-- info: 'TDLean.Constructive.Cx.dh_cons_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_cons_alg

/-- info: 'TDLean.Constructive.Cx.dhP_cons_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_cons_r

/-- info: 'TDLean.Constructive.Cx.dhP_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_symm

/-- info: 'TDLean.Constructive.Cx.dhP_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_unit

/-- info: 'TDLean.Constructive.Cx.pTDI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pTDI

/-- info: 'TDLean.Constructive.Cx.pTDH_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pTDH_in

/-- info: 'TDLean.Constructive.Cx.dhPSI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPSI

/-- info: 'TDLean.Constructive.Cx.dhPSOK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPSOK

/-- info: 'TDLean.Constructive.Cx.dhPS_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPS_in

/-- info: 'TDLean.Constructive.Cx.dhPSseg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPSseg

/-- info: 'TDLean.Constructive.Cx.dhPS_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPS_seg

/-- info: 'TDLean.Constructive.Cx.dhSegI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSegI

/-- info: 'TDLean.Constructive.Cx.dhSegOK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSegOK

/-- info: 'TDLean.Constructive.Cx.dhSeg_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSeg_in

/-- info: 'TDLean.Constructive.Cx.dhSeg_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSeg_cert

/-- info: 'TDLean.Constructive.Cx.dhChunksOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhChunksOK

/-- info: 'TDLean.Constructive.Cx.dhCN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhCN

/-- info: 'TDLean.Constructive.Cx.dhCI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhCI

/-- info: 'TDLean.Constructive.Cx.dhChunks_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhChunks_in

/-- info: 'TDLean.Constructive.Cx.slJr_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slJr_zero

/-- info: 'TDLean.Constructive.Cx.dhKnotB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhKnotB

/-- info: 'TDLean.Constructive.Cx.DHKnot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DHKnot

/-- info: 'TDLean.Constructive.Cx.dhKnot_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhKnot_of

/-- info: 'TDLean.Constructive.Cx.slGsR_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.slGsR_zero

/-- info: 'TDLean.Constructive.Cx.pTDH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pTDH_zero

/-- info: 'TDLean.Constructive.Cx.dhPS_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPS_stop

/-- info: 'TDLean.Constructive.Cx.dhWI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhWI

/-- info: 'TDLean.Constructive.Cx.dhW_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhW_in

/-- info: 'TDLean.Constructive.Cx.dhRowI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRowI

/-- info: 'TDLean.Constructive.Cx.dhPI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhPI

/-- info: 'TDLean.Constructive.Cx.dhVQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhVQ

/-- info: 'TDLean.Constructive.Cx.dhRow_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRow_in

/-- info: 'TDLean.Constructive.Cx.dhSpanOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhSpanOK

/-- info: 'TDLean.Constructive.Cx.dhP_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhP_in
