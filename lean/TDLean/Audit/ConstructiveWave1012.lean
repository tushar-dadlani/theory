/-
  TDLean.Audit.ConstructiveWave1012 -- axiom guards for: the archimedean part of Weil s functional enclosed by one Boolean check (geInf_in); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecGEnc

/-! ### W1012

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inIv_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inIv_respects

/-- info: 'TDLean.Constructive.Cx.eLm_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm_succ

/-- info: 'TDLean.Constructive.Cx.eLm_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm_zero

/-- info: 'TDLean.Constructive.Cx.geRnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRnd

/-- info: 'TDLean.Constructive.Cx.geRnd_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRnd_in

/-- info: 'TDLean.Constructive.Cx.ge0I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge0I

/-- info: 'TDLean.Constructive.Cx.geWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geWI

/-- info: 'TDLean.Constructive.Cx.geOK1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geOK1

/-- info: 'TDLean.Constructive.Cx.geOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geOK

/-- info: 'TDLean.Constructive.Cx.geOK1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geOK1_spec

/-- info: 'TDLean.Constructive.Cx.geInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geInv

/-- info: 'TDLean.Constructive.Cx.geInit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geInit

/-- info: 'TDLean.Constructive.Cx.geStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geStep

/-- info: 'TDLean.Constructive.Cx.geInit_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geInit_inv

/-- info: 'TDLean.Constructive.Cx.geStep_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geStep_inv

/-- info: 'TDLean.Constructive.Cx.geSpE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geSpE

/-- info: 'TDLean.Constructive.Cx.geSpE_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geSpE_in

/-- info: 'TDLean.Constructive.Cx.geTm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTm

/-- info: 'TDLean.Constructive.Cx.geRs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRs

/-- info: 'TDLean.Constructive.Cx.geTI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTI

/-- info: 'TDLean.Constructive.Cx.geRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRun

/-- info: 'TDLean.Constructive.Cx.ge_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_assoc

/-- info: 'TDLean.Constructive.Cx.geRun_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRun_in

/-- info: 'TDLean.Constructive.Cx.geRs_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geRs_snoc

/-- info: 'TDLean.Constructive.Cx.dsum_geRs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_geRs

/-- info: 'TDLean.Constructive.Cx.ge_zero_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_zero_add

/-- info: 'TDLean.Constructive.Cx.geSum_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geSum_in

/-- info: 'TDLean.Constructive.Cx.eLm_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm_nonneg

/-- info: 'TDLean.Constructive.Cx.eLm_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm_anti

/-- info: 'TDLean.Constructive.Cx.geTB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTB

/-- info: 'TDLean.Constructive.Cx.geTB_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTB_bd

/-- info: 'TDLean.Constructive.Cx.geTB_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTB_nn

/-- info: 'TDLean.Constructive.Cx.ge_tail_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_tail_step

/-- info: 'TDLean.Constructive.Cx.ge_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_tail

/-- info: 'TDLean.Constructive.Cx.hq_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_tail

/-- info: 'TDLean.Constructive.Cx.wGS_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGS_near

/-- info: 'TDLean.Constructive.Cx.geGI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geGI

/-- info: 'TDLean.Constructive.Cx.wGS_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGS_in

/-- info: 'TDLean.Constructive.Cx.geEM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geEM

/-- info: 'TDLean.Constructive.Cx.geEP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geEP

/-- info: 'TDLean.Constructive.Cx.geChOK1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChOK1

/-- info: 'TDLean.Constructive.Cx.geChOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChOK

/-- info: 'TDLean.Constructive.Cx.geChOK1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChOK1_spec

/-- info: 'TDLean.Constructive.Cx.geChPI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChPI

/-- info: 'TDLean.Constructive.Cx.geChMI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChMI

/-- info: 'TDLean.Constructive.Cx.geChP_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChP_in

/-- info: 'TDLean.Constructive.Cx.geChM_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geChM_in

/-- info: 'TDLean.Constructive.Cx.geC0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geC0

/-- info: 'TDLean.Constructive.Cx.gePolR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePolR

/-- info: 'TDLean.Constructive.Cx.gePolI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePolI

/-- info: 'TDLean.Constructive.Cx.gePol_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePol_in

/-- info: 'TDLean.Constructive.Cx.geLogR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geLogR

/-- info: 'TDLean.Constructive.Cx.geLogI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geLogI

/-- info: 'TDLean.Constructive.Cx.geLog_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geLog_in

/-- info: 'TDLean.Constructive.Cx.gwLogPi_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLogPi_gen

/-- info: 'TDLean.Constructive.Cx.gePsiI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePsiI

/-- info: 'TDLean.Constructive.Cx.gePsi_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePsi_in

/-- info: 'TDLean.Constructive.Cx.geInfI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geInfI

/-- info: 'TDLean.Constructive.Cx.gwInf_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_gen

/-- info: 'TDLean.Constructive.Cx.geInf_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geInf_in

/-- info: 'TDLean.Constructive.Cx.gePosB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePosB

/-- info: 'TDLean.Constructive.Cx.gePos_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gePos_of
