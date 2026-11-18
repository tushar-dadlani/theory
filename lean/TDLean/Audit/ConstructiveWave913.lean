/-
  TDLean.Audit.ConstructiveWave913 -- axiom guards for: the arithmetic side of Weil s formula for any admissible weight (gWArith, gedgeF_int); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGWTerms

/-! ### W913

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gwFh_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwFh_split

/-- info: 'TDLean.Constructive.Cx.gW_rE_bd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gW_rE_bd3

/-- info: 'TDLean.Constructive.Cx.gP1_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gP1_uc

/-- info: 'TDLean.Constructive.Cx.gQfE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQfE

/-- info: 'TDLean.Constructive.Cx.gQfE_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQfE_loc

/-- info: 'TDLean.Constructive.Cx.gpsiW_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiW_split

/-- info: 'TDLean.Constructive.Cx.gpsiW_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiW_loc

/-- info: 'TDLean.Constructive.Cx.gpsiW_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiW_bd

/-- info: 'TDLean.Constructive.Cx.gpsiW_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiW_dec

/-- info: 'TDLean.Constructive.Cx.gwPsi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi

/-- info: 'TDLean.Constructive.Cx.gw0_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gw0_loc

/-- info: 'TDLean.Constructive.Cx.gw0_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gw0_dec

/-- info: 'TDLean.Constructive.Cx.gwInt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInt0

/-- info: 'TDLean.Constructive.Cx.gw1_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gw1_pt

/-- info: 'TDLean.Constructive.Cx.gwLogPi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLogPi

/-- info: 'TDLean.Constructive.Cx.gpol_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpol_loc

/-- info: 'TDLean.Constructive.Cx.gpol_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpol_dec

/-- info: 'TDLean.Constructive.Cx.gwPole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPole

/-- info: 'TDLean.Constructive.Cx.gW_hz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gW_hz

/-- info: 'TDLean.Constructive.Cx.gGP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGP

/-- info: 'TDLean.Constructive.Cx.gGP_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGP_resp

/-- info: 'TDLean.Constructive.Cx.gGP_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGP_odd

/-- info: 'TDLean.Constructive.Cx.gucs_tk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gucs_tk

/-- info: 'TDLean.Constructive.Cx.gcif0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcif0

/-- info: 'TDLean.Constructive.Cx.gcif1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcif1

/-- info: 'TDLean.Constructive.Cx.gucs_GP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gucs_GP

/-- info: 'TDLean.Constructive.Cx.gcifP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcifP

/-- info: 'TDLean.Constructive.Cx.gGP_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGP_rE

/-- info: 'TDLean.Constructive.Cx.gright_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gright_W

/-- info: 'TDLean.Constructive.Cx.gGP_hz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gGP_hz_bd

/-- info: 'TDLean.Constructive.Cx.gbottom_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gbottom_W

/-- info: 'TDLean.Constructive.Cx.gwPole_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPole_val

/-- info: 'TDLean.Constructive.Cx.gedgeF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeF

/-- info: 'TDLean.Constructive.Cx.gedgeG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeG

/-- info: 'TDLean.Constructive.Cx.gedgeF_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeF_pt

/-- info: 'TDLean.Constructive.Cx.glam_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glam_loc

/-- info: 'TDLean.Constructive.Cx.glam_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glam_dec

/-- info: 'TDLean.Constructive.Cx.gedgeG_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeG_loc

/-- info: 'TDLean.Constructive.Cx.gedgeG_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeG_dec

/-- info: 'TDLean.Constructive.Cx.gedgeF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeF_loc

/-- info: 'TDLean.Constructive.Cx.gedgeF_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeF_dec

/-- info: 'TDLean.Constructive.Cx.gwLam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLam

/-- info: 'TDLean.Constructive.Cx.gwLam_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLam_sum

/-- info: 'TDLean.Constructive.Cx.gWArith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith

/-- info: 'TDLean.Constructive.Cx.gedgeF_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gedgeF_int
