/-
  TDLean.Audit.ConstructiveWave1160 -- axiom guards for: closed forms for the one-parameter Weil function at every real shift: inverse transform, prime terms, pole (cw_ft, cw_prime, cw_pole); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinFT

/-! ### W1160

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cw_le_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_le_stable

/-- info: 'TDLean.Constructive.Cx.cw_eqv_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_eqv_stable

/-- info: 'TDLean.Constructive.Cx.cw_cx_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_cx_stable

/-- info: 'TDLean.Constructive.Cx.cw_sgn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_sgn

/-- info: 'TDLean.Constructive.Cx.cw_ft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_ft

/-- info: 'TDLean.Constructive.Cx.cw_negc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_negc

/-- info: 'TDLean.Constructive.Cx.cw_shiftP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_shiftP

/-- info: 'TDLean.Constructive.Cx.cw_shiftM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_shiftM

/-- info: 'TDLean.Constructive.Cx.cw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_alg

/-- info: 'TDLean.Constructive.Cx.cw_line_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_line_pt

/-- info: 'TDLean.Constructive.Cx.cw_abs_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_abs_add

/-- info: 'TDLean.Constructive.Cx.cw_abs_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_abs_p

/-- info: 'TDLean.Constructive.Cx.cw_abs_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_abs_m

/-- info: 'TDLean.Constructive.Cx.cwc_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cwc_loc

/-- info: 'TDLean.Constructive.Cx.cwc_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cwc_dec

/-- info: 'TDLean.Constructive.Cx.cwl_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cwl_loc

/-- info: 'TDLean.Constructive.Cx.cwl_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cwl_dec

/-- info: 'TDLean.Constructive.Cx.cw_half2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_half2

/-- info: 'TDLean.Constructive.Cx.cw_lineA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_lineA

/-- info: 'TDLean.Constructive.Cx.primeW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.primeW

/-- info: 'TDLean.Constructive.Cx.cw_ofR4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_ofR4

/-- info: 'TDLean.Constructive.Cx.cw_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_prime

/-- info: 'TDLean.Constructive.Cx.gspl_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gspl_resp

/-- info: 'TDLean.Constructive.Cx.cw_zadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_zadd

/-- info: 'TDLean.Constructive.Cx.cw_int0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_int0_alg

/-- info: 'TDLean.Constructive.Cx.cw_int0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_int0

/-- info: 'TDLean.Constructive.Cx.cw_logpi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_logpi

/-- info: 'TDLean.Constructive.Cx.cw_exp_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_exp_real

/-- info: 'TDLean.Constructive.Cx.chW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chW

/-- info: 'TDLean.Constructive.Cx.cw_cos_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_cos_alg

/-- info: 'TDLean.Constructive.Cx.cw_cos_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_cos_zp

/-- info: 'TDLean.Constructive.Cx.chWm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chWm

/-- info: 'TDLean.Constructive.Cx.cw_cos_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_cos_zm

/-- info: 'TDLean.Constructive.Cx.ghP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ghP

/-- info: 'TDLean.Constructive.Cx.ghM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ghM

/-- info: 'TDLean.Constructive.Cx.poleW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poleW

/-- info: 'TDLean.Constructive.Cx.cw_pole_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_pole_alg

/-- info: 'TDLean.Constructive.Cx.cw_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_pole
