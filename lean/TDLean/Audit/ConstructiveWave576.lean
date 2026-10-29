/-
  TDLean.Audit.ConstructiveWave576 -- axiom guards for: W576: Backlund's exact count at height 51.5 (xiCount = 20, ten zeros of zeta below 51.5).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCount515
import TDLean.Constructive.CxCountLog
import TDLean.Constructive.CxCountSides
import TDLean.Constructive.CxZetaHalf515

/-! ### W576: Backlund's exact count at height 51.5 (xiCount = 20, ten zeros of zeta below 51.5)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rhoA_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_close

/-- info: 'TDLean.Constructive.Cx.zetaC_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_conj

/-- info: 'TDLean.Constructive.Cx.zetaC_im_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_im_real

/-- info: 'TDLean.Constructive.Cx.zeta_re_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_re_ge2

/-- info: 'TDLean.Constructive.Cx.xi_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_log

/-- info: 'TDLean.Constructive.Cx.Lxa_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_close

/-- info: 'TDLean.Constructive.Cx.Lxa_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_bd

/-- info: 'TDLean.Constructive.Cx.xi_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low

/-- info: 'TDLean.Constructive.Cx.Lxa_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_resp

/-- info: 'TDLean.Constructive.Cx.side_log_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_log_h

/-- info: 'TDLean.Constructive.Cx.side_log_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_log_v

/-- info: 'TDLean.Constructive.Cx.Lxa_real_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_real_im

/-- info: 'TDLean.Constructive.Cx.Lxa_rot_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_rot_im

/-- info: 'TDLean.Constructive.Cx.Lxa_top_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxa_top_im

/-- info: 'TDLean.Constructive.Cx.count_formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_formula

/-- info: 'TDLean.Constructive.Cx.zeta_half515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half515

/-- info: 'TDLean.Constructive.Cx.low515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low515

/-- info: 'TDLean.Constructive.Cx.arg515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg515

/-- info: 'TDLean.Constructive.Cx.count_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_515

