/-
  TDLean.Audit.ConstructiveWave1165 -- axiom guards for: its Taylor expansion with a sharp tail (twx_taylor); Move 18 Θ link

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaX

/-! ### W1165

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.twxRem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twxRem

/-- info: 'TDLean.Constructive.Cx.twxRem_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twxRem_pt

/-- info: 'TDLean.Constructive.Cx.twx_rem_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_rem_pt

/-- info: 'TDLean.Constructive.Cx.twx_rem_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_rem_bd

/-- info: 'TDLean.Constructive.Cx.twxComb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twxComb

/-- info: 'TDLean.Constructive.Cx.twx_cb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_cb

/-- info: 'TDLean.Constructive.Cx.twx_dlim_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_dlim_comb

/-- info: 'TDLean.Constructive.Cx.twx_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_piece

/-- info: 'TDLean.Constructive.Cx.twx_phi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_phi_re

/-- info: 'TDLean.Constructive.Cx.twx_phiB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_phiB

/-- info: 'TDLean.Constructive.Cx.twx_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twx_taylor
