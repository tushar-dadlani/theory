/-
  TDLean.Audit.ConstructiveWave901 -- axiom guards for: bounds for the four real series and their limits (db1–db4, tser_dlim, wG); Move 10, stage D

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiDB

/-! ### W901

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbq

/-- info: 'TDLean.Constructive.Cx.psq_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psq_db

/-- info: 'TDLean.Constructive.Cx.h2_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h2_db

/-- info: 'TDLean.Constructive.Cx.h1_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h1_db

/-- info: 'TDLean.Constructive.Cx.db1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db1

/-- info: 'TDLean.Constructive.Cx.db2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db2

/-- info: 'TDLean.Constructive.Cx.db3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db3

/-- info: 'TDLean.Constructive.Cx.pyk_np' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyk_np

/-- info: 'TDLean.Constructive.Cx.e1_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1_arg

/-- info: 'TDLean.Constructive.Cx.e2_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e2_arg

/-- info: 'TDLean.Constructive.Cx.exp_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_le1

/-- info: 'TDLean.Constructive.Cx.exp_abs1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_abs1

/-- info: 'TDLean.Constructive.Cx.wD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD_bd

/-- info: 'TDLean.Constructive.Cx.pdb4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdb4_alg

/-- info: 'TDLean.Constructive.Cx.db4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db4

/-- info: 'TDLean.Constructive.Cx.dsum_tq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_tq

/-- info: 'TDLean.Constructive.Cx.nrm_rr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nrm_rr

/-- info: 'TDLean.Constructive.Cx.pabsdiff_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pabsdiff_le

/-- info: 'TDLean.Constructive.Cx.tq0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tq0

/-- info: 'TDLean.Constructive.Cx.q0frac' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q0frac

/-- info: 'TDLean.Constructive.Cx.wtw_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtw_le

/-- info: 'TDLean.Constructive.Cx.tser_dlim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tser_dlim

/-- info: 'TDLean.Constructive.Cx.pdsum_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdsum_im

/-- info: 'TDLean.Constructive.Cx.nrm_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nrm_re

/-- info: 'TDLean.Constructive.Cx.dlim_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dlim_real

/-- info: 'TDLean.Constructive.Cx.wG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG

/-- info: 'TDLean.Constructive.Cx.wG_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG_eqv
