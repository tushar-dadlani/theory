/-
  TDLean.Audit.ConstructiveWave867 -- axiom guards for: the pole term by residues: wPole = π(h(i/2) + h(−i/2)) (wPole_val, wPole_h, edge_lim); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPole

/-! ### W867

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tfW_hz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_hz

/-- info: 'TDLean.Constructive.Cx.kern_refl_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_refl_gen

/-- info: 'TDLean.Constructive.Cx.refl_imW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_imW

/-- info: 'TDLean.Constructive.Cx.kern_refl0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_refl0

/-- info: 'TDLean.Constructive.Cx.kern_refl1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_refl1

/-- info: 'TDLean.Constructive.Cx.GP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GP

/-- info: 'TDLean.Constructive.Cx.GP_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GP_resp

/-- info: 'TDLean.Constructive.Cx.gp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gp_alg

/-- info: 'TDLean.Constructive.Cx.GP_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GP_odd

/-- info: 'TDLean.Constructive.Cx.rWP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rWP

/-- info: 'TDLean.Constructive.Cx.rWP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rWP_bd

/-- info: 'TDLean.Constructive.Cx.ys_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ys_eqv

/-- info: 'TDLean.Constructive.Cx.ys_eqv'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ys_eqv'

/-- info: 'TDLean.Constructive.Cx.y_lt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y_lt1

/-- info: 'TDLean.Constructive.Cx.y_lt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y_lt2

/-- info: 'TDLean.Constructive.Cx.y_lt1h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y_lt1h

/-- info: 'TDLean.Constructive.Cx.pbox_rWP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_rWP

/-- info: 'TDLean.Constructive.Cx.pbox0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox0

/-- info: 'TDLean.Constructive.Cx.pbox1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox1

/-- info: 'TDLean.Constructive.Cx.ucs_tk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_tk

/-- info: 'TDLean.Constructive.Cx.cif0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cif0

/-- info: 'TDLean.Constructive.Cx.cif1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cif1

/-- info: 'TDLean.Constructive.Cx.ucs_GP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_GP

/-- info: 'TDLean.Constructive.Cx.cifP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cifP

/-- info: 'TDLean.Constructive.Cx.dsq_geW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsq_geW

/-- info: 'TDLean.Constructive.Cx.rE_ctr0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_ctr0

/-- info: 'TDLean.Constructive.Cx.rE_ctr1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_ctr1

/-- info: 'TDLean.Constructive.Cx.k0_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k0_rE

/-- info: 'TDLean.Constructive.Cx.k1_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k1_rE

/-- info: 'TDLean.Constructive.Cx.GP_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GP_rE

/-- info: 'TDLean.Constructive.Cx.right_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_W

/-- info: 'TDLean.Constructive.Cx.GP_hz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GP_hz_bd

/-- info: 'TDLean.Constructive.Cx.bottom_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bottom_W

/-- info: 'TDLean.Constructive.Cx.el_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_alg

/-- info: 'TDLean.Constructive.Cx.edge_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_lim

/-- info: 'TDLean.Constructive.Cx.pole_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole_alg

/-- info: 'TDLean.Constructive.Cx.wPole_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPole_val

/-- info: 'TDLean.Constructive.Cx.tfW_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_c0

/-- info: 'TDLean.Constructive.Cx.tfW_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_c1

/-- info: 'TDLean.Constructive.Cx.wPole_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPole_h
