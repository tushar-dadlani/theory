/-
  TDLean.Audit.CxC1bWave1 -- axiom guards for C1b (CxC1Shell, CxC1b): the shell rearrangement of a
  tail-dominated Z^2 series (`Cx.shell_sum`), finite box sums (`Cx.bzz_box`), the coefficient identity on one
  shell (`c1S_shS`: Sum_{N alpha = n, primary} 1/conj(alpha) = a_n/n, via `tcY_zero`), the cusp series as the
  primary lattice series (`c1b`), and (Kg) unconditionally (`kg_c1b`) -- exactly `[propext, Quot.sound]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxC1b

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.shell_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shell_sum

/-- info: 'TDLean.Constructive.Cx.shS_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shS_tel

/-- info: 'TDLean.Constructive.Cx.shT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shT_bd

/-- info: 'TDLean.Constructive.Cx.sh_split_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_split_pt

/-- info: 'TDLean.Constructive.Cx.bzz_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz_box

/-- info: 'TDLean.Constructive.Cx.bzs_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_box

/-- info: 'TDLean.Constructive.Cx.bzz_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz_add

/-- info: 'TDLean.Constructive.Cx.bzz_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz_cmul

/-- info: 'TDLean.Constructive.Cx.bzz_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz_congr

/-- info: 'TDLean.Constructive.Cx.bzz_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz_norm

/-- info: 'TDLean.Constructive.Cx.tdom_pd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdom_pd

/-- info: 'TDLean.Constructive.Cx.bzz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzz

/-- info: 'TDLean.Constructive.Cx.shS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shS

/-- info: 'TDLean.Millennium.BSD.MCx.ofZ_tcS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ofZ_tcS

/-- info: 'TDLean.Millennium.BSD.MCx.fin_cplx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.fin_cplx

/-- info: 'TDLean.Millennium.BSD.MCx.tcY_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tcY_zero

/-- info: 'TDLean.Millennium.BSD.MCx.phC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.phC

/-- info: 'TDLean.Millennium.BSD.MCx.phC_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.phC_bd

/-- info: 'TDLean.Millennium.BSD.MCx.ph_shell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ph_shell

/-- info: 'TDLean.Millennium.BSD.MCx.c1S_shell_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1S_shell_pt

/-- info: 'TDLean.Millennium.BSD.MCx.c1S_shS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1S_shS

/-- info: 'TDLean.Millennium.BSD.MCx.exp_cusp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.exp_cusp

/-- info: 'TDLean.Millennium.BSD.MCx.rt_shS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rt_shS

/-- info: 'TDLean.Millennium.BSD.MCx.gq_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gq_inv_le

/-- info: 'TDLean.Millennium.BSD.MCx.c1S_gq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1S_gq

/-- info: 'TDLean.Millennium.BSD.MCx.c1S_tdom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1S_tdom

/-- info: 'TDLean.Millennium.BSD.MCx.c1S_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1S_zero

/-- info: 'TDLean.Millennium.BSD.MCx.c1b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c1b

/-- info: 'TDLean.Millennium.BSD.MCx.kg_c1b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.kg_c1b
