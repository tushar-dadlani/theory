/-
  TDLean.Audit.ConstructiveWave62 -- axiom guards for: Constructive ladder -- the logarithmic
  derivative of the Euler product in sieve form (path A to `−ζ'/ζ`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogSieve

/-! ### Constructive ladder -- `L_{sdf P} = E_P · (−ζ') − H_P · ζ`, with a rate

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.lnat_le_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_le_nat

/-- info: 'TDLean.Constructive.Cx.ofR_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_respects

/-- info: 'TDLean.Constructive.Cx.wl_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_bound

/-- info: 'TDLean.Constructive.Cx.Ls_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ls_congr

/-- info: 'TDLean.Constructive.Cx.wl_gterm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_gterm

/-- info: 'TDLean.Constructive.Cx.Ls_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ls_zero

/-- info: 'TDLean.Constructive.Cx.wblock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wblock

/-- info: 'TDLean.Constructive.Cx.wreindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wreindex

/-- info: 'TDLean.Constructive.Cx.norm_lw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_lw_le

/-- info: 'TDLean.Constructive.Cx.lsieve_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsieve_bound

/-- info: 'TDLean.Constructive.Cx.Ls_sieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ls_sieve

/-- info: 'TDLean.Constructive.Cx.log_sieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_sieve

/-- info: 'TDLean.Constructive.Cx.wl_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_small

/-- info: 'TDLean.Constructive.Cx.Ls_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ls_rate

/-- info: 'TDLean.Constructive.Cx.log_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_euler
