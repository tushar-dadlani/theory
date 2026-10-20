/-
  TDLean.Audit.ConstructiveWave195 -- axiom guards for: Constructive ladder --
  Gamma factor of xi via Stirling

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiGamma

/-- info: 'TDLean.Constructive.Cx.xr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xr_alg

/-- info: 'TDLean.Constructive.Cx.rearr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rearr_alg

/-- info: 'TDLean.Constructive.Cx.uass_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uass_alg

/-- info: 'TDLean.Constructive.Cx.l4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.l4_alg

/-- info: 'TDLean.Constructive.Cx.negmul_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negmul_sub_alg

/-- info: 'TDLean.Constructive.Cx.usub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.usub_alg

/-- info: 'TDLean.Constructive.Cx.R.lpi_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.lpi_le4

/-- info: 'TDLean.Constructive.Cx.xi_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_ratio

/-- info: 'TDLean.Constructive.Cx.Sx_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sx_eqv

/-- info: 'TDLean.Constructive.Cx.Lxi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_respects

/-- info: 'TDLean.Constructive.Cx.norm_lpi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_lpi_le

/-- info: 'TDLean.Constructive.Cx.Lxi_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_close

/-- info: 'TDLean.Constructive.Cx.lgD_bdN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgD_bdN

/-- info: 'TDLean.Constructive.Cx.Lxi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_bd

/-- info: 'TDLean.Constructive.Cx.xi_zeta_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_zeta_path
