/-
  TDLean.Audit.ConstructiveWave189 -- axiom guards for: Constructive ladder --
  Backlund for zeta, the local data

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaArg

/-- info: 'TDLean.Constructive.Cx.deriv_lip_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_lip_dep

/-- info: 'TDLean.Constructive.Cx.deriv_ucF_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_ucF_dep

/-- info: 'TDLean.Constructive.Cx.D8_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_respects

/-- info: 'TDLean.Constructive.Cx.eta_pow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_pow_bd

/-- info: 'TDLean.Constructive.Cx.approx_combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.approx_combine

/-- info: 'TDLean.Constructive.Cx.poly_approx2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_approx2

/-- info: 'TDLean.Constructive.Cx.pd_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pd_pos

/-- info: 'TDLean.Constructive.Cx.zrect_D8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrect_D8

/-- info: 'TDLean.Constructive.Cx.D8_DS'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_DS'

/-- info: 'TDLean.Constructive.Cx.D8_hz4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_hz4

/-- info: 'TDLean.Constructive.Cx.zeta_uF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_uF

/-- info: 'TDLean.Constructive.Cx.zeta_uF'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_uF'

/-- info: 'TDLean.Constructive.Cx.zeta_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_der

/-- info: 'TDLean.Constructive.Cx.zetaHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaHolo
