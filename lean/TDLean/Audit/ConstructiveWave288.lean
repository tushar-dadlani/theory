/-
  TDLean.Audit.ConstructiveWave288 -- axiom guards for: Constructive ladder -- W288: Cauchy's estimate as a Lipschitz and derivative bound in general; -zeta'/zeta = 1/(s-1) - G'/G with G = (s-1)zeta and its derivative data on boxes.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCauchyLip
import TDLean.Constructive.CxLogDerivG

/-! ### Constructive ladder -- W288: Cauchy's estimate as a Lipschitz and derivative bound in general; -zeta'/zeta = 1/(s-1) - G'/G with G = (s-1)zeta and its derivative data on boxes

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ds_db_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds_db_gen

/-- info: 'TDLean.Constructive.Cx.ds_resp_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ds_resp_gen

/-- info: 'TDLean.Constructive.Cx.cancelL_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancelL_alg

/-- info: 'TDLean.Constructive.Cx.cauchy_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_uc

/-- info: 'TDLean.Constructive.Cx.cauchy_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_lip

/-- info: 'TDLean.Constructive.Cx.cauchy_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_deriv

/-- info: 'TDLean.Constructive.Cx.tidn_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tidn_alg

/-- info: 'TDLean.Constructive.Cx.negz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negz_alg

/-- info: 'TDLean.Constructive.Cx.gd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_alg

/-- info: 'TDLean.Constructive.Cx.lam_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_G

/-- info: 'TDLean.Constructive.Cx.one_bd1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_bd1

/-- info: 'TDLean.Constructive.Cx.GT_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_der

/-- info: 'TDLean.Constructive.Cx.GT_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_resp

/-- info: 'TDLean.Constructive.Cx.GTD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GTD_resp

/-- info: 'TDLean.Constructive.Cx.GT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_bd

/-- info: 'TDLean.Constructive.Cx.GTD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GTD_bd

