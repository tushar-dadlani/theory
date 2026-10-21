/-
  TDLean.Audit.ConstructiveWave257 -- axiom guards for: Constructive ladder --
  Hardy's Z(t) is real with Z(t)^2 = |zeta(1/2+it)|^2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyZ

/-- info: 'TDLean.Constructive.Cx.wFD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFD

/-- info: 'TDLean.Constructive.Cx.wLine_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_two

/-- info: 'TDLean.Constructive.Cx.zGam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zGam

/-- info: 'TDLean.Constructive.Cx.zLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zLine

/-- info: 'TDLean.Constructive.Cx.xi_poly_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_poly_line

/-- info: 'TDLean.Constructive.Cx.Xi_zGam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_zGam

/-- info: 'TDLean.Constructive.Cx.lowmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowmul

/-- info: 'TDLean.Constructive.Cx.q_prod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_prod

/-- info: 'TDLean.Constructive.Cx.pT_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pT_ge

/-- info: 'TDLean.Constructive.Cx.zPf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zPf

/-- info: 'TDLean.Constructive.Cx.lowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowP

/-- info: 'TDLean.Constructive.Cx.pbP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbP

/-- info: 'TDLean.Constructive.Cx.hzc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hzc

/-- info: 'TDLean.Constructive.Cx.HZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HZ

/-- info: 'TDLean.Constructive.Cx.HZ_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HZ_sq
