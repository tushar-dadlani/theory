/-
  TDLean.Audit.ConstructiveWave192 -- axiom guards for: Constructive ladder --
  argument additive over products

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgMul

/-- info: 'TDLean.Constructive.Cx.m4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m4_alg

/-- info: 'TDLean.Constructive.Cx.one11_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one11_alg

/-- info: 'TDLean.Constructive.Cx.ldp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldp_alg

/-- info: 'TDLean.Constructive.Cx.onesum_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.onesum_alg

/-- info: 'TDLean.Constructive.Cx.addmul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.addmul_alg

/-- info: 'TDLean.Constructive.Cx.inv_mul_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_mul_split

/-- info: 'TDLean.Constructive.Cx.ld_mul_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_mul_pt

/-- info: 'TDLean.Constructive.Cx.wF_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_mul

/-- info: 'TDLean.Constructive.Cx.intI_split3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_split3

/-- info: 'TDLean.Constructive.Cx.intI_ld_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_ld_mul

/-- info: 'TDLean.Constructive.Cx.intI_ld_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_ld_mulI

/-- info: 'TDLean.Constructive.Cx.windI_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windI_mul
