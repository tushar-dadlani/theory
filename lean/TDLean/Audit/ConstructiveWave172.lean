/-
  TDLean.Audit.ConstructiveWave172 -- axiom guards for: Constructive ladder --
  the fundamental theorem of algebra: Kneser's iteration, its Cauchy modulus and the root

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFTA2

/-- info: 'TDLean.Constructive.Cx.fM_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fM_ge

/-- info: 'TDLean.Constructive.Cx.fx_fK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fx_fK

/-- info: 'TDLean.Constructive.Cx.fs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fs_eq

/-- info: 'TDLean.Constructive.Cx.fs_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fs_nonneg

/-- info: 'TDLean.Constructive.Cx.fgsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fgsum_le

/-- info: 'TDLean.Constructive.Cx.finit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.finit

/-- info: 'TDLean.Constructive.Cx.fstate_rad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fstate_rad

/-- info: 'TDLean.Constructive.Cx.fbig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fbig

/-- info: 'TDLean.Constructive.Cx.fq_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq_pos

/-- info: 'TDLean.Constructive.Cx.fθ_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fθ_pos

/-- info: 'TDLean.Constructive.Cx.fθ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fθ_eq

/-- info: 'TDLean.Constructive.Cx.fN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fN_le

/-- info: 'TDLean.Constructive.Cx.kfac_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kfac_eq

/-- info: 'TDLean.Constructive.Cx.gsum_succ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum_succ_ge

/-- info: 'TDLean.Constructive.Cx.fkeep_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkeep_le

/-- info: 'TDLean.Constructive.Cx.fmove_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fmove_ge

/-- info: 'TDLean.Constructive.Cx.fnew_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fnew_le

/-- info: 'TDLean.Constructive.Cx.fM_pw_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fM_pw_succ

/-- info: 'TDLean.Constructive.Cx.fz_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_succ

/-- info: 'TDLean.Constructive.Cx.fstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fstep

/-- info: 'TDLean.Constructive.Cx.fx_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fx_nonneg

/-- info: 'TDLean.Constructive.Cx.fx_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fx_le_one

/-- info: 'TDLean.Constructive.Cx.fs_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fs_le_one

/-- info: 'TDLean.Constructive.Cx.fr_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fr_le_one

/-- info: 'TDLean.Constructive.Cx.fq_le_fr1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq_le_fr1

/-- info: 'TDLean.Constructive.Cx.one_le_fK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_fK

/-- info: 'TDLean.Constructive.Cx.fmod_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fmod_eq

/-- info: 'TDLean.Constructive.Cx.fmod_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fmod_le

/-- info: 'TDLean.Constructive.Cx.fρ_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fρ_nonneg

/-- info: 'TDLean.Constructive.Cx.fiter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fiter

/-- info: 'TDLean.Constructive.Cx.fiter_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fiter_step

/-- info: 'TDLean.Constructive.Cx.ftail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ftail

/-- info: 'TDLean.Constructive.Cx.ftail_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ftail_le

/-- info: 'TDLean.Constructive.Cx.fseq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fseq

/-- info: 'TDLean.Constructive.Cx.fval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fval

/-- info: 'TDLean.Constructive.Cx.fz_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fz_ball

/-- info: 'TDLean.Constructive.Cx.flim_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.flim_ball

/-- info: 'TDLean.Constructive.Cx.flim_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.flim_small

/-- info: 'TDLean.Constructive.Cx.fta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fta
