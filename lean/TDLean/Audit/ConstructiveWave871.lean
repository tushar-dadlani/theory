/-
  TDLean.Audit.ConstructiveWave871 -- axiom guards for: good heights for ζ give good heights for ξ (ZSide, wside_of_zside); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilGood

/-! ### W871

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ysg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysg

/-- info: 'TDLean.Constructive.Cx.qabs_yk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qabs_yk

/-- info: 'TDLean.Constructive.Cx.ysg_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysg_abs

/-- info: 'TDLean.Constructive.Cx.ysg_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ysg_ge

/-- info: 'TDLean.Constructive.Cx.ZSide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZSide

/-- info: 'TDLean.Constructive.Cx.fdW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdW

/-- info: 'TDLean.Constructive.Cx.fdW0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdW0

/-- info: 'TDLean.Constructive.Cx.mZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mZ

/-- info: 'TDLean.Constructive.Cx.cZw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cZw

/-- info: 'TDLean.Constructive.Cx.zrLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrLow

/-- info: 'TDLean.Constructive.Cx.Cpz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cpz

/-- info: 'TDLean.Constructive.Cx.psiZ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiZ_bd

/-- info: 'TDLean.Constructive.Cx.KZw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KZw

/-- info: 'TDLean.Constructive.Cx.kz_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz_nat

/-- info: 'TDLean.Constructive.Cx.zl_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl_sum

/-- info: 'TDLean.Constructive.Cx.zrLd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrLd

/-- info: 'TDLean.Constructive.Cx.refl_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_side

/-- info: 'TDLean.Constructive.Cx.refl_x1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_x1

/-- info: 'TDLean.Constructive.Cx.refl_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_x2

/-- info: 'TDLean.Constructive.Cx.nm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nm_alg

/-- info: 'TDLean.Constructive.Cx.wside_of_zside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wside_of_zside

/-- info: 'TDLean.Constructive.Cx.windW_lim_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windW_lim_z
