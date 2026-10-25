/-
  TDLean.Audit.ConstructiveWave417 -- axiom guards for: W417: the sides of the Perron contour for M.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHMuSides

/-! ### W417: the sides of the Perron contour for M

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZFC.fm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.fm_bd

/-- info: 'TDLean.Constructive.Cx.ZFC.eHm_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.eHm_nonneg

/-- info: 'TDLean.Constructive.Cx.ZFC.top_bdM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.top_bdM

/-- info: 'TDLean.Constructive.Cx.ZFC.bot_bdM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.bot_bdM

/-- info: 'TDLean.Constructive.Cx.ZFC.aLM_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.aLM_nonneg

/-- info: 'TDLean.Constructive.Cx.ZFC.left_ptM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.left_ptM

/-- info: 'TDLean.Constructive.Cx.ZFC.left_intM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.left_intM

/-- info: 'TDLean.Constructive.Cx.ZFC.fm_gfac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.fm_gfac

/-- info: 'TDLean.Constructive.Cx.ZFC.zfh_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.zfh_mu

