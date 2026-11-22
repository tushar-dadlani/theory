/-
  TDLean.Audit.ConstructiveWave1212 -- axiom guards for: the closed monotone form of polynomial de Bruijn (dbn_monoP, dbn_iter_mono); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNMonoP

/-! ### W1212

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbF

/-- info: 'TDLean.Constructive.Cx.dbn_pair_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pair_F

/-- info: 'TDLean.Constructive.Cx.dbF_respX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbF_respX

/-- info: 'TDLean.Constructive.Cx.dbn_F_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_F_mono

/-- info: 'TDLean.Constructive.Cx.dbn_pair_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pair_mono

/-- info: 'TDLean.Constructive.Cx.dbn_pp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_pp_mono

/-- info: 'TDLean.Constructive.Cx.dbn_sqrt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_sqrt_le

/-- info: 'TDLean.Constructive.Cx.dbn_monoP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_monoP

/-- info: 'TDLean.Constructive.Cx.dbn_iter_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_iter_mono
