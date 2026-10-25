/-
  TDLean.Audit.ConstructiveWave415 -- axiom guards for: W415: M(x) through the Perron kernel 1/s.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPerron1Mu

/-! ### W415: M(x) through the Perron kernel 1/s

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.JKμ_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JKμ_uci

/-- info: 'TDLean.Constructive.Cx.one_termμ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_termμ

/-- info: 'TDLean.Constructive.Cx.JKμ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JKμ_bd

/-- info: 'TDLean.Constructive.Cx.muT_g1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muT_g1

/-- info: 'TDLean.Constructive.Cx.dsumμ_g1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsumμ_g1

/-- info: 'TDLean.Constructive.Cx.errTμ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errTμ_le

/-- info: 'TDLean.Constructive.Cx.errsumμ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errsumμ_bd

/-- info: 'TDLean.Constructive.Cx.mhμ_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mhμ_main

/-- info: 'TDLean.Constructive.Cx.mhμ_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mhμ_tail

/-- info: 'TDLean.Constructive.Cx.mu_perron1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_perron1

