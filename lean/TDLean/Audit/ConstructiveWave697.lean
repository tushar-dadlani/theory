/-
  TDLean.Audit.ConstructiveWave697 -- axiom guards for: the fifty zeros with 100 < t < 200 as located data on
  Turing's rectangle rT100 (W697).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeroT100

/-! ### `Cx.zsT`, `Cx.h0sT`, `Cx.hapT`, `Cx.sumHT_lo` (W697)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rT100_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rT100_bd

/-- info: 'TDLean.Constructive.Cx.condT_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condT_all

/-- info: 'TDLean.Constructive.Cx.in_rT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_rT

/-- info: 'TDLean.Constructive.Cx.zsT_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsT_lt

/-- info: 'TDLean.Constructive.Cx.h0sT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h0sT

/-- info: 'TDLean.Constructive.Cx.imT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.imT

/-- info: 'TDLean.Constructive.Cx.keyT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.keyT

/-- info: 'TDLean.Constructive.Cx.hapT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hapT

/-- info: 'TDLean.Constructive.Cx.sumH_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumH_ge

/-- info: 'TDLean.Constructive.Cx.qsumHT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsumHT

/-- info: 'TDLean.Constructive.Cx.sumHT_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumHT_lo
