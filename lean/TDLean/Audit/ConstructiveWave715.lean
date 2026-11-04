/-
  TDLean.Audit.ConstructiveWave715 -- axiom guards for: Selberg constants C1, interpolation loss 2^{120} (W715).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelFin4

/-! ### W715

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sch_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_key

/-- info: 'TDLean.Constructive.Cx.sch_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_bd

/-- info: 'TDLean.Constructive.Cx.schS'E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schS'E

/-- info: 'TDLean.Constructive.Cx.lin_TU'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_TU'

/-- info: 'TDLean.Constructive.Cx.coefG3'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefG3'

/-- info: 'TDLean.Constructive.Cx.sel_split2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_split2

/-- info: 'TDLean.Constructive.Cx.sel_interp_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_interp_nat

/-- info: 'TDLean.Constructive.Cx.selberg_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_count

/-- info: 'TDLean.Constructive.Cx.selberg_interp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_interp

/-- info: 'TDLean.Constructive.Cx.selberg_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_positive
