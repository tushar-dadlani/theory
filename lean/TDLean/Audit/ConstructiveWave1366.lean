/-
  TDLean.Audit.ConstructiveWave1366 -- axiom guards for: W1366: the twisted von Mangoldt series, (chi Lambda) * chi = chi log.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl3

/-! ### W1366: the twisted von Mangoldt series, (chi Lambda) * chi = chi log

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbound_cmul1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_cmul1

/-- info: 'TDLean.Constructive.Cx.lamTa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamTa

/-- info: 'TDLean.Constructive.Cx.logTa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logTa

/-- info: 'TDLean.Constructive.Cx.lamTa_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamTa_bound

/-- info: 'TDLean.Constructive.Cx.logTa_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logTa_bound

/-- info: 'TDLean.Constructive.Cx.lchT_bound2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchT_bound2

/-- info: 'TDLean.Constructive.Cx.tw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_alg

/-- info: 'TDLean.Constructive.Cx.conv_tw_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_tw_term

/-- info: 'TDLean.Constructive.Cx.conv_tw_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_tw_mul

/-- info: 'TDLean.Constructive.Cx.conv_tw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_tw

/-- info: 'TDLean.Constructive.Cx.lamChi_series' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamChi_series

/-- info: 'TDLean.Constructive.Cx.lamChi_series_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamChi_series_char

