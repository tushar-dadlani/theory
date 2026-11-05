/-
  TDLean.Audit.ConstructiveWave739 -- axiom guards for: RH to height 308 via Riemann–Siegel certificates and Turing's count (W739).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRH308

/-! ### W739

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rh_upto_308T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_308T

/-- info: 'TDLean.Constructive.Cx.count_exact_W308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_exact_W308

/-- info: 'TDLean.Constructive.Cx.turing_344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_344

/-- info: 'TDLean.Constructive.Cx.no_extra_zeroW3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zeroW3

/-- info: 'TDLean.Constructive.Cx.lzsW3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzsW3

/-- info: 'TDLean.Constructive.Cx.zeros_new_308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_new_308

/-- info: 'TDLean.Constructive.Cx.zeros_win_344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_win_344

/-- info: 'TDLean.Constructive.Cx.lzsT3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzsT3

/-- info: 'TDLean.Constructive.Cx.theta344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta344

/-- info: 'TDLean.Constructive.Cx.side308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side308

/-- info: 'TDLean.Constructive.Cx.far308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far308

/-- info: 'TDLean.Constructive.Cx.side344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side344

/-- info: 'TDLean.Constructive.Cx.far344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far344

/-- info: 'TDLean.Constructive.Cx.zseg308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg308

/-- info: 'TDLean.Constructive.Cx.zseg344' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg344

/-- info: 'TDLean.Constructive.Cx.zre154' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre154

/-- info: 'TDLean.Constructive.Cx.zre172' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre172

/-- info: 'TDLean.Constructive.Cx.rsSignCxRSH23625' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSignCxRSH23625

/-- info: 'TDLean.Constructive.Cx.keyW3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.keyW3
