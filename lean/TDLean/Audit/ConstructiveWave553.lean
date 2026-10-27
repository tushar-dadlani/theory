/-
  TDLean.Audit.ConstructiveWave553 -- axiom guards for: W553: window sums and second moment against Plancherel; sum_id with shifts bounded only for a,b <= N (Selberg F5).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWire2

/-! ### W553: window sums and second moment against Plancherel; sum_id with shifts bounded only for a,b <= N (Selberg F5)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.IkP_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IkP_resp

/-- info: 'TDLean.Constructive.Cx.P_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P_bound

/-- info: 'TDLean.Constructive.Cx.Q2_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q2_bound

/-- info: 'TDLean.Constructive.Cx.θN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.θN_bd

/-- info: 'TDLean.Constructive.Cx.sum_id_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_id_r

