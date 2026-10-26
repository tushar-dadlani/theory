/-
  TDLean.Audit.ConstructiveWave432 -- axiom guards for: W432: power saving => zero-free half-plane; RH <=> psi = x + O(x^(1/2+eps)).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPSZFH

/-! ### W432: power saving => zero-free half-plane; RH <=> psi = x + O(x^(1/2+eps))

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.neg_of_add_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_of_add_zero

/-- info: 'TDLean.Constructive.Cx.dpz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpz_alg

/-- info: 'TDLean.Constructive.Cx.qP_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qP_succ

/-- info: 'TDLean.Constructive.Cx.qP_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qP_end

/-- info: 'TDLean.Constructive.Cx.qP_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qP_bounds

/-- info: 'TDLean.Constructive.Cx.q_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_final

/-- info: 'TDLean.Constructive.Cx.path_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.path_mem

/-- info: 'TDLean.Constructive.Cx.start_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_bd

/-- info: 'TDLean.Constructive.Cx.ps_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_zfhp

/-- info: 'TDLean.Constructive.Cx.rh_iff_ps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_ps

