/-
  TDLean.Audit.ConstructiveWave653 -- axiom guards for: the far zeta term of Turing's bound as a hypothesis BnF,
  |zeta| >= 1/8 on the far segment (W653).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringGam

/-! ### the far term as a hypothesis (W653)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zfar_low7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfar_low7

/-- info: 'TDLean.Constructive.Cx.zside_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zside_bd

/-- info: 'TDLean.Constructive.Cx.turing_moment_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_bound

/-- info: 'TDLean.Constructive.Cx.turing_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_list

/-- info: 'TDLean.Constructive.Cx.turing_partial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_partial

/-- info: 'TDLean.Constructive.Cx.turing_certify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify

/-- info: 'TDLean.Constructive.Cx.turing_certify_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_uc

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam
