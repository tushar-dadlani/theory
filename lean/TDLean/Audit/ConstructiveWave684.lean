/-
  TDLean.Audit.ConstructiveWave684 -- axiom guards for: the side bound at the heights Turing's certificate uses
  (T ≥ 24), K₁ = 133, K₀ = 849 (W684).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringFar

/-! ### `Cx.lg_zXs24`, `Cx.zKJ_spec24`, `Cx.zeta_logint_logJ`, `Cx.side_zlow_bd`, `Cx.turing_certify_far` (W684)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lg6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg6

/-- info: 'TDLean.Constructive.Cx.lg_zXs24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zXs24

/-- info: 'TDLean.Constructive.Cx.kj_small24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kj_small24

/-- info: 'TDLean.Constructive.Cx.zKJ_spec24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec24

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ

/-- info: 'TDLean.Constructive.Cx.side_zlow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_bd

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far
