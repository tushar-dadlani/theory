/-
  TDLean.Audit.ConstructiveWave270 -- axiom guards for: Constructive ladder --
  the real form of Xi

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiReal

/-- info: 'TDLean.Constructive.Cx.lz_re_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_re_two

/-- info: 'TDLean.Constructive.Cx.RXi_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_real
