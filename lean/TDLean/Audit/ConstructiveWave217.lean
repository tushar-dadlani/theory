/-
  TDLean.Audit.ConstructiveWave217 -- axiom guards for: Constructive ladder --
  Jensen's inequality as a root count

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJensenCount

/-- info: 'TDLean.Constructive.Cx.jensen_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_count
