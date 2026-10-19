/-
  TDLean.Audit.ConstructiveWave164 -- axiom guards for: Constructive ladder --
  complex polynomials, Horner evaluation and the Taylor shift

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPoly

/-- info: 'TDLean.Constructive.Cx.peval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval

/-- info: 'TDLean.Constructive.Cx.padd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.padd

/-- info: 'TDLean.Constructive.Cx.pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pscale

/-- info: 'TDLean.Constructive.Cx.pmulLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pmulLin

/-- info: 'TDLean.Constructive.Cx.pshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pshift

/-- info: 'TDLean.Constructive.Cx.pcoef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef

/-- info: 'TDLean.Constructive.Cx.pi1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi1

/-- info: 'TDLean.Constructive.Cx.pi2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi2

/-- info: 'TDLean.Constructive.Cx.pi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi3

/-- info: 'TDLean.Constructive.Cx.pi4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi4

/-- info: 'TDLean.Constructive.Cx.pi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi5

/-- info: 'TDLean.Constructive.Cx.pi6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi6

/-- info: 'TDLean.Constructive.Cx.pi7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi7

/-- info: 'TDLean.Constructive.Cx.pi9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi9

/-- info: 'TDLean.Constructive.Cx.pi10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi10

/-- info: 'TDLean.Constructive.Cx.pi11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi11

/-- info: 'TDLean.Constructive.Cx.peval_padd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_padd

/-- info: 'TDLean.Constructive.Cx.peval_pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pscale

/-- info: 'TDLean.Constructive.Cx.peval_pmulLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pmulLin

/-- info: 'TDLean.Constructive.Cx.peval_pshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pshift

/-- info: 'TDLean.Constructive.Cx.peval_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_zero

/-- info: 'TDLean.Constructive.Cx.peval_respects_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_respects_arg

/-- info: 'TDLean.Constructive.Cx.pshift_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pshift_const

/-- info: 'TDLean.Constructive.Cx.pcoef_padd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_padd

/-- info: 'TDLean.Constructive.Cx.pcoef_pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_pscale

/-- info: 'TDLean.Constructive.Cx.pcoef_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_ge

/-- info: 'TDLean.Constructive.Cx.padd_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.padd_length

/-- info: 'TDLean.Constructive.Cx.pscale_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pscale_length

/-- info: 'TDLean.Constructive.Cx.pmulLin_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pmulLin_length

/-- info: 'TDLean.Constructive.Cx.pshift_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pshift_length

/-- info: 'TDLean.Constructive.Cx.pshift_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pshift_lead

/-- info: 'TDLean.Constructive.Cx.dsum_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_zeros

/-- info: 'TDLean.Constructive.Cx.peval_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_dsum
