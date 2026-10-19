/-
  TDLean.Audit.ConstructiveWave176 -- axiom guards for: Constructive ladder --
  the winding number of a polynomial: logarithmic derivative and the count of roots inside

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindPoly

/-- info: 'TDLean.Constructive.Cx.fd1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd1

/-- info: 'TDLean.Constructive.Cx.fd2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd2

/-- info: 'TDLean.Constructive.Cx.fd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd3

/-- info: 'TDLean.Constructive.Cx.wl1a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl1a

/-- info: 'TDLean.Constructive.Cx.fd4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd4

/-- info: 'TDLean.Constructive.Cx.cadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cadd

/-- info: 'TDLean.Constructive.Cx.pder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pder

/-- info: 'TDLean.Constructive.Cx.peval_pder_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pder_cons

/-- info: 'TDLean.Constructive.Cx.pder_quo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pder_quo

/-- info: 'TDLean.Constructive.Cx.wsumL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsumL

/-- info: 'TDLean.Constructive.Cx.wkn_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_mul

/-- info: 'TDLean.Constructive.Cx.wl1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl1

/-- info: 'TDLean.Constructive.Cx.pfactor_logder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfactor_logder

/-- info: 'TDLean.Constructive.Cx.pfactor_logder_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfactor_logder_inv

/-- info: 'TDLean.Constructive.Cx.wsum_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_ucs

/-- info: 'TDLean.Constructive.Cx.cancel_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_double

/-- info: 'TDLean.Constructive.Cx.rint_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_zero

/-- info: 'TDLean.Constructive.Cx.ofR_mq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mq_add

/-- info: 'TDLean.Constructive.Cx.mem_cons_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_cons_all

/-- info: 'TDLean.Constructive.Cx.wcount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcount

/-- info: 'TDLean.Constructive.Cx.poly_wind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_wind
