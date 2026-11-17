/-
  TDLean.Audit.ConstructiveWave881 -- axiom guards for: certified enclosures for the Weil explicit formula: log n, 1/√n, π, log π, Λ(n), g(log n), wPrimeT (n ≤ 7) to about 10⁻¹⁵; Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilConst

/-! ### W881

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wcS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcS

/-- info: 'TDLean.Constructive.Cx.lnI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnI

/-- info: 'TDLean.Constructive.Cx.ln1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln1

/-- info: 'TDLean.Constructive.Cx.ln2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln2

/-- info: 'TDLean.Constructive.Cx.ln3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln3

/-- info: 'TDLean.Constructive.Cx.ln4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln4

/-- info: 'TDLean.Constructive.Cx.ln5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln5

/-- info: 'TDLean.Constructive.Cx.ln6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln6

/-- info: 'TDLean.Constructive.Cx.ln_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln_in

/-- info: 'TDLean.Constructive.Cx.half_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_mul_le

/-- info: 'TDLean.Constructive.Cx.half_mul_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_mul_ge

/-- info: 'TDLean.Constructive.Cx.isq_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq_in

/-- info: 'TDLean.Constructive.Cx.isq1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq1

/-- info: 'TDLean.Constructive.Cx.isq2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq2

/-- info: 'TDLean.Constructive.Cx.isq3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq3

/-- info: 'TDLean.Constructive.Cx.isq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq4

/-- info: 'TDLean.Constructive.Cx.isq5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq5

/-- info: 'TDLean.Constructive.Cx.isq6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq6

/-- info: 'TDLean.Constructive.Cx.isqI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isqI

/-- info: 'TDLean.Constructive.Cx.isq_in'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq_in'

/-- info: 'TDLean.Constructive.Cx.logPiI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logPiI

/-- info: 'TDLean.Constructive.Cx.lpi_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpi_chk

/-- info: 'TDLean.Constructive.Cx.logpi_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logpi_in

/-- info: 'TDLean.Constructive.Cx.spc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spc_zero

/-- info: 'TDLean.Constructive.Cx.spc_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spc_resp

/-- info: 'TDLean.Constructive.Cx.gSpl_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_mid

/-- info: 'TDLean.Constructive.Cx.gSpl_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_low

/-- info: 'TDLean.Constructive.Cx.spI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spI

/-- info: 'TDLean.Constructive.Cx.const_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.const_in

/-- info: 'TDLean.Constructive.Cx.spc_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spc_in

/-- info: 'TDLean.Constructive.Cx.shift_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_in

/-- info: 'TDLean.Constructive.Cx.gSplI1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSplI1

/-- info: 'TDLean.Constructive.Cx.gSplI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSplI

/-- info: 'TDLean.Constructive.Cx.gchk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gchk

/-- info: 'TDLean.Constructive.Cx.gchk1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gchk1

/-- info: 'TDLean.Constructive.Cx.gSpl_in1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_in1

/-- info: 'TDLean.Constructive.Cx.gSpl_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_in

/-- info: 'TDLean.Constructive.Cx.vonM4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vonM4

/-- info: 'TDLean.Constructive.Cx.vonM6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vonM6

/-- info: 'TDLean.Constructive.Cx.lamI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamI

/-- info: 'TDLean.Constructive.Cx.lam_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_in

/-- info: 'TDLean.Constructive.Cx.gI'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gI'

/-- info: 'TDLean.Constructive.Cx.g_in'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_in'

/-- info: 'TDLean.Constructive.Cx.wPI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPI

/-- info: 'TDLean.Constructive.Cx.wPrimeT_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPrimeT_in
