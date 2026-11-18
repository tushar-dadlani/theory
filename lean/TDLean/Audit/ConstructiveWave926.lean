/-
  TDLean.Audit.ConstructiveWave926 -- axiom guards for: the Gram certificate on span{hat, hat(x−1)} with its explicit-formula meaning (weil_gram2_strict, weil_gram2_meaning, weil_gram2_zeros); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilGram2M

/-! ### W926

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gZ0

/-- info: 'TDLean.Constructive.Cx.qG2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG2

/-- info: 'TDLean.Constructive.Cx.g2Z_eig_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Z_eig_chk

/-- info: 'TDLean.Constructive.Cx.g2Z_pd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Z_pd

/-- info: 'TDLean.Constructive.Cx.qG2_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG2_split

/-- info: 'TDLean.Constructive.Cx.qG2_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG2_lo

/-- info: 'TDLean.Constructive.Cx.weil_gram2_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_strict

/-- info: 'TDLean.Constructive.Cx.weil_gram2_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_nonneg

/-- info: 'TDLean.Constructive.Cx.admF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF

/-- info: 'TDLean.Constructive.Cx.gWArith_S0'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_S0'

/-- info: 'TDLean.Constructive.Cx.gWArith_S1'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_S1'

/-- info: 'TDLean.Constructive.Cx.qG2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG2_alg

/-- info: 'TDLean.Constructive.Cx.gWArith_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_F

/-- info: 'TDLean.Constructive.Cx.lim_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lim_resp

/-- info: 'TDLean.Constructive.Cx.weil_gram2_meaning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_meaning

/-- info: 'TDLean.Constructive.Cx.weil_gram2_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_zeros
