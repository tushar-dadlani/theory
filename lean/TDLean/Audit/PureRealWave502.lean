/-
  TDLean.Audit.PureRealWave502 -- axiom guards for: PureReal H402 (PRamCayley).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamCayley

/-! ### PureReal H402 (PRamCayley)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.Perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.Perm

/-- info: 'TDLean.PureReal.Ram.getN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.getN

/-- info: 'TDLean.PureReal.Ram.pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pmul

/-- info: 'TDLean.PureReal.Ram.peq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.peq

/-- info: 'TDLean.PureReal.Ram.pmem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pmem

/-- info: 'TDLean.PureReal.Ram.pidx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pidx

/-- info: 'TDLean.PureReal.Ram.nidx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nidx

/-- info: 'TDLean.PureReal.Ram.pinv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pinv

/-- info: 'TDLean.PureReal.Ram.symGens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.symGens

/-- info: 'TDLean.PureReal.Ram.expand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.expand

/-- info: 'TDLean.PureReal.Ram.bfs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.bfs

/-- info: 'TDLean.PureReal.Ram.closure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.closure

/-- info: 'TDLean.PureReal.Ram.cayley' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cayley

/-- info: 'TDLean.PureReal.Ram.nlEqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nlEqb

/-- info: 'TDLean.PureReal.Ram.nlEqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nlEqb_sound

/-- info: 'TDLean.PureReal.Ram.nllEqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nllEqb

/-- info: 'TDLean.PureReal.Ram.nllEqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nllEqb_sound

/-- info: 'TDLean.PureReal.Ram.ram_of_literal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ram_of_literal
