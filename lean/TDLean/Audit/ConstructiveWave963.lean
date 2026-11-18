/-
  TDLean.Audit.ConstructiveWave963 -- axiom guards for: the certificate function with oscillatory pairs in explicit real form (pzR, pz_expl, pz_even); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiOsc

/-! ### W963

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pzw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw

/-- info: 'TDLean.Constructive.Cx.pzS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzS

/-- info: 'TDLean.Constructive.Cx.pzP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzP

/-- info: 'TDLean.Constructive.Cx.pzYA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYA

/-- info: 'TDLean.Constructive.Cx.pzYB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYB

/-- info: 'TDLean.Constructive.Cx.pzR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzR

/-- info: 'TDLean.Constructive.Cx.pzw_dsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw_dsq

/-- info: 'TDLean.Constructive.Cx.pzw_hyp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw_hyp

/-- info: 'TDLean.Constructive.Cx.pzw_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw_one

/-- info: 'TDLean.Constructive.Cx.pzw_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw_nn

/-- info: 'TDLean.Constructive.Cx.pz_kre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_kre

/-- info: 'TDLean.Constructive.Cx.pz_kim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_kim

/-- info: 'TDLean.Constructive.Cx.pz_palg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_palg

/-- info: 'TDLean.Constructive.Cx.pz_pair_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_pair_re

/-- info: 'TDLean.Constructive.Cx.pz_Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_Y

/-- info: 'TDLean.Constructive.Cx.pz_expl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_expl

/-- info: 'TDLean.Constructive.Cx.pz_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_nn

/-- info: 'TDLean.Constructive.Cx.pzw_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzw_neg

/-- info: 'TDLean.Constructive.Cx.pzS_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzS_even

/-- info: 'TDLean.Constructive.Cx.pzP_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzP_even

/-- info: 'TDLean.Constructive.Cx.pzYA_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYA_even

/-- info: 'TDLean.Constructive.Cx.pzYB_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYB_even

/-- info: 'TDLean.Constructive.Cx.pz_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_even

/-- info: 'TDLean.Constructive.Cx.pzU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzU

/-- info: 'TDLean.Constructive.Cx.pzUs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzUs

/-- info: 'TDLean.Constructive.Cx.pz_ungrp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_ungrp
