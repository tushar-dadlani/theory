/-
  TDLean.Audit.SpectralZerosWave2 -- axiom guards for: Spectral wave 3.14a, wave 2: the Rocq
  `chk16` kernel-checked (`FirstZeroChk16Full`), `msum16_b` / `xir_16_neg` unconditional by the
  Rocq route (`FirstZeroT16`), and `XiCountData.Ncount_50_ge_9` (`XiCountData50`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.FirstZeroChk16Full
import TDLean.Spectral.FirstZeroT16
import TDLean.Spectral.XiCountData50

/-! ### Spectral wave 3.14a, wave 2: `chk16`, `msum16_b`, `Ncount_50_ge_9`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.FirstZeroChk16.stepsOk_append' depends on axioms:
[propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.stepsOk_append

/-- info: 'TDLean.Spectral.FirstZeroChk16.steps16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.steps16

/-- info: 'TDLean.Spectral.FirstZeroChk16.A16_0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.A16_0

/-- info: 'TDLean.Spectral.FirstZeroChk16.Imsum16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.Imsum16

/-- info: 'TDLean.Spectral.FirstZeroChk16.chk16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroChk16.chk16

/-- info: 'TDLean.Spectral.FirstZeroT16.msum16_b_of_chk16' depends on axioms:
[propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.msum16_b_of_chk16

/-- info: 'TDLean.Spectral.FirstZeroT16.msum16_b' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.msum16_b

/-- info: 'TDLean.Spectral.FirstZeroT16.xir_16_neg_of_chk16' depends on axioms:
[propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.xir_16_neg_of_chk16

/-- info: 'TDLean.Spectral.FirstZeroT16.xir_16_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.xir_16_neg

/-- info: 'TDLean.Spectral.XiCountData.Ncount_50_ge_9' depends on axioms:
[propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_50_ge_9

/-- info: 'TDLean.Spectral.XiCountData.Ncount_50_ge_18' depends on axioms:
[propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XiCountData.Ncount_50_ge_18
