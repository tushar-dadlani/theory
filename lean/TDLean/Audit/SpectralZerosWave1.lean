/-
  TDLean.Audit.SpectralZerosWave1 -- axiom guards for: Spectral wave 3.14a: critical-line zeros (FirstZero ... ZeroCountSandwich).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Audit.SpectralZerosMathlib
import TDLean.Spectral.FirstZero
import TDLean.Spectral.FirstZeroT16
import TDLean.Spectral.FourthZero
import TDLean.Spectral.NineZeros
import TDLean.Spectral.SecondZero
import TDLean.Spectral.SecondZeroT22
import TDLean.Spectral.ThirdZero
import TDLean.Spectral.ThirdZeroT26
import TDLean.Spectral.ZeroCountSandwich
import TDLean.Spectral.ZfunSigns

/-! ### Spectral wave 3.14a: critical-line zeros (FirstZero ... ZeroCountSandwich)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.FirstZeroT16.pos768' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.pos768

/-- info: 'TDLean.Spectral.FirstZeroT16.h16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.h16

/-- info: 'TDLean.Spectral.FirstZeroT16.msum16_b' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.msum16_b

/-- info: 'TDLean.Spectral.FirstZeroT16.xir_16_neg_of_chk16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.xir_16_neg_of_chk16

/-- info: 'TDLean.Spectral.FirstZeroT16.xir_16_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZeroT16.xir_16_neg

/-- info: 'TDLean.Spectral.SecondZeroT22.pos512' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroT22.pos512

/-- info: 'TDLean.Spectral.SecondZeroT22.h22' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroT22.h22

/-- info: 'TDLean.Spectral.SecondZeroT22.ssum22_b' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroT22.ssum22_b

/-- info: 'TDLean.Spectral.SecondZeroT22.xir_22_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZeroT22.xir_22_pos

/-- info: 'TDLean.Spectral.ThirdZeroT26.pos1024' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroT26.pos1024

/-- info: 'TDLean.Spectral.ThirdZeroT26.h26' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroT26.h26

/-- info: 'TDLean.Spectral.ThirdZeroT26.ssum26_b' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroT26.ssum26_b

/-- info: 'TDLean.Spectral.ThirdZeroT26.xir_26_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZeroT26.xir_26_neg

/-- info: 'TDLean.Spectral.FirstZero.crit_zero_payload' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZero.crit_zero_payload

/-- info: 'TDLean.Spectral.FirstZero.xir_10_16_opp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZero.xir_10_16_opp

/-- info: 'TDLean.Spectral.FirstZero.first_zero_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZero.first_zero_exists

/-- info: 'TDLean.Spectral.FirstZero.first_zero_exists_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstZero.first_zero_exists_zeta

/-- info: 'TDLean.Spectral.SecondZero.xir_16_22_opp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZero.xir_16_22_opp

/-- info: 'TDLean.Spectral.SecondZero.second_zero_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZero.second_zero_exists

/-- info: 'TDLean.Spectral.SecondZero.two_distinct_zeros_exist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZero.two_distinct_zeros_exist

/-- info: 'TDLean.Spectral.SecondZero.second_zero_exists_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SecondZero.second_zero_exists_zeta

/-- info: 'TDLean.Spectral.ThirdZero.xir_22_26_opp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZero.xir_22_26_opp

/-- info: 'TDLean.Spectral.ThirdZero.third_zero_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZero.third_zero_exists

/-- info: 'TDLean.Spectral.ThirdZero.three_distinct_zeros_exist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZero.three_distinct_zeros_exist

/-- info: 'TDLean.Spectral.ThirdZero.third_zero_exists_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThirdZero.third_zero_exists_zeta

/-- info: 'TDLean.Spectral.FourthZero.theta315' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.theta315

/-- info: 'TDLean.Spectral.FourthZero.sum315_70' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.sum315_70

/-- info: 'TDLean.Spectral.FourthZero.chk315' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.chk315

/-- info: 'TDLean.Spectral.FourthZero.xir_315_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.xir_315_pos

/-- info: 'TDLean.Spectral.FourthZero.fourth_zero_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.fourth_zero_exists

/-- info: 'TDLean.Spectral.FourthZero.four_distinct_zeros_exist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.four_distinct_zeros_exist

/-- info: 'TDLean.Spectral.FourthZero.fourth_zero_exists_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourthZero.fourth_zero_exists_zeta

/-- info: 'TDLean.Spectral.NineZeros.sq_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.sq_mono

/-- info: 'TDLean.Spectral.NineZeros.sq_alt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.sq_alt

/-- info: 'TDLean.Spectral.NineZeros.eight_zeros_in_gaps' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.eight_zeros_in_gaps

/-- info: 'TDLean.Spectral.NineZeros.ninth_zero_in_10_16' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.ninth_zero_in_10_16

/-- info: 'TDLean.Spectral.NineZeros.nine_zeros' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.nine_zeros

/-- info: 'TDLean.Spectral.NineZeros.nine_le_encard_zeros_10_49' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NineZeros.nine_le_encard_zeros_10_49

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_10_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_10_neg

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_16_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_16_pos

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_22_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_22_neg

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_26_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_26_pos

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_alternates' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_alternates

/-- info: 'TDLean.Spectral.ZfunSigns.Zfun_zero_10_16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZfunSigns.Zfun_zero_10_16

/-- info: 'TDLean.Spectral.ZeroCountSandwich.spec_to_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.spec_to_zero

/-- info: 'TDLean.Spectral.ZeroCountSandwich.crit_inj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.crit_inj

/-- info: 'TDLean.Spectral.ZeroCountSandwich.Re_crit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.Re_crit

/-- info: 'TDLean.Spectral.ZeroCountSandwich.Cmod_crit_lt50' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.Cmod_crit_lt50

/-- info: 'TDLean.Spectral.ZeroCountSandwich.crit_list' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.crit_list

/-- info: 'TDLean.Spectral.ZeroCountSandwich.nine_ordinates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.nine_ordinates

/-- info: 'TDLean.Spectral.ZeroCountSandwich.zero_count_sandwich' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.zero_count_sandwich

/-- info: 'TDLean.Spectral.ZeroCountSandwich.Bxi_50_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.Bxi_50_le

/-- info: 'TDLean.Spectral.ZeroCountSandwich.zero_count_sandwich_18' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroCountSandwich.zero_count_sandwich_18

/-- info: 'TDLean.Audit.SpectralZerosMathlib.riemannZeta_crit_of_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.SpectralZerosMathlib.riemannZeta_crit_of_zetaCont

/-- info: 'TDLean.Audit.SpectralZerosMathlib.riemannZeta_first_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.SpectralZerosMathlib.riemannZeta_first_zero

/-- info: 'TDLean.Audit.SpectralZerosMathlib.riemannZeta_nine_le_encard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.SpectralZerosMathlib.riemannZeta_nine_le_encard

