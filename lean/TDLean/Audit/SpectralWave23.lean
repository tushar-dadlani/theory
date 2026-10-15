/-
  TDLean.Audit.SpectralWave23 -- axiom guards for: Spectral theory -- wave 23 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinBinomial
import TDLean.Spectral.CLPhi0Lower
import TDLean.Spectral.CTwistPerPrime
import TDLean.Spectral.CTwistedCoeff
import TDLean.Spectral.EtaZeta
import TDLean.Spectral.FirstPrimeZeta
import TDLean.Spectral.FunctionFieldPNT
import TDLean.Spectral.GaussThetaTransform
import TDLean.Spectral.HyperbolaUpper
import TDLean.Spectral.JensenZeroFactor
import TDLean.Spectral.PhiThreeFourOne
import TDLean.Spectral.PrimeInfinities
import TDLean.Spectral.PrimorialGrid
import TDLean.Spectral.ThreeFourOne

/-! ### Spectral theory -- wave 23 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinBinomial.binom_thm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinBinomial.binom_thm

/-- info: 'TDLean.Spectral.CEisensteinBinomial.prime_dvd_binom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinBinomial.prime_dvd_binom

/-- info: 'TDLean.Spectral.CEisensteinBinomial.binom_absorb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinBinomial.binom_absorb

/-- info: 'TDLean.Spectral.CEisensteinBinomial.cyc_ring' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinBinomial.cyc_ring

/-- info: 'TDLean.Spectral.CEisensteinBinomial.quotEquivAMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinBinomial.quotEquivAMA

/-- info: 'TDLean.Spectral.CLPhi0Lower.Phi0R_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhi0Lower.Phi0R_lower

/-- info: 'TDLean.Spectral.CLPhi0Lower.chi0part_unbounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhi0Lower.chi0part_unbounded

/-- info: 'TDLean.Spectral.CLPhi0Lower.ppart_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhi0Lower.ppart_bound

/-- info: 'TDLean.Spectral.CLPhi0Lower.tsum_chi0part_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPhi0Lower.tsum_chi0part_tendsto_atTop

/-- info: 'TDLean.Spectral.CTwistPerPrime.per_prime_log_c' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistPerPrime.per_prime_log_c

/-- info: 'TDLean.Spectral.CTwistPerPrime.dchar_index_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistPerPrime.dchar_index_add

/-- info: 'TDLean.Spectral.CTwistPerPrime.dcharMC_index_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistPerPrime.dcharMC_index_add

/-- info: 'TDLean.Spectral.CTwistPerPrime.three_four_one_complex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistPerPrime.three_four_one_complex

/-- info: 'TDLean.Spectral.CTwistedCoeff.Fchi_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedCoeff.Fchi_mul

/-- info: 'TDLean.Spectral.CTwistedCoeff.Gchi_mod_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedCoeff.Gchi_mod_le

/-- info: 'TDLean.Spectral.CTwistedCoeff.Fchi_mod_q0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedCoeff.Fchi_mod_q0

/-- info: 'TDLean.Spectral.CTwistedCoeff.summable_Gchi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedCoeff.summable_Gchi

/-- info: 'TDLean.Spectral.CTwistedCoeff.Gchi_eq_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedCoeff.Gchi_eq_dcharMC

/-- info: 'TDLean.Spectral.EtaZeta.eta_zeta_cont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZeta.eta_zeta_cont

/-- info: 'TDLean.Spectral.EtaZeta.eta_from_zeta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZeta.eta_from_zeta

/-- info: 'TDLean.Spectral.EtaZeta.hasSum_eta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZeta.hasSum_eta

/-- info: 'TDLean.Spectral.EtaZeta.eta_tendsto_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZeta.eta_tendsto_all

/-- info: 'TDLean.Spectral.FirstPrimeZeta.first_prime_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstPrimeZeta.first_prime_zeta

/-- info: 'TDLean.Spectral.FirstPrimeZeta.whole_picture' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstPrimeZeta.whole_picture

/-- info: 'TDLean.Spectral.FirstPrimeZeta.hasSum_cpow_two_geometric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstPrimeZeta.hasSum_cpow_two_geometric

/-- info: 'TDLean.Spectral.FirstPrimeZeta.alt_factor_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FirstPrimeZeta.alt_factor_eq

/-- info: 'TDLean.Spectral.FunctionFieldPNT.ff_pnt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FunctionFieldPNT.ff_pnt

/-- info: 'TDLean.Spectral.FunctionFieldPNT.ff_error' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FunctionFieldPNT.ff_error

/-- info: 'TDLean.Spectral.FunctionFieldPNT.ff_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FunctionFieldPNT.ff_count

/-- info: 'TDLean.Spectral.FunctionFieldPNT.ff_count_divisors' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FunctionFieldPNT.ff_count_divisors

/-- info: 'TDLean.Spectral.GaussThetaTransform.theta_transform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussThetaTransform.theta_transform

/-- info: 'TDLean.Spectral.GaussThetaTransform.theta_transform_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussThetaTransform.theta_transform_limit

/-- info: 'TDLean.Spectral.GaussThetaTransform.SN_ftil_at_0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussThetaTransform.SN_ftil_at_0

/-- info: 'TDLean.Spectral.GaussThetaTransform.theta_transform_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussThetaTransform.theta_transform_int

/-- info: 'TDLean.Spectral.HyperbolaUpper.Lchi1_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaUpper.Lchi1_ne0

/-- info: 'TDLean.Spectral.HyperbolaUpper.hyper_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaUpper.hyper_upper

/-- info: 'TDLean.Spectral.HyperbolaUpper.Lchi1_limit_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaUpper.Lchi1_limit_ne_zero

/-- info: 'TDLean.Spectral.HyperbolaUpper.legendre_L1_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaUpper.legendre_L1_ne_zero

/-- info: 'TDLean.Spectral.JensenZeroFactor.jensen_zero_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactor.jensen_zero_factor

/-- info: 'TDLean.Spectral.JensenZeroFactor.zfk_eq_log_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactor.zfk_eq_log_norm

/-- info: 'TDLean.Spectral.JensenZeroFactor.jensen_zero_factor_complex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactor.jensen_zero_factor_complex

/-- info: 'TDLean.Spectral.JensenZeroFactor.jensen_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactor.jensen_formula

/-- info: 'TDLean.Spectral.PhiThreeFourOne.tfo_phi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiThreeFourOne.tfo_phi

/-- info: 'TDLean.Spectral.PhiThreeFourOne.Re_pterm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiThreeFourOne.Re_pterm

/-- info: 'TDLean.Spectral.PhiThreeFourOne.comb_nonneg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiThreeFourOne.comb_nonneg

/-- info: 'TDLean.Spectral.PhiThreeFourOne.tfo_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PhiThreeFourOne.tfo_logDeriv

/-- info: 'TDLean.Spectral.PrimeInfinities.prime_infinity_picture' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeInfinities.prime_infinity_picture

/-- info: 'TDLean.Spectral.PrimeInfinities.prime_euler_factor_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeInfinities.prime_euler_factor_hasSum

/-- info: 'TDLean.Spectral.PrimeInfinities.primorial_nth_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeInfinities.primorial_nth_prime

/-- info: 'TDLean.Spectral.PrimeInfinities.primorial_cv_infty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeInfinities.primorial_cv_infty

/-- info: 'TDLean.Spectral.PrimorialGrid.primorial_grid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialGrid.primorial_grid

/-- info: 'TDLean.Spectral.PrimorialGrid.dx_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialGrid.dx_cv0

/-- info: 'TDLean.Spectral.PrimorialGrid.primorial_eq_primeInfinities' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialGrid.primorial_eq_primeInfinities

/-- info: 'TDLean.Spectral.PrimorialGrid.primorial_nth_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialGrid.primorial_nth_prime

/-- info: 'TDLean.Spectral.ThreeFourOne.tfo_zeta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThreeFourOne.tfo_zeta

/-- info: 'TDLean.Spectral.ThreeFourOne.per_prime_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThreeFourOne.per_prime_prod

/-- info: 'TDLean.Spectral.ThreeFourOne.Qfac_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThreeFourOne.Qfac_L

/-- info: 'TDLean.Spectral.ThreeFourOne.tfo_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThreeFourOne.tfo_zetaSeries

/-- info: 'TDLean.Spectral.ThreeFourOne.zetaSeries_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThreeFourOne.zetaSeries_ne_zero

