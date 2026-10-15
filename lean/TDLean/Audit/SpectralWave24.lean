/-
  TDLean.Audit.SpectralWave24 -- axiom guards for: Spectral theory -- wave 24 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CDirichletClass
import TDLean.Spectral.CEisensteinFrobenius
import TDLean.Spectral.CEisensteinInertFermat
import TDLean.Spectral.CLSeries
import TDLean.Spectral.EtaZetaStripC
import TDLean.Spectral.EulerProductAssembly
import TDLean.Spectral.EulerProductZetaS
import TDLean.Spectral.JensenOneZero
import TDLean.Spectral.JensenZeroFactorC
import TDLean.Spectral.PrimeReciprocalCollapse
import TDLean.Spectral.PrimorialCircleFourier
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.ZetaLowerBound

/-! ### Spectral theory -- wave 24 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CDirichletClass.class_has_large_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletClass.class_has_large_prime

/-- info: 'TDLean.Spectral.CDirichletClass.class_primes_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletClass.class_primes_infinite

/-- info: 'TDLean.Spectral.CDirichletClass.Ares_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletClass.Ares_bounded

/-- info: 'TDLean.Spectral.CDirichletClass.inclass_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletClass.inclass_iff

/-- info: 'TDLean.Spectral.CEisensteinFrobenius.frob_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFrobenius.frob_pow

/-- info: 'TDLean.Spectral.CEisensteinFrobenius.frob_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFrobenius.frob_add

/-- info: 'TDLean.Spectral.CEisensteinFrobenius.frob_AMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFrobenius.frob_AMA

/-- info: 'TDLean.Spectral.CEisensteinFrobenius.ccong_eZ_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFrobenius.ccong_eZ_iff

/-- info: 'TDLean.Spectral.CEisensteinFrobenius.monomial_decomp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFrobenius.monomial_decomp

/-- info: 'TDLean.Spectral.CEisensteinInertFermat.inert_fermat' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertFermat.inert_fermat

/-- info: 'TDLean.Spectral.CEisensteinInertFermat.epow_q_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertFermat.epow_q_conj

/-- info: 'TDLean.Spectral.CEisensteinInertFermat.freshman_eis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertFermat.freshman_eis

/-- info: 'TDLean.Spectral.CEisensteinInertFermat.frob_mk_eq_star' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertFermat.frob_mk_eq_star

/-- info: 'TDLean.Spectral.CEisensteinInertFermat.inert_fermat_mk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertFermat.inert_fermat_mk

/-- info: 'TDLean.Spectral.CLSeries.L_is_series' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLSeries.L_is_series

/-- info: 'TDLean.Spectral.CLSeries.L_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLSeries.L_unique

/-- info: 'TDLean.Spectral.CLSeries.LC_eq_tsum_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLSeries.LC_eq_tsum_dcharMC

/-- info: 'TDLean.Spectral.CLSeries.LC_hasSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLSeries.LC_hasSum

/-- info: 'TDLean.Spectral.EtaZetaStripC.ceta_zeta_cont_strip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStripC.ceta_zeta_cont_strip

/-- info: 'TDLean.Spectral.EtaZetaStripC.eta_tendsto_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStripC.eta_tendsto_all

/-- info: 'TDLean.Spectral.EtaZetaStripC.strip_zero_iff_eta_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStripC.strip_zero_iff_eta_zero

/-- info: 'TDLean.Spectral.EtaZetaStripC.crit_line_zero_iff_collapse' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStripC.crit_line_zero_iff_collapse

/-- info: 'TDLean.Spectral.EtaZetaStripC.crit_line_zero_iff_eta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EtaZetaStripC.crit_line_zero_iff_eta

/-- info: 'TDLean.Spectral.EulerProductAssembly.euler_assembly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductAssembly.euler_assembly

/-- info: 'TDLean.Spectral.EulerProductAssembly.euler_prod_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductAssembly.euler_prod_eq

/-- info: 'TDLean.Spectral.EulerProductAssembly.denom_nth_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductAssembly.denom_nth_prime

/-- info: 'TDLean.Spectral.EulerProductAssembly.euler_prod_nth_prime_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductAssembly.euler_prod_nth_prime_succ

/-- info: 'TDLean.Spectral.EulerProductZetaS.convergent_euler_product_s' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaS.convergent_euler_product_s

/-- info: 'TDLean.Spectral.EulerProductZetaS.convergent_euler_product_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaS.convergent_euler_product_zetaSeries

/-- info: 'TDLean.Spectral.EulerProductZetaS.euler_product_one_tendsto_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaS.euler_product_one_tendsto_atTop

/-- info: 'TDLean.Spectral.JensenOneZero.jensen_one_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOneZero.jensen_one_zero

/-- info: 'TDLean.Spectral.JensenOneZero.integral_log_norm_one_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOneZero.integral_log_norm_one_zero

/-- info: 'TDLean.Spectral.JensenOneZero.circleAverage_log_norm_one_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOneZero.circleAverage_log_norm_one_zero

/-- info: 'TDLean.Spectral.JensenOneZero.jensen_one_zero_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOneZero.jensen_one_zero_exp

/-- info: 'TDLean.Spectral.JensenZeroFactorC.jensen_zero_factor_C' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactorC.jensen_zero_factor_C

/-- info: 'TDLean.Spectral.JensenZeroFactorC.jensen_zero_factor_C_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactorC.jensen_zero_factor_C_closedBall

/-- info: 'TDLean.Spectral.JensenZeroFactorC.log_norm_arc_sub_eq_zfk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactorC.log_norm_arc_sub_eq_zfk

/-- info: 'TDLean.Spectral.JensenZeroFactorC.polar_exists_arg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenZeroFactorC.polar_exists_arg

/-- info: 'TDLean.Spectral.PrimeReciprocalCollapse.prime_vs_primorial_reciprocal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeReciprocalCollapse.prime_vs_primorial_reciprocal

/-- info: 'TDLean.Spectral.PrimeReciprocalCollapse.inv_primorial_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeReciprocalCollapse.inv_primorial_cv0

/-- info: 'TDLean.Spectral.PrimeReciprocalCollapse.hasSum_inv_primorial_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeReciprocalCollapse.hasSum_inv_primorial_le

/-- info: 'TDLean.Spectral.PrimeReciprocalCollapse.pow2_div_primorial_nth_prime_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeReciprocalCollapse.pow2_div_primorial_nth_prime_tendsto_zero

/-- info: 'TDLean.Spectral.PrimorialCircleFourier.primorial_circle_fourier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialCircleFourier.primorial_circle_fourier

/-- info: 'TDLean.Spectral.PrimorialCircleFourier.primorial_fourier_sin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialCircleFourier.primorial_fourier_sin

/-- info: 'TDLean.Spectral.PrimorialCircleFourier.csample_eq_stdAddChar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialCircleFourier.csample_eq_stdAddChar

/-- info: 'TDLean.Spectral.PrimorialCircleFourier.primorial_dft_tendsto_fourierCoeffOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialCircleFourier.primorial_dft_tendsto_fourierCoeffOn

/-- info: 'TDLean.Spectral.RiemannPsi.Psi_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsi.Psi_FE

/-- info: 'TDLean.Spectral.RiemannPsi.Psi_eq_tsum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsi.Psi_eq_tsum

/-- info: 'TDLean.Spectral.RiemannPsi.Psi_eq_psiNat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsi.Psi_eq_psiNat

/-- info: 'TDLean.Spectral.RiemannPsi.tendsto_Psi_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsi.tendsto_Psi_atTop

/-- info: 'TDLean.Spectral.ZetaLineNonzero.zetaC_line_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineNonzero.zetaC_line_nonzero

/-- info: 'TDLean.Spectral.ZetaLineNonzero.zetaCont_line_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineNonzero.zetaCont_line_nonzero

/-- info: 'TDLean.Spectral.ZetaLineNonzero.zetaCont_ne_zero_of_one_le_re'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineNonzero.zetaCont_ne_zero_of_one_le_re'

/-- info: 'TDLean.Spectral.ZetaLineNonzero.zeta_cont_pole' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLineNonzero.zeta_cont_pole

/-- info: 'TDLean.Spectral.ZetaLowerBound.zeta_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLowerBound.zeta_lower

/-- info: 'TDLean.Spectral.ZetaLowerBound.zeta_lower_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLowerBound.zeta_lower_log

/-- info: 'TDLean.Spectral.ZetaLowerBound.zeta_lower_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLowerBound.zeta_lower_gen

/-- info: 'TDLean.Spectral.ZetaLowerBound.zeta_lower_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLowerBound.zeta_lower_zetaCont

/-- info: 'TDLean.Spectral.ZetaLowerBound.zeta_lower_log_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLowerBound.zeta_lower_log_zetaCont

