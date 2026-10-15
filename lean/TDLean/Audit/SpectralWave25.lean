/-
  TDLean.Audit.SpectralWave25 -- axiom guards for: Spectral theory -- wave 25 of `spectral-theory/`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Spectral.CEisensteinInertChar
import TDLean.Spectral.CEisensteinQuotCong
import TDLean.Spectral.CLContinue
import TDLean.Spectral.CLPrincipal
import TDLean.Spectral.CTwistedSmooth
import TDLean.Spectral.CVonMangoldtChi
import TDLean.Spectral.EventMonoidZeta
import TDLean.Spectral.PNTZetaLine
import TDLean.Spectral.PrimorialDFTEuler
import TDLean.Spectral.RiemannPsiCont
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.ZetaInvHolo

/-! ### Spectral theory -- wave 25 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CEisensteinInertChar.chiq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertChar.chiq_mul

/-- info: 'TDLean.Spectral.CEisensteinInertChar.chiq_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertChar.chiq_conj

/-- info: 'TDLean.Spectral.CEisensteinInertChar.chiq_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertChar.chiq_int

/-- info: 'TDLean.Spectral.CEisensteinInertChar.chiq_eq_inertSymbol' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertChar.chiq_eq_inertSymbol

/-- info: 'TDLean.Spectral.CEisensteinInertChar.inert_trichotomy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInertChar.inert_trichotomy

/-- info: 'TDLean.Spectral.CEisensteinQuotCong.qceq_iff_mem_span' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinQuotCong.qceq_iff_mem_span

/-- info: 'TDLean.Spectral.CEisensteinQuotCong.qceq_cmul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinQuotCong.qceq_cmul

/-- info: 'TDLean.Spectral.CEisensteinQuotCong.qceq_cemb_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinQuotCong.qceq_cemb_iff

/-- info: 'TDLean.Spectral.CEisensteinQuotCong.qceq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinQuotCong.qceq_iff

/-- info: 'TDLean.Spectral.CLContinue.Lterm_cv_halfplane' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLContinue.Lterm_cv_halfplane

/-- info: 'TDLean.Spectral.CLContinue.LCont_eq_LC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLContinue.LCont_eq_LC

/-- info: 'TDLean.Spectral.CLContinue.exists_tendsto_dirichletCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLContinue.exists_tendsto_dirichletCharacter

/-- info: 'TDLean.Spectral.CLContinue.norm_gC_diff_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLContinue.norm_gC_diff_le

/-- info: 'TDLean.Spectral.CLPrincipal.L0_eq_zeta_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipal.L0_eq_zeta_factor

/-- info: 'TDLean.Spectral.CLPrincipal.LC_zero_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipal.LC_zero_eq

/-- info: 'TDLean.Spectral.CLPrincipal.dcharMC_zero_eq_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipal.dcharMC_zero_eq_one

/-- info: 'TDLean.Spectral.CLPrincipal.efac_conv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLPrincipal.efac_conv

/-- info: 'TDLean.Spectral.CTwistedSmooth.cLF_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedSmooth.cLF_cv

/-- info: 'TDLean.Spectral.CTwistedSmooth.cLF_tendsto_LC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedSmooth.cLF_tendsto_LC

/-- info: 'TDLean.Spectral.CTwistedSmooth.euler_product_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedSmooth.euler_product_dcharMC

/-- info: 'TDLean.Spectral.CTwistedSmooth.Cmod_Cwsum_incl_diff_maj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTwistedSmooth.Cmod_Cwsum_incl_diff_maj

/-- info: 'TDLean.Spectral.CVonMangoldtChi.Phichi_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtChi.Phichi_spec

/-- info: 'TDLean.Spectral.CVonMangoldtChi.achi_abs_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtChi.achi_abs_cv

/-- info: 'TDLean.Spectral.CVonMangoldtChi.Phichi_mul_LC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtChi.Phichi_mul_LC

/-- info: 'TDLean.Spectral.CVonMangoldtChi.Phichi_eq_tsum_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtChi.Phichi_eq_tsum_dcharMC

/-- info: 'TDLean.Spectral.EventMonoidZeta.event_monoid_zeta_compression' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EventMonoidZeta.event_monoid_zeta_compression

/-- info: 'TDLean.Spectral.EventMonoidZeta.prime_submonoid_geometric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EventMonoidZeta.prime_submonoid_geometric

/-- info: 'TDLean.Spectral.EventMonoidZeta.euler_product_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EventMonoidZeta.euler_product_norm

/-- info: 'TDLean.Spectral.EventMonoidZeta.norm_eq_zHom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EventMonoidZeta.norm_eq_zHom

/-- info: 'TDLean.Spectral.PNTZetaLine.zero_free_line_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTZetaLine.zero_free_line_holds

/-- info: 'TDLean.Spectral.PNTZetaLine.pnt_zeta_line_reduction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTZetaLine.pnt_zeta_line_reduction

/-- info: 'TDLean.Spectral.PNTZetaLine.newman_transfer_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTZetaLine.newman_transfer_holds

/-- info: 'TDLean.Spectral.PNTZetaLine.pnt_iff_zfl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PNTZetaLine.pnt_iff_zfl

/-- info: 'TDLean.Spectral.PrimorialDFTEuler.dft_indicator' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialDFTEuler.dft_indicator

/-- info: 'TDLean.Spectral.PrimorialDFTEuler.primorial_dft_euler' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialDFTEuler.primorial_dft_euler

/-- info: 'TDLean.Spectral.PrimorialDFTEuler.isPrimitiveRoot_w' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialDFTEuler.isPrimitiveRoot_w

/-- info: 'TDLean.Spectral.PrimorialDFTEuler.primorial_dft_euler_primes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialDFTEuler.primorial_dft_euler_primes

/-- info: 'TDLean.Spectral.RiemannPsiCont.Psi_cont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsiCont.Psi_cont

/-- info: 'TDLean.Spectral.RiemannPsiCont.Psi_recip_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsiCont.Psi_recip_cont

/-- info: 'TDLean.Spectral.RiemannPsiCont.tendsto_Psi_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsiCont.tendsto_Psi_zero

/-- info: 'TDLean.Spectral.RiemannPsiCont.Psi_not_continuousAt_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannPsiCont.Psi_not_continuousAt_zero

/-- info: 'TDLean.Spectral.ThetaTailBounds.Psi_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailBounds.Psi_enclosure

/-- info: 'TDLean.Spectral.ThetaTailBounds.Psi_enclosure_numeric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailBounds.Psi_enclosure_numeric

/-- info: 'TDLean.Spectral.ThetaTailBounds.tendsto_Psi_mul_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaTailBounds.tendsto_Psi_mul_exp

/-- info: 'TDLean.Spectral.ZetaInvHolo.zeta_line_open_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaInvHolo.zeta_line_open_nonzero

/-- info: 'TDLean.Spectral.ZetaInvHolo.zF_inv_holomorphic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaInvHolo.zF_inv_holomorphic

/-- info: 'TDLean.Spectral.ZetaInvHolo.closedHalfPlane_subset_zeroFreeSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaInvHolo.closedHalfPlane_subset_zeroFreeSet

/-- info: 'TDLean.Spectral.ZetaInvHolo.differentiableOn_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaInvHolo.differentiableOn_logDeriv

