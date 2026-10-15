# spectral-theory foundation layer: Coq → mathlib dictionary

How to state a port of any spectral-theory file that imports these: **state it over
mathlib's objects** (right-hand column). The bridge theorem (namespace
`TDLean.Spectral.<File>.`) is the kernel-checked identification with the Coq definition.
All bridges report `[propext, Classical.choice, Quot.sound]`.

Status: **exact** = `↔`/`=` with no hypothesis beyond the Coq one; **cond** = exact under the
stated condition; **one-way** = only the stated implication (gap documented in the file).

## Field and modulus

| Coq | mathlib | bridge | status |
|---|---|---|---|
| `C`, `mkC`, `Re`, `Im` | `ℂ`, `⟨x, y⟩`, `.re`, `.im` | `ComplexField.toComplex : C ≃+* ℂ`, `toComplex_re/_im` | exact |
| `Cadd Copp Cminus Cmul` | `+ - - *` | `toComplex_Cadd` … `toComplex_Cmul`; `Cadd_eq` … (`C` has the transported `Field`) | exact |
| `C0 C1 Ci` | `0 1 I` | `toComplex_C0/_C1/_Ci` | exact |
| `Cinv`, `Cdiv` | `⁻¹`, `/` | `toComplex_Cinv`, `toComplex_Cdiv` | exact, incl. `0` (`Cinv_C0`) |
| `Cconj` | `starRingEnd ℂ` (`conj`) | `toComplex_Cconj` | exact |
| `RtoC r` | `(r : ℂ)` | `toComplex_RtoC` | exact |
| `Cnorm2` | `Complex.normSq` | `Cnorm2_eq_normSq` | exact |
| `ring_theory`, `field_theory` | `ComplexField.RingTheory`, `FieldTheory` (literal records) | — | transcription |
| `Cmod` | `‖·‖` | `Cmodulus.Cmod_eq_norm` | exact |

## Derivatives

| Coq | mathlib | bridge | status |
|---|---|---|---|
| `is_Cderiv F z d` | `HasDerivAt F d z` | `Holomorphic.is_Cderiv_iff_hasDerivAt` (over `ℂ`); `is_CderivC_iff_hasDerivAt` (record `C`, via `lift`) | exact |
| `HolomorphicOn F U` | `∀ z, U z → DifferentiableAt ℂ F z` | `Holomorphic.HolomorphicOn_iff` | exact |
| ″ | `DifferentiableOn ℂ F U` | `HolomorphicOn_iff_differentiableOn` | cond: `IsOpen U` |
| `derivable_pt_lim f x l` | `HasDerivAt f l x` | `CoqReals.derivable_pt_lim_iff` | exact |
| `continuity_pt f x`, `continuity f` | `ContinuousAt f x`, `Continuous f` | `CoqReals.continuity_pt_iff`, `continuity_iff` | exact |
| `antiderivative f G a b` | `(∀ x ∈ Icc a b, HasDerivAt G (f x) x) ∧ a ≤ b` | `CoqReals.antiderivative_iff` | exact |
| `C1_fun g` | `g, g'` with `∀ t, HasDerivAt g (g' t) t`, `Continuous g'` | (signature of `ContinuousCoV.cov_continuous`) | exact |

## Sequences and series

| Coq | mathlib | bridge | status |
|---|---|---|---|
| `Un_cv u l` | `Tendsto u atTop (𝓝 l)` | `CoqReals.Un_cv_iff` | exact |
| `cv_infty u` | `Tendsto u atTop atTop` | `CoqReals.cv_infty_iff` | exact |
| `sum_f_R0 f N` | `∑ i ∈ range (N+1), f i` | `CoqReals.sum_f_R0_eq` | exact |
| `Un_cv (sum_f_R0 b) T` | `Tendsto (fun N ↦ ∑ i ∈ range N, b i) atTop (𝓝 T)` | `CSeries.Un_cv_sum_f_R0_iff` | exact |
| `CUn_cv u l` | `Tendsto u atTop (𝓝 l)` | `CSeries.CUn_cv_iff` | exact |
| `Cpsum a N` | `∑ i ∈ range (N+1), a i` | `CSeries.Cpsum_eq` | exact |
| `Cseries_cv a S` | `Tendsto (fun N ↦ ∑ i ∈ range N, a i) atTop (𝓝 S)` | `CSeries.Cseries_cv_iff` | exact |
| ″ | `HasSum a S` | `Cseries_cv_of_hasSum` (⇐); `Cseries_cv_iff_hasSum` | one-way; cond: `Summable a`. Counterexample: `Cseries_cv_not_hasSum` |
| `Cpow a n`, `Csum f n` | `a ^ n`, `∑ k ∈ range n, f k` | `RootsOfUnity.Cpow_eq`, `Csum_eq` | exact |

## Exponential, roots of unity, powers

| Coq | mathlib | bridge | status |
|---|---|---|---|
| `Cexp t` (EulerFormula) | `Complex.exp (t * I)` | `EulerFormula.Cexp_eq` | exact |
| `w N` | `Complex.exp (2πI / N)` | `RootsOfUnity.w_eq_exp` | exact (all `N`, `w 0 = 1`) |
| `Cexpf w` | `Complex.exp w` | `CexpFull.Cexpf_eq` | exact |
| `ln x` | `Real.log x` | `CoqReals.ln_of_pos`, `ln_of_nonpos` | cond: `0 < x` (Coq `ln x = 0` for `x ≤ 0`) |
| `Rpower x y` | `x ^ y` (rpow) | `CoqReals.Rpower_eq_rpow` | cond: `0 < x` |
| `Cpw c w` | `(c : ℂ) ^ w` (cpow) | `CexpFull.Cpw_eq_cpow` | cond: `0 < c`; `Cpw c w = 1` for `c ≤ 0` (`Cpw_of_nonpos`) |
| `/ 0` | `(0 : ℝ)⁻¹ = 0` | (`RIneq.Rinv_0`) | exact |

## Integrals

| Coq | mathlib | bridge | status |
|---|---|---|---|
| `StepFun`, `RiemannInt_SF φ` | `∫ x in a..b, φ.fe x` | `RiemannInt.StepFun.integral_eq` | exact |
| `Riemann_integrable f a b` | `IntervalIntegrable f volume a b` | `RiemannInt.Riemann_integrable.intervalIntegrable` | one-way (⇒; Riemann ⊊ Lebesgue) |
| `RiemannInt pr` | `∫ x in a..b, f x` | `RiemannInt.RiemannInt_eq` | exact, every witness `pr` |
| `pint f A` / `pint1 f A` | `∫ x in 0..A, f x` / `∫ x in 1..A, f x` | `GaussImproper.pint_coq_eq`, `ImproperCv1.pint1_coq_eq` | exact |
| `ImproperCv f I` | `Tendsto (fun A ↦ ∫ x in 0..A, f x) atTop (𝓝 I)` | `GaussImproper.ImproperCv_coq_iff` (witness), `ImproperCv_iff` | exact |
| `ImproperCv1 f Hf I` | `Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop (𝓝 I)` | `ImproperCv1.ImproperCv1_coq_iff` (witness), `ImproperCv1_iff` | exact |
| ″ | `IntegrableOn f (Ioi 1) ∧ ∫ x in Ioi 1, f x = I` | `ImproperCv1_iff_integral_Ioi`; `ImproperCv1_of_integrableOn` (⇐) | cond: `f ≥ 0` on `[1,∞)`, locally integrable; one-way for signed `f` |
| `CImp f Hre Him I` | `Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop (𝓝 I)` | `CImproperIntegral.CImp_coq_iff` (witness), `CImp_iff` | exact |
| `cont_RI` | `Continuous.intervalIntegrable` | `CImproperIntegral.cont_RI` | exact |
| `Ccont f` | `Continuous f` | `CIntegral2.Ccont_iff` | exact |
| `Cintf f Hf a b` | `∫ x in a..b, f x` | `CIntegral2.Cintf_coq_eq` (witness), `Cintf_eq` (`Ccont f`) | exact |
| `pathint gam gam' f a b` | `∫ u in a..b, f (gam u) * gam' u` | `CPathIntegral.pathint_eq` | cond: continuous integrand (`Ccont`, as in Coq) |
| `seg z0 z1`, `seg'` | `z0 + u * (z1 - z0)`, `z1 - z0`; `TDLean.Newman.chord` | `CPathIntegral.seg_eq_chord`, `hasDerivAt_seg` | exact |
| `arc r`, `arc' r` | `circleMap 0 r`, `deriv (circleMap 0 r)` | `CPathIntegral.arc_eq_circleMap`, `arc'_eq_deriv_circleMap` | exact |
| `pathint (arc r) (arc' r) f 0 (2π)` | `∮ z in C(0, r), f z` | `CPathIntegral.pathint_arc_eq_circleIntegral` | cond: continuous integrand |
| `pathint (arc r) (arc' r) f (-α) α` | `TDLean.Newman.arcIntegral f r α` | `pathint_arc_eq_arcIntegral` | cond: continuous integrand |
| `seg_int f a b` | `∫ u in 0..1, f (seg a b u) * (b - a)`; `TDLean.Newman.chordIntegral f a b` | `CSegInt.seg_int_eq`, `seg_int_eq_chordIntegral` | cond: `f` continuous along the segment |
| `CcontC f` | `Continuous f` | `CSegInt.CcontC_of_continuous` (⇐), `continuous_seg_of_CcontC` | one-way (converse true, unformalised, unused) |
| `mid a c` | `((2⁻¹ : ℝ) : ℂ) * (a + c)` | definition | exact |

## Findings worth knowing when porting

* `Cinv`/`Cdiv` at `0` agree with mathlib; `Cmod_inv`'s hypothesis `c ≠ 0` is unnecessary.
* The factor `2` in `Cintf_ML`, `pathint_ML` is an artifact; sharp: `Cintf_ML_sharp`,
  `pathint_ML_sharp` (`‖∫‖ ≤ M (b - a)`).
* `seg_reverse`, `RInt_reflect_opp` hold with no continuity hypothesis; `Cintf_cov` needs
  neither `g a ≤ g t ≤ g b` nor continuity of the composite when `G` is continuous.
* `cov_continuous`/`cov_local`: monotone-into-range is only used to keep `g '' [a,b]` where
  `f` is continuous (mathlib: `intervalIntegral.integral_comp_mul_deriv''`).
* Coq's `Cpw`, `Rpower`, `ln` statements hold for all real bases only because `ln = 0` on
  `(-∞, 0]`; for `c ≤ 0` they are not statements about a complex power.
* Coq's `Cseries_cv` is conditional (partial-sum) convergence, not mathlib's `HasSum`.
* `MellinElem.v` was deferred in wave 1 and ported in wave 3; its `pint1_le_improper` is
  `CImproperIntegral.pint1_le_improper` through `ImproperCv1_iff`.

## Wave 2 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `argseed c` | `Complex.arg c` | `CArgSeed.argseed_eq_arg` | exact for `c ≠ 0` (`argseed 0 = π/2`) |
| `Csin` | `Complex.sin` | `CSine.Csin_eq` | exact |
| `Cpw` derivative | `HasDerivAt` of `cpow` | `CPowBase.cpow_ofReal_hasDerivAt` | real base `> 0` |
| `PosDir φ c` | `c ≠ 0 ∧ (φ : Real.Angle) = arg c` | `CPolarDir.PosDir_iff_arg` | exact |
| `Un_cv (sum_f_R0 b) T` | `HasSum b T` | `CInfProd.HT_iff` | exact when `b ≥ 0` |
| `cintegral f` (constructive, over ℚ) | `∫ x in 0..1, F x` | `CIntegral.cintegral_eq_integral_of_lipschitz` | `F` a Lipschitz extension of `f` |
| `dconv` (Dirichlet convolution) | `*` in `ArithmeticFunction ℤ` | `DirichletConv.dconv_eq_mul` | exact |
| `mu` | `ArithmeticFunction.moebius` | `DirichletConv.mu_eq_moebius` | exact |
| `psi` (Chebyshev) | `TDLean.PNT.psi` | `Chebyshev.psi_eq_PNT_psi` | exact |
| `Tcheb n` | `Polynomial.Chebyshev.T ℝ n` | `ChebyshevPoly.Tcheb_eq_T` | exact |
| `gterm s n` | `TDLean.Zeta.zetaDiff s n` | `ZetaContinuation.gterm_eq_zetaDiff` | exact (real `s`) |
| ζ continuation `(s−1)⁻¹ + ∑' gterm` | `TDLean.Zeta.zetaCont s` | `ZetaContinuation.zetaCont_ofReal` | real `s ≠ 1` |
| `ellsum` limit | `Real.eulerMascheroniConstant` | `CZetaRegular2.ellsum_eq_eulerMascheroniConstant` | exact |
| `ZIdiv`, `ZImod` | `/`, `%` on `GaussianInt` | `GaussianDivision.toGaussianInt_ZIdiv` / `_ZImod` | exact, incl. `b = 0` |
| `qdivmod` | `/`, `%` on `ℚ[X]` | `QPolyDiv.qdivmod_eq_divmod` | exact |
| `pabs` | `padicNorm` | `Padic.padicNorm_pow_eq_pabs` | exact |
| `grouplike` | `IsGroupLikeElem` on `MonoidAlgebra` | `GroupLike.grouplike_iff_isGroupLikeElem` | exact |
| `Op` (poset opens) | `IsOpen` (Alexandrov / `Topology.IsUpperSet`) | `PosetTopology.Op_iff_isOpen` | exact |

## Wave 3 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Peval` | `(toPoly p).eval` | `BaselVieta.Peval_eq_eval` | exact |
| `nth i p 0` | `(toPoly p).coeff i` | `BaselVieta.coeff_toPoly` | exact |
| `PFR rs` | `∏ (X − C r)` | `BaselVieta.toPoly_PFR` | exact |
| `Eis`, `enorm` | `QuadraticAlgebra ℤ (-1) (-1)`, its norm | `CEisenstein.toQA`, `enorm_eq_norm` | exact |
| `Elt` (BerryKeatingFree) | contains `FreeAlgebra ℂ gen` | `BerryKeatingFree.ofFree` | one-way (injective, not surjective) |
| `Cderiv_fun` | `deriv` | `CDescription.Cderiv_fun_eq_deriv` | exact |
| arc angle reduction | `toIcoMod` | `CCircleBound.arc_reduce_toIcoMod` | exact |
| `ZIdvd` | `∣` on `GaussianInt` | `GaussianGCD.ZIdvd_iff_dvd` | exact |
| Bézout gcd | `EuclideanDomain.gcd`/`gcdA`/`gcdB` | `GaussianGCD.ZI_bezout_mathlib`, `ZI_bezout_associated` | exact, up to units |
| `Sym`/`op`/`val` (INFMonoid) | `NumberTheory.Sym3`, `SignType`, `SignType.castHom` | `INFMonoid.op_eq`, `val_eq_symVal`, `toZMod3` | exact |
| `cgp`, `madd`, `msub` | `=`, `+`, `-` in `ZMod p`, read with `.val` | `CycIndex.cgp_iff`, `madd_eq_val`, `msub_eq_val` | exact (`msub`: b ≤ p) |
| `e i` | `lp.single 2 i 1` / standard `HilbertBasis` | `Ell2Basis.toL2_e`, `stdBasis_apply` | exact |
| `two` | Sierpiński space `Prop` | `FiniteTopology.twoHomeomorphProp` | exact |
| `Delta` | `aeval (X + C X)` into ℤ[X][X] | `HopfPoly.toPoly2_Delta` | exact |
| `Spoly` | `p.comp (-X)` | `HopfPoly.toPoly_Spoly` | exact |
| `constructive_pi` | `Real.pi` | `ConstructivePi.constructive_pi_eq_pi` | exact (Rocq stronger on axioms) |
| `cpi n` | `4·Wₙ·(n+1)/(2n+1)` | `ConstructivePi.cpi_eq_wallis` | exact |
| `improper_integral f` | `∫ x in Ioi 0, F x`, `F` a Lipschitz extension | `ImproperIntegral.improper_integral_eq_integral_Ioi` | exact |
| `series_limit` | `tsum` | `ImproperIntegral.series_limit_eq_tsum` | exact |
| stdlib `cos_approx`/`cos_bound` | `Real.hasSum_cos`; bound on all of ℝ | `IntervalCos.cos_approx_tendsto`, `cos_bound'` | exact |
| `eker a u` | `(max 1 u)^a` | `MellinElem.eker_eq_Rpower` | exact |
| `ImproperCv1 (eker a) (-/(a+1))` | `∫ x in Ioi 1, x^a = -(a+1)⁻¹` | `MellinElem.eker_improper_Ioi` | exact for `a < -1` |
| `logb` | `Real.logb` | `LogBaseChange.logb_coq_eq` | positive arguments |
| `conv` / `qconv` | `(toPoly p * toPoly q).coeff i` | `PolyMonic.conv_eq_coeff_mul` / `QPolyMul.qconv_eq_coeff_mul` | exact |
| `pdivmod` | `/ₘ`, `%ₘ` on ℤ[X] | `PolyDivComp.pdivmod_eq_divByMonic` | exact for monic g, `1 ≤ d` |
| `qdivides` | `∣` in ℚ[X] | `QPolyGcd.qdivides_iff_dvd` | exact |
| `qeuclid` | `EuclideanDomain.gcd` on ℚ[X] | `QPolyGcd.qeuclid_associated_gcd` | up to `Associated`, `qdeg g < fuel` |
| `agree_upto (digits X) (digits Y) (k+1)` | `‖X − Y‖ ≤ p^(−k)` in `ℤ_[p]` | `PadicMetric.agree_digits_succ_iff_norm_le` | exact, p prime |
| `Zopp` | negation on `Zp p` / `ℤ_[p]` | `PadicRingOpp.Zopp_eq_neg`, `zpEquivPadicInt_Zopp` | exact |
| `code ps ks` | `codeN`; `Nat.factorization` | `PrimeFactorizationN.code_natCast`, `codeN_factorization` | exact, distinct primes |
| `primor` | `primorial p_n` | `PrimorialEuler.primor_nth_prime_succ` | when `P = Nat.nth Nat.Prime` |
| `Rls (divisors m) f` | `∑ d ∈ Nat.divisors m, f d` | `RealMobius.Rls_divisors` | exact |
| `heatstep` (LandauerQ) | `heatMatrix *ᵥ ·`, Hermitian | `LandauerQ.heatstep_eq_mulVec` | exact |
| `Riemann_integrable f a b` | ⇐ `ContinuousOn f (Icc a b)`, `a ≤ b` | `RiemannSumGeneral.riemann_integrable_of_continuousOn` | converse direction for continuous `f` (builds the witness) |
| `ord p a` | `orderOf (a : ZMod p)` | `ZmodOrder.ord_eq_orderOf` | `1 ≤ a ≤ p − 1` |
| `Rp`/`Up`/`phi` | `ZMod p` / `(ZMod p)ˣ` / `withZeroUnitsEquiv` | `ZmodMultMonoid.phiEquiv_eq_zmodPrimeEquiv` | exact, p prime |
| per-prime `dconv` | Dirichlet convolution at `p^n` | `VonMangoldt.dconv_eq_mul_apply` | exact |
| `gtermC s n` | `TDLean.Zeta.zetaDiff s n` | `CZetaTerm.gtermC_eq_zetaDiff` | exact, complex `s ≠ 1` |
| `carc c r` | `circleMap c r` | `CWindingCenter.carc_eq_circleMap` | exact |

## Wave 4 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Adj bool`, `aop bool xorb` | `WithZero (Multiplicative (ZMod 2))`, `*` | `AdjBoolINF.phi_eq_adjMulEquiv` | exact |
| `deg_inf` / `deg_fin` (ArakelovDegree) | `log |x|` / `Σ_{p∈T} log (padicNorm p x)` | `ArakelovDegree.deg_inf_eq_log_abs`, `deg_fin_eq_sum_padicNorm` | exact (primes ⊆ T) |
| `econj`; `eunit`, `edvd` | `star`; `IsUnit`, `∣` on `QuadraticAlgebra ℤ (-1) (-1)` | `CEisensteinUnits.toQA_econj`, `eunit_iff_isUnit`, `edvd_iff_dvd` | exact |
| `H` (BerryKeatingH) | `ofFree (ι q·ι p + ι p·ι q)` | `BerryKeatingH.H_eq_ofFree` | exact |
| `e2 rs` | `Multiset.esymm rs 2` | `BaselZeta4.e2_eq_esymm` | exact |
| `zeta2_converges` limit | `π²/6`; `TDLean.Zeta.zetaSeries 2` | `BaselZeta.basel`, `zetaSeries_two` | exact |
| (beyond Rocq) `∑ 1/n⁴` | `π⁴/90`; `TDLean.Zeta.zetaSeries 4` | `BaselZeta4.hasSum_zeta4`, `zetaSeries_four` | exact |
| stdlib `primitive` | `∫ x in a..u, f x` | `CArgPath.primitive_eq_integral` | on `[a,b]` |
| `phfun` (CArgPath) | a continuous lift of `Complex.arg` | `CArgPath.arg_eq_toIocMod_phfun` | on `[a,b]` |
| `CgderivInt a b` | `∫ x in a..b, gderivC s x` | `CFTC.CgderivInt_eq_integral` | `0 < a ≤ b` |
| `d3kb w t` | `−(log t)³ · (t:ℂ)^w` | `CBaseDeriv3.d3kb_eq_cpow` | `t > 0` |
| `diam v0 v1 v2`, `mid a c` | `Metric.diam {v0, v1, v2}`, `midpoint ℝ a c` | `CGoursatGeom.diam_eq_metric_diam`, `mid_eq_midpoint` | exact |
| `Cls l f` | `(l.map f).sum`; `∑ x ∈ l.toFinset, f x` | `CListSum.Cls_eq`, `Cls_eq_finset_sum` | Finset form needs `l.Nodup` |
| Leibniz `Ig`, `Jg` | `HasDerivAt Ig Jg r0` | `CLeibniz.leibniz_hasDerivAt` | under the uniform estimate |
| `psiR x`, `floorN x` | `TDLean.PNT.psi x`, `⌊x⌋₊` | `ChebyshevPsiR.psiR_eq_PNT_psi`, `floorN_eq_natFloor` | exact, every real `x` |
| `bterm s n` | `(s − 1)·TDLean.Zeta.zetaDiff s n` | `CZetaRegular.bterm_eq_zetaDiff` | exact |
| `Bfn s` | `(s − 1)·TDLean.Zeta.zetaCont s` | `CZetaRegular.Bfn_eq` (`Bfn_at1`) | `Re s > 0`, `s ≠ 1` |
| `Fpow s u` | `(u:ℂ)^(−s−1)` | `FusionKernel.Fpow_eq_cpow` | `u > 0` |
| `constructive_sqrt_pi` | `√π = Real.Gamma (1/2)` | `ConstructiveSqrtPi.constructive_sqrt_pi_eq_sqrt_pi`, `_eq_Gamma_half` | exact (Rocq stronger on axioms) |
| `ip f (e i)` | `⟪toL2 f, stdBasis i⟫` | `Ell2Parseval.ip_coord_eq_inner` | exact |
| `GTheta t Ht x` | `gaussPer t x = ∑' n : ℤ, e^{−π(x+n)²t}` | `GaussPeriodTotal.GTheta_spec` | `t > 0`, every `x` |
| `ZIunit` / `ZIassoc` / `ZIirreducible` | `IsUnit` / `Associated` / `Irreducible` (= `Prime`) in `GaussianInt` | `GaussianIrreducible.ZIirreducible_iff_irreducible`, `ZIirreducible_iff_prime` | exact |
| `Harm N` | `(harmonic N : ℝ)` | `HarmonicSum.Harm_eq_harmonic` | exact |
| `Deltam` | `aeval (X * C X)`; mathlib `comul` on `AddMonoidAlgebra ℤ ℕ` | `HopfGrouplike.toPoly2_Deltam`, `Bev_comul` | exact |
| `grouplike` (multiplicative) | `IsGroupLikeElem`; exactly the monomials `X^k` | `HopfGrouplike.grouplike_iff_isGroupLikeElem`, `grouplike_iff_monomial` | exact |
| `op_n`, `val_n` | `List.zipWith op`, `FreeMonoid.lift val` | `INFProduct.val_n_eq_lift` | exact |
| `val_n (map sym_of ks)` | `μ (∏ pᵢ^kᵢ)` | `INFProduct.val_n_moebius` | distinct primes |
| `InvLim` (ChainTower limit) | `ℕ∞` | `InvLimit.orderIsoENat : ℕ∞ ≃o InvLim` | exact |
| `Slh N` | `∑ m ∈ Icc 1 N, log m / m` | `LogHarmonic.Slh_eq_sum` | exact |
| `msum N` | `∑ d ∈ Icc 1 N, Λ d / d` | `MertensVonMangoldt.msum_eq` | exact |
| `Lam_eq_mulog` (Λ = μ * log) | `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt` at `n` | `MuLog.vonMangoldt_eq_sum_moebius_log` | exact, all `n` |
| `HP` for the primes | `n + 2 ≤ Nat.nth Nat.Prime n` | `PrimorialEulerBound.add_two_le_nthPrime` | exact (mathlib's is in banned `PrimeCounting`) |
| `psi p d` | `#{a : orderOf (a : ZMod p) = d}` | `PrimitiveRoot.psi_eq_phi` | `= φ d` for `d ∣ p − 1` |
| `ord p g = p − 1` | `IsPrimitiveRoot (g : ZMod p) (p − 1)` | `PrimitiveRoot.ord_eq_iff_isPrimitiveRoot` | `1 ≤ g ≤ p − 1` |
| `code ps` on smooth numbers | `Equiv` with inverse `Nat.factorization` | `PrimeFactorizationExists.smoothEquiv` | distinct primes |
| `muf (n − i)` | `IncidenceAlgebra.mu R i n` on ℕ | `PosetMobiusFTC.incidence_mu_eq_muf` | `i ≤ n` |
| `mobius_t` | poset Möbius inversion | `PosetMobiusFTC.mobius_t_eq_incidence_mu` | exact |
| `S` (ObserverSwap) | `Matrix.swap`; `LinearEquiv.funCongrLeft` | `ObserverSwap.Smat_mulVec` | exact |
| `qcopr f g` | `IsCoprime (toPoly f) (toPoly g)` in ℚ[X] | `QPolyCoprime.qcopr_iff_isCoprime` | exact |
| `qeval p a = 0` | `X − C a ∣ toPoly p` / `IsRoot` | `QPolyRoot.factor_theorem_iff` | exact |
| common divisors of `Xn1 a`, `Xn1 b` | divisors of `X^gcd − 1` | `Xn1Gcd.dvd_pow_sub_one_gcd_iff` | exact (iff) |
| `Rem N` (SelbergEndgame) | `TDLean.PNT.psi N − N` | `SelbergEndgame.Rem_eq_PNT` | exact |
| `Tlog N − (N ln N − N + ½ ln N)` | `log (Stirling.stirlingSeq N) + ½ log 2` | `StirlingSharp.Tlog_sub_eq_log_stirlingSeq` | exact, `N ≥ 1` |
| horizontal / vertical `seg` path integrals | `∫ x in p..q, f (x + b*I)` / `I • ∫ y in p..q, f (a + y*I)` | `RectWinding.hseg_eq_integral`, `vseg_eq_integral` | `f` continuous along the segment |
| rectangle ∮ dz/z | mathlib rectangle-boundary form `= 2πi` | `RectWinding.rect_winding_boundary` | exact |

## Wave 5 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `e3 rs` | `Multiset.esymm rs 3` | `BaselZeta6.e3_eq_esymm` | exact |
| (beyond Rocq) `∑ 1/n⁶` | `π⁶/945`; `TDLean.Zeta.zetaSeries 6` | `BaselZeta6.hasSum_zeta6`, `zetaSeries_six` | exact |
| `omega0` on `ofFree x` | `FreeAlgebra.algebraMapInv x` (augmentation) | `BerryKeatingRep.omega0_ofFree` | exact |
| `equo`, `erem` | `/`, `%` of `EuclideanDomain (QuadraticAlgebra ℤ (-1) (-1))` | `CEisensteinDiv.toQA_equo`, `toQA_erem` | exact, incl. `d = 0` |
| `Eexp` | `dslope Complex.exp 0` | `CExpEntire.Eexp_eq_expQuot` | exact |
| `g_T`, `g_T'` (CLaplace) | `TDLean.Newman.gT`, `gT'` | `CLaplace.g_T_eq`, `g_T'_eq` | `f` continuous |
| `Im (pathint … Fd/F)` | `phfun b − Complex.arg (F (γ a))` | `CArgPathInt.path_logderiv_phase_arg` | `F (γ a) ≠ 0` |
| `phfun u` under `Re F(γ) > 0` | `Complex.arg (F (γ u))` | `CTurnLock.phfun_eq_arg` | on `[a,b]` |
| off-centre winding `∮ (z − w)⁻¹` | `2πi`; `circleIntegral.integral_sub_inv_of_mem_ball` | `CWindingOffCenter.winding_interior_circleIntegral` | `‖w‖ < R` |
| `prime (Z.of_nat p)` | `Nat.Prime p` | `EuclidPrimes.zprime_natCast_iff` | exact |
| `mult_ind` | multiplicative functions are determined by prime powers | `DirichletPeel.multiplicative_eq_of_prime_powers` | exact |
| `gamma` (EulerMascheroni) | `Real.eulerMascheroniConstant` | `EulerMascheroni.gamma_eq_eulerMascheroniConstant` | exact |
| `Phi n` (Cyclotomic) | `Polynomial.cyclotomic n ℤ` | `Cyclotomic.toPoly_Phi` | exact, every `n` |
| `d2gtermC s n` | `deriv (deriv (TDLean.Zeta.zetaDiff · n)) s` | `CZetaTerm2.d2gtermC_eq_deriv_deriv_zetaDiff` | `s ≠ 1` |
| ζ term at `s = 1` | `zetaDiff 1 n = ell n`; `zetaDiffSum 1 = γ` | `CZetaRegular3.zetaDiff_one`, `zetaDiffSum_one_eq_eulerMascheroni` | exact (Rocq's `gtermC 1 n ≠ ell n`) |
| `recon f N` | partial sum in `stdBasis`; `→ toL2 f` in `lp _ 2` | `Ell2Reconstruct.toL2_recon`, `recon_tendsto` | exact |
| `vm_trace N` | `TDLean.PNT.psi N` | `Ell2VonMangoldt.vm_trace_eq_PNT_psi` | exact |
| `Dmul (z s)` | `zetaOp s : ℓ² →L[ℝ] ℓ²`, self-adjoint, `‖·‖ ≤ 1` | `Ell2Zeta.zetaOp_isSelfAdjoint` | `s ≥ 0` |
| `dzeta s N`, `dvmzeta s N` limits | `zetaSeries s`, `−ζ'/ζ` | `Ell2Zeta.dzeta_tendsto`, `dvmzeta_tendsto` | real `s > 1` |
| `Zfactor (map (p ↦ 1/p²) ps)` | `∏ (1 − p^{−2})⁻¹ ≤ π²/6` | `EulerProductZetaBound.euler_factor_le_pi_sq_div_six` | distinct primes |
| `piR`, `GammaHalf` (FEResidue) | `π`, `√π = Real.Gamma (1/2)` | `FEResidue.piR_eq_pi`, `GammaHalf_eq_Gamma_half` | exact |
| (beyond Rocq) residue of Λ at 1 | `(s − 1)·TDLean.FE.completedZeta s → 1` | `FEResidue.completedZeta_residue_one` | exact |
| `period_integral` | `∫_{−(M+1)}^{M+1} sg = ∫_0^1 gTheta_partial · cos` | `GaussPeriodInt.period_integral_integral` | every `t` |
| `ImproperCv exp_sq (√π/2)` | `∫ x in Ioi 0, e^{−x²} = √π/2` | `GaussValue.gauss_improper_eq_integral_Ioi` | exact |
| `ZIprod l`; `factor_exists` (+ uniqueness) | list product; `UniqueFactorizationMonoid GaussianInt` | `GaussianFactorization.factor_exists_gaussianInt`, `factor_unique` | up to associates |
| `stepQ` (Landauer, over ℝ) | `heatMatrix *ᵥ ·`, Hermitian | `Landauer.stepQ_eq_mulVec` | exact |
| `vp p m` | `multiplicity p m`; `padicValInt p m` | `PadicValuation.vp_eq_padicValInt` | `p ≥ 2`, `m > 0` |
| `peel ps m` | `ps.map m.natAbs.factorization` | `PadicValuation.peel_eq_factorization` | distinct primes |
| `fabs ps ks` | `∏ padicNorm p (codeN qs ks)` | `ProductFormulaQ.fabs_eq_prod_padicNorm` | natural primes |
| `Z2`, `M2` | `∑ y ∈ Iic (m,n)`; `IncidenceAlgebra.mu ℚ` on `ℕ × ℕ` | `ProductFTC.M2_eq_incidence_mu` | exact |
| `EP` at the primes | `∏_{p < p_n} (1 − p⁻²)⁻¹ → π²/6` | `PrimorialZeta.EP_nthPrime_tendsto` | exact |
| stdlib `RiemannInt_P24` (Chasles) | `Riemann_integrable_chasles` | `PsiRIntegrable.Riemann_integrable_chasles` | `a ≤ b ≤ c` |
| `tint t` | `(TDLean.PNT.psi t − t)/(t·t)`; `RiemannInt = ∫` | `PsiRIntegrable.tint_RiemannInt_eq` | `0 < a ≤ b` |
| `cell_contrib N K` | sum `= ∫₀^{log M} ψ(eᵗ) K` | `PiecewiseTransform.transform_eq_sum_cell_contrib` | `K` continuous |
| `Cintf_series` | `HasSum (∫ f n) (∫ S)` | `PerronSeriesInt.Cintf_series_hasSum` | M-test hypotheses |
| `poly_roots_eval` | `toPoly p = 0` | `QPolyPIT.poly_roots_toPoly_eq_zero` | exact |
| `Lam2 n` (Selberg) | `(Λ.pmul log + Λ * Λ) n` | `SelbergSymmetry.Lam2_eq_arith` | exact |
| `selberg_symmetry` | `Λ.pmul log + Λ * Λ = μ * log.pmul log` | `SelbergSymmetry.selberg_symmetry_arith` | pointwise identity; no summatory formula |
| `Σ_{n≤N} Lam2 n` | `Σ Λ(n) log n + Σ_{d≤N} Λ(d)·TDLean.PNT.psi(N/d)` | `SelbergSymmetry.sum_Lam2_eq_psi` | exact |
| `sum2 n` | `∃ z : GaussianInt, n = z.norm` | `SumTwoSquares.sum2_iff_gaussianInt_norm` | exact |
| `∃ x, (x·x + 1) mod p = 0` | `IsSquare (−1 : ZMod p)` ↔ `p % 4 ≠ 3` | `SumTwoSquares.neg1_QR_iff` | `p` prime |
| `dclose`; `zeta_t`/`mobius_t` | `ClosureOperator`, `upperClosure`; `(ℕ → ℚ) ≃ₗ[ℚ] (ℕ → ℚ)` | `ZetaClosureBridge.dcloseOp`, `zetaEquiv` | exact |
| `htermC s n` | `∑ = zetaCont s − 1/(s−1) − 1/2` (2nd-order Euler–Maclaurin) | `ZetaTrap.htermC_hasSum_zetaCont` | `Re s > 0`, `s ≠ 1` |
| `expg` | `Multiplicative (ZMod (p−1)) ≃* (ZMod p)ˣ` | `ZmodUnitsCyclic.expgEquiv` | `p` prime, `g` primitive |

## Wave 6 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `/ fabs (primes_upto B) ks` | `(∏_{p ≤ B} padicNorm p n)⁻¹ = n` | `ArchimedeanTower.archimedean_padicNorm` | `0 < n ≤ B` |
| `newton pts f` | `Lagrange.interpolate pts.toFinset id f` | `BandlimitedInterp.toPoly_newton` | `pts.Nodup` |
| `e4 rs` | `Multiset.esymm rs 4` | `BaselZeta8.e4_eq_esymm` | exact |
| (beyond Rocq) `∑ 1/n⁸` | `π⁸/9450`; `TDLean.Zeta.zetaSeries 8` | `BaselZeta8.zetaSeries_eight` | exact |
| `Cpow_diff_bound`, `Cinv_pow_diff_bound` | `LipschitzOnWith` on a ball / annulus | `CCauchyCont.lipschitzOnWith_pow`, `lipschitzOnWith_inv_pow` | exact |
| `Cintf (Kwn g R n w)` | `∮ z in C(0,R), g z * ((z − w)^n)⁻¹` | `CCauchyAnalytic.Kwn_integral_eq` | `‖w‖ < R` |
| `cauchy_type_holo_gen` | `HasDerivAt (w ↦ ∮ g/(z−w)ⁿ) (n ∮ g/(z−w₀)^{n+1}) w₀` | `CCauchyAnalytic.hasDerivAt_circleIntegral` | `g` continuous; clamp unnecessary |
| `coeff_recur` | `∮ g/z^{n+1} = 2πi/n! · iteratedDeriv n g 0` | `CDerivCoeff.coeff_eq_iteratedDeriv` | `g` entire |
| `Bez z d` (ℤ[ω]); `eirred π` | `EuclideanDomain.gcd`; `Irreducible` ↔ `Prime` | `CEisensteinGcd.Bez_associated_gcd`, `eirred_iff_prime` | up to units |
| `vexp (a·b)`, coprime `a, b ≥ 2` | `Λ (a·b) = 0` | `DirichletVexpCoprime.vonMangoldt_mul_coprime` | exact |
| `CintfD f a b prRe prIm` | `∫ x in a..b, f x` | `CIntegralD.CintfD_eq` | every witness, no continuity |
| `step_transform J K` | `∫₀^{log(J+2)} ψ(eᵗ) K(t) dt` | `CellAdditivity.step_transform_eq_integral` | `K` continuous |
| `dgtermC s n` | `deriv (TDLean.Zeta.zetaDiff · n) s` | `CZetaDeriv2.deriv_zetaDiff_eq_dgtermC` | `s ≠ 1` |
| limit of `d2gtermC_cv` | `ζ'' = 2/(s−1)³ + ∑ d2gtermC` | `CZetaDeriv4.deriv_deriv_zetaCont` | `Re s > 0`, `s ≠ 1` |
| `G_limit` | `ζ(s) − 1/(s−1) → γ` | `CZetaRegular5.zetaCont_sub_pole_tendsto` | exact |
| `crea p`, `anni p` | linear isometry `creaL` and its adjoint (not the CCR) | `Ell2Fock.anniL_eq_adjoint`, `not_ccr` | `p ≥ 1` |
| `vp p n` | `n.factorization p` | `Ell2Fock.vp_eq_factorization` | `p` prime |
| `Dmul (WLam σ)` | `mvmOp σ`, self-adjoint, positive, `‖·‖ ≤ 1/σ` | `Ell2MellinVM.mvmOp_isPositive` | `σ > 0` |
| nonzero eigenvalues of `Dmul Lam` | `{log p : p prime}` | `Ell2Primes.vmPointSpectrum_nonzero` | maximal domain |
| `legendre p a` | `legendreSym p a` | `LegendreSymbol.legendre_eq_legendreSym` | odd prime `p`, every `a` |
| spectrum of `Dmul a` | `spectrum ℝ (DmulL a M Ha) = closure (range a)` | `Ell2Spectral.spectrum_DmulL` | exact (beyond Rocq) |
| `diag_trace (z s) N` limit | `(zetaSeries s).re`; converges ↔ `1 < s` | `Ell2ZetaConverge.zeta_partition_converges_iff` | real `s` |
| `euler_product_zeta2` limit | `π²/6` | `EulerProductZeta.euler_product_zeta2_pi` | exact |
| (beyond Rocq) `∏ (1 − p^{−s})⁻¹` | `≤ Re zetaSeries s` | `EulerReindexR.euler_factor_le_zetaSeries` | `s > 1`, distinct primes |
| `ImproperCvR exp_sq √π` | `∫ x : ℝ, e^{−x²} = √π` | `GaussFull.gauss_R_eq_integral` | exact |
| `gamma_bounds` | `γ ∈ [0.5765495, 0.5774830]` | `GammaConst.eulerMascheroniConstant_bounds` | exact |
| `Psiform N` | `ψ(N) log N + Σ_{d≤N} Λ(d) ψ(N/d)` (`TDLean.PNT.psi`) | `SelbergRForm.Psiform_eq_PNT` | exact |
| `Psiform N` vs `Σ Lam2` | `Σ_{n≤N} Lam2 n + Σ Λ(n) log(N/n)`, gap in `[0, Kup·N]` | `SelbergRForm.Psiform_eq_sum_Lam2`, `sum_vonMangoldt_log_div_le` | exact |
| Selberg's summatory formula | `SelbergRForm.SelbergSummatory` (↔ ψ-form, `selberg_forms_iff`) | **proved**: `SumLogSq.selberg_symmetry_formula` (wave 7) | exact; not in Rocq |
| `∫_a^b tint` | `∫_{log a}^{log b} TDLean.PNT.fNewman` | `TauberianBlock.tint_integral_eq_fNewman` | `0 < a ≤ b` |
| `mu2 a b`; `M2 (Lsum …)` | `μ(p^a q^b)`; `Λ(p^i q^j)` via the incidence μ of `ℕ × ℕ` | `ProductMobius.mu2_eq_moebius`, `vonMangoldt_eq_M2` | distinct primes |
| `compW p` | ring hom `lim ZMod (n!) →+* ℤ_[p]` | `ProfiniteBridge.zhatToPadic` | `p` prime |
| `Phi p` on `InvLim ≃o ℕ∞` | `k ↦ p^k`, `⊤ ↦ 0` in `ℤ_[p]` | `ProfiniteBridge.padic_Phi_coe`, `padic_Phi_top` | `p` prime |
| CRT split of `code (p::ps) (k::ks)` | `ZMod n ≃+* ZMod (p^k) × ZMod m`; `#ZMod (p^k) = |n|_p⁻¹` | `LocalGlobalCompat.crtLocal`, `card_local_eq_inv_padicNorm` | natural primes |
| `SWl (primorial_primes k) n ≠ 0` | `Nat.Coprime (primorial p_k) n` | `PrimorialWaveSieve.SW_nonzero_iff_coprime_primorial` | exact |

## Wave 7 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| (beyond Rocq) `∑ 1/n¹⁰` | `π¹⁰/93555`; `TDLean.Zeta.zetaSeries 10` | `BaselZeta10.zetaSeries_ten` | exact |
| `clampw R w₀` | `LipschitzWith 1` (Rocq states 2) | `CClampCont.clampw_lipschitzWith_one` | `0 < R` |
| `coeff_recur_D` | `∮ g/z^{n+1} = 2πi/n! · iteratedDeriv n g 0` | `CDerivCoeffDom.coeff_eq_iteratedDeriv_D` | `g` differentiable on a ball |
| (beyond Rocq) rational primes in ℤ[ω] | `Prime (p : ℤ[ω]) ↔ p % 3 = 2`; `(∃ π, norm π = p) ↔ p % 3 ≠ 2` | `CEisensteinSplit.prime_natCast_iff`, `exists_norm_eq_iff` | `p` prime |
| `exists_factorization` (ℤ[ω]) | `WfDvdMonoid` factorization; uniqueness by `factors_unique` | `CEisensteinUFD.factorization_unique` | exact |
| `Chyperbola_swap` | `Icc`/`Nat.divisors` sums; `ArithmeticFunction ℂ` convolution | `CHyperbolaSwap.Chyperbola_swap_dirichlet` | exact |
| `CintfD` linearity | `intervalIntegral.integral_add/_sub/_const_mul` | `CIntegralDLin.CintfD_add`, `CintfD_cmul_l` | no `a ≤ b` |
| limit of `dgtermC_cv` | `ζ' = −1/(s−1)² + ∑ dgtermC` | `CZetaDeriv3.deriv_zetaCont` | `Re s > 0`, `s ≠ 1` |
| `d3gtermC s n` | `deriv³ (TDLean.Zeta.zetaDiff · n) s` | `CZetaDeriv5.deriv3_zetaDiff_eq_d3gtermC` | `s ≠ 1` |
| heat trace `Σ e^{−b log n}` limit | `Re zetaSeries b`; converges ↔ `1 < b` | `Ell2Partition.partition_function_converges_iff` | real `b` |
| `zeta_cont s` (Ell2ZetaCont) | `TDLean.Zeta.zetaCont s` | `Ell2ZetaCont.zeta_cont_eq_zetaCont` | real `s ≠ 1` |
| `mu` (Gauss's lemma); `legendre_gauss` | the count in `ZMod.gauss_lemma` | `GaussLemma.mu_eq_card`, `legendre_gauss_of_mathlib` | odd prime, `p ∤ a` |
| `ord q (a mod q)` | `orderOf (a : ZMod q)` | `OrderPrimeMod.ord_mod_eq_orderOf` | `q` prime, `q ∤ a` |
| `leg_sym p a` | `legendreSign p : ZMod p →*₀ SignType` (`sign ∘ quadraticChar`) | `LegendreMonoidHom.mulEquiv_leg_sym` | odd prime, every `a` |
| `reciprocity_count` | `ZMod.sum_mul_div_add_sum_mul_div_eq_mul` | `ReciprocityCount.reciprocity_count_mathlib` | exact |
| (beyond Rocq) Eisenstein + reciprocity from the count | `legendre p q = (−1)^{fsum p q}` | `ReciprocityCount.reciprocity_via_count` | distinct odd primes |
| `conv_swap` | `Σ μ(d)/d · Ginv g (N/d) = Σ (μ * g)(n)/n` | `MobiusMertens.conv_swap_arith` | exact |
| `mob_mertens_one` | `Σ μ(d)/d · harmonic ⌊N/d⌋ = 1` (identity; no bounds) | `MobiusMertens.sum_moebius_div_mul_harmonic` | `N ≥ 1` |
| `qderiv` | `Polynomial.derivative` on ℚ[X] | `QPolyDeriv.toPoly_qderiv` | exact |
| `embZp p z` | `(z : ℤ_[p])` | `ProfiniteLimits.zpEquivPadicInt_embZp` | `p` prime |
| `PrimInf` | a subsingleton (`⊤`, `0` in every `ℤ_[p]`) | `PrimorialInfinity.PrimInf.eq_primorial_infinity` | exact |
| `Slog2 N` swapped | `Σ_{d≤N} Lam2 d · ⌊N/d⌋` | `Slog2Swap.Slog2_swap_sum` | exact |
| `Alsq` bracket | `Σ_{m≤y} log² m = y log²y − 2y log y + 2y + E`, `E ∈ [−2, log²y − 2]` | `SumLogSq.Slog2_bracket` | `y ≥ 1` |
| (beyond Rocq) Möbius sums | `|Σμ(d)/d| ≤ 2`, `|Σμ(d)/d·log(N/d)| ≤ 7`, `Σμ(d)/d·log²(N/d) = 2 log N + O(1)` | `SumLogSq.abs_sum_moebius_div_le`, `abs_sum_moebius_log_le`, `sum_moebius_logsq_asymp` | `N ≥ 1` |
| (beyond Rocq) Selberg's formula | `SelbergRForm.SelbergSummatory`, ψ-form, R-form bound | `SumLogSq.selberg_symmetry_formula`, `selberg_psi_form`, `selberg_R_form_bound` | exact |
| `sum2 n` (full) | `0 ≤ n ∧ ∀ q ≡ 3 (4), Even (v_q n)`; `Nat.eq_sq_add_sq_iff` | `SumTwoSquaresConverse.sum2_iff` | exact |
| `roots_wave p j` | `Σ_{k : ZMod p} (w_p^j)^k = p·[p ∣ j]` | `WaveSieveSpectral.roots_wave_eq_sum_zmod` | `p ≥ 1` |

## Wave 8 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `recon n B` | `(∏_{p≤B} padicNorm p n)⁻¹ = n` | `ArchimedeanConcrete.recon_eq_prod_padicNorm`, `recon_eq` | `0 < n ≤ B` |
| (beyond Rocq) `∑ 1/n¹²` | `691π¹²/638512875`; `TDLean.Zeta.zetaSeries 12` | `BaselZeta12.zetaSeries_twelve` | exact |
| `d3sGC` base derivative | `−(log t)³ t^{−s}` | `CD3sGCKnot.d3sGC_hasDerivAt_cpow` | `t > 0`, `s ≠ 1` |
| `econg π a b` | equality in `ℤ[ω] ⧸ (π)` | `CEisensteinResidue.econg_iff_mk` | exact |
| residue field at a split prime | `ZMod p ≃+* ℤ[ω] ⧸ (π)` | `CEisensteinResidue.residueEquiv` | `N(π) = p` prime |
| `eassoc`; `aperm` | `Associated`; `Multiset.Rel Associated` | `CEisensteinUnique.eassoc_iff_associated`, `aperm_iff_rel` | exact |
| Cauchy-power integral, Lipschitz in the pole | `LipschitzOnWith` of `p ↦ ∮ g/(z−p)^{m+1}` | `CFEChainCont.pole_lipschitzOnWith` | `ρ < R`, sharp constant |
| `goursat` (`Hhol`) | `Differentiable ℂ h → tri_int h = 0`; rectangles; star-shaped regions | `CGoursat.goursat_of_differentiable`, `goursat_rect`, `goursat_starAboutZero` | exact |
| `zetaC s` | `TDLean.Zeta.zetaCont s` | `CZeta.zetaC_eq_zetaCont` | `Re s > 0`, `s ≠ 1` |
| `dirichlet_1_mod_4` | `Nat.exists_prime_gt_modEq_one`; `{q prime : q % 4 = 1}` infinite | `DirichletMod4.infinite_primes_one_mod_four` | exact |
| `Tsum` (Eisenstein); `legendre_eisenstein` | `ReciprocityCount.fsum`; `ZMod.eisenstein_lemma` | `EisensteinLemma.Tsum_eq_fsum`, `legendre_eisenstein_mathlib` | odd `a` necessary |
| Gaussian cosine transform `F` | `∫ e^{−πx²} cos(2πxξ) = e^{−πξ²}`; `𝓕 exp_pi = exp_pi` | `GaussFourier.cosine_transform_exp_pi`, `fourier_exp_pi` | exact (closes Rocq's open step) |
| parameter-Leibniz | `HasDerivAt (v ↦ ∫ x in a..b, phi v x)` | `LeibnizInterval.leibniz_eventually` | local bound |
| `jacobi ps a` | `jacobiSym a (∏ ps)`; `jacobiHom : ℕ →* SignType` | `JacobiMonoidHom.jacobi_val_eq_jacobiSym` | odd primes |
| `euler_subtrace` limit | `Σ_k ⟪Z_s b_{p^k}, b_{p^k}⟫ = (1 − p^{−s})⁻¹` | `Ell2Euler.hasSum_inner_zetaOp_prime_powers` | `p ≥ 2`, `s > 0` |
| `euler_product_zeta` limit (general `s`) | `Re zetaSeries s`; mathlib `eulerProduct_completely_multiplicative` | `EulerProductZetaCont.euler_product_zetaSeries` | real `s > 1` |
| `Dop` (Ell2SpectralTriple) | `diag (log n)`, unbounded; `[D, crea p] = log p · crea p` | `Ell2SpectralTriple.Dop_crea_commutator`, `Dop_unbounded` | not a spectral triple |
| `emb p` | `(IntPoly.toPoly p).map (Int.castRingHom ℚ)`, injective | `QPolyEmbed.toPoly_emb` | exact |
| `qsqfree M` | `Squarefree (toPoly M)` ↔ `Separable` | `QPolySqfree.qsqfree_iff_squarefree`, `qsqfree_iff_separable` | exact |
| `q3even n` | `∀ q ≡ 3 (4) prime, Even (padicValInt q n)` | `TwoSquaresFull.q3even_iff_padicValInt` | `n ≠ 0` |
| `two_squares_iff` | `Nat.eq_sq_add_sq_iff` | `TwoSquaresFull.two_squares_iff_of_nonneg` | `0 ≤ n` (fails at `−1`) |
| `mu_conv_g`; `Wsum_eval` | `μ * 2(log − ζ) = 2(Λ − 1)`; `= 2 Σ Λ(n)/n − 2` | `WsumEval.moebius_mul_gArith`, `Wsum_eval_arith` | `N ≥ 1` |

## Wave 9 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| (beyond Rocq) `∑ 1/n¹⁴` | `2π¹⁴/18243225`; `TDLean.Zeta.zetaSeries 14` | `BaselZeta14.zetaSeries_fourteen` | exact |
| `cterm s n`; `zetaC_eq_dirichlet` | `1/(n+1)^s`, `HasSum` to `zetaSeries s` / `zetaC s` | `CDirichlet.hasSum_cterm_zetaSeries`, `zetaC_hasSum_dirichlet` | `Re s > 1` |
| cubic residue symbol | `cubicSymbol : (ℤ[ω]⧸(π))ˣ →* rootsOfUnity 3`; `μ₃ = {1, ω, ω²}` | `CEisensteinFermat.cubicSymbol_value` | `3 ∣ p − 1` |
| `primary z` | `∃! u : ℤ[ω]ˣ, primary (x·u)` | `CEisensteinPrimary.existsUnique_unit_primary` | `¬ 3 ∣ N x` |
| `InTri v0 v1 v2` | `convexHull ℝ {v0, v1, v2}` | `CGoursatConv.InTri_iff_mem_convexHull` | exact |
| `tri_int_conv` (closed-triangle Goursat) | differentiable on the hull ⇒ `tri_int h = 0` | `CGoursatConv.tri_int_eq_zero_of_convexHull` | `sarea ≠ 0` unnecessary |
| `Prim F z0` | `chordIntegral F z0`; `Complex.IsExactOn F univ` | `CPrimitive.Prim_eq_chordIntegral`, `isExactOn_univ_Prim` | `F` entire |
| `zetaC_holo` derivative `D` | `deriv zetaCont z = −1/(z−1)² + ∑' dgtermC z n` | `CZetaHolo.zetaCont_hasDerivAt` | `Re z > 0`, `z ≠ 1` |
| `d3gtermC` | `Summable (deriv³ (zetaDiff · n) s)` | `CZetaTerm3.summable_deriv3_zetaDiff` | `Re s > 0`, `s ≠ 1` |
| `rect_cauchy` | mathlib rectangle-boundary equation; any quadrilateral | `CauchyRectangle.rect_cauchy_boundary` | `h` entire |
| `sym χ` | `DmulL χ 1`, self-adjoint, spectrum `closure (range χ)`; not invertible in general | `Ell2Symmetry.spectrum_symL`, `sym_not_injective_example` | `|χ| ≤ 1` |
| twisted trace limit | `∑' n, χ n · n^{−b}` | `Ell2Symmetry.twisted_partition_tendsto_tsum` | `b > 1` |
| `sincderiv w` | `deriv Real.sinc w` (not in mathlib) | `FourierSincC1.sincderiv_eq_deriv`, `contDiff_one_real_sinc` | exact |
| `g_deriv ξ` | `−2πξ e^{−πξ²}`, derivative of the Gaussian cosine transform | `GaussDerivValue.g_deriv_eq`, `hasDerivAt_cosine_transform` | exact (closes Rocq's Phase 3) |
| `GTheta1 x` | `deriv (GTheta t)`; `Σ_{n∈ℤ} −2πt(x+n) e^{−π(x+n)²t}` | `GaussPeriodDeriv.deriv_GTheta`, `hasSum_GTheta1_int` | `t > 0` |
| stdlib `CVU fn f x r` | `TendstoUniformlyOn fn f atTop (ball x r)` | `GaussPeriodDeriv.gTheta_deriv_tendstoUniformlyOn` | exact |
| `F_transform ξ` (cosine transform, not theta) | `∫ e^{−πx²} cos(2πxξ) = e^{−πξ²}` | `GaussTransform.F_transform_eq` | exact |
| rational primes in ℤ[i] | `Prime (p : ℤ[i]) ↔ p % 4 = 3`; `(∃ π, N π = p) ↔ p % 4 ≠ 3` | `GaussianPrimes.prime_natCast_iff`, `exists_norm_eq_iff` | `p` prime |
| `PrimeLogSum` limit | `Σ_p −log(1 − p⁻²) = 2 log π − log 2 − log 3` | `LnPiPrimes.hasSum_plog` | exact |
| `qdiv_gcd` | `(g ∣ X^i−1 ∧ g ∣ X^j−1) ↔ g ∣ X^gcd − 1` in ℚ[X] | `QPolyTransfer.qdiv_gcd_iff` | exact |
| `qprod l` | `(l.map (cyclotomic · ℚ)).prod` | `QProd.toPoly_qprod` | exact |
| `quadratic_reciprocity` (Rocq route, complete) | `legendreSym.quadratic_reciprocity` | `QuadraticReciprocity.quadratic_reciprocity_legendreSym` | distinct odd primes |
| `legendre p (p−1)`, `legendre p 2` | `ZMod.χ₄ p`, `ZMod.χ₈ p` | `QuadraticReciprocity.first_supplement_chi4`, `second_supplement_chi8` | odd prime |
| `r2 n` | `Nat.card {z : GaussianInt // z.norm = n}`; Jacobi's formula in wave 10 | `R2Count.r2_eq_card_gaussianInt` | exact |
| `Hsum s` | `zetaCont s − 1/(s−1) − 1/2` | `ZetaEM.Hsum_eq` | `Re s > 0`, `s ≠ 1` |
| truncated trapezoid ζ | error `≤ |s||s+1| N^{−σ−1}/(12(σ+1))` | `ZetaEM.zetaCont_trapezoid_error_sharp` | `N ≥ 1` |
| `zetaC_bound` | `‖zetaCont s‖ ≤ 1/|s−1| + |s|(1 + 1/Re s)` | `ZetaStripBound.norm_zetaCont_le_sharp` | `Re s > 0`, `s ≠ 1` |

## Wave 10 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| (beyond Rocq) `∑ 1/n¹⁶` | `3617π¹⁶/325641566250`; `TDLean.Zeta.zetaSeries 16` | `BaselZeta16.zetaSeries_sixteen` | exact |
| (beyond Rocq) ζ'' as a derivative | `HasDerivAt (deriv zetaCont) (2/(z−1)³ + ∑' d2gtermC z n) z` | `CZetaHolo2.deriv_zetaCont_hasDerivAt` | `Re z > 0`, `z ≠ 1` |
| `Convex U`, `Open U`; `PrimC` | `Convex ℝ U`, `IsOpen U`; `Complex.IsExactOn F U` | `CPrimConv.Convex_iff`, `Open_iff`, `isExactOn_PrimC` | `U` open convex |
| `cauchy_integral_formula` | `∮ F z · z⁻¹ = 2πi F 0`; `DiffContOnCl.circleIntegral_sub_inv_smul` | `CCauchyFormula.cauchy_integral_formula_circleIntegral` | `F` entire |
| `cuberoot z`; `cubic_symbol_mul` | `z³ = 1`; `map_mul` of `cubicSymbol` | `CEisensteinCubicMul.cuberoot_iff_pow_three`, `cubicSymbol_mul` | exact |
| `elam = 1 − ω`; `three_factor` | `Prime (1 − ω)`; `(3) = (1 − ω)²` as ideals | `CEisensteinRamified.elam_prime`, `span_three_eq` | exact |
| `Sfun n` | `∑ d ∈ n.divisors, χ₄ d` | `JacobiRHS.Sfun_eq_sum` | exact |
| (beyond Rocq) Jacobi's formula | `r₂(n) = 4 ∑_{d ∣ n} χ₄(d)` | `JacobiRHS.jacobi_two_squares`, `r2_eq_four_mul_Sfun` | theorem, `n ≥ 1` |
| `r2 n` | `(normSet n).ncard`, `normSet n = {z : GaussianInt | z.norm = n}` | `GaussianNormCount.r2_eq_ncard_normSet` | exact |
| `chi4` | `ZMod.χ₄` | `JacobiRHS.chi4_eq_χ₄`, `Ell2Chi4.chi4_eq_χ₄` | exact |
| `GTheta2`; "Θ_t is C²" | `ℤ`-sum; `ContDiff ℝ 2 (GTheta t)` | `GaussPeriodDeriv2.hasSum_GTheta2_int`, `contDiff_GTheta_two` | stronger than Rocq |
| `zF` (ZetaFn) | `inDomSet.indicator TDLean.Zeta.zetaCont` | `ZetaFn.zF_eq_indicator` | exact (`zF 1 = 0`) |
| `HolomorphicOn zF inDom` | `DifferentiableOn ℂ zF {s | 0 < s.re ∧ s ≠ 1}` | `ZetaFn.zF_differentiableOn` | exact |
| `zeta_residue_bound` | `‖(s−1)ζ(s) − 1‖ ≤ 2‖s−1‖`; the sharp slope is γ | `ZetaResidue.zetaCont_residue_bound`, `residue_slope_tendsto` | `‖s−1‖ ≤ 1/2` |
| `qprod_dvd` | `Finset.prod_dvd_of_coprime`; coprimality automatic | `QPolyProdDvd.qprod_dvd'` | `NoDup` necessary |

## Wave 11 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| (beyond Rocq) `∑ 1/n¹⁸` | `43867π¹⁸/38979295480125`; `TDLean.Zeta.zetaSeries 18` | `BaselZeta18.zetaSeries_eighteen` | exact |
| `TruncDisk R δ` | `TDLean.Newman.truncDisk R δ` | `CTruncDisk.TruncDisk_eq` | exact |
| `Cderiv0_const` | `HasDerivAt H 0` on convex `U` ⇒ constant | `CDerivConst.Cderiv0_const_mathlib` | exact |
| `PrimE` (exceptional point) | `Complex.IsExactOn G V` | `CGoursatExcept.isExactOn_PrimE` | `V` open convex, `G` differentiable off one point |
| χ_π(ω) (first supplement) | `cubicSymbol (omUnit π) = ω̄^{((p−1)/3) mod 3}` | `CEisensteinCubicSupp.cubicSymbol_omega` | `3 ∣ p − 1` |
| `BfnT s` | `CZetaRegular.Breg s`; `HasDerivAt BfnT γ 1` | `CZetaRegular6.BfnT_eq_Breg`, `BfnT_deriv1` | `Re s > 0` |
| `multiplicative f` | `(toAF f).IsMultiplicative` | `DirichletMult.multiplicative_iff_isMultiplicative` | exact |
| `Dprod n` | `∏ d ∈ n.properDivisors, cyclotomic d ℤ` | `CyclotomicProd.toPoly_Dprod` | exact |
| stdlib `derivable_pt_lim_CVU` | `hasDerivAt_of_tendstoUniformly` | `GaussLeibnizCVU.fourier_deriv_via_uniform` | exact |
| `decomp_p2`, `decomp_p3` | `Associated (piTwo ^ k) z`; `Associated (p ^ j) z` | `R2PrimePower.norm_eq_two_pow_iff_associated`, `norm_eq_p3_pow_iff_associated` | exact (↔) |
| `zDF`; `zD2` | `inDomSet.indicator (deriv zetaCont)`; `deriv (deriv zetaCont)` | `ZetaDeriv.zDF_eq_indicator`, `zD2_eq_deriv_deriv` | exact |
| `Bfn1` | `(s − 1)·zetaCont s`; holomorphic on `Re s > −1` (beyond Rocq) | `ZetaEMExt.Bfn1_eq_zetaCont`, `Bfn1_differentiableOn` | exact |
| `zeta_log_bound` | `‖zetaCont s‖ ≤ log|Im s| + 10` on `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2` | `ZetaLogBound.zetaCont_log_bound` | exact |
| `taun`; ζ(2)² series | `σ 0`; `∑ σ₀(n)/n² = ζ(2)²` | `ZetaSquareConstructive.taun_eq_sigma`, `hasSum_sigma_zero_div_sq` | exact (Rocq constructive: stronger on axioms) |

## Wave 12 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| (beyond Rocq) `∑ 1/n²⁰` | `174611π²⁰/1531329465290625`; `TDLean.Zeta.zetaSeries 20` | `BaselZeta20.zetaSeries_twenty` | exact |
| `∀ z, ∃ d, is_Cderiv F z d` | `Differentiable ℂ F` | `CHoloCcontC.forall_hasDerivAt_iff_differentiable` | exact |
| primitive on a disk | `Complex.IsExactOn F (ball 0 R)` | `CPrimitiveDisk.primitive_on_disk_mathlib` | exact |
| Cauchy formula at an interior point | `DiffContOnCl.circleIntegral_sub_inv_smul` | `CCauchyInterior.cauchy_interior_circleIntegral` | exact |
| `chiv p π α` | `cubicSymbol` (executable; kernel-checked examples) | `CEisensteinCubicFun.chiv_eq_cubicSymbol` | `π ∤ α` |
| Euler's criterion for cubes | `ker cubicSymbol` = cubes | `CEisensteinCubicConv.cubicSymbol_eq_one_iff` | exact |
| `trunc_cauchy` (conditional) | `TDLean.Newman.trunc_cauchy` (unconditional) | `CTruncCauchy.trunc_cauchy_unconditional` | Lean form stronger |
| `dsigmak k`, `dsigma`, `dtau` | `σ k`, `σ 1`, `σ 0 = #divisors` | `DirichletDivisor.dsigmak_eq_sigma`, `dtau_eq_card_divisors` | exact |
| `mu_abs_le_1` | `abs_moebius_le_one` (pointwise only; sum bounds are in `SumLogSq`) | `MobiusBound.mu_abs_le_1`, `moebius_sum_bounds` | exact |
| `req N a b`; `zeta` | equality in `AdjoinRoot (cyclotomic N ℚ)`; its root is a primitive `N`-th root | `QPolyQuot.req_iff_mk_eq`, `isPrimitiveRoot_root` | `N ≥ 1` |
| `decomp_p1` | `N z = p^k ↔ ∃ i ≤ k, Associated (π^i π̄^{k−i}) z` | `R2PrimePowerSplit.norm_eq_p1_pow_iff_associated` | `π` prime of norm `p` |
| `had` (FourierHadamard) | `dslope (ftil t) 0`, `ContDiff ℝ 1` | `FourierHadamard.had_eq_dslope`, `contDiff_had` | `t > 0` |
| `ln_le_pow` | `log u ≤ u^d/(d e)`, sharp (sharpens `Real.log_le_rpow_div` by `e`) | `RPowerLogTail.ln_le_pow`, `ln_le_pow_eq` | `d > 0`, `u ≥ 1` |
| `zeta_deriv_log_bound` | `‖deriv zetaCont s‖ ≤ L² + 12L + 36`, `L = log|Im s|` | `ZetaDerivBound.norm_deriv_zetaCont_le` | `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2` |
| `zeta2c` (constructive ζ(2)) | `π²/6 = Re zetaCont 2` | `ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six`, `zeta2c_eq_zetaCont` | exact (Rocq stronger on axioms) |
| `zeta_arc_constructive` | `Σ 1/k² = π²/6`; finite sums `< π²/6`; `Σ σ₀(n)/n² = π⁴/36` | `ZetaMasterConstructive.zeta_arc_pi` | exact |

## Wave 13 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `logF_exp` | zero-free holomorphic on a ball ⇒ `F = exp ∘ G` | `CLogFExp.exists_log_ball` | exact |
| `M R` on a disc | `2π · Real.circleAverage F 0 R = 2π F(0)` | `CMeanValueDisk.M_eq_circleAverage`, `mean_value_disk_mathlib` | `F` differentiable on a larger ball |
| `char_sum_zero` | `Σ_t χ_π(t) = 0` via `sum_hom_units_eq_zero` (no Gauss/Jacobi sums) | `CEisensteinSum.cubicSymbol_sum_eq_zero` | `3 ∣ p − 1` |
| `r_orthogonality` | `∑_{k<N} root^{kd} = if d = 0 then N else 0` in `AdjoinRoot (cyclotomic N ℚ)` | `CycloOrthogonality.r_orthogonality_adjoinRoot` | `d < N` |
| `mu`/`dphi`/`dtau`/`dsigma` at `p^k` | `moebius_apply_prime_pow`, `Nat.totient_prime_pow`, `sigma_*_apply_prime_pow` | `DirichletPPow.sigma_ppow_mathlib` | `p` prime |
| `euler_product_constructive` limit | `π²/6` | `EulerProductConstructive.euler_product_constructive_pi` | exact (Rocq stronger on axioms) |
| `mu_over_d_bound` | `|Σ_{d≤N} μ(d)/d| ≤ 2`; sharp `≤ 1` (beyond Rocq) | `MobiusOverD.abs_sum_moebius_div_le_one` | every `N` |
| `phi_primitive` | `IsPrimitiveRoot (a : ZMod q) n` | `PrimeDivisorPhi.isPrimitiveRoot_of_dvd_cyclotomic` | `q` prime, `q ∤ n`, `q ∣ Φₙ(a)` |
| `Lam` (VonMangoldtReal) | `ArithmeticFunction.vonMangoldt` = `VonMangoldtGlobal.Lam` | `VonMangoldtReal.Lam_eq_vonMangoldt`, `Lam_eq_global` | exact |
| `scaled_transform` | `∫ e^{−πtx²} cos(2πxξ) = (√t)⁻¹ e^{−πξ²/t}` | `GaussScaledTransform.scaled_cosine_integral` | `t > 0` |
| `r2_mult`; `r₂/4` | `r₂(m) r₂(n) = 4 r₂(mn)`; `χ₄ * ζ`, `IsMultiplicative` | `R2Multiplicative.r2_mult`, `r2Quarter_isMultiplicative` | coprime |
| rectangle `∮ dz/(z − w)` | `2πi` for interior `w` | `RectWindingGen.rect_winding_interior_boundary` | `w` interior |
| `gloc t` | `C¹`; `(ftil y − ftil 0)/sin(−y/2)` off 0 | `FourierLocalizeGauss.gloc_eq_div`, `contDiff_gloc` | `y ∈ [−π, π]` |
| `zeta_deriv_log_bound_below` | `‖ζ'(s)‖ ≤ e²(L+4)² + 3e² + 16e³L` | `ZetaDerivBoundExt.norm_deriv_zetaCont_le_below` | `L ≥ 4`, `1 − 1/L ≤ Re s ≤ 2` |
| `zeta_log_bound_ext` | `‖zetaCont s‖ ≤ B(log|Im s| + 15)` | `ZetaLogBoundExt.zetaCont_log_bound_ext` | `0 ≤ d ≤ 1/2`, `1 − d ≤ Re s ≤ 2`, `(|Im s|+3)^d ≤ B` |
| `Lz` | `Re zetaSeries 2 = π²/6 = zeta2c` | `ZetaSquareAnalytic.Lz_eq_pi_sq_div_six`, `Lz_eq_zeta2c` | exact |
| (beyond Rocq) `ζ(s)² = Σ σ₀(n) n^{−s}` | `HasSum (σ₀ n / n^s) (zetaSeries s ^ 2)`; `ζ * ζ = σ 0` | `ZetaSquareAnalytic.hasSum_sigma_zero_cpow` | `Re s > 1` |

## Wave 14 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `kernel3_wgt` integral | `∮_{C(0,R)} G z · z⁻³ = I ∫₀^{2π} G(arc t) wgt t` | `CArcWeight.circleIntegral_mul_inv_cube` | `R > 0` |
| `Chyp N A B` | `Σ_{n≤N} (f * g) n` | `CDirichletExhaustion.Chyp_eq_dirichlet` | exact |
| `corner_cv0` + `Csq_hyp_bound` | `Σ_{n≤N} (f*g) n → (Σ' f)(Σ' g)` | `CDirichletTail.tendsto_sum_dirichlet_mul` | absolutely summable |
| `logF_exp_entire` | entire zero-free `F = exp ∘ G`, `G` entire | `CLogFExpEntire.exists_log_entire` | exact |
| exterior rectangle `∮ dz/(z − w)` | `0` | `CRectWindingExt.rect_winding_exterior_boundary` | `w` outside |
| `DFT N f`, `IDFT N g` | `ZMod.dft (f ∘ val)`, `ZMod.dft.symm` | `DFTInversion.DFT_eq_dft`, `IDFT_eq_invDFT` | `N ≠ 0` |
| `dirichlet_primes_1_mod_n` | `{q prime : q ≡ 1 [MOD n]}` infinite (`Nat.exists_prime_gt_modEq_one`) | `DirichletAP.infinite_primes_one_mod` | class 1 only; general Dirichlet not proved |
| `dirichlet_theory` | `*`, `μ`, `ζ`, `σ k`, `φ`, `IsMultiplicative`, `exp ∘ Λ` | `DirichletMaster.dirichlet_theory_mathlib` | exact |
| `omega n`; `two_om` | `ω n`; `Σ_{d∣n} |μ d| = 2^ω n` | `DirichletZetaSquare.omega_eq_cardDistinctFactors`, `two_om_eq_mathlib` | `n ≠ 0` |
| (beyond Rocq) ζ² ↔ τ | `HasSum (τ n / n^s) (zetaSeries s ^ 2)` | `DirichletZetaSquare.hasSum_dtau_cpow` | `Re s > 1` |
| `coeff_value` limit | `∫₀¹ Θ_t(x) cos(2πxm) = (√t)⁻¹ e^{−πm²/t}` | `GaussCoeffValue.gauss_theta_cos_coeff` | `t > 0` |
| `lambda_conv` | `Σ_{d∣n} Λ(d)G(d)G(n/d) = log n · G(n)` | `LambdaConv.lambda_conv_mathlib` | `G` completely multiplicative |
| Liouville `g` | `λ = (−1)^Ω`; `λ ∗ 1 = 1_squares`; mean → 0 NOT proved | `LiouvilleSign.sum_divisors_liouville` | `n ≠ 0` |
| `mu (smooth pks)` | `μ (∏ pᵢ^kᵢ) = SignType.castHom (∏ Sym3.mulEquiv (sym_of kᵢ))` | `MobiusINFSeam.moebius_smooth_signType` | distinct primes |
| `primorial_tower_zeta2` | `= EulerProductConstructive.euler_product_constructive`; limit `π²/6` | `PrimorialTowerConstructive.primorial_tower_pi` | exact (Rocq stronger on axioms) |
| `jacobi_full` (Rocq route) | second proof of Jacobi's formula | `R2Jacobi.jacobi_two_squares_card` | `n ≥ 1` |
| `selberg2_reindex` | `Σ_n ((Λ∗Λ)(n)/n) f(N/n)`; ψ instance | `SelbergIterate.selberg2_reindex_mathlib`, `selberg2_reindex_psi` | exact (no inequality, no PNT) |
| `lam2_over_n_bound` | `Σ_{n≤N} Λ₂(n)/n = log² N + O(log N)` | `SmoothingLemma.lam2_over_n_isBigO` | `N ≥ 1` |
| `zeta_arc` | every movement with the value `π²/6` named | `ZetaMaster.zeta_arc_pi` | exact |

## Wave 15 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `chi N a n` | `ZMod.stdAddChar.mulShift a n`; `ZMod N ≃+ AddChar (ZMod N) ℂ` | `CharactersModN.chi_eq_mulShift`, `dualEquiv` | `N ≠ 0` (additive characters) |
| `Cconv N f g` | convolution on `ZMod N`; convolution theorem for `ZMod.dft` (not in mathlib) | `DFTConvolution.Cconv_eq_zmod`, `dft_conv` | `N ≠ 0` |
| `BorelCaratheodory` (Rocq hypothesis) | proved from `Complex.borelCaratheodory` + Cauchy estimates | `COrderOne.borelCaratheodory_holds`, `order_one_mathlib` | exact |
| `cdirichlet_product` | `Σ_{n≤N} (A * B) n → SA · SB` | `CDirichletProduct.cdirichlet_product_arith` | absolutely summable |
| `DK n t` | `Σ_{k=−n}^{n} fourier k t`; `= Dsum n t` | `DirichletKernel.DK_eq_fourier`, `DK_eq_Dsum` | exact |
| `lam` | `(−1)^Ω n` = `LiouvilleSign.liouville`; mean → 0 NOT proved | `LiouvilleConcrete.lam_eq_liouville` | exact |
| `plancherel`/`parseval` | Plancherel/Parseval for `ZMod.dft` (not in mathlib) | `Parseval.plancherel_zmod`, `parseval_zmod` | `N ≠ 0` |
| `Pprime N` | `Σ μ(d)/d · Q(⌊N/d⌋) = 2 log N + O(1)` | `PartB.Pprime_bound_sharp` | `N ≥ 1` |
| `pi_count N`; `psi_le_picount_lnN` | `TDLean.PNT.piCount N`; `ψ(x) ≤ π(x) log x` | `PrimePowerReindex.pi_count_eq_piCount`, `PNT_psi_le_piCount_mul_log` | `x ≥ 2` |
| `zero_free_MVP` | `circleAverage (log ‖F ·‖) 0 R = log ‖F 0‖` | `ZeroFreeMVP.circleAverage_log_norm_entire` | `F` entire, zero-free (not about ζ) |
| `zeta_arc_free` | every movement with `π²/6`, `π⁴/36` named | `ZetaArcConstructive.zeta_arc_free_pi` | exact over ℝ (Rocq stronger on axioms) |

## Wave 16 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Phi s` (von Mangoldt series) | `Σ Λ(n)/n^s = −ζ'(s)/ζ(s)` | `CVonMangoldtSeries.pterm_hasSum_logDeriv` | `Re s > 1` |
| `zres s r` | `Σ_{n ≡ r mod 3} n^{−s}` via additive characters | `CZetaMod3.zeta_mod3_split_zeta` | `Re s > 1` |
| `theta N` | `TDLean.PNT.theta N`; Chebyshev's theorem over `piCount` | `ChebyshevPrime.theta_eq_PNT_theta`, `chebyshev_theorem_PNT` | exact |
| `conj_half_zero` | `∫₀^{2π} conj(G(circleMap 0 R t)) wgt t = 0` | `CConjHalf.conj_half_zero_mathlib` | `G` entire |
| `dirichlet_integral` | `∫_{−π}^{π} D_N = 2π` (kernel normalisation, not `∫ sin x/x`) | `DirichletIntegral.dirichlet_integral_mathlib` | exact |
| `dchar p g a` | `DirichletCharacter ℂ p`; every character mod `p` arises | `DirichletModP.dchar_eq_dcharMC`, `exists_dchar_eq` | `p` prime; no primes in progressions |
| `finite_poisson` | `Σ_{r<m} ZMod.dft Φ (r·d) = m Σ_{a<d} Φ (a·m)` (not in mathlib) | `FinitePoisson.finite_poisson_zmod` | `0 < d, m` |
| `lam_eq_sq_conv_mu` | `λ = 1_□ * μ`; `λ * |μ| = ε` (beyond Rocq) | `LiouvilleMobius.liouvilleAF_eq_squareAF_mul_moebius`, `liouvilleAF_mul_absMoebius` | exact |
| `Mert x` | Mertens function; `L(x) = Σ_{e≤√x} M(x/e²)` | `LiouvilleMobius.Mert_eq`, `L_mertens_sqrt` | mean → 0 NOT proved |
| higher-prime-power tail | `Σ_{p≤N} Σ_{k≥2} log p/p^k ≤ 8` | `MertensTailAnalytic.higher_prime_power_tail_le` | all `N`, `K` |

## Wave 17 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `phi_abel` + `cell_increment` | `Σ_{n≤M+1} Λ(n)n^{−s} = ψ(M+1)(M+1)^{−s} + s∫₁^{M+1} ψ(x)x^{−s−1}dx` (`ψ = TDLean.PNT.psi`) | `CVonMangoldtAbel.phi_abel_integral` | every `s`, `M` |
| `dcterm s n` | `−log(n+1)·(n+1)^{−s}`; `Σ dcterm = ζ'(s)` (`zetaCont`, `zetaSeries`) | `CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaSeries` | `Re s > 1` |
| `Llocal`, `dirichlet_L_euler_product` | finite Euler product; infinite: `∏_q (1 − χ(q)q^{−s})⁻¹ = Σ χ(n)n^{−s}` via `EulerProduct.eulerProduct_completely_multiplicative_hasProd` | `DirichletLEuler.dirichlet_L_euler_hasProd` | `p` prime, `Re s > 1` |
| `finv p x = x^(p−2) mod p`; `selfpow p x` | `(x : ZMod p)⁻¹`; `(x : ZMod p)^x` | `FpField.finv_eq_inv`, `FpField.selfpow_cast` | exact, `p` prime, `1 ≤ x ≤ p−1` |
| `mprime N`; `HigherPPTailBounded` | `∑ p ∈ (Icc 1 N).filter Nat.Prime, log p / p`; holds with `C = 8` | `MertensPrime.mprime_eq`, `MertensPrime.higherPPTailBounded` | exact; unconditional `mertens_prime` (`≤ Kup + 8`) |
| `pi_count N ≤ M + theta N / L` | `TDLean.PNT.piCount N ≤ M + TDLean.PNT.theta N / L` | `PiUpperSplit.pi_upper_split_PNT` | exact, `L ≤ log n` on `(M, N]` |
| `Nprimorial N` (PrimorialChebyshev) | `primorial N` (mathlib `N#`) | `PrimorialChebyshev.Nprimorial_eq_primorial` | exact |
| `pnt_theta` (Rocq: open) | `Tendsto (θ N / N) atTop (𝓝 1)`, proved from `TDLean.PNT.tendsto_theta` | `PrimorialChebyshev.pnt_theta_holds` | exact |
| `psi N - theta N` | `TDLean.PNT.psiErr N` | `PsiThetaTail.psi_sub_theta_eq_psiErr` | exact |

## Wave 18 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `chn p π`; degenerate Jacobi sum (CEisensteinJacobi) | `MulChar (ZMod p) EisQA`; `jacobiSum χ χ⁻¹ = −1` | `CEisensteinJacobi.chnMC_natCast`, `jacobi_degenerate_eq_jacobiSum`, `jacobiSum_chnMC_inv` | exact (`N π = p`, `3 ∣ p−1`, `π ∣ t−ω`) |
| `Hreal` (real `dchar`); `chz`, `fchi = chz ∗ 1` | `(dcharMC p g A).IsQuadratic`; `fchi n = Σ_{d∣n} chz d ≥ 0`, `fchi (m²) ≥ 1` | `CRealChar.isQuadratic_dcharMC`, `fchi_eq_sum_divisors`, `fchi_nonneg`, `fchi_sq_pos` | exact |
| `Σ_{a<p−1} dchar p g a n` (CharOrthogonality) | `∑ χ : DirichletCharacter ℂ p, χ n`; `DirichletCharacter.sum_characters_eq` | `CharOrthogonality.sum_dchar_eq_sum_characters`, `char_select` | exact (`g` primitive root) |
| `gauss p g a0` (GaussSum) | `gaussSum (dcharMC p g a0) ZMod.stdAddChar` | `GaussSum.gauss_eq_gaussSum`; `gaussSum_mul_conj_eq_card` (any nontrivial χ) | exact (`p` prime, `g` primitive root) |
| `SN N x`, `KN N x` (FourierKernelRep) | `a₀/2 + Σ_{k∈[1,N]} (a_k cos kx + b_k sin kx)`, `(2π)⁻¹ ∫ y in -π..π, f y * Dsum N (x-y)` | `FourierKernelRep.kernel_representation_integral`, `KN_eq`, `acoef_eq`, `bcoef_eq` | exact (`f` continuous) |
| `is_ppp d`, `lppp N` (MertensTailBound) | `IsPrimePow d ∧ ¬ d.Prime` (proper prime powers in `[1, N]`) | `MertensTailBound.is_ppp_iff` | exact |
| `lam2_sum_bound` (`Σ Lam2 = 2N ln N + O(N)`) | `SelbergRForm.SelbergSummatory`, `Σ (Λ.pmul log + Λ * Λ) n`, const `88 + 2·Kup` (sharp `54 + 4 log 2`) | `SelbergMainTerm.selberg_summatory_rocq_route`, `lam2_sum_bound_arith` | exact, `N ≥ 1` |
| `orbit p x k`; fixed points of `selfpow` | `(selfpow p)^[k] x`; `orderOf (x : ZMod p) ∣ x − 1`; `Function.IsPeriodicPt` with `i + d ≤ p − 1` | `SelfPowerDynamics.selfpow_fixed_orderOf`, `orbit_isPeriodicPt` | `p` prime, `1 ≤ x ≤ p − 1` |
| `theta_asymp_of_psi` (Rocq: conditional) | `Tendsto (θ N / N) atTop (𝓝 1)` unconditionally, via `TDLean.PNT.tendsto_psi` | `ThetaLimit.theta_asymp` | exact |

## Wave 19 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `CCubicChar.chi3 p g` (`dchar p g ((p-1)/3)`) | `DirichletCharacter ℂ p` of order 3 | `CCubicChar.chi3_eq_chi3MC`, `orderOf_chi3MC` | exact (p prime, 3 ∣ p−1, g primitive root) |
| `CEisensteinNormJ.cg p a z` (`p ∣ a − z`) | `(z : ZMod p) = a` | `CEisensteinNormJ.cg_iff` | exact |
| `CEisensteinJacobi.Jsum p π` (`J(χ,χ)` in `Z[om]`) | `jacobiSum χ χ` for `chnMC`, `QuadraticAlgebra.norm` | `CEisensteinNormJ.Jsum_eq_jacobiSum`, `norm_jacobiSum_chnMC` | exact (via `toQA`) |
| `cEF s N` (truncated complex Euler product) | `∏_{p ≤ N+1 prime} Σ_{k≤N} ((p:ℂ)^{−s})^k → TDLean.Zeta.zetaSeries s` | `CEulerProductConv.cEF_eq_prod`, `cEF_tendsto_zetaSeries` | `Re s > 1` |
| `F` completely multiplicative in `Ceuler_reindex_gen` | `χ(m) m^{−s}`, `χ : MulChar (ZMod N) ℂ` | `CEulerReindexGen.Ceuler_reindex_mulChar` | distinct primes |
| `primeRecip N − ln (ln N)` (Mertens II, `O(1)` in Rocq) | converges: `MertensPrime.MertensSecond` | `MertensSecondThm.mertens_second_converges` | exact (beyond Rocq) |
| `dchar p g ((p-1)/2)` (quadratic character, odd `p`) | `legendreSym p n`; `(quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)` | `QuadraticGaussSum.dchar_quadratic_eq_legendreSym`, `dcharMC_quadratic_eq` | exact (odd `p`, primitive root `g`) |
| `nfix p` (fixed points of `x ↦ x^x mod p`) | `((Icc 1 (p-1)).filter fun x => (x : ZMod p)^x = x).card` | `SelfPowerFixedCount.nfix_eq_card_zmod` | exact |
| `D N = psi N ln N - Llog N` (SelbergPsiForm) | `SelbergRForm.E N = ∑ n ∈ Icc 1 N, Λ n * log (N/n)` | `SelbergPsiForm.D_eq_E` | exact |

## Wave 20 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Cyc`, `cmul`, `cpow`, `cdelta`, `beq` (CEisensteinCyc) | `AddMonoidAlgebra (QuadraticAlgebra ℤ (-1) (-1)) (ZMod p)`, its `*`, `^`, `single a 1`, `=` | `CEisensteinCyc.toAMA`, `beq_iff_toAMA`, `toAMA_cmul`, `toAMA_cpow`, `toAMA_cdelta`, `toAMA_surjective` | exact (`1 ≤ p`) |
| `rr t = finv p (1 + p - t)` (CEisensteinJPrimary) | `(1 - t)⁻¹` in `ZMod p` | `CEisensteinJPrimary.cast_rr` | exact (`2 ≤ t ≤ p - 1`) |
| `ompow k` (CEisensteinSupp2) | `ω ^ (k % 3).toNat` in `QuadraticAlgebra ℤ (-1) (-1)`; `ompowHom : Multiplicative (ZMod 3) →* EisQA` | `CEisensteinSupp2.toQA_ompow`, `ompowHom_ofAdd` | exact |
| `Lc c` (limit from a uniform tail bound) / `Lchi1`, `Lchih` | `limUnder atTop (sum_f_R0 c)`; limit of `Σ_{n ∈ Icc 1 N} χ n / n` (resp. `/ √n`), `χ : DirichletCharacter ℂ p` | `CharTailBound.Lc_cv`, `Lchi1_tendsto_Icc`, `Lchih_tendsto_Icc` | exact (under the Rocq hypotheses) |
| `|zetaC s| ≥ (/zeta_cont σ)^2` (Re s > 1); `fourier_pointwise` | `(zeta_cont σ)⁻¹ ≤ ‖TDLean.Zeta.zetaSeries s‖`; `Tendsto (SN f Cf · x) atTop (𝓝 (f x))` | `CEulerProductZeta.zetaC_lower_sharp`, `zetaSeries_lower`; `FourierConverge.fourier_pointwise_on` | exact; Rocq's square is an artifact; `Hg` needed only on `[−π, π]` |
| `Bt n = fchi n / sqrt n`; `RS Bt (N*N)` (HyperbolaLower) | `Σ_{n≤X} (Σ_{d∣n} χ d)/√n → ∞`, any `χ : MulChar (ZMod M) ℤ` | `HyperbolaLower.Bt_tendsto_atTop`, `mulChar_tendsto_atTop` | exact; `B_diverges` is only the lower bound `log(N+1)` |
| `logProd N`, `Rrem N`, `P2` (MertensThirdThm) | `exp (logProd N) = ∏_{p≤N}(1 − 1/p)`; `(∏_{p≤N}(1 − 1/p)) log N → c > 0` | `MertensThirdThm.prod_eq_exp_logProd`, `mertens_third_converges` | exact; `c = e^{−γ}` NOT proved |
| `s · Σ ψ(k+1) Cintf (cexpzt (−s)) (ln (k+1)) (ln (k+2))` (NewmanPhiTerm) | `s ∫_0^{log(M+2)} ψ(e^t) e^{−st} dt → −ζ'(s)/ζ(s)` (`ψ = TDLean.PNT.psi`) | `NewmanPhiTerm.newman_phi_term_laplace`, `newman_phi_term_neg_logDeriv` | `Re s > 1`, along `M → ∞` |

## Wave 21 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `ceq p f g` (quotient of `Cyc` by `cN`) | `toAMA f - toAMA g ∈ Ideal.span {N}`, `N = Σ_x single x 1` in `AddMonoidAlgebra ℤ[ω] (ZMod p)` | `CEisensteinCycQuot.ceq_iff_mem_span`, `toAMA_cN` | exact (`p ≥ 1`) |
| `Zsum f (seq 0 p)` / `power_sum` | `Σ_{x : ZMod p} f x` / `FiniteField.sum_pow_lt_card_sub_one` | `CEisensteinPiDivJ.cast_Zsum`, `power_sum_zmod` | exact (`p` prime) |
| `aterm`, `bterm`; `Phi s * zetaC s = -Σ dcterm` | `Λ n · n^{-s}`, `n^{-s}`; `Phi s * zetaSeries s = -deriv zetaSeries s` | `CVonMangoldtZeta.phi_mul_zetaSeries`, `phi_eq_neg_logDeriv` | `Re s > 1` |
| `CVU fn f 0 ρ` (with `Boule 0 ρ`) | `TendstoUniformlyOn fn f atTop (Metric.ball 0 ρ)` | `LogGeomSeries.logCVU` (stated directly) | exact |
| `lsum θ · r` limit (log-series) | `(-Complex.log (1 - r e^{iθ})).re`, via `Complex.hasSum_taylorSeries_neg_log` | `LogGeomSeries.neg_log_re`, `hasSum_log_geom` | exact for `|r| < 1` |
| `ach`, `bh` (`χ(d)/√d`, `1/√e`); `Bt` | `ArithmeticFunction ℝ` (`achAF`, `bhAF`); `Bt = achAF * bhAF` | `HyperbolaDouble.Bt_eq_mul` | exact, all `n` |
| `Vrem N` (SelbergAverage) | `\|ψ(N) − N\| / N` = `\|Vsig N\|` | `SelbergAverage.Vrem_eq_abs_Vsig`, `Vrem_eq_PNT` | exact |
| `mertens_deep_input` (MertensThirdReduction) | `(∏_{p≤N}(1 − 1/p))·log N → exp (−Real.eulerMascheroniConstant)` | `MertensThirdReduction.mertens_deep_input_iff_product` | exact (statement not proved) |

## Wave 22 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `CDmul a`, `Ce i` (CDiagOperator) | `LinearMap.mulLeft ℂ a` on `ℕ → ℂ`, `Pi.single i 1` | `CDiagOperator.CDmul_eq_mul`, `Ce_eq_single`, `CDmulL_hasEigenvalue_iff` | exact |
| `gs`, `gsb` (Gauss sum in `Cyc`) | `gaussSum (chnMC.ringHomComp singleZeroRingHom) psiU` in `AddMonoidAlgebra ℤ[ω] (ZMod p)` | `CEisensteinGaussSum.toAMA_gs_eq_gaussSum`, `toAMA_gsb_eq_gaussSum` | exact |
| `EF s N` (full Euler product) | `∏ p ∈ (range (N+2)).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹` | `CEulerProductFull.EF_eq_prod`, `EF_tendsto_zetaSeries` | exact |
| `bpp n = Lam n - tterm n` (CPPowTail) | `if n.Prime then 0 else Λ n`; `0 < bpp n ↔ IsPrimePow n ∧ ¬ n.Prime` | `CPPowTail.bpp_eq_ite`, `bpp_pos_iff`, `bpp_eq_coq` | exact |
| `L θ r = -/2 ln(1 - 2r cos θ + r²)` (EulerFactorLog) | `-Real.log ‖1 - r e^{iθ}‖ = (-Complex.log (1 - r e^{iθ})).re` | `EulerFactorLog.L_eq_neg_log_norm`, `L_eq_re_neg_log`, `L_eq_coq` | exact (all θ, r) |
| `PhiR σ N` (CPhiZetaLower) | `∑ k ∈ range (N+1), ‖pterm σ k‖`; series sum `Re(−ζ'/ζ(σ))` for σ > 1 | `CPhiZetaLower.PhiR_eq_norm_pterm`, `hasSum_PhiR_term`, `PhiR_eq_coq` | exact |
| `fpoly c0 a b M` (trig polynomial) | `c0 + ∑ m ∈ Icc 1 M, (a m cos(m·) + b m sin(m·))`; `S_N fpoly = fpoly` for `N ≥ M` | `FourierTrigPoly.fpoly_eq_sum`, `SN_trig_poly` | exact |
| `RiemannInt (logker_int r Hr)` (Jensen kernel integral) | `∫ θ in 0..2π, log ‖1 − a e^{iθ}‖ = 2π · circleAverage (log ‖· − ā‖) 0 1` | `JensenIntegral.jensen_integral_eq_circleAverage`, `jensen_integral_complex` | exact; holds for all `‖a‖ < 1` |
| `w1s p g A d` | `χ(d)/d` (`chz` cast); `RS w1s (M+1) = sum_f_R0 (ca·w1) M` | `HyperbolaBridges.RS_w1s_bridge`, `w1s_tail_Icc` | exact |
| `smeas c w a k` (ScaleMeasure) | `∑ n ∈ (Ico a (a+k)).filter (c ≤ Vrem ·), w n`; level set finite for `c > 0` (PNT) | `ScaleMeasure.smeas_eq_sum`, `level_set_finite` | exact |
| `avg_below L` (SelbergCollapse) | `0 < L` (PNT); with `is_limsup Vrem L` contradictory | `SelbergCollapse.avg_below_iff_pos`, `collapse_hyps_inconsistent` | exact |
| `V`, `v`, `alpha` (SelbergSignedExtremes) | `limsup \|u\| = max (limsup u) (−liminf u)` (`Filter`); all `0` for `Vsig` (PNT) | `SelbergSignedExtremes.alpha_eq_max_filter`, `extremes_eq_zero` | exact |

## Wave 23 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `cyc_ring` / `cyc_ext` setoid ring on `Cyc`; `bterm`, `binom_thm` (CEisensteinBinomial) | `Quotient (cycSetoid p) ≃ AddMonoidAlgebra EisQA (ZMod p)`; `add_pow` | `CEisensteinBinomial.quotEquivAMA`, `toAMA_bterm`, `binom_thm` | exact (`1 ≤ p`) |
| `Lc c r` (CTwistPerPrime) | `Lc (Re z/‖z‖) ‖z‖ = −log ‖1 − z‖`; `L θ r = Lc (cos θ) r` | `CTwistPerPrime.Lc_eq_neg_log_norm`, `L_is_Lc`, `Lc_eq_coq` | exact (`Lc_eq_coq`: `|c| ≤ 1`) |
| `Gchi`, `Fchi` (CTwistedCoeff); `chi0part` (CLPhi0Lower) | `χ(m)/m^s` with `χ = dcharMC`; `Λ(n) n^{−σ}` on `Nat.Coprime n p` | `CTwistedCoeff.Gchi_eq_dcharMC`, `Gchi_eq_coq`, `Fchi_eq_coq`; `CLPhi0Lower.chi0part_eq_coprime` | exact |
| `Jff q = dconv (powq q) mu` (FunctionFieldPNT) | `toAF (powq q) * μ` in `ArithmeticFunction ℤ`; `Σ_{d ∣ n} J_q(d) = q^n` | `FunctionFieldPNT.toAF_Jff`, `ff_count_divisors` | exact; NOT identified with irreducible counts over `F_q` |
| `Lchi1 p g A ≠ 0` (HyperbolaUpper) | `Σ_{n≤N} χ(n)/n → L ≠ 0` for `dcharMC`; Legendre: `Σ (n/p)/n → L ≠ 0` | `HyperbolaUpper.Lchi1_limit_ne_zero`, `legendre_L1_ne_zero` | real nonprincipal χ mod prime `p` |
| alternating sum `Σ (−1)^i z s (i+1)` (EtaZeta) | `HasSum … ((1 − 2^{1−s})·zeta_cont s)`; `= (1 − 2^{1−s})·Re zetaSeries s` | `EtaZeta.hasSum_eta`, `eta_tendsto_all` | real `s > 1` |
| `zfk Rr a θ` (JensenZeroFactor) | `Real.log ‖(Rr : ℂ) * exp (θ * I) - a‖`; `∫_0^{2π} = 2π · circleAverage (log ‖· − a‖) 0 Rr = 2π log Rr` for `‖a‖ ≤ Rr` | `JensenZeroFactor.zfk_eq_log_norm`, `integral_log_norm_sub_eq_circleAverage`, `jensen_zero_factor_complex` | exact (all real args) |
| `primorial P k` (PrimeInfinities, PrimorialGrid) | `∏ i ∈ range k, P i`; at `P = Nat.nth Nat.Prime`, `primorial (k+1) = _root_.primorial (nth Prime k)` | `PrimeInfinities.primorial_eq_prod`, `primorial_nth_prime`; `PrimorialGrid.primorial_eq_primeInfinities` | exact |
| `Qfac a b p`, `EFmod a b N` (ThreeFourOne) | `‖1 − (p : ℂ)^{−(a+ib)}‖⁻¹`; `EFmod a b N = ‖EF ⟨a, b⟩ N‖` | `ThreeFourOne.Qfac_eq_cpow` (cond: `0 < p`), `EFmod_eq` | exact |

## Wave 24 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `ccong d f g` (CEisensteinFrobenius) | `∀ x, toQA d ∣ (toAMA f − toAMA g) x`; for `d = eZ q`: `(q : ℤ[ω][ZMod p]) ∣ toAMA f − toAMA g` | `CEisensteinFrobenius.ccong_iff`, `ccong_eZ_iff`, `ccong_eZ_iff_mk` | exact (`NeZero p`) |
| `cmono c t` | `AddMonoidAlgebra.single (t : ZMod p) (toQA c)` | `CEisensteinFrobenius.toAMA_cmono` | exact |
| `Lterm`, `LC` (CLSeries) | `χ(n+1)(n+1)^{−s}`, `∑' n, Lterm n` (no proof argument); `= ∑' n, dcharMC … n / n^s` | `CLSeries.LC_hasSum`, `L_is_series`, `LC_eq_tsum_dcharMC` | cond: `1 < Re s` |
| `ceta_partial s M`, `ccollapses` | `Σ_{i<2M+2} (−1)^i (i+1)^{−s}` → `(1 − 2^{1−s})·TDLean.Zeta.zetaCont s` (all partial sums), `Tendsto · (𝓝 0)` | `EtaZetaStripC.ceta_zeta_strip_zetaCont`, `eta_tendsto_all` | `Re s > 0`, `s ≠ 1` |
| `euler_prod`, `denom` at `P i = Nat.nth Nat.Prime i` | `n / Nat.totient n`, `n = p_k#` (mathlib `primorial`); `denom k = φ(∏_{i<k} p_i)` | `EulerProductAssembly.euler_prod_nth_prime_succ`, `denom_nth_prime` | exact |
| `jensen_one_zero` (`F = (z − a)G`) | `Real.circleAverage (log ‖F‖) 0 R = log ‖F 0‖ + log (R/‖a‖)` | `JensenOneZero.circleAverage_log_norm_one_zero` | `G` entire zero-free, complex `0 < ‖a‖ < R` |
| `csample N j` (PrimorialCircleFourier) | `w N ^ j`; `ZMod.stdAddChar (j : ZMod N)` | `PrimorialCircleFourier.csample_root'`, `csample_eq_stdAddChar` | exact (`NeZero N` for the character) |
| primorial-grid DFT `N⁻¹ Σ f(j/N) conj χ_m(j)` = `Rsum Fcos − i Rsum Fsin` | limit `fourierCoeffOn zero_lt_one f m` | `PrimorialCircleFourier.dft_eq_Rsum`, `primorial_dft_tendsto_fourierCoeffOn` | `f` continuous on `[0,1]`, `Q i ≥ 2` |
| `primorial` (PrimeReciprocalCollapse, right fold) | `PrimeInfinities.primorial`; `∏ i ∈ range k, P i` | `PrimeReciprocalCollapse.primorial_eq_PrimeInfinities`, `primorial_eq_prod` | exact |
| `Psi t` (RiemannPsi) | `∑' n, e^{−π(n+1)²t}` = `TDLean.FE.psiNat t` | `RiemannPsi.Psi_eq_tsum`, `Psi_eq_psiNat` | exact, every real `t` |
| `zetaC (mkC 1 t) ≠ 0` | `TDLean.Zeta.zetaCont ⟨1, t⟩ ≠ 0` (3-4-1 route) | `ZetaLineNonzero.zetaCont_line_nonzero` | `t ≠ 0` |
| `zeta_lower`, `zeta_lower_log` | `(σ−1)³ ≤ 5831|t|·‖zetaCont(σ+it)‖⁴`, `343(log 2|t|+10)` form | `ZetaLowerBound.zeta_lower_zetaCont`, `zeta_lower_log_zetaCont` | `1 < σ ≤ 2`, `|t| ≥ 1` |

## Wave 25 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `chiq q a = chiv (q·q) q a` (CEisensteinInertChar) | `inertSymbol : (ℤ[ω] ⧸ (q))ˣ →* rootsOfUnity 3`, `u ↦ u^{(q²−1)/3}`; `χ_q(m) = 1` on `ℤ` | `CEisensteinInertChar.chiq_eq_inertSymbol`, `chiq_int` | exact (`q` prime, `q ≡ 2 mod 3`, `q ∤ α`; `q = 2` included) |
| `qceq d f g` (CEisensteinQuotCong) | `toAMA f − toAMA g ∈ Ideal.span {N, single 0 d}` in `AddMonoidAlgebra ℤ[ω] (ZMod p)` | `CEisensteinQuotCong.qceq_iff_mem_span`, `qceq_iff_mk` | exact (`NeZero p`) |
| `Lterm_cv_halfplane` / continued `L(s,χ)` (CLContinue) | `LCont := limUnder` of partial sums; `= CLSeries.LC` on `Re s > 1`; any nontrivial `DirichletCharacter ℂ p` | `CLContinue.LCont_spec`, `LCont_eq_LC`, `exists_tendsto_dirichletCharacter` | `p` prime, `Re s > 0` (partial-sum convergence, not `HasSum`) |
| `efac`; `dchar p g 0` (CLPrincipal) | `1 − p^{−s}` as a Dirichlet series; `dcharMC … 0 = 1`; `LC p g 0 s = (1 − p^{−s})·zetaSeries s` | `CLPrincipal.L0_eq_zeta_factor`, `dcharMC_zero_eq_one`, `LC_zero_eq` | `p ≥ 2`, `Re s > 1` (prime `p` for `dcharMC`) |
| `cLF` (CTwistedSmooth) | `∏_{q<N+2 prime} Σ_{k≤N} (χ(q) q^{−s})^k → Σ' χ(n)/n^s` (`χ = dcharMC`) | `CTwistedSmooth.cLF_tendsto_LC`, `cLF_eq_prod`, `euler_product_dcharMC` | `Re s > 1`, `p` prime, `g` primitive root |
| `achi`, `pchi`, `Phichi` (CVonMangoldtChi); `norm` (EventMonoidZeta) | `Σ' Λ(n) χ(n)/n^s`; `Phichi · LC = Σ log n · χ(n) n^{−s}`; `norm s = zHom s` on `n ≥ 1` | `CVonMangoldtChi.Phichi_eq_tsum_dcharMC`, `Phichi_mul_LC`; `EventMonoidZeta.norm_eq_zHom`, `euler_product_norm` | `Re s > 1`; `n ≥ 1` (Rocq `norm s 0 = 1`) |
| `w N` primitivity (`w_primitive`, `w_pow_eq1_div`) | `IsPrimitiveRoot (w N) N` | `PrimorialDFTEuler.isPrimitiveRoot_w`, `w_pow_eq_one_iff` | exact (`0 < N`) |
| `ZeroFreeLine` | `∀ t ≠ 0, TDLean.Zeta.zetaCont ⟨1, t⟩ ≠ 0` | `PNTZetaLine.zeroFreeLine_iff` | exact |
| `CVU` + `CVU_continuity` (M-test) | `continuousOn_tsum` | `RiemannPsiCont.Psi_continuousOn_Ici` | exact |

## Wave 26 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `relation_A` (CEisensteinRelA): `chiv q θ (p·J) = econj (chn p π q)` | the same identity; via the quotient ring `AddMonoidAlgebra ℤ[ω] (ZMod p) ⧸ (N, θ)` | `CEisensteinRelA.relation_A`, `relation_A_toQA` (`star` form in `QuadraticAlgebra ℤ (-1) (-1)`) | exact |
| `LFun p g A s` (CLHolo1, `proj1_sig` of `Lterm_cv_halfplane`) | `if 0 < Re s then CLContinue.LCont p g A s else 0` (no proof argument); `= CLSeries.LC` (tsum) on `Re s > 1` | `CLHolo1.LFun_series`, `LFun_unique`, `LFun_eq_LC` | exact on `Re s > 0` |
| `zeta_cont σ H0 H1` bound for `L` (CLLineTools.L_mod_le_zeta) | `‖L‖ ≤ Ell2ZetaCont.zeta_cont σ ≤`… `= Re (TDLean.Zeta.zetaSeries σ)` | `CLLineTools.L_mod_le_zeta`, `norm_LC_le_zeta_cont`, `norm_LC_le_zetaSeries` | exact; `Hg`, `Hord`, `H0`, `H1` unused |
| `LF` (CTwistedEuler: `∏_{q≤N+1} (1 − χ(q) q^{−s})⁻¹`) | `∏_{q<N+2 prime} (1 − χ q · q^{−s})⁻¹ → Σ' χ(n)/n^s ≠ 0`, any `χ : DirichletCharacter ℂ p` | `CTwistedEuler.LF_eq_prod`, `euler_product_dirichletCharacter`, `tsum_dirichletCharacter_ne_zero` | `p` prime, `Re s > 1` |
| `Phichi · L` (CVonMangoldtLChi) | `Φ(s,χ) = −L'(s,χ)/L(s,χ)`; `Σ' Λ(n)χ(n)/n^s = −(d/ds Σ' χ(n)/n^s)/Σ' χ(n)/n^s` (`χ = dcharMC`) | `CVonMangoldtLChi.Phichi_eq_neg_logDeriv`, `vonMangoldt_dcharMC_eq_neg_logDeriv` | `Re s > 1` |
| `wker s`, `T s` (MellinTail) | `T s = ∫ x in Ioi 1, x^{s/2−1} ψ(x)`; as `ℂ`: `∫ x in Ioi 1, (x:ℂ)^{s/2−1} · TDLean.FE.psiNat x` | `MellinTail.T_eq_integral`, `T_eq_psiNat`, `T_spec` | exact, every real `s` |
| `Bfn s = (s-1)·zF s` (ZetaPoleCancel) | `TDLean.Zeta.zetaPoleFactor` (`1 + (s-1)·zetaDiffSum`) | `ZetaPoleCancel.Bfn_eq_poleFactor`, `Bderiv_eq` | exact on `inDom`; `Bfn 1 = 0 ≠ 1` |
| `PhiMinus = -B'/B` (ZetaPoleCancel) | `-deriv zetaCont / zetaCont - (s-1)⁻¹`; through `s = 1`: `poleCancel` | `ZetaPoleCancel.PhiMinus_eq_logDeriv_sub`, `PhiMinus_eq_poleCancel` | exact on `zeroFreeSet`; Rocq value at `1` is `0`, limit `-γ` |
| `ClosedSystems.TerminalCS`, `terminal_universal` (Rocq `Axiom`) | terminal object | `ClosedSystems.terminalCS_isTerminal : IsTerminal TerminalCS` (axiom proved; morphism unique) | exact |
| `OddTower.Sym3`, `field3` | `WithZero (Multiplicative (ZMod 2))` | `OddTower.sym3MulEquiv : Sym3 ≃* WithZero (Multiplicative (ZMod 2))` | exact |
| `OddTower.halfstep_encode/_rank/_info` | `ℕ × Fin 2 ≃ ℕ`, `(n / 2, n % 2)` | `OddTower.halfstepEquiv` | exact |

## Wave 27 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `mellin a c`, `Gam a` (GammaReal; `gnear` + `gtail`, split at 1) | `∫ t in Ioi 0, t^(a-1) * exp (-(c*t)) = (1/c)^a * Real.Gamma a`; `Real.Gamma a` | `GammaReal.mellin_eq_integral`, `mellin_eq_Gamma`, `Gam_eq_Gamma` | cond: `0 < a`, `0 < c` (Lean `gnear`/`gtail` are Lebesgue integrals; `gnear_spec`/`gtail_spec` give the Rocq improper limits) |
| `Ares p m s n` (CharSelectorSeries) | `if n*m % p = 1 then (Λ n : ℂ) * (n:ℂ)^(-s) else 0`; `HasSum Ares ((p-1)⁻¹ Σ_a χ_a(m) Phi(s,χ_a))` | `CharSelectorSeries.Ares_coq_eq`, `Ares_hasSum`, `select_neg_logDeriv` (class `n ≡ r`, `Phi = −L'/L`) | exact (all `n`); HasSum for `Re s > 1` |
| `cubic_reciprocity` (`chiv q θ π = chiv p π θ`) | same in `QuadraticAlgebra ℤ (-1) (-1)` via `toQA`; `jacobiSum χ χ = toQA π` for primary `π` | `CEisensteinReciprocity.cubic_reciprocity_toQA`, `Jsum_primary_eq_jacobiSum` | exact; `primary` necessary (`not_reciprocity_without_primary`) |
| `MellinHead.Hu s` (`T(1−s) − 1/s + 1/(s−1)`, the folded head integral) | `∫ t in Ioo 0 1, t^{s/2−1}·TDLean.FE.psiTheta t`; `T s + Hu s = TDLean.FE.completedZeta s` | `MellinHead.Hu_eq_head` (`s > 1`), `MellinHead.T_add_Hu` (all real `s`), `T_add_Hu_eq_zeta` | exact |
| `KappaOmega.kappa_omega` (`√(ν/‖∇u‖)`, "Kolmogorov scale") | `Real.sqrt (ν / g)`, range `Set.Ioi 0` | `KappaOmega.range_kappa_omega`; `kappa_omega_lower_bound` false (`not_kappa_omega_lower_bound`) | exact |
| `MassGap.cube_energy p` (popcount of low 3 bits) | `MassGap.weight (bits p)`; Laplacian `1 − HeatFlow.stepLin` eigenvalue `weight y / 3` on `χ_y` | `MassGap.cube_energy_eq_weight`, `MassGap.laplacian_hasEigenvector` | exact |
| `DPsi t` (ThetaDeriv) | `−Σ' π(n+1)² e^{−π(n+1)²t}` for `t ≥ 1/2` (else `0`); `= deriv RiemannPsi.Psi t` | `ThetaDeriv.Psi_derivable_of_gt`, `deriv_Psi`, `hasSum_dtheta` | `t > 1/2` (Rocq: `x ≥ 1`) |
| `wkerC z u`, `TC z` (ThetaTailEntire) | `ψ(max 1 u)(max 1 u)^{z/2−1}`; `TC z = ∫ x in Ioi 1, wkerC z x = TDLean.FE.mellinTail (z/2 − 1)`, entire | `ThetaTailEntire.TC_eq_mellinTail`, `hasDerivAt_TC`, `TC_agree` | exact, every `z ∈ ℂ` |
| `edkr r u`; `T_growth` (TGrowthBound) | `e^{−ru}`, `∫ x in Ioi 1, e^{−rx} = e^{−r}/r`; `T s ≤ (1−e^{−π})⁻¹(s/π)^{s/2}e^{−s/2}·e^{−π/2}/(π/2)` | `TGrowthBound.edkr_integral_Ioi`, `T_growth_pos` | `r > 0`; `s > 0` (Rocq: `s ≥ 1/2`) |

## Wave 28 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `chiq q π = chn p π q` (CEisensteinRecInert, inert cubic reciprocity, `q ≡ 2 mod 3`) | `toQA (chiq q π) = chnMC … (q : ZMod p)` (mathlib `MulChar (ZMod p) ℤ[ω]`) | `CEisensteinRecInert.cubic_reciprocity_inert`, `cubic_reciprocity_inert_chnMC` | exact; Rocq's `5 ≤ q` dropped (`q = 2` covered) |
| `ccong p d f g` for general `d` (CEisensteinRecInert) | `single 0 (toQA d) ∣ toAMA f − toAMA g` in `AddMonoidAlgebra ℤ[ω] (ZMod p)` | `CEisensteinRecInert.ccong_iff_dvd` | exact (`NeZero p`) |
| `Gam 1`, `Gam (s+1)` (GammaOne, GammaRecur) | `Real.Gamma_one`, `Real.Gamma_add_one` | `GammaOne.Gam_1` (direct, no mathlib Γ), `GammaRecur.Gam_recur` (via `GammaReal.Gam_eq_Gamma`) | exact (`s > 0`) |
| `gtailC z` (GammaTailC; `∫₁^∞ u^{z−1}e^{−u}`), `dgtailC` | `∫ t in Ioi 1, e^{−t} t^{z−1}` (upper incomplete Γ(z,1)), entire; near piece + `gtailC z = Complex.Gamma z` | `GammaTailC.gtailC_eq_integral`, `differentiable_gtailC`, `gnearC_add_gtailC` | exact; Γ split needs `Re z > 0` |
| `cov_recip` (MellinCoV; `t = 1/u`), `rk s k` | `∫₁^B f(1/u)/u² = ∫_{1/B}^1 f` (`integral_comp_mul_deriv''`); `∫ u in Ioi 1, rk s k u = gnear (s/2) (π(k+1)²)` | `MellinCoV.cov_recip`, `recip_eq_gnear_Ioi` | cond: `f` continuous on `[1/B,1]`; `s > 0` |
| `mellin_scale` (MellinKernel) | `mellin a c = c^{−a} · Real.Gamma a` | `MellinKernel.mellin_scale`, `mellin_scale_Gamma` | cond: `0 < a`, `0 < c` |
| `J s` (RiemannThetaFE: `T s + T(1−s) − 1/s + 1/(s−1)`) | `TDLean.FE.completedZeta s` (`Λ`), every real `s`; `π^{−s/2}Γ(s/2)ζ(s)` for `s > 1` | `RiemannThetaFE.J_eq_completedZeta`, `J_eq_zeta` | exact |
| `XiC z` (RiemannXiEntire) | `TDLean.FE.xi` (`= z(z−1)/2 · Λ(z)` off `{0,1}`) | `RiemannXiEntire.XiC_eq_xi`, `XiC_eq_completedZeta` | exact, every `z ∈ ℂ` |
| `Kperron y s`; `perron_residue_circle` | `(y:ℂ)^s / s`; `∮ z in C(0,R), y^z / z = 2πi` | `PerronPower.Kperron_eq_cpow`, `perron_residue_circleIntegral` | cond: `y > 0`, `R > 0` |

## Wave 29 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `GamN s N`, `prodshift s N` | `Real.Gamma s`; `(ascPochhammer ℝ N).eval s` | `GammaExtend.GamN_eq_Gamma`, `prodshift_eq_ascPochhammer` | exact for `s > −N` (poles: both `0`) |
| `RH_XiC` (NicolasCriterion) | `TDLean.Zeta.RiemannHypothesis` | `NicolasCriterion.RH_XiC_iff` | exact (neither side proved) |
| `T s` as `Σ gtl s k` | `HasSum (gtl s) (T s)`; `Γ(s)ζ(s) = ∫₀^∞ t^{s−1}/(e^t−1)` | `MellinTailSeries.hasSum_gtl`, `MellinOperatorBridge.integral_rpow_div_exp_sub_one` | every `s`; `s > 1` |
| `qy y s`, `phi_ext y s` (PerronRemovable) | `((y : ℂ)^s − 1)/s`; `dslope (fun s ↦ (y : ℂ)^s) 0` (entire) | `PerronRemovable.qy_eq_cpow`, `phi_ext_eq_dslope_cpow`, `differentiable_phi_ext` | exact for `y > 0` (`phi_ext_eq_dslope`: `dslope (Cpw y) 0`, every real `y`) |
| `GPsi x`, `DG x` (PsiXDeriv) | `RiemannPsi.Psi (exp x)`, `deriv GPsi x`; `HasSum (gterm x) (−DG x)` | `PsiXDeriv.deriv_GPsi`, `hasSum_gterm` | cond: `exp x > 1/2` (resp. `≥ 1/2`) |
| `RiemannHypothesis` (∀ z, `XiC z = C0 → Re z = /2`); `RH_zeta` | `TDLean.Zeta.RiemannHypothesis` (statement, unproved) | `RiemannHypothesisXi.RiemannHypothesis_iff`, `RH_zeta_iff` | exact (equivalence of unproved Props) |
| zeros of `XiC` | `ζ(z) = 0 ∧ 0 < Re z < 1` (`TDLean.Zeta.zetaCont`) | `RiemannHypothesisXi.XiC_zeros_in_open_strip`, `ZeroAsLimit.nontrivial_zero_iff` | exact |
| (beyond Rocq) `XiC (Cconj z)` | `conj (XiC z)` | `ZetaZeroPairing.XiC_conj` | exact |

## Wave 30 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `fseq g R k` (CAnalyticTower) | `k!/(2πi) ∮_{|z|=R} g z/(z−w)^{k+1}` = `iteratedDeriv k g w` | `CAnalyticTower.fseq_eq_cauchyTower`, `iteratedDeriv_eq_cauchyTower`, `fseq_eq_iteratedDeriv` | cond: `‖w‖ < R/2`; `= iteratedDeriv` for `g` continuous, holomorphic on the disc |
| `rphi F w dw` (CRemovableExt) | `dslope F w` | `CRemovableExt.rphi_eq_dslope` | cond: `HasDerivAt F dw w` |
| `Gclamp F z0 eps` (CClampedTower) | `fun w ↦ F (eps * w + z0)` on `closedBall 0 (11/2)` | `CClampedTower.Gclamp_eqOn` | exact on the ball |
| `tterm n` (GammaCLogTerm, `PrimC (ghat n) 0`) | `log (1 + z/(n+1)) − z/(n+1)` on `Re z > −½` | `GammaCLogTerm.tterm_eq_log` | cond: `Re z > −½` |
| `int_diff s n` / `eta_partial` limit on `0 < s`, `s ≠ 1` | `(1 − 2^{1−s}) · Re (TDLean.Zeta.zetaCont s)` | `EtaZetaStrip.eta_zetaCont_strip` | exact (real `s`) |
| `dgint_lip` (`LipOn … 0 L (Mfin t L)`) | `LipschitzOnWith (Mfin t L) (dgint t) (Icc 0 L)` | `IntegrandLip.dgint_lipschitzOnWith` | exact |
| `gnl s k`, `Σ_k gnl` (MellinHeadSeries) | `gnear (s/2) (π(k+1)²)`; `HasSum (gnl s) (Hu s)`; `gnl + gtl = (π(k+1)²)^{−s/2} Γ(s/2)` | `MellinHeadSeries.hasSum_gnl`, `gnl_add_gtl`, `hasSum_T_add_Hu` | exact for `s > 1` |
| `MertProd k` (MertensThird) | `∏_{p ≤ Nat.nth Prime k} (1 − 1/p)` over `(Icc 1 p_k).filter Nat.Prime` | `MertensThird.MertProd_eq_prod` | exact |
| `MertensThird`, `Nicolas_asymptotic` (MertensThird) | `(∏_{p≤N}(1 − 1/p))·log N → exp (−eulerMascheroniConstant)` over all `N`; `= mertens_deep_input` | `MertensThird.MertensThird_iff_product`, `MertensThird_iff_deep_input`, `MertensThird_iff_Nicolas_asymptotic` | exact (statement not proved; `∃ c > 0` limit proved: `MertProd_log_converges`) |
| rectangle `∮ y^s/s` (PerronKernel) | `2πi` in mathlib's rectangle-boundary form; `= ∮ z in C(0,R), y^z/z` | `PerronKernel.perron_rect_boundary`, `perron_rect_eq_circleIntegral` | `y > 0`, `c, U, T > 0` (transcribed form: every real `y`, no witnesses) |
| `Srefl` / `Sbar` (SpectralReflectionBridge) | `AffineEquiv.pointReflection ℝ (1/2)` / `TDLean.Zeta.refl` | `SpectralReflectionBridge.Srefl_eq_pointReflection`, `Sbar_eq_refl` | exact |
| `Sig i x` (XMomentSum) | `∑' n, (πk²eˣ)^i e^{−πk²eˣ}`; `Sig 0 = GPsi`, `Sig 1 = −DG`; `(Sig i)' = i·Sig i − Sig (i+1)`; stdlib `CVU` ↔ `TendstoUniformlyOn` | `XMomentSum.hasSum_Sig`, `Sig_deriv_of_gt`, `CVU_iff` | `i ≤ 4`, `x ≥ −1/2` (derivative: `x > −1/2`) |

## Wave 31 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `inbox z0 r` (CSquareNoZero) | `reLm ⁻¹' Icc (Re z₀ − r) (Re z₀ + r) ∩ imLm ⁻¹' Icc (Im z₀ − r) (Im z₀ + r)`, convex; `‖f z − f z₀‖ ≤ M‖z − z₀‖ ≤ √2·M·r` | `CSquareNoZero.setOf_inbox`, `convex_inbox`, `box_mvt_lipschitz`, `box_mvt_sharp` | exact (Rocq constant `4` vs sharp `√2`) |
| `xir t`, `crit t` (CoherenceSingularity) | Riemann's `Ξ(t)`: `TDLean.FE.xi (1/2 + t·I) = xir t`; `crit t = 1/2 + t·I` | `CoherenceSingularity.xir_eq_xi`, `crit_eq`, `xir_zero_pos` | exact |
| `RH_XiC` (CoherenceSingularity), `Sbar` | `RiemannHypothesisXi.RiemannHypothesis` (`Iff.rfl`), `TDLean.Zeta.RiemannHypothesis`; `TDLean.Zeta.refl` | `CoherenceSingularity.RH_XiC_iff`, `RH_XiC_iff_zeta`, `Sbar_eq_refl` | exact (neither side proved) |
| `K1 y s` (ExplicitFormulaMainTerm) | `(y : ℂ) ^ s / (s - 1)`; rectangle sum `= ∮ z in C(1, R), K1 y z` | `ExplicitFormulaMainTerm.K1_eq_cpow`, `rect_residue_pole1_eq_circleIntegral` | `y > 0` (circle form every real `y`) |
| `KpoleC y a s` | `(y : ℂ) ^ s / (s - a)`; rectangle sum `= ∮ z in C(a, R), KpoleC y a z` | `ExplicitFormulaPoleZero.KpoleC_eq_cpow`, `rect_residue_poleC_eq_circleIntegral` | `y > 0` (circle form every real `y`) |
| `Igint` (guarded interval `gint`) | enclosure of `IntegrandLip.gint t x`, kernel-evaluated | `IntervalGint.Igint_sound`, `gint_enclosure` | sound, `0 ≤ x` |
| horizontal-edge `y^s/s` bound (PerronEdge) | `‖∫ x in p..q, y^(x+bi)/(x+bi)‖ ≤ \|y^q − y^p\|/(\|b\| log y)` | `PerronEdge.horiz_edge_bound_cpow`, `horiz_edge_bound_sharp` | `y > 1`, `b ≠ 0`; Rocq's factor `2` is an artifact (sharp: `1`) |
| `Vraw y c T`, `Vperron` (PerronVertical); right edge `= Ci · Vraw` | `∫ t in −T..T, y^(c+ti)/(c+ti)`; `(2πi)⁻¹ ∫_{c−iT}^{c+iT} y^s/s = Vperron` | `PerronVertical.Vraw_eq_integral`, `right_edge_eq_integral`, `right_edge_div_two_pi_I` | `y > 0`, `c ≠ 0`; every real `T` (Rocq: `T > 0`) |
| `D1G … D4G` (PsiXDeriv3) | `iteratedDeriv k GPsi` (`GPsi x = ψ(eˣ)`), `k = 1…4`; `\|GPsi^{(k)} e^{x/4}\| ≤ B_k` | `PsiXDeriv3.iteratedDeriv_GPsi`, `iteratedDeriv_GPsi_Qe_bound` | `x > −1/2` (bounds: `x ≥ 0`) |
| `line_defect z` (`(2 Re z − 1)²`) | `dist z (1 − z̄) ^ 2` (`TDLean.Zeta.refl`) | `WeilPositivityReduction.line_defect_eq_dist_sq` | exact |
| `WeilPositive` (Section, arbitrary `Wform`) | `∀ f, 0 ≤ Wform f`; not Weil's form, unproved | `WeilPositivityReduction.W_hyps_iff_conclusion` | circular: hyps ⇔ conclusion |
| `Rpower PI (-(s/2)) * Gam (s/2) * zeta_cont s` (`s > 1`) | `TDLean.FE.completedZeta s` | `ZetaCompleted.zeta_completed_eq_completedZeta` | cond: real `s > 1` |

## Wave 32 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `oint F/(z-w)^2` (`cauchy_deriv`) | `∮ z in C(0,R), F z * ((z-w)*(z-w))⁻¹ = 2πi · deriv F w` (mathlib `two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable`) | `CCauchyDeriv.cauchy_deriv_circleIntegral`, `cauchy_deriv_eq_circleIntegral` | exact, `F` entire, `‖w‖ < R` |
| `hilbert_polya_target` (BerryKeatingDilation) | `∃ t, xir t = 0` (one real zero of Ξ); critical zeros countable | `BerryKeatingDilation.hilbert_polya_target_iff`, `countable_critical_zeros` | exact (target itself unproved) |
| `centre_bound` (`‖G 0‖ ≤ 2M`) | sharp `‖G 0‖ ≤ M` under `DiffContOnCl ℂ G (ball 0 R)` | `CCentreBound.centre_bound_diffContOnCl` | exact, `R > 0` |
| `seg_int f a ·` (endpoint) | `Continuous fun b ↦ ∫ u in 0..1, f (seg a b u) * (b - a)` | `CSegIntCont.continuous_seg_int` | exact (`f` continuous) |
| `Cintf (pki k) 0 (2π)` (Taylor coefficient `a_k`) | `∮ z in C(0, R), f z / z^(k+1)` = `2πi/k! · iteratedDeriv k f 0` | `CTaylorRem.pki_integral_eq_circleIntegral`, `pki_integral_eq_iteratedDeriv` | exact (`f` entire) |
| `K01 y s` | `(y : ℂ) ^ s / (s * (s - 1))` | `ExplicitFormulaPole01.K01_eq_cpow` | cond: `0 < y` |
| `prodfac l z` (JensenMultiZero) | `(l.map (z − ·)).prod`; `circleAverage (log ‖prodfac l · G‖) 0 R = #l log R + log ‖G 0‖` | `JensenMultiZero.prodfac_eq_prod`, `circleAverage_log_norm_multi_zero` | exact; `G` entire zero-free, `‖ρ‖ < R` |
| `LT z T`, `gfull z Hz` (LaplaceFull) | `TDLean.Newman.gT f T z`; `∫ t in Ioi 0, f t · e^{−zt}` (limit of `LT z n`) | `LaplaceFull.LT_eq_gT`, `gfull_cv`, `gfull_tail_sharp` | exact; `f` continuous bounded, `Re z > 0`; sharp constant `1` (Rocq `2`) |
| `Vperron` bound `perron_gt1`; `perron_identity` | `‖(2π)⁻¹∫_{−T}^{T} y^s/s − 1‖ ≤ y^c/(πT log y)`; `HasSum (Λ(n) Vperron(x/n)) ((2π)⁻¹∫ (−ζ'/ζ)(s) x^s/s)` | `PerronGt1.perron_gt1_cpow`; `PerronIdentity.perron_identity_logDeriv` | `y > 1`, `c, T > 0` (sharp, Rocq `2×`); `x > 0`, `c > 1` |
| `Xi s` (XiReflection) | `J s = TDLean.FE.completedZeta s` (Λ, not ξ); `XiC s = s(s−1)/2 · Xi s` | `XiReflection.Xi_eq_completedZeta`, `XiC_eq_Xi` | exact (real `s`; `XiC_eq_Xi` for `s ≠ 0, 1`) |
| `Re TC (crit t)` | `Ξ(t) = xir t = ½ − (t² + ¼)·Re TC(½ + it)` (`TDLean.FE.Zline`) | `ReTCTailBound.xir_eq_ReTC` | exact |
| `wrefl w z` | `(w : ℂ) − z`; `XiC ∘ wrefl w = XiC ↔ w = 1` | `SelfDualCenter.wrefl_symmetry_iff` | exact |
| `XirIntegralReduction`: `TC (1 - crit t)`, `xir` via `TC` | `conj (TC (crit t))`; `TDLean.FE.Zline` | `TC_mirror`, `xir_eq_Zline` (`xir = Zline`) | exact |
| `ZetaLineS.lineC sg t`, `Dts sg t` | `sg + t * I`; `Complex.normSq (s - 1)` | `lineC_eq`, `Dts_eq_normSq`, `Dts_pos_iff_ne_one` | exact |
| `ZetaXiLink`: `XiC s = ½ s(s−1) π^{−s/2} Gam(s/2) zeta_cont s` (real `s > 1`) | `Real.Gamma`, `TDLean.Zeta.zetaCont` / `zetaSeries` | `XiC_is_completed_zeta_Gamma`, `XiC_is_completed_zeta_zetaCont` | exact (`s > 1`) |

## Wave 33 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `lsum l z` (CLogDerivList) | `(l.map fun w => (z - w)⁻¹).sum`; `logDeriv (prodfac l · G) z = lsum l z + logDeriv G z` | `CLogDerivList.lsum_eq_sum`, `logDeriv_prodfac_mul` | exact (off `l`, `G z ≠ 0`) |
| `A2` (CCoeffTwo) | `π · iteratedDeriv 2 G 0`; `∮_{C(0,R)} G z / z³ = I · A2` | `CCoeffTwo.iteratedDeriv_two_eq_A2`, `circleIntegral_eq_I_mul_A2` | exact for `G` entire, `R > 0` |
| `fseq` chain with `fseq (k+1) = (fseq k)'` (CIdentityZero) | `iteratedDeriv k (fseq 0)` | `CIdentityZero.fseq_eq_iteratedDeriv` | exact |
| arc + chord `pathint` sum (Zagier's truncated contour) of `g` | `TDLean.Newman.truncContour g R α`; `∮_C F·newmanKernel R = 2πi F(0)` for `F` holomorphic on open star-shaped `U ∋ 0` | `CTruncKernel.pathint_trunc_eq_truncContour`, `truncContour_mul_newmanKernel` | exact for `g` continuous along both pieces |
| `count_le r l` (JensenCount) | `l.countP (‖·‖ ≤ r)`; `#{‖ρ‖ ≤ r}·log(R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖` | `JensenCount.count_le_eq_countP`, `jensen_count_circleAverage` | exact; `G` entire zero-free, `0 < ‖ρ‖ < R`, any `r > 0` |
| `Sphase t` (DilationBoundary) | `Bxi(−t)·Bxi(t)⁻¹ = if Bxi t = 0 then 0 else 1`; `Bxi t = TDLean.FE.xi (1/2 + t·I)` | `DilationBoundary.Sphase_eq_ite`, `Bxi_eq_xi` | exact |
| `gfull (fun _ => C1) z` (LaplacePhi) | `∫ t in Ioi 0, exp (−z t) = 1/z`; `TDLean.PNT.integral_cexp_neg_Ioi` | `LaplacePhi.laplace_one`, `laplace_one_eq_PNT` | exact (`Re z > 0`) |
| `gfull f` for Newman's `f = ψ(eᵗ)e^{−t} − 1` | `TDLean.PNT.gNewman` | `LaplacePhi.gfull_fNewman_eq`, `newman_g_identity` | exact (`Re z > 0`) |
| right rectangle `∮ y^s/s` (PerronLt1) | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` | `PerronLt1.right_rect_residue_all`, `right_rect_boundary_cpow` | exact (`c, U > 0`; `y > 0` for cpow) |
| `cayley`, `icayley`, `ext_point`, `U1` (SelfAdjointExtension) | `(z − I)/(z + I)` on `ℂ`; `ℝ ≃ {u : ℂ // ‖u‖ = 1 ∧ u ≠ 1}` | `SelfAdjointExtension.cayleyEquiv`, `U1_iff`, `ext_point_cayley`, `cayley_icayley` | exact (Möbius algebra; no operator) |
| `hp_target_via_extension` | `BerryKeatingDilation.hilbert_polya_target`; `∃ t, xir t = 0` | `SelfAdjointExtension.hp_target_via_extension_iff` | exact (neither side proved) |
| `msum`/`ssum (gint t) 0 (L/n) n` vs `Re TC (crit t)` (ReTCQuad, ReTCSimpson) | `Ξ(t) = xir t = TDLean.FE.Zline t ≈ ½ − (t² + ¼)·sum` | `ReTCQuad.xir_quadrature`, `Zline_quadrature`; `ReTCSimpson.xir_simpson` | error bound (no value of Ξ) |
| `GamH a`, `zeta_ext x` (XiTwoSided) | `Real.Gamma a`; `TDLean.FE.zetaFE x` (`Λ π^{s/2}/Γ(s/2)`, the continued ζ) | `XiTwoSided.GamH_eq_Gamma`, `zeta_ext_eq_zetaFE` | exact, every real argument |
| `LambdaC z` (ZetaFunctionalEq, `2 XiC z/(z(z−1))`) | `TDLean.FE.completedZeta z` (Λ); `0` at `z = 0, 1` | `ZetaFunctionalEq.LambdaC_eq_completedZeta`, `LambdaC_zero_one` | exact off `{0, 1}` |
| `Izeta2 … tq M Bq` (ZetaEnclose) | enclosure of `Re/Im TDLean.Zeta.zetaCont (½ + t i)`; kernel instance `−1.47 ≤ ζ(½) ≤ −1.45` | `ZetaEnclose.Izeta2_sound_zetaCont`, `zetaCont_half_enclosure` | sound (`t ≥ 0`, `r²(M+1) ≥ 1`) |

## Wave 34 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Fderiv z = fseq F (radz z) 1 z` (CDerivGlobal) | `deriv F` | `CDerivGlobal.Fderiv_eq_deriv` | exact, `F` entire |
| `second_deriv_bound` `‖A/π‖ ≤ 8/R²(Mf R − Re G 0)` | `‖iteratedDeriv 2 G 0‖ ≤ 4/R²(Mf R − Re G 0)` | `CBorelBound.second_deriv_bound_sharp`, `norm_iteratedDeriv_two_le` | sharp (Rocq's `8` is the `Cintf_dom` artifact) |
| `BorelCaratheodory` (monotone `Mf`) | entire `G`, `Re G ≤ Mf ‖z‖`, `Mf = o(r²)` ⇒ `G` affine | `CBorelBound.affine_of_re_le_subquad` | exact; monotonicity redundant (max modulus) |
| `MPrim F z0` (Morera primitive from vanishing `tri_int`) | `Complex.IsExactOn F U`; `= CPrimConv.PrimC F z0` | `CMorera.isExactOn_MPrim`, `MPrim_eq_PrimC` | exact (`F` continuous, `U` open) |
| uniform limit on `\|w\| < R` (`unif_limit_holo`) | `TendstoUniformlyOn fn g atTop (ball 0 R)` ⇒ `DifferentiableOn ℂ g (ball 0 R)` | `CMorera.tendstoUniformlyOn_of_unif`, `unif_limit_holo_ball` (mathlib `TendstoLocallyUniformlyOn.differentiableOn`) | exact; Rocq's `(R−1)/2` shrink is an artifact |
| `StepSum M − OneSum M` (NewmanIdentity) | `∫_0^{log(M+2)} (ψ(e^t)e^{−t} − 1) e^{−zt} dt` | `NewmanIdentity.StepSum_sub_OneSum_eq` (so `newman_identity` = `NewmanG.newman_g_cv`) | exact |
| `Wxi t` (WeylFunction, "Weyl function") | `cayley (TDLean.FE.Zline t)` = `cayleyEquiv (Ξ t)` | `WeylFunction.Wxi_eq_Zline`, `Wxi_eq_cayleyEquiv` | exact (not an operator Weyl function) |
| `cayley` on `Im z > 0` (WeylHerglotz) | `{z // 0 < z.im} ≃ Metric.ball (0 : ℂ) 1` | `WeylHerglotz.upperDiscEquiv` | exact |
| `lineC sq tq`, `IzetaS` enclosure | `TDLean.Zeta.zetaCont (σ + t i)` | `ZetaEncloseS.IzetaS_sound_zetaCont` | cond: `σ ≥ ½`, `t ≥ 0`, `s ≠ 1` |
| `BderivT`, `PhiMinusT` (ZetaPoleCancel2) | `deriv BfnT`; `ZetaPoleCancel.poleCancel = −B'/B`, `B = zetaPoleFactor` (value `−γ` at `1`) | `ZetaPoleCancel2.BderivT_eq_deriv`, `PhiMinusT_eq_poleCancel`, `PhiMinusT_one` | exact on `Re s > 0` |
| `zeta_ext` at `0` / `zeta_zero` (ZetaZero) | removable value `ζ(0) = −1/2`: `zetaFE = zetaReg` on punctured disc, `zetaReg s = ξ(s)π^{s/2}/((s−1)Γ(s/2+1))` | `ZetaZero.zetaFE_eq_zetaReg`, `tendsto_zetaFE_zero`, `zeta_ext_tendsto_zero` | exact as limit; point values `zeta_ext 0 = zetaFE 0 = 0` are conventions |
| `zeta_neg1` hypothesis `Gam (1/2) = Rpower PI (1/2)` (ZetaValues) | `Real.Gamma_one_half_eq` | `ZetaValues.Gam_half`, `zeta_ext_neg1`, `zetaFE_neg1` | exact (Rocq conditional, Lean unconditional) |

## Wave 35 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Cmul (Gd u) (Cinv (G u))` with `G' = Gd` (cofactor log-derivative, `CLoopCofactor`) | `logDeriv G = deriv G / G` | `CLoopCofactor.logDeriv_differentiableOn` (zero-free holomorphic `G` on open `U`) | exact (definitional) |
| identity-theorem propagation (`CIdentityProp.identity_propagate`, all derivatives vanish at `p`) | `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` | `CIdentityProp.eqOn_zero_of_iteratedDeriv_eq_zero` (open preconnected `U`, `iteratedDeriv k f p = 0`) | one-way (Rocq's chain is global) |
| `IzetaS` boolean certificate (`ZetaSBounds.zetaS_bounds`, `Qle_bool`/`andb`) | `decide (a ≤ b) && …` evaluated by `decide +kernel` | `ZetaSBounds.zetaS_bounds_zetaCont` (bounds on `TDLean.Zeta.zetaCont (σ + t i)`) | exact |
| `DivBy F R₂ l`, `disk_holo`, `ptcont` (CZeroListFactor) | `F = prodfac l · G`, `DifferentiableOn ℂ G (ball 0 R₂)`, `Continuous G` | `CZeroListFactor.disk_holo_iff`, `ptcont_iff`; `DivBy_distinct_open` | exact; location condition `‖w‖ < (R₂−1)/2` is an artifact |
| `nf a`, `mf a` (GammaContinuity); `gam_shift_bounds` | `1 − t^a`, `e^{(a−1)u−a}`; `1 − a ≤ Real.Gamma (1 + a) ≤ 1 + e^{−1} a/(1−a)` | `GammaContinuity.integral_nf`, `integral_mf_Ioi`, `Gamma_one_add_bounds` | exact (`0 ≤ a`; `a < 1`; `0 < a < 1`) |
| `scaled_disk_zero` (CScaledDisk) | identity theorem on `{Re > 0}` (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) | `CScaledDisk.halfplane_zero` | Rocq's disc `‖z−z₀‖ < ε`, `6ε < Re z₀` is an artifact |
| `Qle_bool a b = true` (Rocq `QArith`) | `decide (a ≤ b) = true` | `FirstZeroBridge.Qbound_hi`/`Qbound_lo` (`of_decide_eq_true` + cast) | exact |
| `vm_compute` check of `Imsum … n` (`FirstZeroChk*.chk*`) | `decide +kernel` on a checked table of partial sums | `FirstZeroBridge.Imsum_of_steps` (`stepI`, `stepsOk`) | exact (linear kernel cost; direct fold is quadratic) |
| `jensen_count_D` (disc cofactor) | `Real.circleAverage (log ‖prodfac l · G‖) 0 R` | `JensenCountDisk.jensen_count_circleAverage_disk` | one-way (inequality, any `r > 0`) |
| `chk22` / `chk26` (`vm_compute` of `Issum`) | `ssum (gint t) 0 h n` bounded by kernel-checked integer certificate | `SecondZeroChk22.chk22_meaning`, `ssum22_le`; `ThirdZeroChk26.chk26_meaning`, `ssum26_ge` | Rocq lemma pending (computation); its meaning proved unconditionally |
| exact Taylor enclosure of `exp`/`cos` over `ℤ` (beyond Rocq) | `Real.exp`, `Real.cos` via `Complex.exp_bound'` | `SecondZeroChk22.texpR_bound`, `ccos_bound`, `g_sound` | exact (sound enclosure of `gint`) |
| `Wxi t = cayley (xir t)` "winding" | `exp(i(2 arctan Ξ(t) − π))`, phase in `(−2π, 0)` | `WeylWinding.Wxi_phase`, `phase_mem` | exact; winding number is 0 |

## Wave 36 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| four-edge `Cadd (pathint (seg A B) …) …` round `[x0,x1]×[y0,y1]`, `Inside` (CArgPrincipleRect) | `rectLoop x0 x1 y0 y1 f` (definitional abbreviation); with `f = logDeriv (prodfac l · G)` it is `#l · 2πI` | `CArgPrincipleRect.arg_principle_rect`, `arg_principle_rect_logDeriv` | exact (Rocq `Ccont` witnesses dropped); `Convex ℝ`/`IsOpen`/`Continuous h = logDeriv G` on `U` |
| `Cintf_ext_on` / `pathint_ext_on` (agreement on `(a,b)`) | `setIntegral_congr_fun` on `Ioo` + `integral_Ioc_eq_integral_Ioo` | `CArgPrincipleRect.Cintf_ext_on` | exact, no integrability needed |
| `ptcont_eq_off_finite`, `prodfac_cancel` (CFiniteCancel); `disk_value_bound`/`disk_deriv_bound` (CCauchyEstimate) | `Continuous.ext_on` + `Set.Countable.dense_compl`; `Complex.norm_le_of_forall_mem_frontier_norm_le`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` | `CFiniteCancel.eq_of_eqOn_compl_countable`; `CCauchyEstimate.disk_value_bound_sharp` (`‖G w‖ ≤ M`), `disk_deriv_bound_sharp` (`≤ 2M/Rr`) | exact / Rocq constants 4, 8 not sharp |
| `CImp0 f Hre Him I` (CImpZero) | `Tendsto (fun ε ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 I)`; `IntegrableOn f (Ioc 0 1)` ⇒ value `∫ x in Ioc 0 1, f x` | `CImpZero.CImp0_coq_iff` (witness), `CImp0_iff`, `CImp0_of_integrableOn` | exact (gated integrability of Re/Im); Lebesgue bridge one-way |
| `HUmargin` domain (CIdentityPropDom: `U z → ‖z'−z‖ < R+1 → U z'`) | `{z \| U z} = ∅ ∨ = univ`; honest domain version on open preconnected `U` | `CIdentityPropDom.U_empty_or_univ`, `chain_eqOn_zero` | exact; Rocq's "domain" is all of `ℂ` |
| `peel_decay`, `qpeel` (CPeelBound/Gen) | `‖F 0‖ ≤ M / qpeel^n` for `G ∈ DiffContOnCl ℂ G (ball 0 R)`; `qpeel (1/4) = 3` | `CPeelBound.peel_decay_sharp`, `CPeelBoundGen.peel_decay_gen_sharp`, `qpeel_quarter` | sharp (Rocq's factor 2 is the ML artefact) |
| `Un_cv (fun N => theta N / INR N) 1` (hypothesis of `PiUpperAssembly`) | `Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1)`, a theorem | `PiUpperAssembly.theta_ratio_cv1` (from `TDLean.PNT.tendsto_theta`, `theta_eq_PNT_theta`) | exact; discharges the hypothesis |
| `Dseq N` (`PiUpperAssembly.v`) | `(log N)⁻¹ + θ(N)/N · (log N/(log N − 2 log log N))` | `PiUpperAssembly.Dseq_cv1_uncond` (`→ 1`) | exact |
| `IzetaS … (1#2)` vs `Izeta2` (ZetaCertHalf2) | `ZetaEnclose.Izeta2` | `ZetaCertHalf2.IzetaS_half` (all parameters, not one instance) | exact |
| `zeta_ext (-3)` (ZetaNeg3) | `TDLean.FE.zetaFE (-3) = 1/120 = -bernoulli 4 / 4` | `ZetaNeg3.zetaFE_neg3`, `ZetaNeg3.zeta_ext_neg3_bernoulli` | exact |
| `hilbert_polya_open` (HilbertPolyaCapstone) | `∃ t, xir t = 0` (proved, kernel-checked) | `HilbertPolyaCapstone.hilbert_polya_open_iff`, `hilbert_polya_open_holds` | exact; not RH |

## Wave 37 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `insideb x0 x1 y0 y1 w` (`Rlt_dec` Boolean), `filter insideb l` | `CArgPrincipleFilter.insideb` (`decide` on the four strict inequalities), `List.filter` | `insideb_iff : insideb … w = true ↔ Inside …` | exact |
| `OffLines x0 x1 y0 y1 w` | `CArgPrincipleFilter.OffLines` | `offLines_of_inside`; `offlines_edge_ne` | exact |
| `eturn F Fd P Q M` (edge turning, `phfun 1 − phfun 0`) | `CRectTurning.eturn F Fd P Q` (no witness) = `∫ u in 0..1, (Fd(seg u)/F(seg u)·seg' u).im` | `eturn_eq_integral` (exact); `eturn_coe_angle` (≡ `arg (F Q) − arg (F P)` in `Real.Angle`) | exact |
| `betaI s N` (`GammaGaussLimit`, `proj1_sig` of an improper limit) | `∫ u in 0..1, u^(s-1) * (1-u)^N`; `N^s · betaI s N = Real.GammaSeq s N` | `GammaGaussLimit.betaI_spec`, `betaI_eq`, `betaI_eq_GammaSeq` | exact (`s > 0`) |
| `gauss_limit` (`N^s betaI s N → Gam s`) | `Real.GammaSeq_tendsto_Gamma` | `GammaGaussLimit.gauss_limit_Gamma` | exact (`s > 0`) |
| `PeelLen F R₂ R n` (`CZeroFree`) | maximal peel list ⇒ zeros of `F` in `‖z‖ < R/4` are exactly `l` | `CZeroFree.cofactor_zero_free_iff` | exact |
| `gnearC z` (GammaNearC; `∫_(0,1] u^{z−1}e^{−u}`, kernel `gnkC z u = Cpw u (z−1)·e^{−u}`) | `∫ t in Ioc 0 1, e^{−t} t^{z−1}` (lower incomplete γ(z,1)); `gnearC z + gtailC z = Complex.Gamma z` | `GammaNearC.gnearC_eq_integral`, `gnearC_add_gtailC`, `gnearC_spec` | exact; convergence/Γ split need `Re z > 0` |
| `pi_asymp_of_psi` (PNTConditional; `Un_cv (pi_count N/(N/ln N)) 1` given ψ ~ N) | `Tendsto (π(N)/(N/log N)) atTop (𝓝 1)`; = `π(N)·log N/N` (`TDLean.PNT.tendsto_piCount`) | `PNTConditional.pi_asymp`, `pi_asymp_eq_piCount_mul_log`, `pi_asymp_PNT` | exact; hypothesis discharged (unconditional) |
| `zeta_ext (−5)` (ZetaNeg5) | `−1/252 = −B₆/6` (mathlib `bernoulli 6 = 1/42`); `TDLean.FE.zetaFE (−5)` | `ZetaNeg5.zeta_ext_neg5`, `zetaFE_neg5`, `zeta_ext_neg5_bernoulli` | exact |

## Wave 38 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `edge_turn_seed` (CRectStretch: `Re F > 0` on an edge ⇒ `eturn = argseed (F Q) − argseed (F P)`) | `Complex.arg (F Q) − Complex.arg (F P)` | `CRectStretch.edge_turn_arg` (via `CArgSeed.argseed_eq_arg`) | exact (under `Re F > 0` on the edge) |
| `rect_empty_list` (boundary half-plane ⇒ no zeros, all-inside form) | filtered form: `l.filter (insideb …) = []` | `CRectStretch.rect_no_inside_filter` (via `CRectTurning.rect_turning_count_filter`) | exact; strengthens Rocq (only `OffLines` needed) |
| `Ccont0 k` (`GammaNearCHolo`; Re/Im `continuity_pt` at every `t > 0`) | `∀ t, 0 < t → ContinuousAt k t` | `GammaNearCHolo.Ccont0_iff` | exact |
| `dgnearC z` (`proj1_sig` of `CImp0_abs`, `∫_{(0,1]} ln u · gnkC z u`) | `deriv gnearC z`; `dgnearC z + GammaTailC.dgtailC z = deriv Complex.Gamma z` | `GammaNearCHolo.deriv_gnearC`, `hasDerivAt_Gamma` | exact for `Re z > 0` |
| `Pval s = s e^{Winf} e^{γ s}` (`GammaWeierstrass`, Weierstrass product) | `(Real.Gamma s)⁻¹` | `GammaWeierstrass.Pval_eq_inv_Gamma`, `weierstrass_tendsto` | exact for `s > 0` |
| `jensen_count_complete` list `l` (zeros of `F` in `|z| < R_j`) | `{z | ‖z‖ < R_c/8 ∧ F z = 0}.ncard ≤ log(2M/‖F 0‖)/log 3` | `JensenCountComplete.zeros_ncard_le`, `jensen_count_complete_iff` | exact (completeness `↔`); ncard one-way |
| `Un_cv Vrem 0` (PsiAsymp) | `Tendsto (fun N ↦ ψ N / N) atTop (𝓝 1)`; `is_limsup Vrem 0` | `PsiAsymp.psi_asymp_iff`, `Vrem_cv0_iff` | exact |

## Wave 39 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `ptcont_at F z` (CPeelAtCentre) | `ContinuousAt F z` | `CPeelAtCentre.ptcont_at_iff` | exact |
| `EdgeCont F Fd P Q` (CRectNoZero) | `Ccont (fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u)` (definitional) | `CIntegral2.Ccont_iff` (↔ `Continuous`) | exact |
| `GammaC z = gnearCt z + gtailC z` (GammaC.v) | `Complex.Gamma z` on `{Re z > 0}` | `GammaC.GammaC_eq_Gamma` | exact on `Re z > 0`; off it `GammaC = gtailC` (not Γ) |
| `Wc z` (`proj1_sig` of `Pprod_cv` on `wcf z`), `Pc z = z e^{γz} Wc z` | `∏' k, wcf z k` (`tprod`); `(Complex.Gamma z)⁻¹` | `GammaCWeierstrass.Wc_hasProd`, `Pc_eq_inv_Gamma` | exact, every `z ∈ ℂ` (poles: both `0`) |
| `dip_scales L`, `dipw b N` (SelbergDip) | `0 < L` (PNT + Mertens); contradictory with `is_limsup Vrem L` | `SelbergDip.dip_scales_iff_pos`, `dip_hyps_inconsistent` | exact |
| `TintCauchy` (TauberianSqueeze) | `True`: Cauchy tail of `∫₁^∞ (ψ(t) − t)/t²`, which converges to `Re (gNewman 0)` | `TauberianSqueeze.tint_cauchy`, `tint_integral_tendsto` | exact (proved) |
| `XiM Rc` / `xi_zero_count` (XiZeroCount) | `{z : ‖z‖ < R ∧ XiC z = 0}.ncard`, finite, `6 ≤ · ≤ (log 4 + 4(8R+2) log(8R+2))/log 3` (`R ≥ 27`) | `XiZeroCount.xi_zeros_ncard_le`, `xi_zeros_ncard_bounds` | upper bound exact; lower bound from ThirdZeroChk26 |

## Wave 40 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Lf z` (GammaCLogSum) | `∑' k, (Complex.log (1 + z/(k+1)) − z/(k+1))`; `exp (Lf z) = Wc z` | `GammaCLogSum.Lf_eq_tsum_log`, `Wc_eq_exp_Lf` | cond: `0 < Re z` (`Lf = 0` elsewhere) |
| `Wc z` (GammaCWeierstrass product) | `Complex.exp (−γ z) * (Complex.Gamma (z + 1))⁻¹` | `GammaCHolo.Wc_eq` | exact, every `z` |
| `wfac n w` | `(1 + w/n) * Complex.exp (−(w/n))` | `GammaCHolo.wcf_wfac` (`wcf w (m+1) = wfac (m+1) w`) | exact (`wfac 0 = 1`) |
| `wang z k`, `Wangl z`, `Pang z` (GammaDir; arctan angle series of the Weierstrass product) | `HasSum (wang z) (Wangl z)`; `(Pang z : Real.Angle) = −arg (Complex.Gamma z)` | `GammaDir.hasSum_wang`, `Pang_eq_neg_arg_Gamma` | exact for `Re z > 0`, `Im z ≥ 0` |
| `dlog_total_weight` (`Σ Λ(n) ln n / n`, SelbergDlogWeight) | `\|Σ_{n∈Icc 1 N} Λ n log n / n − log² N / 2\| ≤ 2 Kup log N + 1`; ratio `→ ½` | `SelbergDlogWeight.dlog_total_weight_sum`, `dlog_ratio_tendsto` | exact, `N ≥ 1` (Mertens only) |
| `signed_pin` (SelbergPin) | vacuous (`is_limsup Vrem α ∧ 0 < α` false, PNT); honest: bounded `u` with bounded signed Selberg average has `limsup u = −liminf u` | `SelbergPin.pin_hyps_inconsistent`, `limsup_eq_neg_liminf`, `signed_pin_noPNT` | exact, PNT-free |
| `nf t = tint(eᵗ) eᵗ` (TintCoV) | `TDLean.PNT.fNewman t = ψ(eᵗ)e⁻ᵗ − 1` | `TintCoV.nf_eq_fNewman`; `RiemannInt_nf_eq` (`RiemannInt pr = ∫ a..b, fNewman`) | exact, every `t` |
| `lambda2_dip L` (SelbergSelfImprove) | `0 < L` | `SelbergSelfImprove.lambda2_dip_iff_pos` | exact (`←` uses the PNT) |
| peel cofactor `G` of `XiC` (XiPeelComplete) | entire `G` with `ξ = (∏ (z − ρ)) · G`, zeros in `‖z‖ < R` = `l` | `XiPeelComplete.xi_peel_entire`, `xi_zeros_eq_list` | exact per radius |
| `Bxi r`, `xi_sum_inv_sq` hypothesis `Hgrow` (XiZeroDensity) | `Bxi (2^{k+1}) ≤ 642 (k+1) 2^k`; `Summable (ρ ↦ ‖ρ‖⁻²)` over `{z | XiC z = 0}` | `XiZeroDensity.Bxi_growth`, `summable_xi_zeros_inv_sq` | exact (Rocq conditional, Lean unconditional) |
| `XiPeel s` (XiZeroDensity) | `∃ G, Differentiable ℂ G ∧ XiC = prodfac s · G` | `XiZeroDensity.XiPeel_iff` | exact |
| `Bfn1` (ZetaEMExt/ZetaEMExtHolo) | `(s − 1)·TDLean.FE.zetaFE s` on `Re s > −1`, `s ∉ {0,1}`; `Bfn1 0 = 1/2` | `ZetaEMExtHolo.Bfn1_eq_zetaFE`, `Bfn1_zero` | exact |

## Wave 41 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `L_unif_tail` / `Ebound` (CLHolo2; uniform tail bound of `Σ χ(n) n^{−s}` on `σ₀ ≤ Re s, \|s\| ≤ M`) | `TendstoUniformlyOn (Lpart p g A) (LFun p g A) atTop {σ₀ ≤ Re s ∧ ‖s‖ ≤ M}`; `DifferentiableOn ℂ (LFun p g A) {0 < Re s}` | `CLHolo2.L_tendstoUniformlyOn_box`, `LFun_differentiableOn` (mathlib `TendstoLocallyUniformlyOn.differentiableOn`) | exact; holomorphy of `L(s, χ)` on `Re s > 0` beyond Rocq |
| `tz0/tz1/tz2`, `tQ`, `tper_prime` (CTwist341) | `‖χ n‖ n^{−a}`, `χ n · n^{−(a+ib)}`, `χ n² · n^{−(a+2ib)}` for `χ : DirichletCharacter ℂ N`; `tQ z = ‖1 − z‖⁻¹` | `CTwist341.three_four_one_dirichletCharacter`, `tz12_eq_dcharMC` | exact; any `n ≥ 2`, `a > 0` |
| `zeta_ext (-13)` (ZetaNeg13) | `−B₁₄/14 = −1/12`; `TDLean.FE.zetaFE (−13)` | `ZetaNeg13.zeta_ext_neg13_bernoulli`, `zetaFE_neg13` | exact |
| `RHSz z` (CZetaXiComplex, `½z(z−1)·Cpw π (−z/2)·GammaC(z/2)·zF z`) | `z(z−1)/2 · π^{−z/2} Γ(z/2) TDLean.Zeta.zetaCont z`; `= XiC z = TDLean.FE.xi z` | `CZetaXiComplex.RHSz_eq`, `XiC_eq_RHSz`, `xi_eq_completed` | exact on `{Re z > 0} \ {1}` (Rocq: `Re z > 1`); fails at `z = 1` and `Re z < 0` |
| `Wc z ≠ 0` (GammaExpLog) | `Wc z = 0 ↔ z ∈ {−1, −2, …}`; `wcf z k = 0 ↔ z = −k` | `GammaExpLog.Wc_eq_zero_iff`, `wcf_eq_zero_iff` | exact, every `z` (Rocq: `Re z > 0`) |
| `LTN z a b` (NewmanTransform) | `∫ t in a..b, fNewmanC t · exp(−z t)`; `LTN z 0 T = TDLean.Newman.gT fNewmanC T z`; `→ TDLean.PNT.gNewman z` | `NewmanTransform.LTN_eq`, `LTN_eq_gT`, `LTN_tendsto_gNewman` | exact, every witness; limit for `Re z > 0` |
| `w n = Lam n * ln n / n`, `Dlogf N = Σ w n · Vsig(N/n)` (SelbergDlogControl) | `Λ n * Real.log n / n`; `Σ_{n ∈ Icc 1 N} Λ n log n / n · Vsig (N/n)` | `SelbergDlogControl.Dlogf_eq` (`rfl` + `Rls_seq`) | exact |
| `wnt α δ N n` (not-a-deep-trough indicator) | `if -α+δ < Vsig (N/n) then 1 else 0` | definitional; `wnt_mass_tendsto`: mass ~ ½ log² N for δ < α (PNT) | exact |
| `Lam2 − 2 Lam·ln` (signed degree-2 weight) | `(Λ * Λ) n − Λ n * log n` (Dirichlet convolution) | `SelbergStarSigned.signed_weight_eq` | exact |
| `Hall : ∀ z, XiC z = C0 → Cmod z < R0` (XiFiniteFactor, "all zeros of ξ in one disc") | FALSE for every `R0`: `{z \| ξ z = 0}.Infinite` (`TDLean.FE.xi`) | `XiFiniteFactor.not_Hall`, `xi_zeros_infinite`, `FE_xi_zeros_infinite`, `xi_ne_poly_mul_zeroFree` | negation (Rocq `xi_finite_factor` vacuous) |
| `xi_good_radius` (`r/(Bxi cov + 1) ≤ del ≤ \|w − ρ\|` on `\|w\| = rr ∈ [2r, 4r]`) | sharp: `del = r/(n(cov) + 1)`, `n(cov) = ncard {‖z‖ < cov, ξ z = 0} ≤ Bxi cov` | `XiGoodRadius.xi_good_radius_ncard`, `xi_ncard_le_Bxi`, `xi_good_radius_explicit` | exact (radial separation only) |
| `xi_Hgrow` (`Bxi (2^{k+1}) ≤ agrow (k+1) 2^k`, symbolic `agrow`) | same hypothesis as `XiZeroDensity.Bxi_growth` (constant `642`) | `XiHgrow.xi_Hgrow`, `xi_Hgrow_642`, `summable_xi_zeros_inv_sq` | exact |

## Wave 42 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `bl2 a n` (CLDeriv) | `Real.log (n+1) ^ 2 * (n+1:ℝ) ^ (-a)`; summable for `a > 1` | `CLDeriv.summable_bl2`, `bl2_sum_cv` | exact |
| `Cseries_cv (Ldterm p g A s) D` (hypothesis of `LFun_deriv`) | `D = deriv (LFun p g A) s`; the series always converges on `Re s > 0` | `CLDeriv.Ldterm_series_deriv`, `LFun_deriv_halfplane`, `hasSum_neg_deriv_LFun` | exact; hypothesis redundant, `Re s > 1` relaxable to `Re s > 0` |
| `shwL`, `fnwL`, `gwL` (CLHolo3 clamped chart) | `LFun` holomorphic on `{Re s > 0}` (`DifferentiableOn`) | `CLHolo3.LFun_differentiableOn_of_holo` (Rocq route; agrees with `CLHolo2.LFun_differentiableOn`) | exact |
| `tEF f N`; `tfo_L` (CTwistEuler341) | `∏_{q ≤ N+1} ‖1 − f q‖⁻¹ = ‖LF N‖`; `1 ≤ ‖L(a,1)‖³‖L(a+ib,χ)‖⁴‖L(a+2ib,χ²)‖`, `L(s,ψ) = Σ' ψ(n)/n^s`, any `χ : DirichletCharacter ℂ p` | `CTwistEuler341.tEF_eq`, `tfo_LC`, `tfo_dirichletCharacter` | `p` prime, `a > 1` (nothing on `Re s = 1`) |
| `RHSc z` (CZetaStripId) | `z/2 · π^{−z/2} Γ(z/2) · CZetaRegular.Breg z = TDLean.FE.xi z` | `CZetaStripId.XiC_completed_strip`, `xi_eq_Breg_strip`, `xi_eq_zero_iff_zetaCont_eq_zero` | `Re z > 0` (incl. `z = 1`) |
| `NK K`, `LTN'` (NewmanHolo) | `∫ₐᵇ fNewmanC · K`; `LTN' z 0 T = TDLean.Newman.gT' fNewmanC T z` | `NewmanHolo.NK_eq`, `LTN'_eq_gT'`, `LTN_holo` | `K` continuous, `0 ≤ a ≤ b` |
| `gN z` (NewmanTail; `R_complete` limit of `LTN z 0 n`) | `limUnder atTop (LTNn z)` = `TDLean.PNT.gNewman z` | `NewmanTail.gN_eq_gNewman`, `gN_tail_sharp` (`‖g − LTN z 0 T‖ ≤ (Kup+1)e^{−xT}/x`) | exact for `Re z > 0`; Rocq constant 2 not sharp |
| `Lxi t` / `xi_ln_bound` (XiLnBound) | `log ‖ξ z‖ ≤ Lxi ‖z‖ ≤ (\|log M0\| + 3)‖z‖ log ‖z‖` (`‖z‖ ≥ 8`) | `XiLnBound.xi_ln_bound`, `xi_ln_bound_tlogt`; `XiM_neg3` (Rocq `XiM_pos` ∀t false with rpow) | exact (`ln` = `Real.log`, both `0` at `0`) |
| `incl l1 l2` of peel lists (XiPeelEntire) | `l1.Subperm l2` (multiset containment), from order uniqueness by continuity | `XiPeelEntire.peel_subperm`, `xi_peel_directed_mult`, `order_unique` | exact; Rocq has set containment only |
| `ZeroEnum rho` (XiZeroEnum.v; enumeration of ξ's zeros with multiplicity, a hypothesis in Rocq) | `XiZeroEnum.ZeroEnum`; witness `xiEnum : ℕ → ℂ`, `Set.range rho = {z \| XiC z = 0}` | `zeroEnum_exists` (sorted by modulus), `ZeroEnum.range_eq`, `ZeroEnum.tendsto` (clause 2 ↔ `Tendsto ‖rho ·‖ atTop atTop`) | exact; hypothesis now constructed |
| `takeN rho N` (XiZeroEnum.v) | `(List.range N).map rho`; `∑ i ∈ Finset.range N, g (rho i) = sumlist g (takeN rho N)` | `sum_range_eq_sumlist` | exact |
| `invmod`/`Aser` dyadic sums at ξ (XiSumBounds.v) | `∑ x ∈ t, ‖x‖⁻¹` / `∑' ρ : {ξ ρ = 0 ∧ 2^K ≤ ‖ρ‖}, ‖ρ‖⁻²` | `xi_finset_inv1`, `xi_tsum_tail` (constant 642) | exact |

## Wave 43 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `GammaCNe0.Pc Lf z = z·Cexpf(γz)·Cexpf(Lf z)` (Section-parametrised reciprocal Weierstrass factor) | `(Complex.Gamma z)⁻¹` for `Lf = GammaCLogSum.Lf` | `GammaCNe0.Pc_final_eq_inv_Gamma` | exact on `Re z > 0` |
| `zeta_ext (-17)` | `-(bernoulli 18)/18 = -43867/14364`; `TDLean.FE.zetaFE (-17)` | `ZetaNeg17.zeta_ext_neg17_bernoulli`, `ZetaNeg17.zetaFE_neg17` | exact |
| `LFun p g A (mkC 1 t) <> C0` (CLLineNonzero; Rocq needs `χ²` non-principal) | `LFun p g A ⟨1, t⟩ ≠ 0` for every non-principal `χ` mod prime `p`, every `t`; mathlib form: for `χ : DirichletCharacter ℂ p`, `χ ≠ 1`, `Re s ≥ 1`, partial sums of `Σ χ(n) n^{−s}` tend to a nonzero limit | `CLLineNonzero.LFun_line_nonzero_all`, `LFun_ne_zero_of_one_le_re`, `dirichletCharacter_line_ne_zero`, `exists_tendsto_ne_zero` | unconditional (beyond Rocq); `χ²=χ₀, t=0` via `HyperbolaUpper.Lchi1_ne0` |
| `is_Cderiv LFun s (Copp (Cmul Phichi LFun))` (CLLogDeriv) | `HasDerivAt (LFun p g A) (−Phi·L) s`; `logDeriv (LFun p g A) s = −Phichi`; `Phi = −L'/L` | `CLLogDeriv.LFun_logderiv`, `logDeriv_LFun`, `Phichi_eq_neg_logDeriv_LFun` | `Re s > 1`, χ non-principal |
| `Efac z rho` (XiHadamardProd) | `(1 - z * rho⁻¹) * Complex.exp (z * rho⁻¹)` = `CWeierFactor.weierFactor1 (z / rho)` | `XiHadamardProd.Efac_eq_weierFactor1` | exact |
| `Pprod (fun n => Efac z (rho n))` limit (`hadamard_prod_cv`) | `hadProd rho z := ∏' n, Efac z (rho n)` (`HasProd`, locally uniform on `ℂ`, entire) | `XiHadamardProd.hadProd_tendsto`, `hadProd_hasProdLocallyUniformlyOn` | exact for every `ZeroEnum rho` (`zeroEnum_hadSeq`) |
| `minmod l d` (XiZeroModulus) | `min d (min over l of ‖c‖)` (structural recursion) | `XiZeroModulus.minmod_le_in`, `minmod_le_default` | exact |

## Wave 44 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `lterm ρ z n` (CSpecDet) | `(z - ρₙ)⁻¹ + ρₙ⁻¹`; partial sums → `logDeriv (hadProd ρ) z` | `CSpecDet.logDeriv_Pprod`, `CSpecDet.hadProd_logDeriv` | exact (finite `N`); limit cond: `HadSeq ρ`, `z ∉ {ρₙ}` |
| `Phichi p g 0 s` (principal `χ₀`) | `Phi s − log p · p^{−s}/(1 − p^{−s})` = `−logDeriv zetaCont s − …` | `CLPrincipalLogDeriv.Phichi_zero_eq`, `Phichi_zero_eq_logDeriv_zeta` | cond: `p` prime, `g` primitive root, `Re s > 1` |
| `digamma w dG` (ExplicitFormulaDigamma, `dG · (GammaC w)⁻¹`) | `logDeriv Complex.Gamma w` (= mathlib's `Complex.digamma w`, not imported: its file pulls in banned `Gamma.Deligne`) | `ExplicitFormulaDigamma.digamma_eq_logDeriv`, `digamma_GammaC`, `logDeriv_Gamma_half` | `Re w > 0`, `dG = Γ'(w)` (any `dG`: just `dG/GammaC w`) |
| `LambdaC w = Cpw π (−w/2) · GammaC(w/2) · zetaC w` (ZetaStripConfinement) | `π^{−w/2} Γ(w/2) ζ(w)` (`cpow`, `Complex.Gamma`, `TDLean.Zeta.zetaCont`) | `ZetaStripConfinement.LambdaC_completion_strip` | `Re w > 0`, `w ≠ 1` (Rocq: `Re w > 1`) |
| `ccollapses (ceta_partial (crit t))` at a sign change of `xir` (CritLineZeroCollapse) | `ζ(½+it) = 0 ∧ Σ_{i<N} (−1)^i (i+1)^{−(½+it)} → 0` | `CritLineZeroCollapse.crit_sign_change_gives_zeta_eta`; unconditional `three_zero_collapses` | conditional on `xir a·xir b < 0`; discharged on (14,15), (15,22), (22,26) |
| `XiProdFactor.Wlist l z`, `Slist l` (list Weierstrass product, `∑ ρ⁻¹`) | `∏_{ρ∈l} Efac z ρ`, `∑_{ρ∈l} ρ⁻¹`; `Wlist (takeN ρ (N+1)) = Pprod_N` | `XiProdFactor.Wlist_takeN`, `prodfac_Wlist` | exact |
| `hadamard_prod_unif` (ε–N uniform convergence on `‖z‖ ≤ Rr`) | `TendstoUniformlyOn F P atTop (closedBall 0 Rr)` | `XiHadamardUnif.hadamard_prod_unif_iff`, `hadProd_tendstoUniformlyOn` | exact |
| Hadamard factorisation of `ξ` (Rocq: only `ξ = H_N · Pprod_N`) | `ξ z = exp (A + B z) * ∏' n, Efac z ρₙ` | `XiProdFactor.xi_hadamard`, `xi_hadamard_exists` (for `TDLean.FE.xi`) | proved (beyond Rocq) |
| `Zfun` (XirSignZ.v), Hardy's `Z(t) = Re(Uvec t · ζ(½+it))`, `Uvec = A/\|A\|` | no mathlib Hardy `Z`; `Uvec t = π^{−it/2}Γ(¼+it/2)/\|Γ(¼+it/2)\|` (`= e^{iθ(t)}`) | `XirSignZ.Uvec_eq_cpow`, `Uvec_mul_zF_eq` (product real), `abs_Zfun` (`\|Z\| = \|zetaCont(½+it)\|`) | exact |
| `xir t = −cpos t · Zfun t` (Ξ vs Hardy Z) | `TDLean.FE.Zline` (= Ξ, not Hardy's `Z`; opposite sign) | `XirSignZ.xir_sign_Z`, `Zline_eq_neg_cpos_mul_Zfun`; `cpos_pos` | exact |

## Wave 45 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `CriticalDepth.expit d = exp d / (1 + exp d)` / `logit s = ln (s/(1−s))` | `Real.sigmoid`; `logitOrderIso : Set.Ioo 0 1 ≃o ℝ` | `CriticalDepth.expit_eq_sigmoid`, `logitOrderIso` | exact |
| `CListProdBound.prodR f l` | `(l.map f).prod` (and `XiProdFactor.Wlist l z = (l.map (Efac z)).prod`) | `CListProdBound.prodR_eq_prod`, `Wlist_eq_prod` | exact |
| class sum `CDirichletClass.Ares p m σ` diverging at `1⁺` (Dirichlet, prime modulus) | `{q | q.Prime ∧ (q : ZMod p) = a}.Infinite` (shape of banned `Nat.setOf_prime_and_eq_mod_infinite`) | `CClassPartial.class_sum_tendsto_atTop`, `setOf_prime_and_eq_mod_infinite` | exact (prime `p` only) |
| `theta t` (GammaArg) | `−(t/2) log π + arg Γ(¼ + it/2)` in `Real.Angle` (Riemann–Siegel θ mod 2π) | `GammaArg.theta_eq_arg_Gamma`, `theta_angle` | cond: `t ≥ 0` |
| `refl1 z` (ZetaWindowCount) | `1 − starRingEnd ℂ z` | `ZetaWindowCount.refl1_eq` | exact |
| ζ'/ζ ↔ ξ'/ξ bridge (ExplicitFormulaXiZetaBridge header) | `logDeriv zetaCont = logDeriv XiC − 1/z − 1/(z−1) + ½ log π − ½ logDeriv Γ (z/2)` | `ExplicitFormulaXiZetaBridge.logDeriv_zetaCont_eq` | cond: `Re z > 0`, `z ≠ 1`, `ζ z ≠ 0` |
| `Hseq rho N z` (`XiC z · (Pprod N)⁻¹`, XiProdLimit) | `→ exp (A + B z)` off the zeros (Hadamard cofactor) | `XiProdLimit.Hseq_tendsto_hadamard`, `Hseq_limit_eq` | pointwise, `z ∉ range ρ` |
| `rsh M`, `Ttl M` (XiTailProd tail of the zero enumeration) | `n ↦ ρ (n + (M+1))`; `∑' n, ‖ρ (n+M+1)‖⁻²`; tail limit `hadProd (rsh M)` | `XiTailProd.rsh_eq_shift`, `Ttl_eq_tsum`, `hadProd_head_tail`, `tail_tendstoUniformlyOn` | exact |
| `xi_zero_outside` (no list holds all ξ zeros) | `¬ Bornology.IsBounded {z \| XiC z = 0}` | `XiInfinitelyManyZeros.xi_zeros_not_bounded` | exact (beyond Rocq) |

## Wave 46 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `DigammaSeries.digamma_series` (`digamma z dG = −(1/z + γ + Sderiv z)`) | `logDeriv Complex.Gamma z = −(z⁻¹ + γ + Σ' gterm k z)` (`= Complex.digamma`, not imported) | `DigammaSeries.logDeriv_Gamma_eq_series`, `hasSum_logDeriv_Gamma` | exact on `Re z > 0` |
| `ExplicitFormulaXiLogDeriv.XiC_logderiv` (ξ'/ξ via the four factors, `Re z > 1`) | `logDeriv XiC z = B + Σₙ [1/(z−ρₙ) + 1/ρₙ]` (partial sums, any `ZeroEnum ρ`) | `ExplicitFormulaXiLogDeriv.logDeriv_XiC_hadamard`, `logDeriv_zetaCont_hadamard` | exact off the zeros; `B` not computed |
| `Itheta pr M Ma tq n` (ThetaEnclose; rational interval for `theta`) | `theta tq ∈ Set.Icc ilo ihi`; `θ(26) ∈ [5.048, 5.084]`, `≡ −13 log π + arg Γ(¼+13i)` mod 2π | `ThetaEnclose.Itheta_sound_mem`, `theta_26_bounds` (`decide +kernel`), `theta_26_angle` | exact, `tq > 0`, `n ≥ 1` |
| `ZeroEnumG rho Gseq`, `Hcof rho Gseq N` (XiHcof; packaged cofactors, entire cofactor) | `Hcof N = H · hadProd (rsh ρ N)` on all of `ℂ`; `Hcof N z → exp (A + B z)` for every `z` | `XiHcof.zeroEnumG_of_zeroEnum`, `Hcof_eq_tail`, `Hcof_tendsto` | exact; `ZeroEnumG` satisfiable from any `ZeroEnum` |
| `LBexp rr del K` bound on `Pw` (XiProdLower; min. modulus on a good circle) | `exp (LBexp rr del K) ≤ ‖hadProd ρ w‖`; `‖e^{A+Bw}‖ · exp LBexp ≤ ‖ξ w‖` | `XiProdLower.xi_prod_lower_hadProd`, `xi_prod_lower_circle_uncond`, `cofactor_upper_circle` | cond: `‖w‖ = rr` on the circle of `xi_good_radius` |
| `rmin` (sup of lower bounds of zero moduli) | `sInf (‖·‖ '' {z | ξ z = 0})` = `‖xiEnum 0‖` | `XiRmin.rmin_eq_sInf`, `rmin_eq_norm_xiEnum_zero` | exact (attained; `2 < rmin`) |
| `TM` (tail product limit, `proj1_sig`) | `hadProd (rsh ρ M)` = `∏'ₙ Efac z (ρ (M+n+1))` | `XiTMHolo.TM_eq_hadProd` | exact |
| `IZ` (interval `cos θ·Re ζ − sin θ·Im ζ`) | encloses `XirSignZ.Zfun t` (Hardy's `Z`), `t ≥ 0` | `ZSign.IZ_sound`, `IZ_sound_zetaCont` | one-way (soundness) |
| `ZetaNTBound.WM T` (monotone majorant of `Wbnd`) | `ZetaNTBound.WM`; `WM T ≤ 11 log T / log (11/9)` | `ZetaNTBound.Wbnd_le_WM`, `WM_le_log` | exact (T ≥ 3) |
| zero lists `zF z = 0, 0 < Re < 1, 3 ≤ Im ≤ T` (N(T) upper bound) | `ZetaNTBound.NSet T ⊆ ℂ` over `TDLean.Zeta.zetaCont`, `Set.ncard` | `ZetaNTBound.mem_NSet_iff`, `NSet_ncard_le_T_log_T` | exact; upper bound O(T log T) only |

## Wave 47 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `Cinf p g m sig Hs` (CClassLimit; `Re Ftot / (p−1)`) | `∑' k, CDirichletClass.Ares p m σ k` = `Re (CClassPartial.classVal σ)` | `CClassLimit.Cinf_eq_tsum`, `Cinf_eq_classVal`, `class_hasSum` | exact (`σ > 1`) |
| `digamma z dG` bound `Re ≤ 3 + ½ ln(1+(Im z)²)` (DigammaBound, `0 < Re z ≤ 1`) | `(logDeriv Complex.Gamma z).re ≤ 3 + ½ log(1 + z.im²)` | `DigammaBound.re_logDeriv_Gamma_le`, `re_logDeriv_Gamma_half_le` | exact (witness-free) |
| CheapSign boolean certificate (`Izeta2` ∘ `Itheta` ∘ `IZ`, `Qle_bool`) | `decide (thr ≤ i.ilo)` evaluated by `decide +kernel` ⇒ sign of `xir`/Hardy `Z` | `CheapSign.xir_pos_cheap_r`, `chk10_cheap`, `xir_10_pos_cheap` | exact |
| `gext z` (NewmanGExt, `(PhiMinusT (z+1) − 1)/(z+1)`) | `TDLean.PNT.gNewman z`; `= ∫_0^∞ (ψ(e^t)e^{−t} − 1)e^{−zt} dt` on `Re z > 0`; holomorphic on open `gRegion ⊇ {Re z ≥ 0}` | `NewmanGExt.gext_eq_gNewman`, `gext_eq_laplace`, `differentiableOn_gext` | exact on `Re z > −1` |
| `cofval l z` (XiGseqSkolem, cofactor by description) | `ξ z / ∏_{ρ ∈ l}(z − ρ)` off `l`, its entire extension; `IsCof l G ↔ ξ = prodfac l · G ∧ Differentiable ℂ G` | `XiGseqSkolem.cofval_eq_div`, `IsCof_iff`, `zeroEnumG_xiEnum` | exact (`XiPeel l`) |
| `Bub`, `negLBexp_bound` (XiBubBound); Rocq `Bxi_nonneg` ∀s | `exp(−Cu r log²r) ≤ ‖hadProd ρ w‖` on a circle `‖w‖ ∈ [2r,4r]`; `Bxi s < 0` for some `s` with `rpow` | `XiBubBound.hadProd_lower_circle`, `Bxi_nonneg_false` | exact for `r ≥ Rbase`; `Bxi_nonneg` ported for `s ≥ −1` |
| `XiHcofCoh.Qblk ρ M k z` (factor block after index `M`) | `∏ j ∈ range (k+1), Efac z (ρ (M+j+1))` (`Finset.prod`) | `XiHcofCoh.Qblk_eq_prod` (rfl); `Hcof M = e^{A+Bz} · TM M` (`Hcof_eq_exp_mul_TM`) | exact |
| `XiTMSelect.natsel f e` (via `sig_forall_dec`), `Msel r` | `Nat.find` (least `n` with `f n < e`), classical | `natsel_spec`, `natsel_le`; `TM (Msel r) = hadProd (rsh ρ (Msel r))` | exact (Lean index is minimal) |
| `ZeroFreeRegion.region_of_zero'` (β ≤ 1 − 27/(256K), `K` from a bound `M` on ‖ζ'‖) | conditional on `M`; no uniform region | `region_of_zero_zetaCont` (`zetaCont`, `deriv zetaCont`); `region_hyps_of_zero` | conditional (per-zero) |

## Wave 48 additions

| Coq | Lean / mathlib | Bridge | Status |
|---|---|---|---|
| `zeta_zero_free` (ZetaZeroFree; β ≤ 1 − 27/(256 Kg g), `Kg` explicit) | zeros of `TDLean.Zeta.zetaCont` with β > 0, \|g\| ≥ 2; `Kg g ≤ 5488 e⁴ (log(\|g\|+3)+12)⁹` | `ZetaZeroFree.zeta_zero_free_zetaCont`, `Kg_le`, `zeta_zero_free_region` | exact; unconditional |
| MoreZeros `chk35 … chk49` (`vm_compute` of the CheapSign pipeline) | `decide +kernel` on 10-term blocks of `ISum2`, chained (`run`, `chain`) | `MoreZeros.xir_35_neg … xir_49_neg`, `Zfun_signs` | exact (kernel-checked) |
| sign alternation ⇒ zeros (not in Rocq `MoreZeros.v`) | `ZeroCounting.alternation_zeros`, `Set.encard` | `MoreZeros.zeros_26_49`, `nine_le_encard_zeros` | lower bound only |
| `dirichlet_arithmetic_progression` (CDirichletAP; prime p, primitive root g) | `{q \| q.Prime ∧ (q : ZMod p) = m⁻¹}` infinite | `CDirichletAP.dirichlet_ap_infinite`, `dirichlet_ap_noroot`, `dirichlet_ap_modEq` | exact; prime moduli only |
| `BfnT_ne0_unif`, `gext_holo_strip` (BfnUniform; `deln` box radii, `compact_P3`) | `IsCompact.exists_thickening_subset_open` | `BfnUniform.BfnT_ne0_thickening`, `zF_ne0_unif`, `gext_holo_strip_gNewman` | exact (qualitative δ) |
| `gN z` (NewmanGN; limit of `LTN z 0 n`, `Re z > 0`) | `TDLean.PNT.gNewman z`; `Tendsto` in real `T` | `NewmanGN.gN_eq_gext`, `gN_eq_gNewman'`, `gN_zero_eq_gext` | exact; also at z = 0 |
| `Pinf z` (XiHadamardLocal; limit of Hadamard partial products) | `hadProd ρ` (`tprod`) | `XiHadamardLocal.Pinf_eq_hadProd`, `local_H_eq_exp`, `xi_hadamard_global` | exact; local ⇒ global |
