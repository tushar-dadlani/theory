/-
  TDLean.Spectral.BerryKeatingDilation

  ORACLE: spectral-theory/BerryKeatingDilation.v

  What the Rocq file proves. A "boundary condition" is any `B : ℝ → ℂ`, with
  `spec B t :↔ B t = 0`. For `Bxi t = XiC (½ + it)`: `spec Bxi t ↔ XiC (crit t) = 0`
  (`spec_Bxi_zero`, restated as `dilation_spectrum_is_zeros`) `↔ xir t = 0` (`spec_Bxi_xir`).
  Under the hypothesis `RH_XiC`, every zero `z` of `XiC` is `crit (Im z)` with
  `spec Bxi (Im z)` (`RH_zeros_are_Bxi_spectrum`). `mellin a c = c^{−a} Γ(a)`
  (`dilation_is_character`, i.e. `MellinKernel.mellin_scale`). For any `zord : ℕ → ℝ`,
  `Hdil = Dmul zord` (the diagonal multiplication operator) has `Hdil (e n) = zord n · e n` and
  `⟨Hdil e n, e n⟩ = zord n` (`Hdil_eigen`, `Hdil_matrix_elt`).

  What it does not prove. No dilation operator `−i(x d/dx + ½)` is defined anywhere in the
  file; the "Hamiltonian" `Hdil` is the diagonal operator with whatever real numbers
  `zord n` are supplied. Nothing about where the zeros of `ξ` lie is proved; RH enters only
  as the hypothesis `RH_XiC` (a `Prop`, unproved).

  Mathlib identifications (beyond Rocq). For bounded `zord` (`|zord n| ≤ M`), `Hdil` is the
  self-adjoint `Ell2Operator.DmulL zord M` on `lp _ 2` (`Hdil_isSelfAdjoint`), and its
  spectrum in `ℓ² →L[ℝ] ℓ²` is `closure (range zord)` (`Hdil_spectrum`).

  Findings.
  * `dilation_spectrum_is_zeros` is misnamed: it is `spec_Bxi_zero`, the unfolding of two
    definitions; no dilation or spectrum of an operator is involved.
  * `Hdil_eigen_real` (`∃ r, zord n = r`), `Hdil_eigen_boundary` and `Hdil_Bxi_spectrum` are
    tautologies (the conclusion is the hypothesis, or a real number is a real number).
  * `hilbert_polya_target` is NOT a Hilbert–Pólya statement: it only asks for a sequence
    enumerating the critical-line zeros of `XiC`. It is equivalent to the existence of ONE zero
    of `Ξ = xir` on the real line (`hilbert_polya_target_iff`), since the zeros of the
    nonzero entire `XiC` are isolated, hence countable (`countable_critical_zeros`). It says
    nothing about off-line zeros or RH. That a real zero of `Ξ` exists (Hardy; the first at
    `t ≈ 14.13`) is not proved here: `hilbert_polya_target` is kept as a `def … : Prop`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2Spectral
import TDLean.Spectral.MellinKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace TDLean.Spectral.BerryKeatingDilation

open Filter Topology Complex
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC XiC_zero_one)
open TDLean.Spectral.CoherenceSingularity (crit xir XiC_crit_eq RH_XiC RH_zeros_reach_R)
open TDLean.Spectral.Ell2 (ip)
open TDLean.Spectral.Ell2Basis (e)
open TDLean.Spectral.Ell2Operator (Dmul DmulL)
open TDLean.Spectral.GammaReal (mellin Gam)

/-! ## A. The boundary-condition interface -/

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : Boundary. -/
abbrev Boundary := ℝ → ℂ

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : spec.
The zero set of `B`. -/
def spec (B : Boundary) (t : ℝ) : Prop := B t = 0

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : RtoC_eq_C0. -/
theorem RtoC_eq_C0 (r : ℝ) : (r : ℂ) = 0 ↔ r = 0 := Complex.ofReal_eq_zero

/-! ## B. The Mellin scaling character -/

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : dilation_character.
`c^{−a}` (Rocq's `Rpower c (−a)`; equal to `Real.rpow` for `c > 0`). -/
noncomputable def dilation_character (a c : ℝ) : ℝ := c ^ (-a)

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : dilation_is_character.
`∫₀^∞ t^{a−1} e^{−ct} dt = c^{−a} Γ(a)`. -/
theorem dilation_is_character (a c : ℝ) (Ha : 0 < a) (Hc : 0 < c) :
    mellin a c = dilation_character a c * Gam a :=
  MellinKernel.mellin_scale a c Ha Hc

/-- The same with mathlib's `Real.Gamma`. -/
theorem dilation_is_character_Gamma (a c : ℝ) (Ha : 0 < a) (Hc : 0 < c) :
    mellin a c = dilation_character a c * Real.Gamma a :=
  MellinKernel.mellin_scale_Gamma a c Ha Hc

/-! ## C. The boundary `Bxi` -/

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : Bxi.
`Bxi t = XiC (½ + it)`. -/
noncomputable def Bxi (t : ℝ) : ℂ := XiC (crit t)

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : spec_Bxi_zero. -/
theorem spec_Bxi_zero (t : ℝ) : spec Bxi t ↔ XiC (crit t) = 0 := Iff.rfl

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : spec_Bxi_xir.
`spec Bxi t ↔ Ξ(t) = 0` (`xir t = Re ξ(½ + it)`). -/
theorem spec_Bxi_xir (t : ℝ) : spec Bxi t ↔ xir t = 0 := by
  rw [spec, Bxi, XiC_crit_eq, RtoC_eq_C0]

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : dilation_spectrum_is_zeros.
Misnamed: this is `spec_Bxi_zero` (definitional), no dilation operator is involved. -/
theorem dilation_spectrum_is_zeros (t : ℝ) : spec Bxi t ↔ XiC (crit t) = 0 :=
  spec_Bxi_zero t

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : RH_zeros_are_Bxi_spectrum.
IF `RH_XiC` (unproved), every zero `z` of `XiC` is `crit (Im z)` and `spec Bxi (Im z)`. -/
theorem RH_zeros_are_Bxi_spectrum (HRH : RH_XiC) (z : ℂ) (hz : XiC z = 0) :
    z = crit z.im ∧ spec Bxi z.im := by
  have h := RH_zeros_reach_R.1 HRH z hz
  exact ⟨h, by rw [spec, Bxi, ← h]; exact hz⟩

/-! ## D. The diagonal realisation -/

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : Hdil.
The diagonal multiplication operator by `zord`. -/
def Hdil (zord : ℕ → ℝ) : (ℕ → ℝ) → (ℕ → ℝ) := Dmul zord

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : Hdil_eigen. -/
theorem Hdil_eigen (zord : ℕ → ℝ) (n m : ℕ) : Hdil zord (e n) m = zord n * e n m :=
  Ell2Basis.Dmul_eigen zord n m

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : Hdil_matrix_elt.
`⟨D_zord e n, e n⟩ = zord n` (Rocq's `ip` carries the `ℓ²` proofs `Ell2_diag_e`, `Ell2_e`). -/
theorem Hdil_matrix_elt (zord : ℕ → ℝ) (n : ℕ) : ip (Dmul zord (e n)) (e n) = zord n :=
  Ell2Zeta.diag_matrix_elt zord n

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : Hdil_eigen_real.
Tautology: a real number is equal to some real number. -/
theorem Hdil_eigen_real (zord : ℕ → ℝ) (n : ℕ) : ∃ r : ℝ, zord n = r := ⟨zord n, rfl⟩

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : Hdil_eigen_boundary.
Tautology: the conclusion is the hypothesis. -/
theorem Hdil_eigen_boundary (B : Boundary) (zord : ℕ → ℝ) (Hzord : ∀ n, spec B (zord n))
    (n : ℕ) : B (zord n) = 0 := Hzord n

/-- ORACLE: spectral-theory/BerryKeatingDilation.v : Hdil_Bxi_spectrum.
Tautology: the conclusion is the hypothesis. -/
theorem Hdil_Bxi_spectrum (zord : ℕ → ℝ) (Hz : ∀ n, spec Bxi (zord n)) (n : ℕ) :
    XiC (crit (zord n)) = 0 := Hz n

/-- For bounded `zord`, the operator on `lp _ 2` is self-adjoint (mathlib's
`IsSelfAdjoint`). -/
theorem Hdil_isSelfAdjoint (zord : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |zord n| ≤ M) :
    IsSelfAdjoint (DmulL zord M Ha) :=
  Ell2Operator.DmulL_isSelfAdjoint zord M Ha

/-- For bounded `zord`, the spectrum of the operator is `closure (range zord)`. -/
theorem Hdil_spectrum (zord : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |zord n| ≤ M) :
    spectrum ℝ (DmulL zord M Ha) = closure (Set.range zord) :=
  Ell2Spectral.spectrum_DmulL zord M Ha

/-! ## E. The "Hilbert–Pólya target" -/

/-- ORACLE (definition): spectral-theory/BerryKeatingDilation.v : hilbert_polya_target.
A sequence of real zeros of `Ξ` reaching every zero of `XiC` on `Re z = ½`. Despite the name,
this is equivalent to `∃ t, xir t = 0` (`hilbert_polya_target_iff`); it is not proved here. -/
def hilbert_polya_target : Prop :=
  ∃ zord : ℕ → ℝ, (∀ n, spec Bxi (zord n)) ∧
    ∀ z : ℂ, XiC z = 0 → z.re = 2⁻¹ → ∃ n, z = crit (zord n)

/-- The zeros of `XiC` are isolated (`XiC` is entire and `XiC 0 = ½`), hence countable. -/
theorem countable_zeros_XiC : {z : ℂ | XiC z = 0}.Countable := by
  set Z := {z : ℂ | XiC z = 0}
  have han : AnalyticOnNhd ℂ XiC Set.univ := fun z _ => differentiable_XiC.analyticAt z
  have hne : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, XiC w ≠ 0 := by
    intro z
    rcases (han z trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z) h (Set.mem_univ (0 : ℂ))
      rw [XiC_zero_one.1] at this; norm_num at this
    · exact h
  have hd : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro z _
    rw [inf_principal_eq_bot]
    exact hne z
  have : Countable Z := (TopologicalSpace.separableSpace_iff_countable).1 inferInstance
  exact Set.countable_coe_iff.1 this

theorem crit_injective : Function.Injective crit := fun a b h => by
  simpa [crit] using congrArg Complex.im h

/-- The real zeros of `Ξ` (equivalently the ordinates of zeros of `XiC` on `Re z = ½`) form a
countable set. -/
theorem countable_critical_zeros : {t : ℝ | xir t = 0}.Countable := by
  have h : {t : ℝ | xir t = 0} = crit ⁻¹' {z : ℂ | XiC z = 0} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_preimage, XiC_crit_eq, RtoC_eq_C0]
  rw [h]; exact countable_zeros_XiC.preimage crit_injective

/-- Finding: `hilbert_polya_target` holds iff `Ξ` has at least one real zero. It is a
countability statement, not a spectral realisation and not RH. -/
theorem hilbert_polya_target_iff : hilbert_polya_target ↔ ∃ t : ℝ, xir t = 0 := by
  constructor
  · rintro ⟨zord, hz, -⟩; exact ⟨zord 0, (spec_Bxi_xir _).1 (hz 0)⟩
  · rintro ⟨t, ht⟩
    obtain ⟨zord, hr⟩ := countable_critical_zeros.exists_eq_range ⟨t, ht⟩
    refine ⟨zord, fun n => (spec_Bxi_xir _).2 ?_, fun z hz hre => ?_⟩
    · have : zord n ∈ Set.range zord := ⟨n, rfl⟩
      rw [← hr] at this; exact this
    · have hc : z = crit z.im := by apply Complex.ext <;> simp [crit, hre]
      have : z.im ∈ Set.range zord := by
        rw [← hr]; change xir z.im = 0
        rw [← RtoC_eq_C0, ← XiC_crit_eq, ← hc]; exact hz
      obtain ⟨n, hn⟩ := this
      exact ⟨n, by rw [hn]; exact hc⟩

end TDLean.Spectral.BerryKeatingDilation
