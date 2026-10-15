/-
  TDLean.Spectral.CSpecDet

  ORACLE: spectral-theory/CSpecDet.v

  WHAT THE ROCQ FILE PROVES. Derivatives of the genus-one Weierstrass factor
  `Efac z ρ = (1 − z/ρ) e^{z/ρ}` (`XiHadamardProd.Efac`) and of its finite products:
  * `isd_val`: rewriting the value of a derivative;
  * `Efac_deriv`: `d/dz Efac z ρ = −(z/ρ²) e^{z/ρ}`, for every `ρ` (incl. `ρ = 0`, `0⁻¹ = 0`);
  * `lterm ρ z n = 1/(z − ρₙ) + 1/ρₙ` (definition);
  * `Efac_logderiv`: `d/dz Efac z ρ = Efac z ρ · (1/(z − ρ) + 1/ρ)` for `ρ ≠ 0`, `z ≠ ρ`;
  * `Pprod_logderiv`: for `P_N(z) = ∏_{k ≤ N} Efac z ρₖ`, `P_N' = P_N · Σ_{k ≤ N} lterm ρ z k`
    when no `ρₖ` is `0` or `z`.
  All four results and `lterm` are ported with their names; `is_Cderiv F z d` is
  `HasDerivAt F d z` (`Holomorphic.is_Cderiv_iff_hasDerivAt`), `Pprod`/`Cpsum` are
  `CInfProd.Pprod`/`CSeries.Cpsum`.

  BEYOND ROCQ.
  * `logDeriv_Pprod`: mathlib's `logDeriv P_N z = Σ_{k ≤ N} lterm ρ z k`.
  * `hadProd_logDeriv`: the infinite version the header describes but the file does NOT prove:
    for `HadSeq ρ` (`‖ρₙ‖ ≥ 1`, `Σ ‖ρₙ‖⁻² < ∞`) and `z` not among the `ρₙ`, the partial sums
    `Σ_{k ≤ N} (1/(z − ρₖ) + 1/ρₖ)` converge to `logDeriv (hadProd ρ) z` (derivatives of the
    locally uniformly convergent partial products, `TendstoLocallyUniformlyOn.deriv`).

  FINDINGS. All four Rocq results are true, none vacuous. The NAME and header overclaim:
  no operator, determinant `det₂(I − K)`, Hilbert–Schmidt class or trace occurs; the
  "spectral determinant" is the Weierstrass product over an arbitrary sequence `ρ`. The header's
  "regularized resolvent trace" `(d/dz) log det₂ = Σ_ρ [1/(z−ρ) + 1/ρ]` (convergence via
  `T_M'/T_M → 0`) is not in the Rocq file, which stops at FINITE products; it is
  `hadProd_logDeriv` here. Nothing about ζ, ξ's zeros or RH.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.XiHadamardProd
import Mathlib.Analysis.Calculus.LogDeriv

namespace TDLean.Spectral.CSpecDet

open Finset Filter Topology
open TDLean.Spectral.XiHadamardProd (Efac HadSeq hadProd hadProd_hasProdLocallyUniformlyOn
  differentiable_Efac hadProd_eq_zero_iff Efac_eq_zero_iff)
open TDLean.Spectral.CInfProd (Pprod Pprod_S)
open TDLean.Spectral.CSeries (Cpsum)

/-- ORACLE: spectral-theory/CSpecDet.v : isd_val. -/
theorem isd_val (F : ℂ → ℂ) (z d d' : ℂ) (H : HasDerivAt F d z) (E : d = d') :
    HasDerivAt F d' z := E ▸ H

/-! ## A. the Weierstrass factor, differentiated -/

/-- ORACLE: spectral-theory/CSpecDet.v : Efac_deriv. Pole-free, no hypothesis on `ρ`. -/
theorem Efac_deriv (rho z : ℂ) :
    HasDerivAt (fun w => Efac w rho) (-(z * (rho⁻¹ * rho⁻¹) * Complex.exp (z * rho⁻¹))) z := by
  have hu : HasDerivAt (fun w => w * rho⁻¹) rho⁻¹ z := hasDerivAt_mul_const _
  have h := ((hasDerivAt_const z (1 : ℂ)).sub hu).mul hu.cexp
  unfold Efac
  exact isd_val _ _ _ _ h (by simp only [Pi.sub_apply]; ring)

/-- ORACLE: spectral-theory/CSpecDet.v : lterm. `1/(z − ρₙ) + 1/ρₙ`. -/
noncomputable def lterm (rho : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ := (z - rho n)⁻¹ + (rho n)⁻¹

/-- ORACLE: spectral-theory/CSpecDet.v : Efac_logderiv. -/
theorem Efac_logderiv (rho z : ℂ) (hr : rho ≠ 0) (hz : z ≠ rho) :
    HasDerivAt (fun w => Efac w rho) (Efac z rho * ((z - rho)⁻¹ + rho⁻¹)) z := by
  refine isd_val _ _ _ _ (Efac_deriv rho z) ?_
  have hzr : z - rho ≠ 0 := sub_ne_zero.2 hz
  unfold Efac
  field_simp
  ring

/-! ## B. the finite product: log-derivative = partial sum -/

/-- ORACLE: spectral-theory/CSpecDet.v : Pprod_logderiv. -/
theorem Pprod_logderiv (rho : ℕ → ℂ) (z : ℂ) (N : ℕ) (hne : ∀ k, rho k ≠ 0)
    (hz : ∀ k, z ≠ rho k) :
    HasDerivAt (fun w => Pprod (fun k => Efac w (rho k)) N)
      (Pprod (fun k => Efac z (rho k)) N * Cpsum (lterm rho z) N) z := by
  induction N with
  | zero =>
    have h := Efac_logderiv (rho 0) z (hne 0) (hz 0)
    simpa [Pprod, Cpsum, lterm] using h
  | succ N ih =>
    have e : (fun w => Pprod (fun k => Efac w (rho k)) (N + 1))
        = fun w => Pprod (fun k => Efac w (rho k)) N * Efac w (rho (N + 1)) :=
      funext fun w => Pprod_S _ N
    rw [e, Pprod_S]
    refine isd_val _ _ _ _ (ih.mul (Efac_logderiv (rho (N + 1)) z (hne _) (hz _))) ?_
    simp only [Cpsum, lterm]
    ring

/-! ## C. Beyond Rocq -/

/-- **mathlib's `logDeriv` of a finite Weierstrass product is the partial sum of `lterm`.** -/
theorem logDeriv_Pprod (rho : ℕ → ℂ) (z : ℂ) (N : ℕ) (hne : ∀ k, rho k ≠ 0)
    (hz : ∀ k, z ≠ rho k) :
    logDeriv (fun w => Pprod (fun k => Efac w (rho k)) N) z = Cpsum (lterm rho z) N := by
  have hP : Pprod (fun k => Efac z (rho k)) N ≠ 0 := by
    rw [Pprod, prod_ne_zero_iff]
    exact fun k _ h0 => hz k ((Efac_eq_zero_iff (hne k)).1 h0)
  rw [logDeriv_apply, (Pprod_logderiv rho z N hne hz).deriv, mul_div_cancel_left₀ _ hP]

/-- **The regularized trace**: for `HadSeq ρ` and `z ∉ {ρₙ}`, the partial sums of
`Σ (1/(z − ρₙ) + 1/ρₙ)` converge to `logDeriv (hadProd ρ) z` (`hadProd ρ = ∏' Efac · ρₙ`). -/
theorem hadProd_logDeriv {rho : ℕ → ℂ} (h : HadSeq rho) {z : ℂ} (hz : ∀ k, z ≠ rho k) :
    Tendsto (fun N => Cpsum (lterm rho z) N) atTop (𝓝 (logDeriv (hadProd rho) z)) := by
  have hne : ∀ n, rho n ≠ 0 := fun n hc => by
    have := h.1 n; rw [hc, norm_zero] at this; linarith
  set F : ℕ → ℂ → ℂ := fun N w => ∏ i ∈ range N, Efac w (rho i) with hF
  have hU := (hadProd_hasProdLocallyUniformlyOn h).tendstoLocallyUniformlyOn_finsetRange
  have hdiff : ∀ N, DifferentiableOn ℂ (F N) Set.univ := fun N =>
    (Differentiable.fun_finset_prod fun i _ => differentiable_Efac (rho i)).differentiableOn
  have hD := (hU.deriv (Eventually.of_forall hdiff) isOpen_univ).tendsto_at (Set.mem_univ z)
  have hV := hU.tendsto_at (Set.mem_univ z)
  have h0 : hadProd rho z ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (hadProd_eq_zero_iff h z).1 h0
    exact hz n hn.symm
  have hlim := ((tendsto_add_atTop_iff_nat 1).2 hD).div ((tendsto_add_atTop_iff_nat 1).2 hV) h0
  rw [logDeriv_apply]
  refine hlim.congr fun N => ?_
  change deriv (fun w => Pprod (fun k => Efac w (rho k)) N) z
    / Pprod (fun k => Efac z (rho k)) N = _
  rw [← logDeriv_apply, logDeriv_Pprod rho z N hne hz]

end TDLean.Spectral.CSpecDet
