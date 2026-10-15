/-
  TDLean.Spectral.XiProdLimit

  ORACLE: spectral-theory/XiProdLimit.v

  WHAT THE ROCQ FILE PROVES. For an enumeration `ρ` of the zeros of `ξ` (`ZeroEnum ρ`) with
  `‖ρₙ‖ ≥ 1`, and `z` not among the `ρₙ`:
  * `Efac_ne0`, `Pprod_ne0`: the factors and partial products are nonzero off the zeros;
  * `CUn_cv_mod_ge`: a limit of terms eventually `≥ c` in modulus is `≥ c` in modulus;
  * `hadamard_prod_ne0`: the limit `P` of the partial products `∏_{k ≤ N} Efac z ρₖ` is `≠ 0`
    (head product times tail products of modulus `≥ ½`);
  * `CUn_cv_scal`, `CUn_cv_inv` (limit of `c uₙ`, of `uₙ⁻¹`);
  * `Hseq ρ N z := ξ z · (∏_{k ≤ N} Efac z ρₖ)⁻¹`, `Hseq_eq` (it is the cofactor of
    `XiProdFactor.xi_prod_factor` wherever the product is nonzero), and `Hseq_cv`:
    `Hseq ρ N z → ξ z / P` as `N → ∞`.
  All 8 results and the definition `Hseq` are ported (`CUn_cv` as `Tendsto`, per DICTIONARY).
  `hadamard_prod_ne0` is proved here from `XiHadamardProd.hadProd_eq_zero_iff` (the limit is
  `hadProd ρ z`), not by the Rocq head/tail estimate (that estimate is `XiTailProd`).

  BEYOND ROCQ.
  * `hadProd_ne_zero_gen`: the limit is nonzero for every `HadSeq` (`‖ρₙ‖ ≥ 1`,
    `∑ ‖ρₙ‖⁻² < ∞`); `ZeroEnum` is not needed, and for a `ZeroEnum` the hypothesis
    `‖ρₙ‖ ≥ 1` is a theorem (`XiHadamardProd.zeroEnum_hadSeq`): `hadamard_prod_ne0_uncond`.
  * `Hseq_tendsto_hadamard`: the limit of `Hseq` IS Hadamard's cofactor: there are `A B` with
    `Hseq ρ N z → exp (A + B z)` for every `z` off the zeros (`XiProdFactor.xi_hadamard`),
    and `Hseq_limit_eq`: the limit `ξ z / hadProd ρ z` extends to an entire zero-free
    function (`XiHadamardProd.xi_eq_hadProd_mul`). So the header's "`H_N` is forced to
    converge" holds pointwise off the zeros, to `e^{A + Bz}`.

  FINDINGS. All true as stated, none vacuous (`ZeroEnum` exists: `XiZeroEnum.zeroEnum_exists`;
  `Hlow` holds for every enumeration). The convergence is pointwise and only off the zeros;
  at a zero `ρₙ` the Rocq `Hseq` divides by `0`. Nothing about where the zeros lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiProdFactor
import TDLean.Spectral.XiHadamardUnif

namespace TDLean.Spectral.XiProdLimit

open Finset Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHadamardProd (Efac hadProd HadSeq zeroEnum_hadSeq)

/-! ## A. Factors are nonzero off the zero set -/

/-- ORACLE: spectral-theory/XiProdLimit.v : Efac_ne0. -/
theorem Efac_ne0 (z rho : ℂ) (hr : rho ≠ 0) (hz : z ≠ rho) : Efac z rho ≠ 0 :=
  fun h => hz ((XiHadamardProd.Efac_eq_zero_iff hr).1 h)

/-- ORACLE: spectral-theory/XiProdLimit.v : Pprod_ne0. -/
theorem Pprod_ne0 (f : ℕ → ℂ) (N : ℕ) (hf : ∀ k, f k ≠ 0) : Pprod f N ≠ 0 :=
  prod_ne_zero_iff.2 fun k _ => hf k

/-! ## B. A limit of terms bounded below is bounded below -/

/-- ORACLE: spectral-theory/XiProdLimit.v : CUn_cv_mod_ge. -/
theorem CUn_cv_mod_ge (u : ℕ → ℂ) (l : ℂ) (c : ℝ) (N0 : ℕ) (hcv : Tendsto u atTop (𝓝 l))
    (hge : ∀ n, N0 ≤ n → c ≤ ‖u n‖) : c ≤ ‖l‖ :=
  ge_of_tendsto hcv.norm (eventually_atTop.2 ⟨N0, hge⟩)

/-! ## C. The limit product is nonzero -/

theorem rho_ne0 {rho : ℕ → ℂ} (hlow : ∀ n, 1 ≤ ‖rho n‖) (n : ℕ) : rho n ≠ 0 := fun h => by
  have := hlow n; rw [h, norm_zero] at this; linarith

/-- **Beyond Rocq.** For any `HadSeq ρ` and `z` off the `ρₙ`, the limit of the partial
products is nonzero (it is `hadProd ρ z`). -/
theorem hadProd_ne_zero_gen {rho : ℕ → ℂ} (hs : HadSeq rho) (z : ℂ) (hz : ∀ n, z ≠ rho n)
    (P : ℂ) (hP : Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 P)) : P ≠ 0 := by
  rw [tendsto_nhds_unique hP (XiHadamardProd.hadProd_tendsto hs z)]
  intro h0
  obtain ⟨n, hn⟩ := (XiHadamardProd.hadProd_eq_zero_iff hs z).1 h0
  exact hz n hn.symm

/-- ORACLE: spectral-theory/XiProdLimit.v : hadamard_prod_ne0.
For a `ZeroEnum ρ` with `‖ρₙ‖ ≥ 1` and `z` off the `ρₙ`, the limit `P` of the partial
products `∏_{k ≤ N} Efac z ρₖ` is nonzero. -/
theorem hadamard_prod_ne0 (rho : ℕ → ℂ) (He : ZeroEnum rho) (hlow : ∀ n, 1 ≤ ‖rho n‖)
    (z : ℂ) (hz : ∀ n, z ≠ rho n) (P : ℂ)
    (hP : Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 P)) : P ≠ 0 :=
  hadProd_ne_zero_gen ⟨hlow, (zeroEnum_hadSeq He).2⟩ z hz P hP

/-- `hadamard_prod_ne0` without `‖ρₙ‖ ≥ 1` (a theorem for every `ZeroEnum`). -/
theorem hadamard_prod_ne0_uncond (rho : ℕ → ℂ) (He : ZeroEnum rho) (z : ℂ)
    (hz : ∀ n, z ≠ rho n) (P : ℂ)
    (hP : Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 P)) : P ≠ 0 :=
  hadProd_ne_zero_gen (zeroEnum_hadSeq He) z hz P hP

/-! ## D. Limit arithmetic -/

/-- ORACLE: spectral-theory/XiProdLimit.v : CUn_cv_scal. -/
theorem CUn_cv_scal (c : ℂ) (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => c * u n) atTop (𝓝 (c * l)) :=
  h.const_mul c

/-- ORACLE: spectral-theory/XiProdLimit.v : CUn_cv_inv.
(The hypothesis `∀ n, uₙ ≠ 0` is not needed in Lean.) -/
theorem CUn_cv_inv (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) (hl : l ≠ 0)
    (_hu : ∀ n, u n ≠ 0) : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 l⁻¹) :=
  h.inv₀ hl

/-! ## E. The cofactor sequence and its limit -/

/-- ORACLE (definition): spectral-theory/XiProdLimit.v : Hseq.
`ξ z · (∏_{k ≤ N} Efac z ρₖ)⁻¹`. -/
noncomputable def Hseq (rho : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  XiC z * (Pprod (fun k => Efac z (rho k)) N)⁻¹

/-- ORACLE: spectral-theory/XiProdLimit.v : Hseq_eq.
`Hseq` is the cofactor of `XiProdFactor.xi_prod_factor` wherever the product is nonzero. -/
theorem Hseq_eq (rho : ℕ → ℂ) (N : ℕ) (z : ℂ) (H : ℂ → ℂ)
    (hid : ∀ w, XiC w = H w * Pprod (fun k => Efac w (rho k)) N)
    (hne : Pprod (fun k => Efac z (rho k)) N ≠ 0) : H z = Hseq rho N z := by
  unfold Hseq; rw [hid z, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- ORACLE: spectral-theory/XiProdLimit.v : Hseq_cv.
Off the zeros, `Hseq ρ N z → ξ z · P⁻¹` where `P` is the limit of the partial products. -/
theorem Hseq_cv (rho : ℕ → ℂ) (He : ZeroEnum rho) (hlow : ∀ n, 1 ≤ ‖rho n‖) (z : ℂ)
    (hz : ∀ n, z ≠ rho n) (P : ℂ)
    (hP : Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 P)) :
    Tendsto (fun N => Hseq rho N z) atTop (𝓝 (XiC z * P⁻¹)) := by
  have hPne := hadamard_prod_ne0 rho He hlow z hz P hP
  have hfne : ∀ k, Efac z (rho k) ≠ 0 := fun k => Efac_ne0 z _ (rho_ne0 hlow k) (hz k)
  exact CUn_cv_scal _ _ _ (CUn_cv_inv _ _ hP hPne fun N => Pprod_ne0 _ N hfne)

/-! ## Beyond Rocq: the limit is Hadamard's cofactor `e^{A + Bz}` -/

/-- **The limit of `Hseq` is the Weierstrass cofactor**: `ξ z / hadProd ρ z`, which agrees
off the zeros with an entire nowhere-zero `H` satisfying `ξ = hadProd ρ · H`. -/
theorem Hseq_limit_eq {rho : ℕ → ℂ} (He : ZeroEnum rho) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ (∀ z, XiC z = hadProd rho z * H z) ∧
      ∀ z, (∀ n, z ≠ rho n) → Tendsto (fun N => Hseq rho N z) atTop (𝓝 (H z)) := by
  obtain ⟨H, hH, hne, hid⟩ := XiHadamardProd.xi_eq_hadProd_mul He
  have hs := zeroEnum_hadSeq He
  refine ⟨H, hH, hne, hid, fun z hz => ?_⟩
  have hc := Hseq_cv rho He hs.1 z hz _ (XiHadamardProd.hadProd_tendsto hs z)
  have hP0 := hadProd_ne_zero_gen hs z hz _ (XiHadamardProd.hadProd_tendsto hs z)
  rwa [hid z, mul_comm (hadProd rho z), mul_assoc, mul_inv_cancel₀ hP0, mul_one] at hc

/-- **`Hseq ρ N z → e^{A + Bz}`** off the zeros, with `A B` the constants of Hadamard's
factorisation `ξ z = e^{A + Bz} hadProd ρ z` (`XiProdFactor.xi_hadamard`). -/
theorem Hseq_tendsto_hadamard {rho : ℕ → ℂ} (He : ZeroEnum rho) :
    ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
      ∀ z, (∀ n, z ≠ rho n) →
        Tendsto (fun N => Hseq rho N z) atTop (𝓝 (Complex.exp (A + B * z))) := by
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard He
  have hs := zeroEnum_hadSeq He
  refine ⟨A, B, hAB, fun z hz => ?_⟩
  have hc := Hseq_cv rho He hs.1 z hz _ (XiHadamardProd.hadProd_tendsto hs z)
  have hP0 := hadProd_ne_zero_gen hs z hz _ (XiHadamardProd.hadProd_tendsto hs z)
  rwa [hAB z, mul_assoc, mul_inv_cancel₀ hP0, mul_one] at hc

end TDLean.Spectral.XiProdLimit
