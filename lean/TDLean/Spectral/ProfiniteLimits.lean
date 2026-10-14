/-
  TDLean.Spectral.ProfiniteLimits

  ORACLE: spectral-theory/ProfiniteLimits.v

  WHAT IS PROVED. For `p ≥ 2`, in the coherent-residue model `Zp p` of `PadicIntegers`:
  * `embZp p z` embeds a natural number (digits `z mod pⁿ`, `projZ_embZp`);
  * `p^k → 0` levelwise: at level `n`, `p^k` has digit `0` for every `k ≥ n`
    (`padic_pow_cv_zero`, `padic_pow_to_Zzero`);
  * the chain-tower top goes to `0` (`padic_top_is_zero`, from `ProfiniteBridge.Phi_infty`),
    and `Zbot = emb 0` is the least element of `InvLim` (`bot_least`);
  * over ℝ, `(p^k)⁻¹ → 0` (`padic_radius_cv0`, Rocq `Un_cv`) and `k · ln p → +∞`
    (`padic_logsize_diverges`, Rocq `cv_infty`); master `infinity_zero_neginfty`.
  All 8 Rocq results ported (plus `embZp`, `Zbot`).

  TRANSCRIPTION. Rocq `Un_cv`, `cv_infty`, `ln` are `CoqReals.Un_cv`, `cv_infty`, `ln`
  (transcriptions of the stdlib definitions); `INR (p^k)` is `((p ^ k : ℕ) : ℝ)`.

  MATHLIB IDENTIFICATIONS (`p` prime, `PadicIntegers.zpEquivPadicInt : Zp p ≃+* ℤ_[p]`,
  `InvLimit.orderIsoENat : ℕ∞ ≃o InvLim`).
  * `embZp p z` is the cast `(z : ℤ_[p])` (`zpEquivPadicInt_embZp`).
  * `p^k → 0` in the topology of `ℤ_[p]` (`tendsto_padic_pow`); the Rocq "radius"
    `(p^k)⁻¹` is the `p`-adic norm `‖(p : ℤ_[p])^k‖` (`norm_padic_pow_eq_radius`) and the
    Rocq "log-size" `k · ln p` is `−log ‖(p : ℤ_[p])^k‖` (`log_norm_padic_pow`).
  * `Un_cv`/`cv_infty` become `Tendsto … (𝓝 0)` / `Tendsto … atTop` (`tendsto_radius`,
    `tendsto_logsize`).
  * `Zbot = orderIsoENat 0` and it is the bottom of `InvLim` (`Zbot_eq_orderIsoENat`,
    `isBot_Zbot`); `infty = orderIsoENat ⊤` (`InvLimit.orderIsoENat_top`).

  FINDINGS. All true as stated, none vacuous. The hypothesis `2 ≤ p` is not used in
  `padic_pow_cv_zero` / `padic_pow_to_Zzero` (`padic_pow_cv_zero'` holds for every `p`).
  The "−∞" of the header is the divergence `−log ‖p^k‖_p → +∞`, stated as Rocq does with the
  negated sequence; there is no extended-real object. The Rocq "Reals layer" uses classical
  axioms; Lean `[propext, Classical.choice, Quot.sound]` throughout.
-/
import TDLean.Spectral.ProfiniteBridge
import TDLean.Spectral.CoqReals
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TDLean.Spectral.ProfiniteLimits

open Filter Topology
open TDLean.Spectral.PadicIntegers TDLean.Spectral.InvLimit TDLean.Spectral.ChainTower
open TDLean.Spectral.ProfiniteBridge

/-! ## 1. Zero as the limit of `p^k` in the tower -/

/-- Rocq `embZp p z`: the natural number `z` in `Zp p` (digits `z mod pⁿ`). -/
def embZp (p z : ℕ) : Zp p := ⟨fun n => z % p ^ n, fun n => (nested_mod p z n).symm⟩

/-- ORACLE: spectral-theory/ProfiniteLimits.v : projZ_embZp. -/
theorem projZ_embZp (p z n : ℕ) : projZ p n (embZp p z) = z % p ^ n := rfl

/-- The digit of `p^k` at level `n ≤ k` is `0`, for every `p`. -/
theorem padic_pow_cv_zero' (p n k : ℕ) (hk : n ≤ k) : projZ p n (embZp p (p ^ k)) = 0 := by
  rw [projZ_embZp, show k = n + (k - n) by omega, pow_add]
  exact Nat.mul_mod_right _ _

/-- ORACLE: spectral-theory/ProfiniteLimits.v : padic_pow_cv_zero.
(`2 ≤ p` is not needed: `padic_pow_cv_zero'`.) -/
theorem padic_pow_cv_zero (p n : ℕ) (_Hp : 2 ≤ p) :
    ∃ K, ∀ k, K ≤ k → projZ p n (embZp p (p ^ k)) = 0 :=
  ⟨n, fun k hk => padic_pow_cv_zero' p n k hk⟩

/-- ORACLE: spectral-theory/ProfiniteLimits.v : padic_pow_to_Zzero. -/
theorem padic_pow_to_Zzero (p n k : ℕ) (_Hp : 2 ≤ p) (Hk : n ≤ k) :
    projZ p n (embZp p (p ^ k)) = projZ p n (Zzero p) :=
  padic_pow_cv_zero' p n k Hk

/-- ORACLE: spectral-theory/ProfiniteLimits.v : padic_top_is_zero. -/
theorem padic_top_is_zero (p : ℕ) (Hp : 2 ≤ p) (n : ℕ) : projZ p n (Phi p Hp infty) = 0 :=
  Phi_infty p Hp n

/-- Rocq `Zbot := emb 0`, the order-bottom of the tower limit. -/
def Zbot : InvLim := emb 0

/-- ORACLE: spectral-theory/ProfiniteLimits.v : bot_least. -/
theorem bot_least (X : InvLim) : leL Zbot X := fun n => by
  change min 0 n ≤ val (projL n X)
  simp

/-- Under `ℕ∞ ≃o InvLim`, `Zbot` is `0 = ⊥`. -/
theorem Zbot_eq_orderIsoENat : Zbot = orderIsoENat ⊥ := (orderIsoENat_coe 0).symm

theorem isBot_Zbot : IsBot Zbot := fun X => (le_iff_leL _ _).2 (bot_least X)

/-! ## 2. The reals layer -/

open TDLean.Spectral.CoqReals (Un_cv cv_infty Un_cv_iff cv_infty_iff ln ln_of_pos)

/-- `(p^k)⁻¹ → 0` (mathlib form). -/
theorem tendsto_radius (p : ℕ) (Hp : 2 ≤ p) :
    Tendsto (fun k : ℕ => (((p ^ k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast Hp
  have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt h1)
  simpa [Function.comp_def] using this

/-- ORACLE: spectral-theory/ProfiniteLimits.v : padic_radius_cv0. -/
theorem padic_radius_cv0 (p : ℕ) (Hp : 2 ≤ p) :
    Un_cv (fun k => (((p ^ k : ℕ) : ℝ))⁻¹) 0 :=
  (Un_cv_iff _ _).2 (tendsto_radius p Hp)

/-- `k · log p → +∞` (mathlib form). -/
theorem tendsto_logsize (p : ℕ) (Hp : 2 ≤ p) :
    Tendsto (fun k : ℕ => (k : ℝ) * Real.log p) atTop atTop := by
  have h : 0 < Real.log p := Real.log_pos (by exact_mod_cast Hp)
  exact tendsto_natCast_atTop_atTop.atTop_mul_const h

/-- ORACLE: spectral-theory/ProfiniteLimits.v : padic_logsize_diverges. -/
theorem padic_logsize_diverges (p : ℕ) (Hp : 2 ≤ p) :
    cv_infty (fun k => (k : ℝ) * ln (p : ℝ)) := by
  rw [ln_of_pos (by exact_mod_cast (show 0 < p by omega))]
  exact (cv_infty_iff _).2 (tendsto_logsize p Hp)

/-- ORACLE: spectral-theory/ProfiniteLimits.v : infinity_zero_neginfty. -/
theorem infinity_zero_neginfty :
    (∀ X, leL X infty) ∧ (∀ X, leL Zbot X) ∧
    (∀ p (Hp : 2 ≤ p) n, projZ p n (Phi p Hp infty) = 0) ∧
    (∀ p n, 2 ≤ p → ∃ K, ∀ k, K ≤ k → projZ p n (embZp p (p ^ k)) = 0) ∧
    (∀ p, 2 ≤ p → Un_cv (fun k => (((p ^ k : ℕ) : ℝ))⁻¹) 0) ∧
    (∀ p : ℕ, 2 ≤ p → cv_infty (fun k => (k : ℝ) * ln (p : ℝ))) :=
  ⟨infty_top, bot_least, padic_top_is_zero, padic_pow_cv_zero, padic_radius_cv0,
    padic_logsize_diverges⟩

/-! ## 3. In mathlib's `ℤ_[p]` -/

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- `embZp p z` is the natural number `z` in `ℤ_[p]`. -/
theorem zpEquivPadicInt_embZp (z : ℕ) : zpEquivPadicInt p (embZp p z) = (z : ℤ_[p]) := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [toZModPow_zpEquivPadicInt, projZ_embZp, ZMod.natCast_mod, map_natCast]

/-- `p^k → 0` in `ℤ_[p]`. -/
theorem tendsto_padic_pow : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl)

/-- The Rocq tower sequence `embZp p (p^k)` is `p^k` in `ℤ_[p]`, hence `→ 0`. -/
theorem tendsto_embZp_pow :
    Tendsto (fun k : ℕ => zpEquivPadicInt p (embZp p (p ^ k))) atTop (𝓝 0) := by
  simp_rw [zpEquivPadicInt_embZp, Nat.cast_pow]
  exact tendsto_padic_pow p

/-- The Rocq radius `(p^k)⁻¹` is the `p`-adic norm of `p^k`. -/
theorem norm_padic_pow_eq_radius (k : ℕ) :
    ‖(p : ℤ_[p]) ^ k‖ = (((p ^ k : ℕ) : ℝ))⁻¹ := by
  rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, Nat.cast_pow]

/-- The Rocq log-size `k · log p` is `−log ‖p^k‖_p`. -/
theorem log_norm_padic_pow (k : ℕ) :
    Real.log ‖(p : ℤ_[p]) ^ k‖ = -((k : ℝ) * Real.log p) := by
  rw [PadicInt.norm_p_pow, Real.log_zpow]; push_cast; ring

end Padic

end TDLean.Spectral.ProfiniteLimits
