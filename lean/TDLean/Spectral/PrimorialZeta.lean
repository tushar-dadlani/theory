/-
  TDLean.Spectral.PrimorialZeta

  ORACLE: spectral-theory/PrimorialZeta.v

  WHAT THE ROCQ FILE PROVES. A conditional limit statement, not the Euler product. For any
  `P : ℕ → ℝ` with `i + 2 ≤ P i` and `EP n = ∏_{i<n} (1 − P i^{−2})⁻¹`
  (`PrimorialEuler.EP`), and `zpart N = Σ_{k≤N} 1/(k+1)²` (`ZetaConverge.zpart`):
  * `lim_le`: a convergent sequence bounded by `c` has limit `≤ c`;
  * `tower_is_zeta`: if `zpart → Lz`, and (hypothesis 1) `EP n ≤ Lz` for all `n`, and
    (hypothesis 2) every `zpart N` is `≤` some `EP n`, then `EP → Lz`;
  * `tower_is_zeta2`: the same with `Lz` the limit of `zpart`.
  The Euler factorisation — the two hypotheses — is assumed, not proved; for an arbitrary
  `P` (Rocq never uses primality) the hypotheses are usually false. So in Rocq nothing about
  `ζ(2)` or the primes is proved: it is a squeeze between two monotone sequences.

  WHAT IS PROVED HERE BEYOND ROCQ (unconditionally, for the actual primes
  `P i = p_i = Nat.nth Nat.Prime i`):
  * `EP_nthPrime_tendsto`: `∏_{i<n} (1 − p_i^{−2})⁻¹ → π²/6`, the Euler product for `ζ(2)`,
    from mathlib's `EulerProduct.eulerProduct_completely_multiplicative` (the general Euler
    product for completely multiplicative summable `f`, here `f n = n^{−2}`) and the
    repository's from-scratch Basel value `BaselZeta.basel_tendsto` (mathlib's
    `ZetaValues` is not used);
  * `crux_upper_nthPrime`, `crux_lower_nthPrime`: Rocq's two hypotheses hold for the primes,
    so `tower_is_zeta2_nthPrime` is `tower_is_zeta2` with its hypotheses discharged.

  MATHLIB IDENTIFICATIONS. `Un_cv` is `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`);
  `lim_le` is `le_of_tendsto'`; `EP p_· n = ∏_{p < p_n prime} (1 − p^{−2})⁻¹` over
  `Nat.primesBelow (p_n)` (`EP_nthPrime_eq_primesBelow`); `zpart`'s limit is `π²/6`.

  FINDINGS. The three Rocq results are true as stated (conditional). The header's "THE
  PRIMORIAL TOWER'S LIMIT IS zeta(2)" is not proved in Rocq; it is proved here.
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimorialEulerBound
import TDLean.Spectral.BaselZeta
import Mathlib.NumberTheory.EulerProduct.Basic

namespace TDLean.Spectral.PrimorialZeta

open Filter Topology Finset TDLean.Spectral.PrimorialEuler TDLean.Spectral.PrimorialEulerBound
  TDLean.Spectral.ZetaConverge

/-- ORACLE: spectral-theory/PrimorialZeta.v : lim_le.
    A convergent sequence bounded above by `c` has limit `≤ c`. -/
theorem lim_le (Un : ℕ → ℝ) (l c : ℝ) (Hcv : Tendsto Un atTop (𝓝 l)) (Hb : ∀ n, Un n ≤ c) :
    l ≤ c :=
  le_of_tendsto' Hcv Hb

section TowerZeta

variable {P : ℕ → ℝ} (HP : ∀ i : ℕ, (i : ℝ) + 2 ≤ P i)
include HP

/-- ORACLE: spectral-theory/PrimorialZeta.v : tower_is_zeta.
    Conditional: given Rocq's two "crux" hypotheses, `EP → Lz`. -/
theorem tower_is_zeta (Lz : ℝ) (HLz : Tendsto zpart atTop (𝓝 Lz))
    (Hupper : ∀ n, EP P n ≤ Lz) (Hlower : ∀ N, ∃ n, zpart N ≤ EP P n) :
    Tendsto (EP P) atTop (𝓝 Lz) := by
  obtain ⟨L, HL⟩ := EP_converges HP
  have Hle_lim : ∀ n, EP P n ≤ L := fun n => (EP_mono HP).ge_of_tendsto HL n
  have HLup : L ≤ Lz := lim_le _ L Lz HL Hupper
  have Hz_le : ∀ N, zpart N ≤ L := fun N => by
    obtain ⟨n, hn⟩ := Hlower N; exact hn.trans (Hle_lim n)
  have HLlo : Lz ≤ L := lim_le zpart Lz L HLz Hz_le
  rwa [le_antisymm HLup HLlo] at HL

/-- ORACLE: spectral-theory/PrimorialZeta.v : tower_is_zeta2.
    `tower_is_zeta` at the limit of `zpart` (which is `π²/6`, `BaselZeta.basel_choose`). -/
theorem tower_is_zeta2 (Hupper : ∀ n, EP P n ≤ Classical.choose zeta2_converges)
    (Hlower : ∀ N, ∃ n, zpart N ≤ EP P n) :
    Tendsto (EP P) atTop (𝓝 (Classical.choose zeta2_converges)) :=
  tower_is_zeta HP _ (Classical.choose_spec zeta2_converges) Hupper Hlower

end TowerZeta

/-! ## The Euler product for `ζ(2)` over the actual primes (beyond Rocq) -/

/-- `n ↦ n^{−2}` as a completely multiplicative function `ℕ →*₀ ℝ`. -/
noncomputable def invSq : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ 2)⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_pow, mul_inv]

theorem summable_invSq : Summable (‖invSq ·‖) := by
  have := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  refine this.congr fun n => ?_
  simp [invSq]

theorem tsum_invSq : ∑' n, invSq n = Real.pi ^ 2 / 6 := by
  have hs : Summable (fun n => invSq n) := summable_invSq.of_norm
  rw [hs.tsum_eq_zero_add]
  have h0 : invSq 0 = 0 := map_zero invSq
  have hz : (fun k => invSq (k + 1)) = zterm := funext fun k => by simp [invSq, zterm]
  rw [h0, zero_add, hz]
  have hsz : Tendsto zpart atTop (𝓝 (∑' k, zterm k)) :=
    (summable_zterm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hsz BaselZeta.basel_tendsto

/-- `EP` at the primes is the Euler product over the primes below `p_n`. -/
theorem EP_nthPrime_eq_primesBelow (n : ℕ) :
    EP (fun i => (nthPrime i : ℝ)) n = ∏ p ∈ Nat.primesBelow (nthPrime n), (1 - invSq p)⁻¹ := by
  rw [EP_eq_prod, Nat.primesBelow, ← image_nth_prime_range,
    prod_image fun a _ b _ h => nthPrime_strictMono.injective h]
  rfl

/-- The Euler product for `ζ(2)`: `∏_{i<n} (1 − p_i^{−2})⁻¹ → π²/6`. -/
theorem EP_nthPrime_tendsto :
    Tendsto (EP fun i => (nthPrime i : ℝ)) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative summable_invSq
  rw [tsum_invSq] at h
  have h2 := h.comp nthPrime_strictMono.tendsto_atTop
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, EP_nthPrime_eq_primesBelow]

/-- Rocq's first hypothesis holds for the primes: every rung is `≤ ζ(2)`. -/
theorem crux_upper_nthPrime (n : ℕ) :
    EP (fun i => (nthPrime i : ℝ)) n ≤ Classical.choose zeta2_converges := by
  rw [BaselZeta.basel_choose]
  exact (EP_mono HP_nthPrime).ge_of_tendsto EP_nthPrime_tendsto n

/-- Rocq's second hypothesis holds for the primes: rungs eventually dominate `zpart N`. -/
theorem crux_lower_nthPrime (N : ℕ) : ∃ n, zpart N ≤ EP (fun i => (nthPrime i : ℝ)) n := by
  have hlt : zpart N < Real.pi ^ 2 / 6 := by
    have h1 : zpart N < zpart (N + 1) := by
      simp only [zpart, sum_range_succ _ (N + 1)]; linarith [zterm_pos (N + 1)]
    exact h1.trans_le (zpart_growing.ge_of_tendsto BaselZeta.basel_tendsto (N + 1))
  obtain ⟨n, hn⟩ := (EP_nthPrime_tendsto.eventually (eventually_gt_nhds hlt)).exists
  exact ⟨n, hn.le⟩

/-- `tower_is_zeta2` for the primes, with both hypotheses discharged. -/
theorem tower_is_zeta2_nthPrime :
    Tendsto (EP fun i => (nthPrime i : ℝ)) atTop (𝓝 (Classical.choose zeta2_converges)) :=
  tower_is_zeta2 HP_nthPrime crux_upper_nthPrime crux_lower_nthPrime

end TDLean.Spectral.PrimorialZeta
