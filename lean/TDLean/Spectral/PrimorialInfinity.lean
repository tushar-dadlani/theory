/-
  TDLean.Spectral.PrimorialInfinity

  ORACLE: spectral-theory/PrimorialInfinity.v

  WHAT IS PROVED. A record `PrimInf` bundling
  * a point `pi_order` of the chain-tower limit `InvLim` that is above every point
    (`pi_order_top`),
  * a point `pi_ring` of `Zhat = lim ZMod (n!)`,
  * `pi_bridge`: in every `Zp p` (`p ≥ 2`), `compW pi_ring` and `Phi pi_order` have the same
    digits,
  * `pi_arch`: for `0 < n ≤ B`, `n` factors over the primes `≤ B` with exponents `ks` and
    `n = (fabs (primes_upto B) ks)⁻¹`, `n · fabs = 1` (a restatement of
    `ArchimedeanTower.archimedean_reconstruct`, `arch_is_recip_finite`);
  its inhabitant `primorial_infinity` (`infty`, `Wzero`); the master
  `primorial_infinity_coheres` (projections of the four fields, plus `compW Wzero = 0`); and
  `adele_split`: for `0 < n`, `n · fabs (primes_upto n) ks = 1` with `code … ks = n`.
  All 3 Rocq results ported, with the record and its inhabitant.

  MATHLIB IDENTIFICATIONS.
  * Under `InvLimit.orderIsoENat : ℕ∞ ≃o InvLim`, `pi_order` is `⊤`
    (`orderIsoENat_symm_pi_order`); under `ProfiniteBridge.zhatToPadic` and
    `PadicIntegers.zpEquivPadicInt`, `pi_ring` and `Phi pi_order` are `0` in every `ℤ_[p]`
    (`primInf_padic`).
  * `adele_split` is the product formula at a positive integer:
    `n · ∏_{p ≤ n} padicNorm p n = 1` (`adele_split_padicNorm`, via
    `ArchimedeanTower.archimedean_padicNorm`), with Rocq's `fabs` equal to that product
    (`ArchimedeanTower.archimedean_reconstruct_padicNorm`).

  FINDINGS.
  * `PrimInf` has exactly one inhabitant up to its proof fields: `pi_order_top` forces
    `pi_order = infty` and `pi_bridge` forces `pi_ring = Wzero` (taking the modulus `p = n!`,
    `k = 1`), so `PrimInf` is a `Subsingleton` (`PrimInf.eq_primorial_infinity`,
    `subsingleton`). The record certifies nothing beyond `infty` and `Wzero`.
  * `pi_arch` does not mention the record's data: the "archimedean face" is a fact about
    every positive integer (`ArchimedeanTower`), carried along as a field.
  * `adele_split` proves only `|n| · ∏_{p ≤ n} |n|_p = 1` for a positive integer `n` (the
    product formula, with `arch := n` and `ringf := fabs …`). No adele ring, no `ℝ × 𝔸_f`
    decomposition, no rational non-integers appear.
  Rocq: axiom-free; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ProfiniteBridge
import TDLean.Spectral.ArchimedeanTower

namespace TDLean.Spectral.PrimorialInfinity

open Finset
open TDLean.Spectral.PadicIntegers TDLean.Spectral.InvLimit TDLean.Spectral.ChainTower
open TDLean.Spectral.ProfiniteInteger (M Zhat digitsW Wzero digit_lt zhatRingEquiv
  zhatRingEquiv_zero)
open TDLean.Spectral.ProfiniteBridge TDLean.Spectral.ProductFormulaQ
open TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.ArchimedeanTower

/-- ORACLE: spectral-theory/PrimorialInfinity.v : arch_is_recip_finite. -/
theorem arch_is_recip_finite (n : ℤ) (B : ℕ) (Hn : 0 < n) (HB : n ≤ (B : ℤ)) :
    ∃ ks : List ℕ, code (primes_upto B) ks = n ∧ (n : ℚ) = (fabs (primes_upto B) ks)⁻¹ ∧
      (n : ℚ) * fabs (primes_upto B) ks = 1 := by
  obtain ⟨ks, -, Hc, Hpf, Hrec⟩ := archimedean_reconstruct n B Hn HB
  exact ⟨ks, Hc, Hrec, Hpf⟩

/-- Rocq `Record PrimInf`. -/
structure PrimInf where
  pi_order : InvLim
  pi_order_top : ∀ X, leL X pi_order
  pi_ring : Zhat
  pi_bridge : ∀ p (Hp : 2 ≤ p) k, projZ p k (compW p Hp pi_ring) = projZ p k (Phi p Hp pi_order)
  pi_arch : ∀ (n : ℤ) (B : ℕ), 0 < n → n ≤ (B : ℤ) → ∃ ks : List ℕ,
    code (primes_upto B) ks = n ∧ (n : ℚ) = (fabs (primes_upto B) ks)⁻¹ ∧
      (n : ℚ) * fabs (primes_upto B) ks = 1

/-- Rocq `primorial_infinity`: `infty`, `Wzero`. -/
def primorial_infinity : PrimInf where
  pi_order := infty
  pi_order_top := infty_top
  pi_ring := Wzero
  pi_bridge := fun p Hp k => (compW_Wzero p Hp k).trans (Phi_infty p Hp k).symm
  pi_arch := arch_is_recip_finite

/-- ORACLE: spectral-theory/PrimorialInfinity.v : primorial_infinity_coheres. -/
theorem primorial_infinity_coheres :
    (∀ X, leL X primorial_infinity.pi_order) ∧
    (∀ p (Hp : 2 ≤ p) k, projZ p k (compW p Hp primorial_infinity.pi_ring)
        = projZ p k (Phi p Hp primorial_infinity.pi_order)) ∧
    (∀ p (Hp : 2 ≤ p) k, projZ p k (compW p Hp primorial_infinity.pi_ring)
        = projZ p k (Zzero p)) ∧
    (∀ (n : ℤ) (B : ℕ), 0 < n → n ≤ (B : ℤ) → ∃ ks : List ℕ,
      code (primes_upto B) ks = n ∧ (n : ℚ) = (fabs (primes_upto B) ks)⁻¹ ∧
        (n : ℚ) * fabs (primes_upto B) ks = 1) :=
  ⟨primorial_infinity.pi_order_top, primorial_infinity.pi_bridge,
    fun p Hp k => compW_Wzero p Hp k, primorial_infinity.pi_arch⟩

/-! ## Every `PrimInf` is `primorial_infinity` -/

namespace PrimInf

/-- `pi_order_top` forces `pi_order = infty`. -/
theorem pi_order_eq (X : PrimInf) : X.pi_order = infty :=
  le_antisymm ((le_iff_leL _ _).2 (infty_top _)) ((le_iff_leL _ _).2 (X.pi_order_top infty))

/-- `pi_bridge` forces `pi_ring = Wzero` (use the modulus `p = n!` at level `1`). -/
theorem pi_ring_eq (X : PrimInf) : X.pi_ring = Wzero := by
  apply Subtype.ext; funext n
  change digitsW X.pi_ring n = 0
  by_cases hn : 2 ≤ n
  · have hM : 2 ≤ M n := le_trans hn (Nat.self_le_factorial n)
    have hb := X.pi_bridge (M n) hM 1
    rw [pi_order_eq X, Phi_infty, compW_proj, pow_one] at hb
    have hg := projW_gap (M n - n) X.pi_ring n
    rw [Nat.add_sub_cancel' (show n ≤ M n from Nat.self_le_factorial n)] at hg
    rw [← hg]; exact hb
  · have hlt := digit_lt X.pi_ring n
    have h1 : M n = 1 := by
      interval_cases n <;> rfl
    change digitsW X.pi_ring n < M n at hlt
    omega

theorem eq_primorial_infinity (X : PrimInf) : X = primorial_infinity := by
  obtain ⟨o, ho, r, hb, ha⟩ := X
  have h1 := pi_order_eq ⟨o, ho, r, hb, ha⟩
  have h2 := pi_ring_eq ⟨o, ho, r, hb, ha⟩
  simp only at h1 h2
  subst h1 h2
  rfl

instance subsingleton : Subsingleton PrimInf :=
  ⟨fun X Y => (eq_primorial_infinity X).trans (eq_primorial_infinity Y).symm⟩

/-- Under `ℕ∞ ≃o InvLim`, `pi_order` is `⊤`. -/
theorem orderIsoENat_symm_pi_order (X : PrimInf) : orderIsoENat.symm X.pi_order = ⊤ := by
  rw [pi_order_eq, ← orderIsoENat_top, OrderIso.symm_apply_apply]

/-- In every `ℤ_[p]`, both faces of a `PrimInf` are `0`. -/
theorem primInf_padic (X : PrimInf) (p : ℕ) (Hp : 2 ≤ p) [Fact p.Prime] :
    zhatToPadic p Hp (zhatRingEquiv X.pi_ring) = 0 ∧
      zpEquivPadicInt p (Phi p Hp X.pi_order) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [pi_ring_eq]; exact (congrArg _ zhatRingEquiv_zero).trans (map_zero _)
  · rw [pi_order_eq, ← orderIsoENat_top]; exact padic_Phi_top p Hp

end PrimInf

/-! ## The "adele split" -/

/-- ORACLE: spectral-theory/PrimorialInfinity.v : adele_split.
What this proves: for `0 < n`, `n · fabs (primes_upto n) ks = 1` where `code … ks = n` —
the product formula at a positive integer. Nothing about adeles. -/
theorem adele_split (n : ℤ) (Hn : 0 < n) :
    ∃ arch ringf : ℚ, arch = n ∧
      (∃ (B : ℕ) (ks : List ℕ), code (primes_upto B) ks = n ∧ ringf = fabs (primes_upto B) ks) ∧
      arch * ringf = 1 := by
  obtain ⟨ks, Hc, -, Hpf⟩ := arch_is_recip_finite n n.toNat Hn (by omega)
  exact ⟨n, _, rfl, ⟨n.toNat, ks, Hc, rfl⟩, Hpf⟩

/-- The honest content of `adele_split`: `|n| · ∏_{p ≤ n} |n|_p = 1` (mathlib `padicNorm`). -/
theorem adele_split_padicNorm (n : ℕ) (hn : 0 < n) :
    (n : ℚ) * ∏ p ∈ primesLE n, padicNorm p (n : ℚ) = 1 := by
  have h := archimedean_padicNorm n n hn le_rfl
  have hne : ∏ p ∈ primesLE n, padicNorm p (n : ℚ) ≠ 0 := by
    intro h0
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    exact hn0 (by rw [h, h0, inv_zero])
  have := inv_mul_cancel₀ hne
  rwa [← h] at this

end TDLean.Spectral.PrimorialInfinity
