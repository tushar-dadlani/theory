/-
  TDLean.Spectral.PadicMetric

  ORACLE: spectral-theory/PadicMetric.v

  WHAT IS PROVED. For digit sequences `a b : ℕ → ℕ`, `agree_upto a b k` (`a n = b n` for all
  `n < k`) and the radius `prad k = Padic.pabs p k = p^{-k}`. Rocq proves: `agree_upto` is
  reflexive, symmetric, monotone in `k`, satisfies `agree a b k₁ → agree b c k₂ →
  agree a c (min k₁ k₂)`; `prad` is antitone, `prad (min k₁ k₂) = max (prad k₁) (prad k₂)`,
  positive; agreement at every level forces equality. All 10 results are ported
  (`padic_metric` is the bundle).

  MATHLIB IDENTIFICATION. For `p` prime and `X Y : Zp p` (via `zpEquivPadicInt : Zp p ≃+* ℤ_[p]`):
  `agree_upto (digits X) (digits Y) (k + 1) ↔ ‖X - Y‖ ≤ p^{-k}` in `ℤ_[p]`
  (`agree_digits_succ_iff_norm_le`, from `PadicInt.ker_toZModPow` and
  `PadicInt.norm_le_pow_iff_mem_span_pow`).

  FINDINGS.
  * Off by one. The header says `agree_upto a b k` "means `|a - b|_p ≤ pabs k`". On the digit
    sequences of `Zp` the level-`n` digit is the residue mod `p^n`, and level `0` is always
    `0`; so `agree_upto (digits X) (digits Y) k` means `X ≡ Y mod p^(k-1)`, i.e.
    `|X - Y|_p ≤ p^{-(k-1)} = prad (k-1)`, not `prad k`. In particular agreement up to level
    `1` holds for every pair (`agree_digits_one`). The Rocq file never proves the
    identification, so no stated theorem is false; the correct one is proved here.
  * Everything proved is about arbitrary functions `ℕ → ℕ` (prefix agreement) and the
    function `k ↦ p^{-k}`; neither coherence nor a norm on `ℤ_p` is used, so the "strong
    triangle inequality" is prefix agreement composed with `Padic.pabs_min`. The genuine
    ultrametric on `ℤ_[p]` is mathlib's (`padicNormE.nonarchimedean`).
  * The Rocq hypothesis `2 ≤ p` is used only through `Padic.pabs_antitone`/`pabs_min`
    (which need `1 ≤ p`) and `pabs_pos` (`0 < p`); those are the hypotheses here.
  * "Completeness" (`Zmediate`) is not proved in this file.
  * Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.Padic
import TDLean.Spectral.PadicRing

namespace TDLean.Spectral.PadicMetric

open TDLean.Spectral.Padic TDLean.Spectral.PadicIntegers

variable (p : ℕ)

/-- Rocq `prad k = pabs p k = p^{-k}`. -/
def prad (k : ℕ) : ℚ := pabs p k

/-- Rocq `agree_upto a b k`: `a n = b n` for every `n < k`. -/
def agree_upto (a b : ℕ → ℕ) (k : ℕ) : Prop := ∀ n, n < k → a n = b n

/-- ORACLE: spectral-theory/PadicMetric.v : agree_refl. -/
theorem agree_refl (a : ℕ → ℕ) (k : ℕ) : agree_upto a a k := fun _ _ => rfl

/-- ORACLE: spectral-theory/PadicMetric.v : agree_sym. -/
theorem agree_sym (a b : ℕ → ℕ) (k : ℕ) (h : agree_upto a b k) : agree_upto b a k :=
  fun n hn => (h n hn).symm

/-- ORACLE: spectral-theory/PadicMetric.v : agree_mono. -/
theorem agree_mono (a b : ℕ → ℕ) (k1 k2 : ℕ) (hk : k2 ≤ k1) (h : agree_upto a b k1) :
    agree_upto a b k2 := fun n hn => h n (by omega)

/-- ORACLE: spectral-theory/PadicMetric.v : agree_ultra. -/
theorem agree_ultra (a b c : ℕ → ℕ) (k1 k2 : ℕ) (hab : agree_upto a b k1)
    (hbc : agree_upto b c k2) : agree_upto a c (min k1 k2) := fun n hn => by
  rw [hab n (by omega)]; exact hbc n (by omega)

/-- ORACLE: spectral-theory/PadicMetric.v : prad_antitone. -/
theorem prad_antitone (hp : 1 ≤ p) (k1 k2 : ℕ) (h : k1 ≤ k2) : prad p k2 ≤ prad p k1 :=
  pabs_antitone hp h

/-- ORACLE: spectral-theory/PadicMetric.v : prad_min. -/
theorem prad_min (hp : 1 ≤ p) (k1 k2 : ℕ) :
    prad p (min k1 k2) = max (prad p k1) (prad p k2) := pabs_min hp k1 k2

/-- ORACLE: spectral-theory/PadicMetric.v : strong_triangle. -/
theorem strong_triangle (hp : 1 ≤ p) (a b c : ℕ → ℕ) (k1 k2 : ℕ)
    (hab : agree_upto a b k1) (hbc : agree_upto b c k2) :
    agree_upto a c (min k1 k2) ∧ prad p (min k1 k2) = max (prad p k1) (prad p k2) :=
  ⟨agree_ultra a b c k1 k2 hab hbc, prad_min p hp k1 k2⟩

/-- ORACLE: spectral-theory/PadicMetric.v : separated. -/
theorem separated (a b : ℕ → ℕ) (h : ∀ k, agree_upto a b k) (n : ℕ) : a n = b n :=
  h (n + 1) n (Nat.lt_succ_self n)

/-- ORACLE: spectral-theory/PadicMetric.v : prad_pos. -/
theorem prad_pos (hp : 0 < p) (k : ℕ) : 0 < prad p k := pabs_pos hp k

/-- ORACLE: spectral-theory/PadicMetric.v : padic_metric. The bundle. -/
theorem padic_metric (hp : 1 ≤ p) :
    (∀ a k, agree_upto a a k)
    ∧ (∀ a b k, agree_upto a b k → agree_upto b a k)
    ∧ (∀ a b k1 k2, k2 ≤ k1 → agree_upto a b k1 → agree_upto a b k2)
    ∧ (∀ a b c k1 k2, agree_upto a b k1 → agree_upto b c k2 →
        agree_upto a c (min k1 k2) ∧ prad p (min k1 k2) = max (prad p k1) (prad p k2))
    ∧ (∀ a b, (∀ k, agree_upto a b k) → ∀ n, a n = b n)
    ∧ (∀ k, 0 < prad p k) :=
  ⟨agree_refl, agree_sym, agree_mono, fun a b c k1 k2 => strong_triangle p hp a b c k1 k2,
    separated, prad_pos p (by omega)⟩

/-! ## The identification with the norm of `ℤ_[p]` -/

/-- A coherent digit sequence: the level-`n` digit is the level-`k` digit mod `p^n`. -/
theorem digits_eq_mod (X : Zp p) {n k : ℕ} (h : n ≤ k) : digits X n = digits X k % p ^ n := by
  induction k, h using Nat.le_induction with
  | base => exact (PadicRing.redcoh_mod_self X.2 n).symm
  | succ k hnk ih =>
    have hk : digits X k = digits X (k + 1) % p ^ k := X.2 k
    rw [ih, hk, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hnk)]

/-- Level `0` digits are always `0`, so agreement up to level `1` holds for every pair. -/
theorem agree_digits_one (X Y : Zp p) : agree_upto (digits X) (digits Y) 1 := by
  intro n hn
  obtain rfl : n = 0 := by omega
  have hx := PadicRing.redcoh_mod_self X.2 0
  have hy := PadicRing.redcoh_mod_self Y.2 0
  simp only [pow_zero, Nat.mod_one] at hx hy
  change X.1 0 = Y.1 0
  rw [← hx, ← hy]

/-- Agreement up to level `k + 1` is agreement of the level-`k` digit. -/
theorem agree_succ_iff (X Y : Zp p) (k : ℕ) :
    agree_upto (digits X) (digits Y) (k + 1) ↔ digits X k = digits Y k := by
  refine ⟨fun h => h k (Nat.lt_succ_self k), fun h n hn => ?_⟩
  rw [digits_eq_mod p X (Nat.le_of_lt_succ hn), digits_eq_mod p Y (Nat.le_of_lt_succ hn), h]

/-- **The header's metric, corrected.** For `p` prime, agreement of the digit sequences up to
level `k + 1` is `‖X - Y‖ ≤ p^{-k}` in `ℤ_[p]`. -/
theorem agree_digits_succ_iff_norm_le [Fact p.Prime] (X Y : Zp p) (k : ℕ) :
    agree_upto (digits X) (digits Y) (k + 1) ↔
      ‖zpEquivPadicInt p X - zpEquivPadicInt p Y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [agree_succ_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff, toZModPow_zpEquivPadicInt, toZModPow_zpEquivPadicInt]
  simp only [projZ]
  rw [ZMod.natCast_eq_natCast_iff']
  exact (iff_of_eq (congrArg₂ _ (PadicRing.redcoh_mod_self X.2 k)
    (PadicRing.redcoh_mod_self Y.2 k))).symm

/-- The same, with the radius written as Rocq's `prad k = pabs p k`. -/
theorem agree_digits_succ_iff_norm_le_prad [Fact p.Prime] (X Y : Zp p) (k : ℕ) :
    agree_upto (digits X) (digits Y) (k + 1) ↔
      ‖zpEquivPadicInt p X - zpEquivPadicInt p Y‖ ≤ ((prad p k : ℚ) : ℝ) := by
  rw [agree_digits_succ_iff_norm_le]
  simp [prad, pabs, zpow_neg, zpow_natCast]

end TDLean.Spectral.PadicMetric
