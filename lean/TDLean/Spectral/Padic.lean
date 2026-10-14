/-
  TDLean.Spectral.Padic

  ORACLE: spectral-theory/Padic.v

  WHAT IS PROVED. For `p : ℕ`, `ppow v = p ^ v` and `pabs v = (p ^ v)⁻¹ : ℚ` (Rocq:
  `1 # ppow v`). Transcribed and proved: `ppow_mult`, `ppow_le`, `pabs_pos`, `pabs_one`,
  `pabs_mult`, `pabs_antitone`, `pabs_min`, `pabs_ultrametric`, `arch_padic_opposite` (with
  `BiView.alpha`) and the bundle `padic_ultrametric`.

  MATHLIB IDENTIFICATIONS.
  * For `p` prime, `pabs v` is mathlib's `padicNorm p` of any rational of `p`-adic valuation
    `v` (`padicNorm_eq_pabs`), in particular of `p ^ v` (`padicNorm_pow_eq_pabs`).
  * `pabs_mult` is `padicNorm.mul` restricted to powers of `p` (`pabs_mult_padicNorm`).
  * The genuine strong triangle inequality is mathlib's `padicNorm.nonarchimedean`, restated
    here as `padicNorm_ultrametric`; see the finding below.

  FINDINGS.
  * The Rocq hypothesis `Hp : 2 ≤ p` is never used: Rocq's `p` is a `positive`, so `p ≥ 1`
    already makes every result true. Here `0 < p` (for `pabs_pos`) or `1 ≤ p` (for the
    order results) is assumed; `pabs_one`, `pabs_mult`, `ppow_mult` need nothing.
  * `pabs_ultrametric` is not the ultrametric inequality: `pabs` is a function of a natural
    number (a valuation), and the theorem says only that `v ↦ p^{-v}` is antitone, so
    `u ≥ min v w ⇒ p^{-u} ≤ max(p^{-v}, p^{-w})`. The fact that the valuation of a sum is
    `≥ min` — the actual content of the strong triangle law — is not in the Rocq file. It is
    mathlib's `padicValRat.min_le_padicValRat_add` / `padicNorm.nonarchimedean`, stated here
    over `ℚ` as `padicNorm_ultrametric`.
  * Rocq: "Closed under the global context"; the transcriptions here are over `ℕ`/`ℚ`.
-/
import TDLean.Spectral.BiView
import Mathlib.NumberTheory.Padics.PadicNorm

namespace TDLean.Spectral.Padic

open TDLean.Spectral.BiView

variable (p : ℕ)

/-- ORACLE: spectral-theory/Padic.v : ppow. -/
def ppow (v : ℕ) : ℕ := p ^ v

/-- ORACLE: spectral-theory/Padic.v : pabs. The value `p^{-v}`. -/
def pabs (v : ℕ) : ℚ := ((p : ℚ) ^ v)⁻¹

variable {p}

/-- ORACLE: spectral-theory/Padic.v : ppow_mult. -/
theorem ppow_mult (v w : ℕ) : ppow p (v + w) = ppow p v * ppow p w := pow_add p v w

/-- ORACLE: spectral-theory/Padic.v : ppow_le. (Needs `1 ≤ p`; Rocq's `p` is positive.) -/
theorem ppow_le (hp : 1 ≤ p) {v w : ℕ} (h : v ≤ w) : ppow p v ≤ ppow p w :=
  Nat.pow_le_pow_right hp h

/-- ORACLE: spectral-theory/Padic.v : pabs_pos. -/
theorem pabs_pos (hp : 0 < p) (v : ℕ) : 0 < pabs p v := by
  unfold pabs; positivity

/-- ORACLE: spectral-theory/Padic.v : pabs_one. -/
theorem pabs_one : pabs p 0 = 1 := by simp [pabs]

/-- ORACLE: spectral-theory/Padic.v : pabs_mult. -/
theorem pabs_mult (v w : ℕ) : pabs p (v + w) = pabs p v * pabs p w := by
  simp only [pabs, pow_add, mul_inv]

/-- ORACLE: spectral-theory/Padic.v : pabs_antitone. -/
theorem pabs_antitone (hp : 1 ≤ p) {v w : ℕ} (h : v ≤ w) : pabs p w ≤ pabs p v := by
  unfold pabs
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 h)

/-- ORACLE: spectral-theory/Padic.v : pabs_min. -/
theorem pabs_min (hp : 1 ≤ p) (v w : ℕ) : pabs p (min v w) = max (pabs p v) (pabs p w) := by
  rcases le_total v w with h | h
  · rw [min_eq_left h, max_eq_left (pabs_antitone hp h)]
  · rw [min_eq_right h, max_eq_right (pabs_antitone hp h)]

/-- ORACLE: spectral-theory/Padic.v : pabs_ultrametric. As stated in Rocq this is the
antitonicity of `v ↦ p^{-v}` (no sum appears); the strong triangle law proper is
`padicNorm_ultrametric`. -/
theorem pabs_ultrametric (hp : 1 ≤ p) {v w u : ℕ} (h : min v w ≤ u) :
    pabs p u ≤ max (pabs p v) (pabs p w) := by
  rw [← pabs_min hp]; exact pabs_antitone hp h

/-- ORACLE: spectral-theory/Padic.v : arch_padic_opposite. -/
theorem arch_padic_opposite (hp : 1 ≤ p) {v w : ℕ} (h : v ≤ w) :
    alpha (v : ℤ) ≤ alpha (w : ℤ) ∧ pabs p w ≤ pabs p v :=
  ⟨alpha_monotone (by exact_mod_cast h), pabs_antitone hp h⟩

/-- ORACLE: spectral-theory/Padic.v : padic_ultrametric. -/
theorem padic_ultrametric (hp : 1 ≤ p) :
    (∀ v, 0 < pabs p v)
    ∧ pabs p 0 = 1
    ∧ (∀ v w, pabs p (v + w) = pabs p v * pabs p w)
    ∧ (∀ v w, v ≤ w → pabs p w ≤ pabs p v)
    ∧ (∀ v w u, min v w ≤ u → pabs p u ≤ max (pabs p v) (pabs p w))
    ∧ (∀ v w : ℕ, v ≤ w → alpha (v : ℤ) ≤ alpha (w : ℤ) ∧ pabs p w ≤ pabs p v) :=
  ⟨pabs_pos hp, pabs_one, pabs_mult, fun _ _ => pabs_antitone hp,
    fun _ _ _ => pabs_ultrametric hp, fun _ _ => arch_padic_opposite hp⟩

/-! ## Identification with mathlib's `padicNorm` -/

/-- `pabs v` is the `p`-adic norm of any rational of `p`-adic valuation `v` (any `p`). -/
theorem padicNorm_eq_pabs {x : ℚ} (hx : x ≠ 0) {v : ℕ} (hv : padicValRat p x = v) :
    padicNorm p x = pabs p v := by
  rw [padicNorm.eq_zpow_of_nonzero hx, hv, zpow_neg, zpow_natCast, pabs]

section Mathlib

variable [hp : Fact p.Prime]

/-- `pabs v = ‖p ^ v‖_p`. -/
theorem padicNorm_pow_eq_pabs (v : ℕ) : padicNorm p ((p : ℚ) ^ v) = pabs p v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine padicNorm_eq_pabs (pow_ne_zero v hp0) ?_
  rw [padicValRat.pow hp0, padicValRat.self hp.out.one_lt, mul_one]

/-- `pabs_mult` is the multiplicativity of `padicNorm` on powers of `p`. -/
theorem pabs_mult_padicNorm (v w : ℕ) :
    padicNorm p ((p : ℚ) ^ (v + w)) = padicNorm p ((p : ℚ) ^ v) * padicNorm p ((p : ℚ) ^ w) := by
  rw [pow_add, padicNorm.mul]

/-- The genuine strong triangle inequality on `ℚ` (mathlib's `padicNorm.nonarchimedean`),
which `pabs_ultrametric` only shadows. -/
theorem padicNorm_ultrametric (x y : ℚ) :
    padicNorm p (x + y) ≤ max (padicNorm p x) (padicNorm p y) :=
  padicNorm.nonarchimedean

end Mathlib

end TDLean.Spectral.Padic
