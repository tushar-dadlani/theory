import TDLean.Millennium.BSD17CoeffRecip
import TDLean.Millennium.BSD17CoeffHecke

/-!
# BSD (rank 2, `y² = x³ − 17x`): the L-series coefficients are the Hecke lattice sum, choice-free

**`aN_W17_eq`**: for every `n ≥ 1`, `aₙ(W17) = thetaCoeff17 n`, where

`thetaCoeff17 n = Σ_{x, y ∈ [−n, n], y even, x + y ≡ 1 (mod 4), x² + y² = n} psiRe17 x y`

and `psiRe17 x y = Re(χ̄(α) α)`, `α = x + iy`, `χ(α) = (17/α)₄ = i^k` with
`((x + 4y)(x − 4y)³)⁴ ≡ 4^k (mod 17)`: so `psiRe17 x y ∈ {x, y, −x, −y}` (`0` if `17 ∣ N α`).

* **`ap_W17`**: at a prime `p ≡ 1 (mod 4)`, `p ≠ 17`, `p = a² + b²` primary,
  `a_p(W17) = 2 Re(χ̄(π) π)` (`= 2·psiRe17 a b`). Proof: `a_p ≡ a_p(W32)·17^m = 2a·17^m (mod p)`
  (`ap_W17_cong`, Jacobsthal sums mod `p`), `2 Re(χ̄(π)π) ≡ 2a·17^m` (`recip17`: quartic
  reciprocity for `17` via quartic Gauss sums in `ℤ[i][ℤ/p]` and Frobenius mod `17`), and both
  lie in `{±2a, ±2b}`, which are distinct mod `p` (`ap_W17_pin`).
* `a_p = 0` for `p ≡ 3 (mod 4)` and `p = 2, 17`; Hecke relations for the lattice sum and
  multiplicativity (`BSD17CoeffHecke.aN_W17_eq_of`).

Tier `[propext, Quot.sound]` (`Audit/MillenniumBSD15.lean`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

theorem tab17_vals : ∀ n : ℕ, n < 17 → n ≠ 0 →
    (cRe17 n = 1 ∧ cIm17 n = 0) ∨ (cRe17 n = -1 ∧ cIm17 n = 0) ∨
    (cRe17 n = 0 ∧ cIm17 n = 1) ∨ (cRe17 n = 0 ∧ cIm17 n = -1) := by
  decide +kernel

/-- `Re ψ(α) ∈ {±x, ±y}` when `17 ∤ N α`. -/
theorem psi17_cases {x y : ℤ} (h : ¬ (17 : ℤ) ∣ x ^ 2 + y ^ 2) :
    psiRe17 x y = x ∨ psiRe17 x y = -x ∨ psiRe17 x y = -y ∨ psiRe17 x y = y := by
  obtain ⟨n, hn, en⟩ := nat_of_range (t17_range x y).1 (t17_range x y).2
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply h
    have h0 : (17 : ℤ) ∣ (x + 4 * y) * (x - 4 * y) ^ 3 := Int.dvd_of_emod_eq_zero (by
      have := en; unfold t17 at this; rw [this]; rfl)
    have h17 := isPrime17
    rw [show (x + 4 * y) * (x - 4 * y) ^ 3 = (x + 4 * y) * ((x - 4 * y) * ((x - 4 * y) * (x - 4 * y)))
      by ring] at h0
    have hd : (17 : ℤ) ∣ (x + 4 * y) ∨ (17 : ℤ) ∣ (x - 4 * y) := by
      rcases zdvd_mul h17 _ _ h0 with h' | h'
      · exact Or.inl h'
      · rcases zdvd_mul h17 _ _ h' with h'' | h''
        · exact Or.inr h''
        · rcases zdvd_mul h17 _ _ h'' with h''' | h'''
          · exact Or.inr h'''
          · exact Or.inr h'''
    rcases hd with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (x - 4 * y) + y ^ 2, by linear_combination (x - 4 * y) * hr⟩
    · exact ⟨r * (x + 4 * y) + y ^ 2, by linear_combination (x + 4 * y) * hr⟩
  unfold psiRe17
  rw [en]
  rcases tab17_vals n hn hn0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; ring

/-- **`a_p(W17) = 2 Re(χ̄(π) π)`** at every prime `p ≡ 1 (mod 4)`, `p ≠ 17`, `π = a + bi`
primary. -/
theorem ap_W17 : ApFormula17 := by
  intro p hp h1 h17 a b hab hb h4
  have hm : p = 4 * (p / 4) + 1 := by omega
  obtain ⟨c1, hc1⟩ := ap_W17_cong hp hm
  rw [gauss_formula hp h1 a b hab hb h4] at hc1
  obtain ⟨c2, hc2⟩ := recip17 hp h1 h17 a b hab
  have hN : ¬ (17 : ℤ) ∣ a ^ 2 + b ^ 2 := by
    rw [← hab]; intro h
    rcases hp.2 17 (Int.ofNat_dvd.mp h) with e | e
    · exact absurd e (by decide)
    · exact h17 e.symm
  refine ap_W17_pin hp h1 h17 a b (2 * psiRe17 a b) hab hb h4 ?_ ⟨c1 - c2, by
    linear_combination hc1 - hc2⟩
  rcases psi17_cases hN with e | e | e | e <;> rw [e]
  · left; rfl
  · right; left; ring
  · right; right; right; ring
  · right; right; left; rfl

/-- **The L-series coefficients of `y² = x³ − 17x` are the CM lattice sum**: for `n ≥ 1`,
`aₙ(W17) = Σ_{α primary, N α = n} Re(χ̄(α) α)`, choice-free. -/
theorem aN_W17_eq (n : ℕ) (hn : 0 < n) : aN W17 n = thetaCoeff17 n :=
  aN_W17_eq_of ap_W17 n hn

end TDLean.Millennium.BSD.CF
