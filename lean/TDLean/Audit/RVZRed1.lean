/-
  TDLean.Audit.RVZRed1 -- **route T, (H) ⇒ (R) ⇒ (T), piece 1: the function `E₁*` of `O = ℤ[ω]`**
  (Classical, Audit only).

  `E1h z = ζ_O(z) − η₁ · conj z` with `η₁ = η(1)` the quasi-period of `ζ_O` at `1` (`RVZWeier2/6`). Legendre's
  relation (`η₁ = 2π/√3`, not proved in M2) identifies it with `E₁*(z) = ζ_O(z) − (2π/√3) conj z`
  (`E1h_eq_of_legendre`); nothing below needs it, because `η(l) = η₁ conj l` on `O` (`weierstrassEta_hex`)
  already makes `E1h` periodic.

  * `hex_coord_inj`, `hex_div_mem`: `(a + bω)/N ∈ O ⇒ N ∣ a, N ∣ b` (integers `a, b`);
  * `E1h_add_mem` (periodic off `O`), `E1h_neg` (odd), `E1h_mul_omega` (`E1h(ωz) = ω̄ E1h z`);
  * `E1h_add_formula`: the ζ-addition theorem for `E1h` (the antilinear part is additive);
  * `third_add_div_notMem`, `wp_third_ne`: for `p ≢ 0 (mod 3)` and `(c, d) ≢ 0 (mod p)`, the points `1/3`,
    `y/p`, `1/3 ± y/p` (`y = c + dω`) are not in `O` and `℘(1/3) ≠ ℘(y/p)`;
  * `E1h_third_add`: `E1h(1/3 + y/p) = E1h(1/3) + E1h(y/p) + ½(℘'(1/3) − ℘'(y/p))/(℘(1/3) − ℘(y/p))`.
-/
import TDLean.Audit.RVZWeier7

open ComplexConjugate

noncomputable section

namespace RVZRed

set_option linter.unusedSectionVars false

open PeriodPair

/-- `η₁ = η(1)`, the quasi-period of `ζ_O` at `1`. -/
def eta1 : ℂ := hexPair.weierstrassEta hexOne

/-- **`E₁*` of `O`** (Legendre-free form): `E1h z = ζ_O(z) − η₁ conj z`. -/
def E1h (z : ℂ) : ℂ := hexPair.weierstrassZeta z - eta1 * conj z

/-- With Legendre's relation, `E1h = ζ_O − (2π/√3) conj`. -/
theorem E1h_eq_of_legendre
    (hLeg : hexPair.weierstrassEta hexOne * omegaHex - hexPair.weierstrassEta hexOmega =
      2 * Real.pi * Complex.I) (z : ℂ) :
    E1h z = hexPair.weierstrassZeta z - ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj z := by
  have h := weierstrassEta_hex_of_legendre hLeg hexOne
  simp only [hexOne, map_one, mul_one] at h
  unfold E1h eta1
  rw [show hexPair.weierstrassEta hexOne = hexPair.weierstrassEta ⟨1, hexPair.ω₁_mem_lattice⟩ from rfl, h]

/-! ## Lattice membership -/

/-- `x + yω = x' + y'ω` with real `x, y, x', y'` forces `x = x'`, `y = y'`. -/
theorem hex_coord_inj {x y x' y' : ℝ} (h : (x : ℂ) + y * omegaHex = x' + y' * omegaHex) :
    x = x' ∧ y = y' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, omegaHex] at h1 h2
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hy : y = y' := by
    have : (y - y') * Real.sqrt 3 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hs
  subst hy
  exact ⟨by linarith, rfl⟩

/-- **`(a + bω)/N ∈ O ⇒ N ∣ a ∧ N ∣ b`.** -/
theorem hex_div_mem {a b : ℤ} {N : ℕ} (hN : 0 < N)
    (h : ((a : ℂ) + b * omegaHex) / N ∈ hexPair.lattice) : (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  simp only [hexPair_ω₁, hexPair_ω₂, mul_one] at hmn
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ((N * m : ℤ) : ℝ) + ((N * n : ℤ) : ℝ) * omegaHex = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * omegaHex := by
    rw [eq_div_iff hN'] at hmn
    push_cast
    linear_combination hmn
  obtain ⟨e1, e2⟩ := hex_coord_inj (by exact_mod_cast e)
  exact ⟨⟨m, by exact_mod_cast e1.symm⟩, ⟨n, by exact_mod_cast e2.symm⟩⟩

theorem hex_int_mem (a b : ℤ) : (a : ℂ) + b * omegaHex ∈ hexPair.lattice :=
  mem_lattice.mpr ⟨a, b, by simp⟩

/-! ## Symmetries of `E1h` -/

theorem E1h_add_mem {z l : ℂ} (hz : z ∉ hexPair.lattice) (hl : l ∈ hexPair.lattice) :
    E1h (z + l) = E1h z := by
  unfold E1h
  have e := hexPair.weierstrassZeta_add_coe hz ⟨l, hl⟩
  have e2 := weierstrassEta_hex ⟨l, hl⟩
  simp only at e e2
  rw [e, e2, map_add]
  unfold eta1
  ring

theorem E1h_neg (z : ℂ) : E1h (-z) = -E1h z := by
  unfold E1h
  rw [hexPair.weierstrassZeta_neg, map_neg]
  ring

theorem E1h_mul_omega (z : ℂ) : E1h (omegaHex * z) = conj omegaHex * E1h z := by
  unfold E1h
  rw [weierstrassZeta_hex_mul_omega, map_mul, omegaHex_inv, conj_omegaHex]
  ring

/-- **ζ-addition for `E1h`.** -/
theorem E1h_add_formula {z w : ℂ} (hz : z ∉ hexPair.lattice) (hw : w ∉ hexPair.lattice)
    (hzw : z + w ∉ hexPair.lattice) (hne : hexPair.weierstrassP z ≠ hexPair.weierstrassP w) :
    E1h (z + w) = E1h z + E1h w + (1 / 2) * (hexPair.derivWeierstrassP z - hexPair.derivWeierstrassP w) /
        (hexPair.weierstrassP z - hexPair.weierstrassP w) := by
  have h := hexPair.weierstrassZeta_add_formula hz hw hzw hne
  unfold E1h
  rw [map_add]
  linear_combination h

/-! ## The points `1/3`, `y/p`, `1/3 + y/p` -/

/-- `zC c d = c + dω`. -/
abbrev zC (c d : ℤ) : ℂ := (c : ℂ) + d * omegaHex

section Points

variable {p : ℕ} (hp0 : 0 < p) (hp3 : ¬ (3 : ℤ) ∣ p)
include hp0 hp3

theorem third_eq : (1 / 3 : ℂ) = zC 1 0 / (3 : ℕ) := by simp [zC]

theorem third_notMem : (1 / 3 : ℂ) ∉ hexPair.lattice := fun h => by
  rw [third_eq hp0 hp3] at h
  have := (hex_div_mem (by norm_num) h).1
  norm_num at this

theorem third_add_div (c d : ℤ) :
    (1 / 3 : ℂ) + zC c d / p = zC (p + 3 * c) (3 * d) / ((3 * p : ℕ)) := by
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  simp only [zC]; push_cast; field_simp; ring

theorem third_sub_div (c d : ℤ) :
    (1 / 3 : ℂ) - zC c d / p = zC (p - 3 * c) (-(3 * d)) / ((3 * p : ℕ)) := by
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  simp only [zC]; push_cast; field_simp; ring

theorem three_p_ndvd (c : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) : ¬ ((3 * p : ℕ) : ℤ) ∣ p + s * 3 * c := by
  intro ⟨q, hq⟩
  apply hp3
  push_cast at hq
  rcases hs with rfl | rfl
  · exact ⟨p * q - c, by linear_combination hq⟩
  · exact ⟨p * q + c, by linear_combination hq⟩

theorem third_add_notMem (c d : ℤ) : (1 / 3 : ℂ) + zC c d / p ∉ hexPair.lattice := fun h => by
  rw [third_add_div hp0 hp3] at h
  exact three_p_ndvd hp0 hp3 c 1 (Or.inl rfl) (by simpa using (hex_div_mem (by omega) h).1)

theorem third_sub_notMem (c d : ℤ) : (1 / 3 : ℂ) - zC c d / p ∉ hexPair.lattice := fun h => by
  rw [third_sub_div hp0 hp3] at h
  have := (hex_div_mem (by omega) h).1
  exact three_p_ndvd hp0 hp3 c (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg, mul_comm, mul_assoc] using this)

omit hp3 in
theorem div_notMem {c d : ℤ} (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) : zC c d / p ∉ hexPair.lattice :=
  fun h => hcd (hex_div_mem hp0 h)

/-- **`℘(1/3) ≠ ℘(y/p)`** for `y ≢ 0 (mod p)`. -/
theorem wp_third_ne {c d : ℤ} (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    hexPair.weierstrassP (1 / 3) ≠ hexPair.weierstrassP (zC c d / p) := fun h => by
  rcases hexPair.weierstrassP_eq_imp (third_notMem hp0 hp3) (div_notMem hp0 hcd) h with h' | h'
  · exact third_sub_notMem hp0 hp3 c d h'
  · exact third_add_notMem hp0 hp3 c d h'

/-- **`E1h(1/3 + y/p)` by ζ-addition.** -/
theorem E1h_third_add {c d : ℤ} (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    E1h (1 / 3 + zC c d / p) = E1h (1 / 3) + E1h (zC c d / p) +
      (1 / 2) * (hexPair.derivWeierstrassP (1 / 3) - hexPair.derivWeierstrassP (zC c d / p)) /
        (hexPair.weierstrassP (1 / 3) - hexPair.weierstrassP (zC c d / p)) :=
  E1h_add_formula (third_notMem hp0 hp3) (div_notMem hp0 hcd) (third_add_notMem hp0 hp3 c d)
    (wp_third_ne hp0 hp3 hcd)

end Points

end RVZRed
