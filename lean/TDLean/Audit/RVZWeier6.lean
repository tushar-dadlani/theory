/-
  TDLean.Audit.RVZWeier6 -- **route T, M2: the hexagonal lattice `O = ℤ[ω]`** (Classical, Audit only).

  `hexPair` is the `PeriodPair` `(1, ω)`, `ω = e^{2πi/3} = -1/2 + (√3/2) i`. Its lattice is stable under
  multiplication by `ω`, so

  * `weierstrassZeta_hex_mul_omega : ζ_O(ω z) = ω⁻¹ ζ_O(z)` (`ω⁻¹ = ω̄ = -1 - ω`);
  * `weierstrassEta_hex_omega : η(ω) = ω̄ η(1)`;
  * `weierstrassEta_hex : η(l) = η(1) · conj(l)` for every `l ∈ O`;
  * `weierstrassEta_hex_of_legendre`: from Legendre's relation `η(1) ω - η(ω) = 2πi`,
    `η(l) = (2π/√3) · conj(l)` (the form T1b uses).

  Legendre's relation itself (a residue computation, or a by-product of the `q`-series for `ζ`) is NOT proved
  here.
-/
import TDLean.Audit.RVZWeier2

open Filter Topology Set ComplexConjugate

noncomputable section

namespace PeriodPair

/-- `ω = e^{2πi/3} = -1/2 + (√3/2) i`. -/
def omegaHex : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma omegaHex_sq : omegaHex ^ 2 = -1 - omegaHex := by
  apply Complex.ext <;> simp [omegaHex, sq] <;> nlinarith [sqrt3_mul_self]

lemma omegaHex_ne_zero : omegaHex ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [omegaHex] at this

lemma omegaHex_inv : omegaHex⁻¹ = -1 - omegaHex :=
  inv_eq_of_mul_eq_one_right (by linear_combination -omegaHex_sq)

lemma conj_omegaHex : conj omegaHex = -1 - omegaHex := by
  apply Complex.ext <;> simp [omegaHex] <;> ring

lemma omegaHex_sub_conj : omegaHex - conj omegaHex = Real.sqrt 3 * Complex.I := by
  apply Complex.ext <;> simp [omegaHex] <;> ring

/-- The period pair `(1, ω)` of `O = ℤ[ω]`. -/
def hexPair : PeriodPair where
  ω₁ := 1
  ω₂ := omegaHex
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    replace h : (s : ℂ) * 1 + (t : ℂ) * omegaHex = 0 := h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [omegaHex, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im] at h1 h2
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have ht : t = 0 := by
      rcases mul_eq_zero.1 (show t * Real.sqrt 3 = 0 by linarith) with h | h
      · exact h
      · exact absurd h hs3
    subst ht
    exact ⟨by linarith, rfl⟩

@[simp] lemma hexPair_ω₁ : hexPair.ω₁ = 1 := rfl
@[simp] lemma hexPair_ω₂ : hexPair.ω₂ = omegaHex := rfl

lemma omegaHex_mul_mem {x : ℂ} (hx : x ∈ hexPair.lattice) : omegaHex * x ∈ hexPair.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hx
  refine mem_lattice.mpr ⟨-n, m - n, ?_⟩
  simp only [hexPair_ω₁, hexPair_ω₂]
  push_cast
  linear_combination (-(n : ℂ)) * omegaHex_sq

lemma omegaHex_inv_mul_mem {x : ℂ} (hx : x ∈ hexPair.lattice) :
    omegaHex⁻¹ * x ∈ hexPair.lattice := by
  rw [omegaHex_inv, show (-1 - omegaHex) * x = -x - omegaHex * x by ring]
  exact sub_mem (neg_mem hx) (omegaHex_mul_mem hx)

/-- Multiplication by `ω` as a permutation of `O`. -/
def omegaEquiv : hexPair.lattice ≃ hexPair.lattice where
  toFun l := ⟨omegaHex * l, omegaHex_mul_mem l.2⟩
  invFun l := ⟨omegaHex⁻¹ * l, omegaHex_inv_mul_mem l.2⟩
  left_inv l := Subtype.ext (by simp [← mul_assoc, inv_mul_cancel₀ omegaHex_ne_zero])
  right_inv l := Subtype.ext (by simp [← mul_assoc, mul_inv_cancel₀ omegaHex_ne_zero])

lemma omega_div_aux (a b : ℂ) : 1 / (omegaHex * a - omegaHex * b) = omegaHex⁻¹ * (1 / (a - b)) := by
  rw [← mul_sub, one_div, mul_inv, one_div]

lemma omega_div_aux2 (a b : ℂ) : omegaHex * a / (omegaHex * b) ^ 2 = omegaHex⁻¹ * (a / b ^ 2) := by
  by_cases hb : b = 0
  · simp [hb]
  · have := omegaHex_ne_zero
    field_simp

/-- `ζ_O(ω z) = ω⁻¹ ζ_O(z)`. -/
lemma weierstrassZeta_hex_mul_omega (z : ℂ) :
    hexPair.weierstrassZeta (omegaHex * z) = omegaHex⁻¹ * hexPair.weierstrassZeta z := by
  simp only [weierstrassZeta]
  rw [← omegaEquiv.tsum_eq, ← tsum_mul_left]
  congr 1
  funext l
  simp only [omegaEquiv, Equiv.coe_fn_mk]
  rw [omega_div_aux, omega_div_aux2, one_div (omegaHex * _), mul_inv, ← one_div]
  ring

/-- The lattice points `1` and `ω` of `O`. -/
def hexOne : hexPair.lattice := ⟨1, hexPair.ω₁_mem_lattice⟩
def hexOmega : hexPair.lattice := ⟨omegaHex, hexPair.ω₂_mem_lattice⟩

/-- `η(ω) = ω̄ η(1)`. -/
lemma weierstrassEta_hex_omega :
    hexPair.weierstrassEta hexOmega = conj omegaHex * hexPair.weierstrassEta hexOne := by
  have h0 : (1 / 2 : ℂ) ∉ hexPair.lattice := by
    simpa using hexPair.ω₁_div_two_notMem_lattice
  have h0' : omegaHex * (1 / 2) ∉ hexPair.lattice := by
    simpa [mul_one_div] using hexPair.ω₂_div_two_notMem_lattice
  have e1 := hexPair.weierstrassZeta_add_coe h0' hexOmega
  have e2 := hexPair.weierstrassZeta_add_coe h0 hexOne
  have e3 := weierstrassZeta_hex_mul_omega (1 / 2 + 1)
  have e4 := weierstrassZeta_hex_mul_omega (1 / 2)
  simp only [hexOmega, hexOne] at e1 e2
  rw [show omegaHex * (1 / 2) + omegaHex = omegaHex * (1 / 2 + 1) by ring, e3, e4, e2] at e1
  rw [conj_omegaHex, ← omegaHex_inv]
  simp only [hexOmega, hexOne]
  linear_combination -e1

/-- **`η` on `O`**: `η(l) = η(1) · conj(l)`. -/
theorem weierstrassEta_hex (l : hexPair.lattice) :
    hexPair.weierstrassEta l = hexPair.weierstrassEta hexOne * conj (l : ℂ) := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp l.2
  have hl : l = m • hexOne + n • hexOmega := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, hexOne, hexOmega, zsmul_eq_mul]
    rw [← hmn]; simp
  have := hexPair.weierstrassEtaHom.map_add (m • hexOne) (n • hexOmega)
  simp only [map_zsmul] at this
  change hexPair.weierstrassEta _ = _ at this
  simp only [weierstrassEtaHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [hl, this, weierstrassEta_hex_omega]
  simp only [Submodule.coe_add, Submodule.coe_smul, hexOne, hexOmega, zsmul_eq_mul, map_add,
    map_mul, map_intCast, map_one]
  ring

/-- With **Legendre's relation** `η(1) ω - η(ω) = 2πi`: `η(l) = (2π/√3) conj(l)` on `O`. -/
theorem weierstrassEta_hex_of_legendre
    (hLeg : hexPair.weierstrassEta hexOne * omegaHex - hexPair.weierstrassEta hexOmega =
      2 * Real.pi * Complex.I) (l : hexPair.lattice) :
    hexPair.weierstrassEta l = (2 * Real.pi / Real.sqrt 3 : ℝ) * conj (l : ℂ) := by
  rw [weierstrassEta_hex]
  congr 1
  rw [weierstrassEta_hex_omega] at hLeg
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    exact_mod_cast this
  have key : hexPair.weierstrassEta hexOne * (Real.sqrt 3 * Complex.I) = 2 * Real.pi * Complex.I := by
    rw [← omegaHex_sub_conj]; linear_combination hLeg
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have k2 : (hexPair.weierstrassEta hexOne * Real.sqrt 3 - 2 * Real.pi) * Complex.I = 0 := by
    linear_combination key
  have k3 := (mul_eq_zero.1 k2).resolve_right hI
  push_cast
  field_simp
  linear_combination k3

end PeriodPair
