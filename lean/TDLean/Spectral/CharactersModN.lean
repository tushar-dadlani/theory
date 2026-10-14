/-
  TDLean.Spectral.CharactersModN

  ORACLE: spectral-theory/CharactersModN.v

  WHAT IS PROVED. All nine Rocq results and the definition. `chi N a n = w N ^ (a n)`
  (`w N = e^{2πi/N}`) is a character of the additive group `ℤ/Nℤ` with values in the `N`-th roots
  of unity: `chi_add`, `chi_0`, `chi_pow_N`, `chi_periodic_n`; the labels add (`chi_mul`); and
  the two orthogonality relations of the character table, with squared norm `N`
  (`char_orthogonality_row`, `char_orthogonality_col`), both, as in Rocq, the two-index DFT
  orthogonality `DFTInversion.orthogonality_2`. `conj_w_pow`: `conj (w^j) = wc^j`.
  `characters_of_Z_mod_N` is the conjunction.

  MATHLIB IDENTIFICATIONS.
  * `chi N a n = ZMod.stdAddChar.mulShift a n` (`chi_eq_mulShift`, via wave 14's
    `DFTInversion.stdAddChar_natCast_mul`): `chi N a` is the additive character `chiChar N a :
    AddChar (ZMod N) ℂ`, `y ↦ e^{2πi a y/N}`.
  * The dual group: `a ↦ chiChar N a` is an isomorphism `dualEquiv N : ZMod N ≃+ AddChar (ZMod N)
    ℂ` (injective because `stdAddChar` is primitive, `AddChar.to_mulShift_inj_of_isPrimitive`;
    surjective by `AddChar.card_eq`). `chi_mul` is its additivity.
  * Column orthogonality is mathlib's `AddChar.sum_apply_eq_ite` summed over all of
    `AddChar (ZMod N) ℂ` (`char_orthogonality_col_mathlib`), and the Rocq sum is that sum
    (`sum_chi_eq_sum_addChar`).
  * As the Rocq header says, these are the characters of the additive group, not Dirichlet
    characters (characters of `(ℤ/Nℤ)ˣ`). For comparison, mathlib's Dirichlet orthogonality
    `DirichletCharacter.sum_char_inv_mul_char_eq` over `ℂ` is restated as
    `dirichlet_orthogonality` (`Σ_χ χ(a)⁻¹ χ(b) = φ(N)·[a = b]` for a unit `a`); it is not a
    consequence of anything in this file.

  FINDINGS. All true as stated, none vacuous. `Nat.eqb a b` tests are `a = b` here.
  `chi_add`, `chi_0`, `chi_mul` hold for every `N` (including `N = 0`, where `w 0 = 1`);
  `characters_of_Z_mod_N` uses `0 < N` only for `chi_pow_N` and the orthogonality relations.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DFTInversion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace TDLean.Spectral.CharactersModN

open Complex Finset
open TDLean.Spectral.RootsOfUnity (w w_pow_N)
open TDLean.Spectral.DFTInversion (wc orthogonality_2 stdAddChar_natCast_mul)

/-- ORACLE: spectral-theory/CharactersModN.v : chi. The character `χ_a(n) = w_N^{a n}`. -/
noncomputable def chi (N a n : ℕ) : ℂ := w N ^ (a * n)

/-- ORACLE: spectral-theory/CharactersModN.v : conj_w_pow. -/
theorem conj_w_pow (N j : ℕ) : starRingEnd ℂ (w N ^ j) = wc N ^ j := by
  rw [wc, map_pow]

/-- ORACLE: spectral-theory/CharactersModN.v : chi_add. -/
theorem chi_add (N a m n : ℕ) : chi N a (m + n) = chi N a m * chi N a n := by
  rw [chi, chi, chi, mul_add, pow_add]

/-- ORACLE: spectral-theory/CharactersModN.v : chi_0. -/
theorem chi_0 (N a : ℕ) : chi N a 0 = 1 := by rw [chi, mul_zero, pow_zero]

/-- ORACLE: spectral-theory/CharactersModN.v : chi_pow_N. -/
theorem chi_pow_N (N a n : ℕ) (hN : 0 < N) : chi N a n ^ N = 1 := by
  rw [chi, ← pow_mul, mul_comm (a * n) N, pow_mul, w_pow_N N hN, one_pow]

/-- ORACLE: spectral-theory/CharactersModN.v : chi_mul. The dual group law. -/
theorem chi_mul (N a b n : ℕ) : chi N a n * chi N b n = chi N (a + b) n := by
  rw [chi, chi, chi, ← pow_add, add_mul]

/-- ORACLE: spectral-theory/CharactersModN.v : chi_periodic_n. -/
theorem chi_periodic_n (N a n : ℕ) (hN : 0 < N) : chi N a (n + N) = chi N a n := by
  rw [chi, chi, mul_add, pow_add, mul_comm a N, pow_mul (w N) N a, w_pow_N N hN, one_pow,
    mul_one]

/-- ORACLE: spectral-theory/CharactersModN.v : char_orthogonality_row.
`Σ_{n<N} χ_a(n) conj χ_b(n) = N·[a = b]` for `a, b < N`. -/
theorem char_orthogonality_row (N a b : ℕ) (_hN : 0 < N) (ha : a < N) (hb : b < N) :
    ∑ n ∈ range N, chi N a n * starRingEnd ℂ (chi N b n) = if a = b then (N : ℂ) else 0 := by
  rw [← orthogonality_2 N a b ha hb]
  refine sum_congr rfl fun n _ => ?_
  rw [chi, chi, conj_w_pow, mul_comm a n, mul_comm b n, mul_comm]

/-- ORACLE: spectral-theory/CharactersModN.v : char_orthogonality_col.
`Σ_{a<N} χ_a(n) conj χ_a(m) = N·[n = m]` for `n, m < N`. -/
theorem char_orthogonality_col (N n m : ℕ) (_hN : 0 < N) (hn : n < N) (hm : m < N) :
    ∑ a ∈ range N, chi N a n * starRingEnd ℂ (chi N a m) = if n = m then (N : ℂ) else 0 := by
  rw [← orthogonality_2 N n m hn hm]
  refine sum_congr rfl fun a _ => ?_
  rw [chi, chi, conj_w_pow, mul_comm]

/-- ORACLE: spectral-theory/CharactersModN.v : characters_of_Z_mod_N. -/
theorem characters_of_Z_mod_N (N : ℕ) (hN : 0 < N) :
    (∀ a m n, chi N a (m + n) = chi N a m * chi N a n) ∧
    (∀ a, chi N a 0 = 1) ∧
    (∀ a n, chi N a n ^ N = 1) ∧
    (∀ a b n, chi N a n * chi N b n = chi N (a + b) n) ∧
    (∀ a b, a < N → b < N →
      ∑ n ∈ range N, chi N a n * starRingEnd ℂ (chi N b n) = if a = b then (N : ℂ) else 0) ∧
    (∀ n m, n < N → m < N →
      ∑ a ∈ range N, chi N a n * starRingEnd ℂ (chi N a m) = if n = m then (N : ℂ) else 0) :=
  ⟨chi_add N, chi_0 N, fun a n => chi_pow_N N a n hN, chi_mul N,
    fun a b ha hb => char_orthogonality_row N a b hN ha hb,
    fun n m hn hm => char_orthogonality_col N n m hN hn hm⟩

/-! ## mathlib: additive characters of `ZMod N` -/

section Mathlib

variable (N : ℕ) [NeZero N]

/-- `χ_a` as a bundled additive character of `ZMod N`: `y ↦ e^{2πi a y/N}`. -/
noncomputable def chiChar (a : ZMod N) : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift a

/-- The Rocq `chi` is mathlib's `stdAddChar.mulShift`. -/
theorem chi_eq_mulShift (a n : ℕ) : chi N a n = chiChar N a n := by
  rw [chiChar, AddChar.mulShift_apply, stdAddChar_natCast_mul, chi]

/-- The dual-group map `a ↦ χ_a` is additive (this is `chi_mul`). -/
noncomputable def dualHom : ZMod N →+ AddChar (ZMod N) ℂ where
  toFun := chiChar N
  map_zero' := by simp [chiChar, AddChar.mulShift_zero]; rfl
  map_add' a b := (ZMod.stdAddChar.mulShift_mul a b).symm

/-- The dual group of `ZMod N` is `ZMod N`: `a ↦ χ_a` is an isomorphism. -/
noncomputable def dualEquiv : ZMod N ≃+ AddChar (ZMod N) ℂ :=
  AddEquiv.ofBijective (dualHom N) <| by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N), rfl⟩

theorem dualEquiv_apply (a : ZMod N) : dualEquiv N a = chiChar N a := rfl

/-- `chi_mul` is the additivity of `dualEquiv`. -/
theorem chi_mul_dual (a b n : ℕ) :
    chi N a n * chi N b n = dualEquiv N ((a : ZMod N) + b) n := by
  rw [map_add, AddChar.add_apply, dualEquiv_apply, dualEquiv_apply, chi_eq_mulShift,
    chi_eq_mulShift]

/-- Column orthogonality in mathlib: `Σ_{ψ ∈ (ZMod N)^} ψ(x − y) = N·[x = y]`
(`AddChar.sum_apply_eq_ite`). -/
theorem char_orthogonality_col_mathlib (x y : ZMod N) :
    ∑ ψ : AddChar (ZMod N) ℂ, ψ (x - y) = if x = y then (N : ℂ) else 0 := by
  rw [AddChar.sum_apply_eq_ite, ZMod.card]
  simp only [sub_eq_zero]

/-- The Rocq column sum is the sum over the whole dual group: summing over `a < N` is summing
over `dualEquiv`, and `χ_a(n) conj χ_a(m) = χ_a(n − m)`. -/
theorem sum_chi_eq_sum_addChar (n m : ℕ) :
    ∑ a ∈ range N, chi N a n * starRingEnd ℂ (chi N a m)
      = ∑ ψ : AddChar (ZMod N) ℂ, ψ ((n : ZMod N) - m) := by
  rw [DFTInversion.sum_range_eq_sum_zmod N]
  rw [← (dualEquiv N).toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, dualEquiv_apply]
  rw [chi_eq_mulShift, chi_eq_mulShift, ZMod.natCast_zmod_val, AddChar.map_sub_eq_div,
    div_eq_mul_inv, AddChar.inv_apply_eq_conj]

/-- `char_orthogonality_col` again, from mathlib's `AddChar.sum_apply_eq_ite`. -/
theorem char_orthogonality_col_via_mathlib (n m : ℕ) (hn : n < N) (hm : m < N) :
    ∑ a ∈ range N, chi N a n * starRingEnd ℂ (chi N a m) = if n = m then (N : ℂ) else 0 := by
  rw [sum_chi_eq_sum_addChar, char_orthogonality_col_mathlib]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt hm] at this
  · rintro rfl; rfl

/-- For comparison (not proved from this file): mathlib's orthogonality of Dirichlet characters
mod `N` over `ℂ`, `Σ_χ χ(a)⁻¹ χ(b) = φ(N)·[a = b]` for a unit `a`. -/
theorem dirichlet_orthogonality {a : ZMod N} (ha : IsUnit a) (b : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ b = if a = b then (N.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

end Mathlib

end TDLean.Spectral.CharactersModN
