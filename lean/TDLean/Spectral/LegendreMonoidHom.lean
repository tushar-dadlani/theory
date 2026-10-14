/-
  TDLean.Spectral.LegendreMonoidHom

  ORACLE: spectral-theory/LegendreMonoidHom.v

  WHAT IS PROVED. `leg_sym p a ∈ {I, N, F}` is the Legendre symbol with values in the sign
  monoid of `INFMonoid` (`F` if `p ∣ a`, else `I`/`N` by Euler's half-power test). For an odd
  prime `p`: `val ∘ leg_sym = legendre` (`leg_sym_val`, for every `p`), multiplicativity
  `leg_sym p (a·b mod p) = op (leg_sym p a) (leg_sym p b)` for residues `a, b < p`, zero case
  included (`legendre_mult`, `leg_sym_hom`), a non-residue exists (a primitive root,
  `exists_nonresidue`), `leg_sym p` is onto `{I, N, F}` (`leg_sym_surjective`), and the
  conjunction `legendre_universal_quotient`. All 11 Rocq results are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime`; `Sym`, `op`, `val` are wave 4's
  `INFMonoid` (= `NumberTheory.Sym3`, `Sym3.mulEquiv : Sym3 ≃* SignType`); `pw`, `hlf`,
  `legendre` are waves 3/6's `ZmodOrder.pw`, `LegendreSymbol.hlf`, `LegendreSymbol.legendre`.

  MATHLIB IDENTIFICATIONS.
  * The Legendre symbol as a bundled hom `legendreSign p : ZMod p →*₀ SignType`,
    `x ↦ sign (quadraticChar (ZMod p) x)`; `SignType.castHom ∘ legendreSign p` is mathlib's
    `quadraticChar (ZMod p)` (`castHom_legendreSign`), so on integers it is `legendreSym p`
    (`legendreSym.hom`), and `Sym3.mulEquiv (leg_sym p a) = legendreSign p a` for every
    `a : ℕ` (`mulEquiv_leg_sym`). So `leg_sym_hom` is `map_mul` and `leg_sym_surjective` is
    `legendreSign_surjective`.
  * The kernel on units is the squares: `leg_sym p a = I ↔ IsSquare (a : ZMod p)` for `p ∤ a`
    (`leg_sym_eq_I_iff`, mathlib's Euler criterion).

  FINDINGS. All true as stated; nothing vacuous. The bounds `a, b < p` in `legendre_mult`,
  `leg_sym_hom` are unnecessary: the identity holds for all `a, b` (`leg_sym_mul`). The header's
  "universal quadratic quotient" is not proved in Rocq (no factorization property is stated):
  what is proved is that `leg_sym p` is a surjective monoid hom onto `{I, N, F}`; Lean adds that
  its kernel on units is the squares (`leg_sym_eq_I_iff`), so `(ZMod p)ˣ/squares ≅ {I, N}`.
  `hlf_double` needs only `p` odd. Rocq "axiom-free"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.LegendreSymbol
import TDLean.Spectral.INFMonoid
import TDLean.Spectral.PrimitiveRoot

namespace TDLean.Spectral.LegendreMonoidHom

open TDLean.NumberTheory TDLean.MonoidAlgebra
open TDLean.Spectral.ZmodOrder TDLean.Spectral.LegendreSymbol TDLean.Spectral.INFMonoid
open Sym3 (I N F)

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : leg_sym.
The Legendre symbol with values in the sign monoid `{I, N, F}`. -/
def leg_sym (p a : ℕ) : Sym :=
  if a % p = 0 then F else if pw p a (hlf p) = 1 then I else N

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : p_ge3. -/
theorem p_ge3 (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.two_le; omega

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : leg_sym_val.
`val ∘ leg_sym = legendre` (same case split), for every `p`. -/
theorem leg_sym_val (p a : ℕ) : val (leg_sym p a) = legendre p a := by
  unfold leg_sym legendre; split_ifs <;> rfl

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : legendre_zero. -/
theorem legendre_zero (p a : ℕ) (ha : a % p = 0) : legendre p a = 0 := by
  unfold legendre; rw [if_pos ha]

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : mul_mod_zero_l. -/
theorem mul_mod_zero_l (p a b : ℕ) (ha : a % p = 0) : a * b % p = 0 := by
  rw [Nat.mul_mod, ha, zero_mul, Nat.zero_mod]

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : mul_mod_zero_r. -/
theorem mul_mod_zero_r (p a b : ℕ) (hb : b % p = 0) : a * b % p = 0 := by
  rw [mul_comm]; exact mul_mod_zero_l p b a hb

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : legendre_mult.
Multiplicativity on residues, including the zero case. -/
theorem legendre_mult (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (a b : ℕ) (ha : a < p)
    (hb : b < p) : legendre p (a * b % p) = legendre p a * legendre p b := by
  by_cases ha0 : a % p = 0
  · rw [legendre_zero p a ha0, mul_mod_zero_l p a b ha0, legendre_zero p 0 (Nat.zero_mod p),
      zero_mul]
  by_cases hb0 : b % p = 0
  · rw [legendre_zero p b hb0, mul_mod_zero_r p a b hb0, legendre_zero p 0 (Nat.zero_mod p),
      mul_zero]
  rw [Nat.mod_eq_of_lt ha] at ha0
  rw [Nat.mod_eq_of_lt hb] at hb0
  exact legendre_mult_unit p a b hp hodd ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : leg_sym_hom.
The homomorphism property `leg_sym p (a·b mod p) = op (leg_sym p a) (leg_sym p b)`. -/
theorem leg_sym_hom (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (a b : ℕ) (ha : a < p)
    (hb : b < p) : leg_sym p (a * b % p) = op (leg_sym p a) (leg_sym p b) := by
  apply val_inj
  rw [val_hom, leg_sym_val, leg_sym_val, leg_sym_val]
  exact legendre_mult p hp hodd a b ha hb

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : hlf_double. (Only `p` odd is used.) -/
theorem hlf_double (p : ℕ) (hodd : p % 2 = 1) : 2 * hlf p = p - 1 := by
  unfold hlf; omega

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : exists_nonresidue.
A primitive root is a non-residue. -/
theorem exists_nonresidue (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ leg_sym p g = N := by
  have hp3 := p_ge3 p hp hodd
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  refine ⟨g, hg, ?_⟩
  unfold leg_sym
  rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_neg]
  intro hc
  have hd := ord_divides p g (hlf p) hp hg hc
  rw [hord] at hd
  have := hlf_double p hodd
  have := Nat.le_of_dvd (by unfold hlf; omega) hd
  omega

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : leg_sym_surjective. -/
theorem leg_sym_surjective (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (s : Sym) :
    ∃ a, a < p ∧ leg_sym p a = s := by
  have hp3 := p_ge3 p hp hodd
  cases s with
  | I =>
    refine ⟨1, by omega, val_inj _ _ ?_⟩
    rw [leg_sym_val, legendre_1 p hp hodd]; rfl
  | N =>
    obtain ⟨g, hg, hN⟩ := exists_nonresidue p hp hodd
    exact ⟨g, by omega, hN⟩
  | F =>
    refine ⟨0, by omega, ?_⟩
    unfold leg_sym; rw [Nat.zero_mod, if_pos rfl]

/-- ORACLE: spectral-theory/LegendreMonoidHom.v : legendre_universal_quotient.
The conjunction: `val ∘ leg_sym = legendre`, the hom property on residues, surjectivity. -/
theorem legendre_universal_quotient (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) :
    (∀ a, val (leg_sym p a) = legendre p a) ∧
    (∀ a b, a < p → b < p → leg_sym p (a * b % p) = op (leg_sym p a) (leg_sym p b)) ∧
    (∀ s, ∃ a, a < p ∧ leg_sym p a = s) :=
  ⟨leg_sym_val p, leg_sym_hom p hp hodd, leg_sym_surjective p hp hodd⟩

/-! ## mathlib: the Legendre symbol as a hom `ZMod p →*₀ SignType` -/

/-- The Legendre symbol as a monoid-with-zero hom `ZMod p →*₀ SignType`:
`x ↦ sign (quadraticChar (ZMod p) x)`. -/
noncomputable def legendreSign (p : ℕ) [Fact p.Prime] : ZMod p →*₀ SignType where
  toFun x := SignType.sign (quadraticChar (ZMod p) x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [map_mul, sign_mul]

/-- `SignType.castHom ∘ legendreSign p = quadraticChar (ZMod p)`. -/
theorem castHom_legendreSign (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    SignType.castHom (legendreSign p x) = quadraticChar (ZMod p) x := by
  change ((SignType.sign (quadraticChar (ZMod p) x) : SignType) : ℤ) = _
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> rfl

/-- On integers, `legendreSign` is mathlib's `legendreSym` (`legendreSym.hom p`). -/
theorem castHom_legendreSign_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    SignType.castHom (legendreSign p a) = legendreSym.hom p a :=
  castHom_legendreSign p a

/-- The bridge: `Sym3.mulEquiv (leg_sym p a) = legendreSign p a` for every `a : ℕ`
(odd prime `p`). -/
theorem mulEquiv_leg_sym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    Sym3.mulEquiv (leg_sym p a) = legendreSign p a := by
  apply symVal_injective
  rw [← val_eq_symVal, leg_sym_val, legendre_eq_legendreSym p hp2]
  change _ = SignType.castHom (legendreSign p a)
  rw [castHom_legendreSign, legendreSym, Int.cast_natCast]

/-- `legendreSign p` is onto `SignType` (= `{I, N, F}`). -/
theorem legendreSign_surjective (p : ℕ) [hpf : Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (legendreSign p) := by
  intro s
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hpf.out).resolve_left hp2
  obtain ⟨a, -, ha⟩ := leg_sym_surjective p hpf.out hodd (Sym3.mulEquiv.symm s)
  exact ⟨a, by rw [← mulEquiv_leg_sym p hp2, ha, MulEquiv.apply_symm_apply]⟩

/-- `leg_sym p` factors through `ZMod p`: `leg_sym p (a mod p) = leg_sym p a`. -/
theorem leg_sym_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    leg_sym p (a % p) = leg_sym p a := by
  apply Sym3.mulEquiv.injective
  rw [mulEquiv_leg_sym p hp2, mulEquiv_leg_sym p hp2, ZMod.natCast_mod]

/-- `leg_sym_hom` without the bounds `a, b < p`. -/
theorem leg_sym_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℕ) :
    leg_sym p (a * b % p) = op (leg_sym p a) (leg_sym p b) := by
  apply Sym3.mulEquiv.injective
  rw [op_eq, MulEquiv.apply_symm_apply, mulEquiv_leg_sym p hp2, mulEquiv_leg_sym p hp2,
    mulEquiv_leg_sym p hp2, ZMod.natCast_mod, Nat.cast_mul, map_mul]

/-- The kernel on units is the squares: for `p ∤ a`, `leg_sym p a = I ↔ IsSquare (a : ZMod p)`. -/
theorem leg_sym_eq_I_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) (hnd : ¬ p ∣ a) :
    leg_sym p a = I ↔ IsSquare (a : ZMod p) := by
  rw [← legendre_eq_one_iff_isSquare p hp2 a hnd, ← leg_sym_val]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact val_inj _ _ (h.trans rfl)

end TDLean.Spectral.LegendreMonoidHom
