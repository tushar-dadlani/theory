/-
  TDLean.Spectral.FpField

  ORACLE: spectral-theory/FpField.v

  WHAT IS PROVED. All ten Rocq results, on `{1, …, p−1}` with `pw p x k = x^k mod p`:
  * `finv p x = x^(p−2) mod p` is a multiplicative inverse (`inv_correct`, Fermat) and a unit
    (`finv_unit`); `selfpow p x = x^x mod p`; both are `1` at `x = 1` (`finv_1`, `selfpow_1`,
    `triad_collapse`); `pw_x_1`, `triad_powers_of_x`: `finv, x, selfpow` are `pw p x` at the
    exponents `p−2, 1, x`;
  * `pw_mod_pm1`: exponents of a unit act mod `p − 1`; `dlog_triad`: for a primitive root
    `g`, `dlog (finv x) = dlog x·(p−2) mod (p−1)` and `dlog (selfpow x) = dlog x·x mod (p−1)`;
  * `Fp_field_triad` bundles them, the primitive root coming from `units_cyclic`.

  TRANSCRIPTION. `prime (Z.of_nat p)` is `p.Prime`; `pw`, `ord` are `ZmodOrder.pw`,
  `ZmodOrder.ord`, `dlog` is `DirichletModP.dlog`.

  MATHLIB IDENTIFICATIONS. `finv_eq_inv`: `(finv p x : ZMod p) = (x : ZMod p)⁻¹` (the field
  inverse of `ZMod p`); `selfpow_cast`: `(selfpow p x : ZMod p) = (x : ZMod p)^x`;
  `ord p g = p − 1` is `IsPrimitiveRoot (g : ZMod p) (p − 1)`
  (`PrimitiveRoot.ord_eq_iff_isPrimitiveRoot`).
  BEYOND ROCQ. `dlog_finv_add`: `dlog (finv x) + dlog x ≡ 0 (mod p−1)`, i.e. the header's
  "reciprocal is negation" (Rocq only states `L·(p−2)`; `p − 2 ≡ −1`).

  FINDINGS. All true, none vacuous. `dlog_triad`'s first conjunct `dlog x = dlog x` is a
  tautology (the header's "x : L"). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletModP

namespace TDLean.Spectral.FpField

open TDLean.Spectral.ZmodPStar TDLean.Spectral.ZmodOrder TDLean.Spectral.PrimitiveRoot
  TDLean.Spectral.DirichletModP

/-- ORACLE (definition): spectral-theory/FpField.v : finv. `x^(p−2) mod p`. -/
def finv (p x : ℕ) : ℕ := pw p x (p - 2)

/-- ORACLE: spectral-theory/FpField.v : inv_correct. `x · finv x ≡ 1 (mod p)` (Fermat). -/
theorem inv_correct (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    x * finv p x % p = 1 := by
  have hp2 := hp.two_le
  rw [finv, pw, Nat.mul_mod_mod, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  exact fermat p x hp hx.1 hx.2

/-- ORACLE: spectral-theory/FpField.v : finv_unit. -/
theorem finv_unit (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    1 ≤ finv p x ∧ finv p x ≤ p - 1 :=
  pw_unit p x (p - 2) hp hx

/-- ORACLE (definition): spectral-theory/FpField.v : selfpow. `x^x mod p`. -/
def selfpow (p x : ℕ) : ℕ := pw p x x

/-- ORACLE: spectral-theory/FpField.v : finv_1. -/
theorem finv_1 (p : ℕ) (hp : 2 ≤ p) : finv p 1 = 1 := pw_1 p _ hp

/-- ORACLE: spectral-theory/FpField.v : selfpow_1. -/
theorem selfpow_1 (p : ℕ) (hp : 2 ≤ p) : selfpow p 1 = 1 := pw_1 p _ hp

/-- ORACLE: spectral-theory/FpField.v : triad_collapse. -/
theorem triad_collapse (p : ℕ) (hp : 2 ≤ p) : finv p 1 = 1 ∧ 1 = 1 ∧ selfpow p 1 = 1 :=
  ⟨finv_1 p hp, rfl, selfpow_1 p hp⟩

/-- ORACLE: spectral-theory/FpField.v : pw_x_1. -/
theorem pw_x_1 (p x : ℕ) (_hp : 2 ≤ p) (hx : 1 ≤ x ∧ x ≤ p - 1) : pw p x 1 = x := by
  rw [pw, pow_one, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: spectral-theory/FpField.v : triad_powers_of_x. -/
theorem triad_powers_of_x (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    finv p x = pw p x (p - 2) ∧ x = pw p x 1 ∧ selfpow p x = pw p x x ∧
      finv p x * x % p = 1 :=
  ⟨rfl, (pw_x_1 p x hp.two_le hx).symm, rfl, by rw [Nat.mul_comm]; exact inv_correct p x hp hx⟩

/-- ORACLE: spectral-theory/FpField.v : pw_mod_pm1. -/
theorem pw_mod_pm1 (p a k : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    pw p a k = pw p a (k % (p - 1)) := by
  have hp2 := hp.two_le
  have hper : pw p a (p - 1) = 1 := fermat p a hp ha.1 ha.2
  conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
  rw [pw_add, pw_pow_ord_mul p a _ _ hp2 hper, one_mul]; simp only [pw, Nat.mod_mod]

/-- ORACLE: spectral-theory/FpField.v : dlog_triad. -/
theorem dlog_triad (p g x : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    dlog p g x = dlog p g x ∧
      dlog p g (finv p x) = dlog p g x * (p - 2) % (p - 1) ∧
      dlog p g (selfpow p x) = dlog p g x * x % (p - 1) := by
  have hp2 := hp.two_le
  have hxg : pw p g (dlog p g x) = x := dlog_inv p g x hp hg hord hx
  have key : ∀ m, dlog p g (pw p x m) = dlog p g x * m % (p - 1) := fun m => by
    rw [← hxg, ← pw_mul_exp, hxg, pw_mod_pm1 p g _ hp hg,
      dlog_pow p g _ hp hg hord (Nat.mod_lt _ (by omega))]
  exact ⟨rfl, key _, key _⟩

/-- ORACLE: spectral-theory/FpField.v : Fp_field_triad. -/
theorem Fp_field_triad (p : ℕ) (hp : p.Prime) :
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 → x * finv p x % p = 1) ∧
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 → 1 ≤ finv p x ∧ finv p x ≤ p - 1) ∧
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 →
      finv p x = pw p x (p - 2) ∧ x = pw p x 1 ∧ selfpow p x = pw p x x) ∧
    (finv p 1 = 1 ∧ selfpow p 1 = 1) ∧
    (∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      ∀ x, 1 ≤ x ∧ x ≤ p - 1 →
        dlog p g (finv p x) = dlog p g x * (p - 2) % (p - 1) ∧
        dlog p g (selfpow p x) = dlog p g x * x % (p - 1)) := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  refine ⟨fun x hx => inv_correct p x hp hx, fun x hx => finv_unit p x hp hx,
    fun x hx => (triad_powers_of_x p x hp hx).elim fun a b => ⟨a, b.1, b.2.1⟩,
    ⟨finv_1 p hp.two_le, selfpow_1 p hp.two_le⟩, g, hg, hord, fun x hx => ?_⟩
  exact (dlog_triad p g x hp hg hord hx).2

/-! ## Beyond Rocq: the field `ZMod p` and the negation law -/

/-- `finv` is the field inverse of `ZMod p`. -/
theorem finv_eq_inv (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    ((finv p x : ℕ) : ZMod p) = (x : ZMod p)⁻¹ := by
  haveI := Fact.mk hp
  have h1 : ((x * finv p x : ℕ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, inv_correct p x hp hx, Nat.cast_one]
  rw [Nat.cast_mul] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

/-- `selfpow` is `x^x` in `ZMod p`. -/
theorem selfpow_cast (p x : ℕ) : ((selfpow p x : ℕ) : ZMod p) = (x : ZMod p) ^ x := by
  rw [selfpow, pw, ZMod.natCast_mod, Nat.cast_pow]

/-- The reciprocal is negation in discrete-log space: `dlog (1/x) + dlog x ≡ 0 (mod p−1)`. -/
theorem dlog_finv_add (p g x : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    (dlog p g (finv p x) + dlog p g x) % (p - 1) = 0 := by
  have hp2 := hp.two_le
  rw [(dlog_triad p g x hp hg hord hx).2.1, Nat.mod_add_mod,
    show dlog p g x * (p - 2) + dlog p g x = dlog p g x * (p - 1) by
      rw [show p - 1 = p - 2 + 1 by omega, Nat.mul_succ], Nat.mul_mod_left]

end TDLean.Spectral.FpField
