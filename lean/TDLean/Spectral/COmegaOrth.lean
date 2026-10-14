/-
  TDLean.Spectral.COmegaOrth

  ORACLE: spectral-theory/COmegaOrth.v

  WHAT IS PROVED. All five Rocq results and the definition. With `ω = om = e^{2πi/3}` (wave 6
  `COmega`): `ω^n = ω^{n mod 3}` (`om_pow_mod`); the orthogonality at `N = 3`,
  `Σ_{a<3} ω^{am} = 3·[3 ∣ m]` (`om_orth3`, from wave 3's
  `RootsOfUnity.dft_orthogonality_delta` at `N = 3`, as in Rocq); the residue indicator
  `eq3 n r = [n ≡ r mod 3]`; `3 ∣ n + 2r ↔ n ≡ r (mod 3)` (`mod3_shift`); the shifted
  orthogonality `Σ_{a<3} ω^{a(n+2r)} = 3·[n ≡ r]` (`om_orth3_shift`); and the projector
  `3 Σ_{n<N} [n ≡ r] f n = Σ_{a<3} Σ_{n<N} ω^{a(n+2r)} f n` (`residue_split`).

  MATHLIB IDENTIFICATIONS. `Csum f N = Σ_{k ∈ range N} f k`, `RtoC (INR 3) = (3 : ℂ)`.
  `ω` is a primitive cube root of unity (`COmega.om_isPrimitiveRoot`), and `om_orth3` is also
  `IsPrimitiveRoot.geom_sum_eq_zero` (`om_orth3_isPrimitiveRoot`, a second proof). The left side
  of `residue_split` is the sum over the residue class: `Σ_{n<N} [n ≡ r] f n =
  Σ_{n ∈ range N, n ≡ r [MOD 3]} f n` (`sum_eq3_eq_filter`), so `residue_split_filter` states
  the projector with `Finset.filter` and `Nat.ModEq`. Since `ω^{2r} = ω^{-r} = conj (ω^r)`, the
  projector is character orthogonality on `ℤ/3ℤ` (`om_pow_two_mul`).

  FINDINGS. All true as stated, none vacuous. `mod3_shift` is a Boolean equation in Rocq
  (`=?`), stated here as the equivalent `↔`; Rocq's `Nat.eqb` tests are propositional `if`s.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.COmega
import TDLean.Spectral.DFTInversion

namespace TDLean.Spectral.COmegaOrth

open Complex Finset
open TDLean.Spectral.COmega (om om_pow3 om_isPrimitiveRoot)

/-- ORACLE: spectral-theory/COmegaOrth.v : om_pow_mod. `ω^n = ω^{n mod 3}`. -/
theorem om_pow_mod (n : ℕ) : om ^ n = om ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, om_pow3, one_pow, one_mul]

/-- `ω^{am} = (ω^{m mod 3})^a`. -/
theorem om_pow_mul_mod (a m : ℕ) : om ^ (a * m) = (om ^ (m % 3)) ^ a := by
  rw [← pow_mul, om_pow_mod (a * m), om_pow_mod (m % 3 * a)]
  congr 1
  rw [Nat.mul_mod, Nat.mul_mod (m % 3) a, Nat.mod_mod, mul_comm (a % 3)]

/-- ORACLE: spectral-theory/COmegaOrth.v : om_orth3.
`Σ_{a<3} ω^{am} = 3` if `3 ∣ m`, else `0`. -/
theorem om_orth3 (m : ℕ) :
    ∑ a ∈ range 3, om ^ (a * m) = if m % 3 = 0 then (3 : ℂ) else 0 := by
  simp_rw [om_pow_mul_mod]
  have h := RootsOfUnity.dft_orthogonality_delta 3 (m % 3) (Nat.mod_lt _ (by norm_num))
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num]
  exact h

/-- `om_orth3` from mathlib's `IsPrimitiveRoot.geom_sum_eq_zero`. -/
theorem om_orth3_isPrimitiveRoot (m : ℕ) :
    ∑ a ∈ range 3, om ^ (a * m) = if m % 3 = 0 then (3 : ℂ) else 0 := by
  simp_rw [om_pow_mul_mod]
  split_ifs with h
  · simp [h]
  · have hm : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm
    · rw [hm, pow_one]; exact om_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
    · rw [hm]
      exact (om_isPrimitiveRoot.pow_of_coprime 2 (by norm_num)).geom_sum_eq_zero (by norm_num)

/-- ORACLE: spectral-theory/COmegaOrth.v : eq3. The indicator `[n ≡ r (mod 3)]`. -/
noncomputable def eq3 (n r : ℕ) : ℂ := if n % 3 = r % 3 then 1 else 0

/-- ORACLE: spectral-theory/COmegaOrth.v : mod3_shift.
`3 ∣ n + 2r ↔ n ≡ r (mod 3)` (Rocq: the Boolean form). -/
theorem mod3_shift (n r : ℕ) : (n + 2 * r) % 3 = 0 ↔ n % 3 = r % 3 := by omega

/-- ORACLE: spectral-theory/COmegaOrth.v : om_orth3_shift. -/
theorem om_orth3_shift (n r : ℕ) :
    ∑ a ∈ range 3, om ^ (a * (n + 2 * r)) = 3 * eq3 n r := by
  rw [om_orth3, eq3]
  simp only [mod3_shift]
  split_ifs <;> ring

/-- ORACLE: spectral-theory/COmegaOrth.v : residue_split. The projector onto a residue class:
`3 Σ_{n<N} [n ≡ r] f n = Σ_{a<3} Σ_{n<N} ω^{a(n+2r)} f n`. -/
theorem residue_split (f : ℕ → ℂ) (N r : ℕ) :
    3 * ∑ n ∈ range N, eq3 n r * f n
      = ∑ a ∈ range 3, ∑ n ∈ range N, om ^ (a * (n + 2 * r)) * f n := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul, om_orth3_shift, mul_assoc]

/-- The indicator sum is the sum over the residue class. -/
theorem sum_eq3_eq_filter (f : ℕ → ℂ) (N r : ℕ) :
    ∑ n ∈ range N, eq3 n r * f n = ∑ n ∈ (range N).filter (fun n => n ≡ r [MOD 3]), f n := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [eq3]
  unfold Nat.ModEq
  split_ifs <;> simp

/-- `residue_split` with `Finset.filter`: the terms with `n ≡ r (mod 3)`, times `3`. -/
theorem residue_split_filter (f : ℕ → ℂ) (N r : ℕ) :
    3 * ∑ n ∈ (range N).filter (fun n => n ≡ r [MOD 3]), f n
      = ∑ a ∈ range 3, ∑ n ∈ range N, om ^ (a * (n + 2 * r)) * f n := by
  rw [← sum_eq3_eq_filter, residue_split]

/-- `ω^{2r} = conj (ω^r)` (= `ω^{-r}`): the projector is character orthogonality on `ℤ/3ℤ`. -/
theorem om_pow_two_mul (r : ℕ) : om ^ (2 * r) = starRingEnd ℂ (om ^ r) := by
  have h1 : starRingEnd ℂ om * om = 1 := DFTInversion.wc_w_1 3
  have h3 : om * om ^ 2 = 1 := by rw [← pow_succ', om_pow3]
  have hc : starRingEnd ℂ om = om ^ 2 := by
    calc starRingEnd ℂ om = starRingEnd ℂ om * (om * om ^ 2) := by rw [h3, mul_one]
      _ = om ^ 2 := by rw [← mul_assoc, h1, one_mul]
  rw [map_pow, hc, ← pow_mul]

end TDLean.Spectral.COmegaOrth
