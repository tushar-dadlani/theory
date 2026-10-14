/-
  TDLean.Spectral.CCubicChar

  ORACLE: spectral-theory/CCubicChar.v

  WHAT IS PROVED. All six Rocq results and the definition `chi3`.
  * `w_pow_third`: for `3 ∣ N`, `N > 0`, `w_N^{N/3} = ω` (`ω = COmega.om = e^{2πi/3}`).
  * `chi3 p g n = dchar p g ((p−1)/3) n`; for `3 ∣ p − 1` and `p ∤ n`:
    `chi3 = ω^{dlog (n mod p)}` (`chi3_om`), `chi3³ = 1` (`chi3_cube`), and its value is one
    of `1, ω, ω²` (`chi3_values`).
  * `cubic_gauss_sum_abs`: for a prime `p ≡ 1 mod 3`, `p ≥ 7`, some primitive root `g` gives
    `g(χ₃) · conj g(χ₃) = p` (an instance of `GaussSum.gauss_sum_abs`).

  TRANSCRIPTION. `Cpow a k` is `a ^ k` (`RootsOfUnity.Cpow_eq`), `Cmul om om` is `om * om`,
  `RtoC (INR p)` is `((p : ℝ) : ℂ)`, `Nat.divide` is `∣`, `prime (Z.of_nat p)` is `p.Prime`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). For a prime `p ≡ 1 mod 3` and a primitive root `g`,
  `chi3MC := dcharMC p g ((p−1)/3) : DirichletCharacter ℂ p` has `chi3 n = chi3MC n`
  (`chi3_eq_chi3MC`), `chi3MC ^ 3 = 1` (`chi3MC_pow_three`), `chi3MC ≠ 1`, hence
  **`orderOf chi3MC = 3`** (`orderOf_chi3MC`): a cubic character in mathlib's sense. Also
  `‖g(χ₃)‖ = √p` (`norm_cubic_gauss`).

  FINDINGS. All true as stated, none vacuous. The hypothesis `7 ≤ p` of `cubic_gauss_sum_abs`
  is redundant: a prime with `3 ∣ p − 1` is already `≥ 7` (`seven_le_of_dvd`; `p = 4` is the
  only other candidate `> 1`), so `cubic_gauss_sum_abs'` drops it. `chi3_om`, `chi3_cube`,
  `chi3_values` need no primality and no hypothesis on `g` (only `3 ∣ p − 1`, `p ∤ n`).
  The header's "chi3 has ORDER 3" is, in Rocq, only `χ(n)³ = 1` pointwise; order exactly 3
  is `orderOf_chi3MC`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussSum
import TDLean.Spectral.COmegaOrth

namespace TDLean.Spectral.CCubicChar

open Complex
open TDLean.Spectral.RootsOfUnity (w w_eq_exp)
open TDLean.Spectral.COmega (om om_pow3)
open TDLean.Spectral.COmegaOrth (om_pow_mod)
open TDLean.Spectral.DirichletModP (dchar dlog dcharMC dchar_eq_dcharMC)
open TDLean.Spectral.GaussSum (gauss gauss_sum_abs)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## A. the `(N/3)`-th power of a primitive `N`-th root is `ω` -/

/-- ORACLE: spectral-theory/CCubicChar.v : INR3. -/
theorem INR3 : ((3 : ℕ) : ℝ) = 3 := by norm_num

/-- ORACLE: spectral-theory/CCubicChar.v : w_pow_third. `w_N^{N/3} = ω` for `3 ∣ N`, `N > 0`. -/
theorem w_pow_third (N : ℕ) (Hd : 3 ∣ N) (HN : 0 < N) : w N ^ (N / 3) = om := by
  obtain ⟨q, rfl⟩ := Hd
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [om, w_eq_exp, w_eq_exp, Nat.mul_div_cancel_left q (by norm_num), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-! ## B. the cubic character -/

/-- ORACLE: spectral-theory/CCubicChar.v : chi3. `χ₃ = dchar p g ((p−1)/3)`. -/
noncomputable def chi3 (p g n : ℕ) : ℂ := dchar p g ((p - 1) / 3) n

/-- ORACLE: spectral-theory/CCubicChar.v : chi3_om. `χ₃(n) = ω^{dlog (n mod p)}`. -/
theorem chi3_om (p g n : ℕ) (Hd : 3 ∣ p - 1) (Hp : 0 < p - 1) (Hn : n % p ≠ 0) :
    chi3 p g n = om ^ dlog p g (n % p) := by
  rw [chi3, dchar, if_neg Hn, pow_mul, w_pow_third (p - 1) Hd Hp]

/-- ORACLE: spectral-theory/CCubicChar.v : chi3_cube. `χ₃(n)³ = 1` for `p ∤ n`. -/
theorem chi3_cube (p g n : ℕ) (Hd : 3 ∣ p - 1) (Hp : 0 < p - 1) (Hn : n % p ≠ 0) :
    chi3 p g n ^ 3 = 1 := by
  rw [chi3_om p g n Hd Hp Hn, ← pow_mul, mul_comm, pow_mul, om_pow3, one_pow]

/-- ORACLE: spectral-theory/CCubicChar.v : chi3_values. `χ₃(n) ∈ {1, ω, ω²}` for `p ∤ n`. -/
theorem chi3_values (p g n : ℕ) (Hd : 3 ∣ p - 1) (Hp : 0 < p - 1) (Hn : n % p ≠ 0) :
    chi3 p g n = 1 ∨ chi3 p g n = om ∨ chi3 p g n = om * om := by
  rw [chi3_om p g n Hd Hp Hn, om_pow_mod]
  have h : dlog p g (n % p) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (dlog p g (n % p) % 3)
  · left; rw [pow_zero]
  · right; left; rw [pow_one]
  · right; right; rw [sq]

/-! ## C. the cubic Gauss sum -/

/-- ORACLE: spectral-theory/CCubicChar.v : cubic_gauss_sum_abs.
For a prime `p ≡ 1 mod 3`, `p ≥ 7`: some primitive root `g` has `g(χ₃) conj g(χ₃) = p`. -/
theorem cubic_gauss_sum_abs (p : ℕ) (Hp : p.Prime) (Hd : 3 ∣ p - 1) (Hp7 : 7 ≤ p) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      gauss p g ((p - 1) / 3) * starRingEnd ℂ (gauss p g ((p - 1) / 3)) = ((p : ℝ) : ℂ) :=
  gauss_sum_abs p Hp _ ⟨Nat.div_pos (by omega) (by norm_num), Nat.div_lt_self (by omega)
    (by norm_num)⟩

/-- A prime `p` with `3 ∣ p − 1` is at least `7`: the hypothesis `7 ≤ p` above is redundant. -/
theorem seven_le_of_dvd (p : ℕ) (Hp : p.Prime) (Hd : 3 ∣ p - 1) : 7 ≤ p := by
  have h2 := Hp.two_le
  obtain ⟨k, hk⟩ := Hd
  by_contra h
  have : k = 1 := by omega
  subst this
  have h4 : p = 4 := by omega
  subst h4
  exact absurd Hp (by decide)

/-- `cubic_gauss_sum_abs` without the redundant `7 ≤ p`. -/
theorem cubic_gauss_sum_abs' (p : ℕ) (Hp : p.Prime) (Hd : 3 ∣ p - 1) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      gauss p g ((p - 1) / 3) * starRingEnd ℂ (gauss p g ((p - 1) / 3)) = ((p : ℝ) : ℂ) :=
  cubic_gauss_sum_abs p Hp Hd (seven_le_of_dvd p Hp Hd)

/-! ## mathlib: `χ₃` is a Dirichlet character of order exactly `3` -/

section Mathlib

variable (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)

/-- The cubic character as a mathlib `DirichletCharacter ℂ p`. -/
noncomputable def chi3MC : DirichletCharacter ℂ p := dcharMC p g hp hg hord ((p - 1) / 3)

/-- `chi3` is the mathlib Dirichlet character `chi3MC`. -/
theorem chi3_eq_chi3MC (n : ℕ) : chi3 p g n = chi3MC p g hp hg hord (n : ZMod p) :=
  dchar_eq_dcharMC p g hp hg hord _ n

/-- `χ₃ ^ 3 = 1` as a multiplicative character. -/
theorem chi3MC_pow_three (Hd : 3 ∣ p - 1) : chi3MC p g hp hg hord ^ 3 = 1 := by
  haveI := Fact.mk hp
  have h2 := hp.two_le
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← ZMod.natCast_zmod_val (u : ZMod p),
    ← chi3_eq_chi3MC]
  refine chi3_cube p g _ Hd (by omega) ?_
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  intro h
  exact u.ne_zero ((ZMod.val_eq_zero _).1 h)

/-- `χ₃ ≠ 1`. -/
theorem chi3MC_ne_one (Hd : 3 ∣ p - 1) : chi3MC p g hp hg hord ≠ 1 := by
  haveI := Fact.mk hp
  have h7 := seven_le_of_dvd p hp Hd
  exact GaussSum.dcharMC_ne_one p g _ hg hord
    ⟨Nat.div_pos (by omega) (by norm_num), Nat.div_lt_self (by omega) (by norm_num)⟩

/-- **`χ₃` has order exactly `3`** in the group of Dirichlet characters mod `p`. -/
theorem orderOf_chi3MC (Hd : 3 ∣ p - 1) : orderOf (chi3MC p g hp hg hord) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (chi3MC_pow_three p g hp hg hord Hd) (chi3MC_ne_one p g hp hg hord Hd)

/-- `‖g(χ₃)‖ = √p`. -/
theorem norm_cubic_gauss (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (Hd : 3 ∣ p - 1) : ‖gauss p g ((p - 1) / 3)‖ = Real.sqrt p := by
  have h7 := seven_le_of_dvd p hp Hd
  exact GaussSum.norm_gauss p g _ hp hg hord
    ⟨Nat.div_pos (by omega) (by norm_num), Nat.div_lt_self (by omega) (by norm_num)⟩

end Mathlib

end TDLean.Spectral.CCubicChar
