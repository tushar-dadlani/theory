/-
  TDLean.Spectral.LegendreSymbol

  ORACLE: spectral-theory/LegendreSymbol.v

  WHAT IS PROVED. Over an odd prime `p`, with `hlf p = (p − 1)/2` and `pw p a k = a^k mod p`
  (`ZmodOrder.pw`): `2·hlf p = p − 1` (`two_hlf`); `pw` depends only on `a mod p` and is
  multiplicative in the base (`pow_mod_base`, `pw_mul_base`); Fermat for every `a` prime to `p`
  (`fermat_gen`); `a^((p−1)/2) mod p ∈ {1, p − 1}` (`euler_pm1`). The Legendre symbol is
  *defined* by Euler's criterion (`legendre p a = 0` if `p ∣ a`, `1` if `a^((p−1)/2) ≡ 1`,
  else `−1`), and the file proves: it takes values in `{0, ±1}` (`legendre_cases`,
  `legendre_pm1`, `legendre_unit`), Euler's congruence `a^((p−1)/2) ≡ (a/p) (mod p)`
  (`legendre_euler`), a sign is determined by its residue mod `p ≥ 3` (`sign_mod_inj`),
  `(1/p) = 1` (`legendre_1`) and multiplicativity on units (`legendre_mult_unit`). All 12 Rocq
  results are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `Nat.divide` is `∣`; `Z.modulo` is `%` on `ℤ` (both Euclidean for positive modulus).

  MATHLIB IDENTIFICATIONS.
  * `legendre p a = legendreSym p a` for every odd prime `p` and every `a : ℕ`, including
    `p ∣ a` (`legendre_eq_legendreSym`); so `legendre_euler` is `legendreSym.eq_pow`.
  * Euler's criterion proper (the file's name for it, without the squares):
    `legendre p a = 1 ↔ IsSquare (a : ZMod p)` for `p ∤ a` (`legendre_eq_one_iff_isSquare`,
    mathlib `legendreSym.eq_one_iff` / `ZMod.euler_criterion`).
  * Beyond Rocq (the header calls this the foundation for "Gauss's lemma / quadratic
    reciprocity", which it does not prove): quadratic reciprocity for `legendre`
    (`legendre_quadratic_reciprocity`, from `legendreSym.quadratic_reciprocity`), and complete
    multiplicativity for all `a, b` (`legendre_mul`, `legendreSym.mul`).

  FINDINGS. All true as stated; nothing vacuous. `legendre_mult_unit` restricts to units
  `1 ≤ a, b ≤ p − 1`, but the identity holds for all `a, b` (`legendre_mul`). `legendre` is
  defined for every `p`; at `p = 2` (excluded by `p mod 2 = 1`) `hlf 2 = 0`, so `legendre 2 a`
  is `1` for odd `a`, which agrees with `legendreSym 2`. Rocq "Closed under the global
  context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace TDLean.Spectral.LegendreSymbol

open TDLean.Spectral.ZmodOrder TDLean.Spectral.ZmodPStar TDLean.Spectral.SumTwoSquares

/-- Rocq `hlf p = (p − 1)/2`. -/
def hlf (p : ℕ) : ℕ := (p - 1) / 2

/-- ORACLE: spectral-theory/LegendreSymbol.v : two_hlf. -/
theorem two_hlf (p : ℕ) (hodd : p % 2 = 1) (hp : 2 ≤ p) : 2 * hlf p = p - 1 := by
  unfold hlf; omega

/-- For odd `p`, `hlf p` is mathlib's exponent `p / 2`. -/
theorem hlf_eq_div_two (p : ℕ) (hodd : p % 2 = 1) : hlf p = p / 2 := by
  unfold hlf; omega

/-- ORACLE: spectral-theory/LegendreSymbol.v : pow_mod_base. -/
theorem pow_mod_base (n a k : ℕ) : (a % n) ^ k % n = a ^ k % n := (Nat.pow_mod a k n).symm

/-- ORACLE: spectral-theory/LegendreSymbol.v : pw_mul_base. -/
theorem pw_mul_base (p a b k : ℕ) : pw p (a * b % p) k = pw p a k * pw p b k % p := by
  unfold pw
  rw [pow_mod_base, mul_pow, Nat.mul_mod]

/-- ORACLE: spectral-theory/LegendreSymbol.v : fermat_gen. -/
theorem fermat_gen (p a : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ a) : a ^ (p - 1) % p = 1 := by
  have hp2 := hp.two_le
  rw [← pow_mod_base]
  have hlt := Nat.mod_lt a (show 0 < p by omega)
  have hne : a % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  exact fermat p (a % p) hp (by omega) (by omega)

/-- ORACLE: spectral-theory/LegendreSymbol.v : euler_pm1. -/
theorem euler_pm1 (p a : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hnd : ¬ p ∣ a) :
    pw p a (hlf p) = 1 ∨ pw p a (hlf p) = p - 1 := by
  have hp2 := hp.two_le
  have hlo : pw p a (hlf p) ≠ 0 := fun hz =>
    not_div_pow p a (hlf p) hp hnd (Nat.dvd_of_mod_eq_zero hz)
  have hhi : pw p a (hlf p) < p := Nat.mod_lt _ (by omega)
  have hsq : pw p a (hlf p) * pw p a (hlf p) % p = 1 := by
    rw [← pw_add, show hlf p + hlf p = p - 1 by have := two_hlf p hodd hp2; omega]
    exact fermat_gen p a hp hnd
  exact sqrt1 p _ hp ⟨by omega, by omega⟩ hsq

/-- Rocq `legendre p a`, defined by Euler's criterion. -/
def legendre (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if pw p a (hlf p) = 1 then 1 else -1

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_cases. -/
theorem legendre_cases (p a : ℕ) :
    legendre p a = 0 ∨ legendre p a = 1 ∨ legendre p a = -1 := by
  unfold legendre; split_ifs <;> simp

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_unit. -/
theorem legendre_unit (p a : ℕ) (hnd : ¬ p ∣ a) :
    legendre p a = if pw p a (hlf p) = 1 then 1 else -1 := by
  unfold legendre
  rw [if_neg fun h => hnd (Nat.dvd_of_mod_eq_zero h)]

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_pm1. -/
theorem legendre_pm1 (p a : ℕ) (hnd : ¬ p ∣ a) : legendre p a = 1 ∨ legendre p a = -1 := by
  rw [legendre_unit p a hnd]; split_ifs <;> simp

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_euler.
Euler's congruence `a^((p−1)/2) ≡ (a/p) (mod p)`. -/
theorem legendre_euler (p a : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hnd : ¬ p ∣ a) :
    (pw p a (hlf p) : ℤ) % p = legendre p a % p := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  rw [legendre_unit p a hnd]
  rcases euler_pm1 p a hp hodd hnd with E | E <;> rw [E]
  · simp
  · rw [if_neg (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [show (p : ℤ) - 1 = -1 + 1 * p by ring, Int.add_mul_emod_self_right]

/-- ORACLE: spectral-theory/LegendreSymbol.v : sign_mod_inj. -/
theorem sign_mod_inj (p : ℕ) (s t : ℤ) (hp : 3 ≤ p) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hmod : s % p = t % p) : s = t := by
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  have h2 : (-1 : ℤ) % p = p - 1 := by
    rw [show (-1 : ℤ) = (p - 1) + (-1) * p by ring, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | rfl | (exfalso; omega)

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_1. -/
theorem legendre_1 (p : ℕ) (hp : p.Prime) (_hodd : p % 2 = 1) : legendre p 1 = 1 := by
  have hp2 := hp.two_le
  rw [legendre_unit p 1 (fun h => by have := Nat.le_of_dvd one_pos h; omega),
    pw_1 p _ hp2, if_pos rfl]

/-- ORACLE: spectral-theory/LegendreSymbol.v : legendre_mult_unit. -/
theorem legendre_mult_unit (p a b : ℕ) (hp : p.Prime) (hodd : p % 2 = 1)
    (ha : 1 ≤ a ∧ a ≤ p - 1) (hb : 1 ≤ b ∧ b ≤ p - 1) :
    legendre p (a * b % p) = legendre p a * legendre p b := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hub := Nat.mod_lt (a * b) (show 0 < p by omega)
  have hna := unit_not_div p a ha.1 ha.2
  have hnb := unit_not_div p b hb.1 hb.2
  have hab0 : a * b % p ≠ 0 := by
    intro E
    rcases prime_mult_nat p a b hp (Nat.dvd_of_mod_eq_zero E) with H | H
    · exact hna H
    · exact hnb H
  have hnab := unit_not_div p (a * b % p) (by omega) (by omega)
  apply sign_mod_inj p _ _ hp3 (legendre_pm1 p _ hnab)
  · rcases legendre_pm1 p a hna with E | E <;> rcases legendre_pm1 p b hnb with F | F <;>
      rw [E, F] <;> norm_num
  · rw [← legendre_euler p _ hp hodd hnab, pw_mul_base, Int.mul_emod (legendre p a),
      ← legendre_euler p a hp hodd hna, ← legendre_euler p b hp hodd hnb, ← Int.mul_emod]
    push_cast
    rw [Int.emod_emod_of_dvd _ dvd_rfl]

/-! ## mathlib: `legendre` is `legendreSym` -/

theorem natCast_pw (p a k : ℕ) : ((pw p a k : ℕ) : ZMod p) = (a : ZMod p) ^ k := by
  rw [pw, ZMod.natCast_mod, Nat.cast_pow]

/-- `legendre p a = legendreSym p a` for every odd prime `p` and every `a`. -/
theorem legendre_eq_legendreSym (p : ℕ) [hpf : Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    legendre p a = legendreSym p a := by
  have hp := hpf.out
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  by_cases hd : p ∣ a
  · have h0 : legendre p a = 0 := by
      unfold legendre; rw [if_pos (Nat.mod_eq_zero_of_dvd hd)]
    rw [h0, eq_comm, legendreSym.eq_zero_iff, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hd
  · have hne : ((a : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    apply sign_mod_inj p _ _ hp3 (legendre_pm1 p a hd) (legendreSym.eq_one_or_neg_one p hne)
    rw [← legendre_euler p a hp hodd hd, ← ZMod.intCast_eq_intCast_iff', legendreSym.eq_pow,
      Int.cast_natCast, Int.cast_natCast, natCast_pw, hlf_eq_div_two p hodd]

/-- Euler's criterion in mathlib's form: for `p ∤ a`, `(a/p) = 1 ↔ a` is a square mod `p`. -/
theorem legendre_eq_one_iff_isSquare (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ)
    (hnd : ¬ p ∣ a) : legendre p a = 1 ↔ IsSquare (a : ZMod p) := by
  rw [legendre_eq_legendreSym p hp2, legendreSym.eq_one_iff' p]
  rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hnd

/-- Complete multiplicativity for all `a, b` (not only units), via `legendreSym.mul`. -/
theorem legendre_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℕ) :
    legendre p (a * b) = legendre p a * legendre p b := by
  rw [legendre_eq_legendreSym p hp2, legendre_eq_legendreSym p hp2,
    legendre_eq_legendreSym p hp2, Nat.cast_mul, legendreSym.mul]

/-- **Quadratic reciprocity** for `legendre` (beyond Rocq): for distinct odd primes `p, q`,
`(q/p)(p/q) = (−1)^(((p−1)/2)((q−1)/2))`. -/
theorem legendre_quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendre p q * legendre q p = (-1) ^ (hlf p * hlf q) := by
  have hpo : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  have hqo : q % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hq
  rw [legendre_eq_legendreSym p hp, legendre_eq_legendreSym q hq, hlf_eq_div_two p hpo,
    hlf_eq_div_two q hqo, mul_comm]
  exact legendreSym.quadratic_reciprocity hp hq hpq

end TDLean.Spectral.LegendreSymbol
