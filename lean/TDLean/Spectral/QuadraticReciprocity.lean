/-
  TDLean.Spectral.QuadraticReciprocity

  ORACLE: spectral-theory/QuadraticReciprocity.v

  WHAT IS PROVED. For the Rocq Legendre symbol `legendre p a` (wave 6, defined by Euler's
  criterion), and `hlf p = (p − 1)/2`:
  * `quadratic_reciprocity`: for distinct odd primes `p, q`,
    `legendre p q · legendre q p = (−1)^{((p−1)/2)((q−1)/2)}`;
  * `first_supplement`: `legendre p (p − 1) = (−1)^{(p−1)/2}` (the symbol of `−1 ≡ p − 1`);
  * `second_supplement`: `legendre p 2 = (−1)^{(p²−1)/8}`;
  with the helpers `distinct_primes_ndvd`, `Zpow_mod_cong`, `res_two`, `mu_two`
  (`μ(2) = h − ⌊h/2⌋` in Gauss's lemma, `h = (p−1)/2`), `sq_over_8`
  (`(p²−1)/8 = h(h+1)/2`), `even_2x`, `hmod4`, `parity_h`, `mu_two_parity`. All 12 Rocq results
  are ported.

  DOES THE ROCQ FILE COMPLETE THE PROOF? Yes. `quadratic_reciprocity` is assembled exactly as
  in Rocq: Eisenstein's lemma (wave 8 `EisensteinLemma.legendre_eisenstein`, itself from
  Gauss's lemma, wave 7 `GaussLemma.legendre_gauss`) in both directions, and the lattice-point
  count (wave 7 `ReciprocityCount.reciprocity_count`). With this file the Rocq chain
  `LegendreSymbol → GaussLemma → EisensteinLemma → ReciprocityCount → QuadraticReciprocity`
  proves reciprocity without importing it. The two supplements are proved too (the first by
  Euler's criterion, the second by Gauss's lemma with `a = 2`).

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime`; `(-1) ^ Z.of_nat n` is
  `(-1 : ℤ) ^ n`; Rocq's boolean `Nat.even x` is `Even x` (as in `EisensteinLemma`), and
  `(… =? 0)` is `… = 0`; `res`, `mu` are `GaussLemma.res`, `GaussLemma.mu`.

  MATHLIB IDENTIFICATIONS (`legendre p a = legendreSym p a`, wave 6
  `LegendreSymbol.legendre_eq_legendreSym`).
  * `quadratic_reciprocity` is mathlib's `legendreSym.quadratic_reciprocity`
    (`quadratic_reciprocity_legendreSym`); the same statement was proved in wave 6 from mathlib
    (`LegendreSymbol.legendre_quadratic_reciprocity`) and in wave 7 from the Rocq count
    (`ReciprocityCount.reciprocity_via_count`); `quadratic_reciprocity_eq_waves` records that
    all three agree (they are the same proposition).
  * `first_supplement` is `legendreSym.at_neg_one`: `legendre p (p − 1) = χ₄ p`
    (`first_supplement_chi4`).
  * `second_supplement` is `legendreSym.at_two`: `legendre p 2 = χ₈ p` (`second_supplement_chi8`);
    so `(−1)^{(p²−1)/8} = χ₈ p` for every odd prime (`neg_one_pow_eq_chi8`).
  * `Zpow_mod_cong` is `Int.ModEq.pow`; `distinct_primes_ndvd` is
    `Nat.prime_dvd_prime_iff_eq`.

  FINDINGS. All true as stated; nothing vacuous. `first_supplement` only needs `p` an odd
  prime; the primality of `q` in `quadratic_reciprocity` is genuinely used (Eisenstein needs
  `p ∤ q`). Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.LegendreSymbol
import TDLean.Spectral.GaussLemma
import TDLean.Spectral.EisensteinLemma
import TDLean.Spectral.ReciprocityCount

namespace TDLean.Spectral.QuadraticReciprocity

open TDLean.Spectral.LegendreSymbol TDLean.Spectral.GaussLemma TDLean.Spectral.EisensteinLemma
  TDLean.Spectral.ReciprocityCount

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : distinct_primes_ndvd. -/
theorem distinct_primes_ndvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ p ∣ q :=
  fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)

/-! ## The main theorem -/

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : quadratic_reciprocity.
**Quadratic reciprocity** for the Rocq Legendre symbol, by Rocq's route: Eisenstein's lemma
both ways and the lattice-point count. -/
theorem quadratic_reciprocity (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) :
    legendre p q * legendre q p = (-1) ^ (hlf p * hlf q) := by
  rw [legendre_eisenstein (a := q) hp hpo (distinct_primes_ndvd p q hp hq hpq) hqo,
    legendre_eisenstein (a := p) hq hqo (distinct_primes_ndvd q p hq hp (Ne.symm hpq)) hpo,
    Tsum_eq_fsum, Tsum_eq_fsum, ← pow_add, reciprocity_count p q hp hq hpq hpo hqo]

/-- `quadratic_reciprocity` is mathlib's `legendreSym.quadratic_reciprocity`. -/
theorem quadratic_reciprocity_legendreSym (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  have hpo : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  have hqo : q % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hq
  have h := quadratic_reciprocity p q Fact.out Fact.out hpq hpo hqo
  rw [legendre_eq_legendreSym p hp, legendre_eq_legendreSym q hq, hlf_eq_div_two p hpo,
    hlf_eq_div_two q hqo] at h
  rw [mul_comm]; exact_mod_cast h

/-- The three routes in the repository prove the same statement: this file (Rocq's
Eisenstein route), wave 6 (`legendreSym.quadratic_reciprocity`) and wave 7 (Rocq count plus
mathlib's Eisenstein lemma). -/
theorem quadratic_reciprocity_eq_waves (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) :
    (legendre p q * legendre q p = (-1) ^ (hlf p * hlf q)) ∧
      (legendre p q * legendre q p = (-1) ^ (hlf p * hlf q)) ∧
      (legendre p q * legendre q p = (-1) ^ (hlf p * hlf q)) := by
  haveI := Fact.mk hp; haveI := Fact.mk hq
  exact ⟨quadratic_reciprocity p q hp hq hpq hpo hqo,
    legendre_quadratic_reciprocity p q (by omega) (by omega) hpq,
    reciprocity_via_count p q hp hq hpq hpo hqo⟩

/-! ## The first supplement -/

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : Zpow_mod_cong. -/
theorem Zpow_mod_cong (a b n : ℤ) (m : ℕ) (h : a % n = b % n) : a ^ m % n = b ^ m % n :=
  Int.ModEq.pow m h

/-- `legendre p (p − 1) = χ₄ p` (mathlib `legendreSym.at_neg_one`). -/
theorem first_supplement_chi4 (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    legendre p (p - 1) = ZMod.χ₄ p := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  rw [legendre_eq_legendreSym p hp2, legendreSym.mod,
    show ((p - 1 : ℕ) : ℤ) % p = (-1) % p by
      rw [show ((p - 1 : ℕ) : ℤ) = -1 + 1 * p by rw [Nat.cast_sub hp.one_le]; push_cast; ring,
        Int.add_mul_emod_self_right],
    ← legendreSym.mod, legendreSym.at_neg_one hp2]

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : first_supplement.
`(−1/p) = (−1)^{(p−1)/2}`, with `−1` represented by `p − 1`. -/
theorem first_supplement (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    legendre p (p - 1) = (-1) ^ hlf p := by
  rw [first_supplement_chi4 p hp hpo, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
  rcases Nat.even_or_odd (hlf p) with h | h
  · rw [h.neg_one_pow, if_pos]
    obtain ⟨k, hk⟩ := h; unfold hlf at hk; omega
  · rw [h.neg_one_pow, if_neg]
    obtain ⟨k, hk⟩ := h; unfold hlf at hk; omega

/-! ## The second supplement -/

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : res_two.
For `a = 2` and `1 ≤ k ≤ (p−1)/2`, `(2k) mod p = 2k`. -/
theorem res_two (p k : ℕ) (hpo : p % 2 = 1) (hp2 : 2 ≤ p) (hk : 1 ≤ k ∧ k ≤ hlf p) :
    res p 2 k = 2 * k := by
  have := two_hlf p hpo hp2
  unfold res; rw [Nat.mod_eq_of_lt (by omega)]; ring

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : mu_two.
The Gauss count for `a = 2`: `μ = (p−1)/2 − ⌊((p−1)/2)/2⌋`. -/
theorem mu_two (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) : mu p 2 = hlf p - hlf p / 2 := by
  have hp2 := hp.two_le
  unfold mu
  rw [filter_ext_in _ (fun k => !decide (k ≤ hlf p / 2)) _ fun k hk => by
    rw [List.mem_range'_1] at hk
    rw [res_two p k hpo hp2 ⟨hk.1, by omega⟩]
    congr 1; exact decide_eq_decide.2 (by omega)]
  have hL := List.length_eq_length_filter_add (l := List.range' 1 (hlf p))
    (fun j => decide (j ≤ hlf p / 2))
  rw [count_le, List.length_range'] at hL
  omega

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : sq_over_8.
`(p² − 1)/8 = h(h+1)/2` with `h = (p−1)/2`. -/
theorem sq_over_8 (p : ℕ) (hpo : p % 2 = 1) (hp2 : 2 ≤ p) :
    (p * p - 1) / 8 = hlf p * (hlf p + 1) / 2 := by
  have hp : p = 2 * hlf p + 1 := by unfold hlf; omega
  generalize hlf p = h at hp
  subst hp
  rw [show (2 * h + 1) * (2 * h + 1) = 4 * (h * (h + 1)) + 1 by ring, Nat.add_sub_cancel,
    show (8 : ℕ) = 4 * 2 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 4)]

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : even_2x.
Parity is read off `(2x) mod 4`. -/
theorem even_2x (x : ℕ) : Even x ↔ (2 * x) % 4 = 0 := by
  rw [Nat.even_iff]; omega

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : hmod4. -/
theorem hmod4 (h : ℕ) : (h + h % 2) % 4 = (h * (h + 1)) % 4 := by
  have e : h % 2 = h % 4 % 2 := (Nat.mod_mod_of_dvd h (by norm_num)).symm
  rw [e, Nat.add_mod, Nat.mul_mod, Nat.add_mod h 1]
  have hr : h % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize h % 4 = r at hr ⊢
  interval_cases r <;> rfl

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : parity_h. -/
theorem parity_h (h : ℕ) : Even (h - h / 2) ↔ Even (h * (h + 1) / 2) := by
  rw [even_2x, even_2x, show 2 * (h - h / 2) = h + h % 2 by omega,
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self h), hmod4]

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : mu_two_parity. -/
theorem mu_two_parity (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    Even (mu p 2) ↔ Even ((p * p - 1) / 8) := by
  rw [mu_two p hp hpo, sq_over_8 p hpo hp.two_le]; exact parity_h _

/-- ORACLE: spectral-theory/QuadraticReciprocity.v : second_supplement.
`(2/p) = (−1)^{(p²−1)/8}`, from Gauss's lemma. -/
theorem second_supplement (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    legendre p 2 = (-1) ^ ((p * p - 1) / 8) := by
  have hnd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd two_pos h; have := hp.two_le; omega
  rw [legendre_gauss hp hpo hnd]
  exact neg1_pow_same _ _ (mu_two_parity p hp hpo)

/-- `legendre p 2 = χ₈ p` (mathlib `legendreSym.at_two`). -/
theorem second_supplement_chi8 (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    legendre p 2 = ZMod.χ₈ p := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  rw [legendre_eq_legendreSym p hp2]
  exact_mod_cast legendreSym.at_two hp2

/-- For every odd prime, `(−1)^{(p²−1)/8} = χ₈ p`: Rocq's second supplement and mathlib's. -/
theorem neg_one_pow_eq_chi8 (p : ℕ) (hp : p.Prime) (hpo : p % 2 = 1) :
    ((-1 : ℤ) ^ ((p * p - 1) / 8)) = ZMod.χ₈ p := by
  rw [← second_supplement p hp hpo, second_supplement_chi8 p hp hpo]

end TDLean.Spectral.QuadraticReciprocity
