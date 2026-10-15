/-
  TDLean.Spectral.CRealChar

  ORACLE: spectral-theory/CRealChar.v

  WHAT IS PROVED. All ten Rocq results and the two definitions. Rocq's section hypotheses
  (`p` prime, `g` a primitive root, `Hreal : ∀ n, conj χ(n) = χ(n)` for `χ = dchar p g A`)
  become explicit arguments, each lemma taking only those its proof uses.
  * `dchar_pm1`: a real character is `±1` off the multiples of `p`.
  * `chz p g A : ℕ → ℤ` (`0`, `1` or `−1`): `chz_spec` (`(chz n : ℂ) = χ(n)`), `chz_values`,
    `chz_abs_le1`, `IZR_RtoC_inj` (injectivity of `ℤ → ℝ → ℂ`), `chz_mul` (completely
    multiplicative), `chz_one`, `chz_mult` (Rocq `multiplicative`).
  * `fchi = chz ∗ 1` (`DirichletConv.dconv chz done`) and `fchi_mult`. `Hp2` is `p ≥ 2`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Hreal` says exactly that the mathlib Dirichlet character `dcharMC p g A` is quadratic
    (`MulChar.IsQuadratic`): `isQuadratic_dcharMC`. It is not vacuous: it holds for `A = 0`
    (`Hreal_zero`, the principal character) and, for odd `p`, `A = (p − 1)/2`
    (`Hreal_half`, the Legendre-symbol character).
  * `fchi n = Σ_{d ∣ n} chz d` (`fchi_eq_sum_divisors`), and
    `toAF fchi = toAF chz * ζ` with `toAF chz` multiplicative (`isMultiplicative_toAF_fchi`).
  * The positivity half that the Rocq header announces as prose is proved here:
    `fchi n ≥ 0` for every `n` (`fchi_nonneg`) and `fchi (m²) ≥ 1` for `m ≥ 1`
    (`fchi_sq_pos`), from the prime-power values `fchi (q^k) = Σ_{j ≤ k} chz(q)^j`
    (`fchi_prime_pow`) and `neg_one_geom_sum`.

  FINDINGS. All true as stated, none vacuous. The divergence `Σ_{n≤x} f(n)/√n → ∞` and the
  conclusion `L(1, χ) ≠ 0` sketched in the Rocq header are not proved in this file; both are
  proved downstream (`HyperbolaLower.Bt_tendsto_atTop`, `HyperbolaUpper.Lchi1_ne0`).
  `chz` uses classical decidable equality on `ℂ` (Rocq `Ceq_dec2`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletLEuler
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.ZetaFn

namespace TDLean.Spectral.CRealChar

open Complex Finset
open TDLean.Spectral.RootsOfUnity (w w_eq_exp)
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.DirichletModP (dchar dchar_zero dchar_1 dchar_mul dchar_eq_dcharMC dcharMC)
open TDLean.Spectral.DirichletConv (dconv done toAF toAF_dconv toAF_done toAF_apply_of_pos)
open TDLean.Spectral.DirichletMult (multiplicative multiplicative_iff_isMultiplicative)

/-- ORACLE: spectral-theory/CRealChar.v : Hp2. -/
theorem Hp2 (p : ℕ) (hp : p.Prime) : 2 ≤ p := hp.two_le

/-- ORACLE: spectral-theory/CRealChar.v : dchar_pm1.
A real character is `±1` off the multiples of `p`. -/
theorem dchar_pm1 (p g A : ℕ) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (n : ℕ) (hn : n % p ≠ 0) : dchar p g A n = 1 ∨ dchar p g A n = -1 := by
  have hm := CharModulus.Cmod_dchar_1 p g A n hn
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (hreal n)
  rw [hr, norm_real, Real.norm_eq_abs] at hm
  rcases abs_eq (zero_le_one) |>.1 hm with h | h
  · left; rw [hr, h, ofReal_one]
  · right; rw [hr, h, ofReal_neg, ofReal_one]

open Classical in
/-- ORACLE: spectral-theory/CRealChar.v : chz. The `ℤ`-valued avatar of `χ`. -/
noncomputable def chz (p g A n : ℕ) : ℤ :=
  if n % p = 0 then 0 else if dchar p g A n = 1 then 1 else -1

/-- ORACLE: spectral-theory/CRealChar.v : chz_spec. -/
theorem chz_spec (p g A : ℕ) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (n : ℕ) : (((chz p g A n : ℤ) : ℝ) : ℂ) = dchar p g A n := by
  unfold chz
  split_ifs with h0 h1
  · rw [dchar_zero p g A n (Nat.dvd_of_mod_eq_zero h0)]; simp
  · rw [h1]; simp
  · rcases dchar_pm1 p g A hreal n h0 with h | h
    · exact absurd h h1
    · rw [h]; simp

/-- ORACLE: spectral-theory/CRealChar.v : chz_values. -/
theorem chz_values (p g A n : ℕ) : chz p g A n = 0 ∨ chz p g A n = 1 ∨ chz p g A n = -1 := by
  unfold chz; split_ifs <;> simp

/-- ORACLE: spectral-theory/CRealChar.v : chz_abs_le1. -/
theorem chz_abs_le1 (p g A n : ℕ) : |chz p g A n| ≤ 1 := by
  rcases chz_values p g A n with h | h | h <;> rw [h] <;> norm_num

/-- ORACLE: spectral-theory/CRealChar.v : IZR_RtoC_inj. -/
theorem IZR_RtoC_inj (a b : ℤ) (h : (((a : ℝ)) : ℂ) = ((b : ℝ) : ℂ)) : a = b := by
  exact_mod_cast h

/-- ORACLE: spectral-theory/CRealChar.v : chz_mul. Completely multiplicative. -/
theorem chz_mul (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) (m n : ℕ) :
    chz p g A (m * n) = chz p g A m * chz p g A n := by
  apply IZR_RtoC_inj
  rw [Int.cast_mul, ofReal_mul, chz_spec p g A hreal, chz_spec p g A hreal,
    chz_spec p g A hreal, dchar_mul p g hp hg hord]

/-- ORACLE: spectral-theory/CRealChar.v : chz_one. -/
theorem chz_one (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) : chz p g A 1 = 1 := by
  apply IZR_RtoC_inj
  rw [chz_spec p g A hreal, dchar_1 p g A hp hg hord]; simp

/-- ORACLE: spectral-theory/CRealChar.v : chz_mult. -/
theorem chz_mult (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) : multiplicative (chz p g A) :=
  ⟨chz_one p g A hp hg hord hreal, fun m n _ _ _ => chz_mul p g A hp hg hord hreal m n⟩

/-- ORACLE: spectral-theory/CRealChar.v : fchi. `f = χ ∗ 1`. -/
noncomputable def fchi (p g A : ℕ) : ℕ → ℤ := dconv (chz p g A) done

/-- ORACLE: spectral-theory/CRealChar.v : fchi_mult. -/
theorem fchi_mult (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) : multiplicative (fchi p g A) :=
  DirichletMult.dconv_mult _ _ (chz_mult p g A hp hg hord hreal) DirichletMult.done_mult

/-! ## Beyond Rocq: mathlib's quadratic characters, and the positivity half -/

/-- `Hreal` is exactly: the mathlib character `dcharMC p g A` is quadratic. -/
theorem isQuadratic_dcharMC (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    (dcharMC p g hp hg hord A).IsQuadratic
      ↔ ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n := by
  haveI := Fact.mk hp
  constructor
  · intro h n
    rw [dchar_eq_dcharMC p g hp hg hord]
    rcases h (n : ZMod p) with h | h | h <;> rw [h] <;> simp
  · intro hreal a
    have ha : a = ((a.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val a).symm
    rw [ha, ← dchar_eq_dcharMC p g hp hg hord]
    by_cases h0 : a.val % p = 0
    · left; exact dchar_zero p g A _ (Nat.dvd_of_mod_eq_zero h0)
    · right; exact dchar_pm1 p g A hreal _ h0

/-- `Hreal` holds for the principal character `A = 0`. -/
theorem Hreal_zero (p g : ℕ) : ∀ n, starRingEnd ℂ (dchar p g 0 n) = dchar p g 0 n := by
  intro n; unfold dchar; split_ifs <;> simp

/-- `w (2M) ^ M = −1`. -/
theorem w_pow_half (M : ℕ) (hM : 1 ≤ M) : w (2 * M) ^ M = -1 := by
  rw [w_eq_exp, ← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [show (M : ℂ) * (2 * Real.pi * I / ((2 * M : ℕ) : ℂ)) = Real.pi * I by
    push_cast; field_simp]
  exact Complex.exp_pi_mul_I

/-- `Hreal` holds for `A = (p − 1)/2`, `p` odd (the quadratic character). -/
theorem Hreal_half (p g : ℕ) (hp : 3 ≤ p) (hodd : Odd p) :
    ∀ n, starRingEnd ℂ (dchar p g ((p - 1) / 2) n) = dchar p g ((p - 1) / 2) n := by
  intro n
  obtain ⟨M, hM⟩ := hodd
  have hp1 : p - 1 = 2 * M := by omega
  unfold dchar
  split_ifs
  · simp
  · rw [hp1, show 2 * M / 2 = M by omega, pow_mul, w_pow_half M (by omega)]
    simp

/-- `fchi n = Σ_{d ∣ n} chz d`. -/
theorem fchi_eq_sum_divisors (p g A n : ℕ) : fchi p g A n = ∑ d ∈ n.divisors, chz p g A d := by
  rw [fchi, DirichletConv.dconv_eq_sum_divisors]; simp [done]

/-- `toAF fchi` is multiplicative, and `toAF fchi = toAF chz * ζ`. -/
theorem isMultiplicative_toAF_fchi (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    (toAF (fchi p g A)).IsMultiplicative ∧
      toAF (fchi p g A) = toAF (chz p g A) * ArithmeticFunction.zeta := by
  refine ⟨(multiplicative_iff_isMultiplicative _).1 (fchi_mult p g A hp hg hord hreal), ?_⟩
  rw [fchi, toAF_dconv, toAF_done]

/-- `fchi (q^k) = Σ_{j ≤ k} chz(q)^j` for a prime `q`. -/
theorem fchi_prime_pow (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (q k : ℕ) (hq : q.Prime) :
    fchi p g A (q ^ k) = ∑ j ∈ range (k + 1), chz p g A q ^ j := by
  rw [fchi_eq_sum_divisors, Nat.sum_divisors_prime_pow hq]
  have hpow : ∀ j, chz p g A (q ^ j) = chz p g A q ^ j := fun j => by
    induction j with
    | zero => simp [chz_one p g A hp hg hord hreal]
    | succ j ih => rw [pow_succ, chz_mul p g A hp hg hord hreal, ih, pow_succ]
  exact sum_congr rfl fun j _ => hpow j

/-- `Σ_{j<n} c^j ≥ 0` for `c ∈ {0, 1, −1}`, and `≥ 1` when `n` is odd. -/
theorem geom_sum_trichotomy (c : ℤ) (hc : c = 0 ∨ c = 1 ∨ c = -1) (k : ℕ) :
    0 ≤ ∑ j ∈ range (k + 1), c ^ j ∧ (Even k → 1 ≤ ∑ j ∈ range (k + 1), c ^ j) := by
  rcases hc with rfl | rfl | rfl
  · rw [sum_range_succ']; simp
  · simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast
    exact ⟨by positivity, fun _ => by omega⟩
  · rw [neg_one_geom_sum]
    by_cases he : Even (k + 1)
    · rw [if_pos he]
      refine ⟨le_rfl, fun hk => ?_⟩
      exact absurd he (Nat.not_even_iff_odd.2 hk.add_one)
    · rw [if_neg he]; exact ⟨zero_le_one, fun _ => le_rfl⟩

/-- `fchi n = ∏_{q^k ∥ n} fchi (q^k)` for `n ≥ 1`. -/
theorem fchi_factorization (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (n : ℕ) (hn : n ≠ 0) :
    fchi p g A n = ∏ q ∈ n.primeFactors, fchi p g A (q ^ n.factorization q) := by
  have h := (isMultiplicative_toAF_fchi p g A hp hg hord hreal).1.multiplicative_factorization
    (toAF (fchi p g A)) hn
  rw [toAF_apply_of_pos _ (Nat.pos_of_ne_zero hn), Finsupp.prod, Nat.support_factorization] at h
  rw [h]
  refine prod_congr rfl fun q hq => ?_
  exact toAF_apply_of_pos _ (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos)

/-- **`f = χ ∗ 1 ≥ 0`** for a real character. -/
theorem fchi_nonneg (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (n : ℕ) : 0 ≤ fchi p g A n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [fchi, DirichletConv.dconv_zero]
  rw [fchi_factorization p g A hp hg hord hreal n hn.ne']
  refine prod_nonneg fun q hq => ?_
  rw [fchi_prime_pow p g A hp hg hord hreal q _ (Nat.prime_of_mem_primeFactors hq)]
  exact (geom_sum_trichotomy _ (chz_values p g A q) _).1

/-- **`f(m²) ≥ 1`** for `m ≥ 1`, for a real character. -/
theorem fchi_sq_pos (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (m : ℕ) (hm : 1 ≤ m) : 1 ≤ fchi p g A (m ^ 2) := by
  rw [fchi_factorization p g A hp hg hord hreal _ (pow_ne_zero 2 (by omega))]
  refine prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun q hq => ?_
  rw [fchi_prime_pow p g A hp hg hord hreal q _ (Nat.prime_of_mem_primeFactors hq)]
  refine (geom_sum_trichotomy _ (chz_values p g A q) _).2 ?_
  rw [Nat.factorization_pow]
  exact ⟨m.factorization q, by simp [two_mul]⟩

end TDLean.Spectral.CRealChar
