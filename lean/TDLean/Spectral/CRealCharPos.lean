/-
  TDLean.Spectral.CRealCharPos

  ORACLE: spectral-theory/CRealCharPos.v

  WHAT IS PROVED. All twelve Rocq results. For a real character `χ = dchar p g A` mod a prime
  `p` (Rocq's section hypotheses `Hp`, `Hg`, `Hord`, `Hreal` become explicit arguments) and
  `f = χ ∗ 1` (`CRealChar.fchi`, over the `ℤ`-avatar `chz` of `χ`):
  * the three geometric sums `Σ_{j≤k} c^j` for `c = 0, 1, −1` (`gsum_0`, `gsum_1`, `gsum_m1`,
    with `pow_m1`);
  * `f` is multiplicative (`fmult`); `χ(q^j) = χ(q)^j` (`chz_ppow`);
    `f n = Σ_{d ∣ n} χ(d)` (`fchi_div_sum`); `f(q^k) = Σ_{j≤k} χ(q)^j` for prime `q`
    (`fchi_ppow`);
  * `f(q^k) ≥ 0`, and `≥ 1` for even `k` (`fchi_ppow_nonneg`, `fchi_ppow_even_ge1`);
  * **`f n ≥ 0`** (`fchi_nonneg`) and **`f(n²) ≥ 1`** (`fchi_sq_ge1`) for `n ≥ 1`.

  TRANSCRIPTION. `sumf` is `HopfGroupTensor.sumf` (a list sum), `seq 0 (S k)` is
  `List.range (k + 1)`, `divisors` is `Totient.divisors`, `prime (Z.of_nat q)` is
  `q.Prime`, `Nat.even k = true` is `Even k`, `Z.of_nat j` exponents are `ℕ` exponents.
  `CRealChar` (wave 18) already proved `fchi_nonneg`/`fchi_sq_pos` by mathlib's
  `multiplicative_factorization`; here the Rocq route is replayed through `DirichletPeel.mult_ind`.

  BEYOND ROCQ (mathlib). The positivity holds for EVERY `ℤ`-valued mathlib character
  `χ : MulChar (ZMod N) ℤ` (any modulus `N`, these are exactly the real characters; their
  values are `0, ±1`, `mulChar_int_values`): `0 ≤ Σ_{d ∣ n} χ(d)`
  (`sum_divisors_mulChar_nonneg`) and `1 ≤ Σ_{d ∣ m²} χ(d)` for `m ≠ 0`
  (`one_le_sum_divisors_mulChar_sq`).

  FINDINGS. All true as stated, none vacuous (`Hreal` holds for `A = 0` and, `p` odd, for
  `A = (p−1)/2`: `CRealChar.Hreal_zero`, `Hreal_half`). `fchi_nonneg` also holds at `n = 0`
  (`f 0 = 0`). As the header says, this is only the arithmetic half: the divergence of
  `Σ f(n)/√n` and `L(1, χ) ≠ 0` are not proved in this file (they are downstream:
  `HyperbolaLower.Bt_tendsto_atTop`, `HyperbolaUpper.Lchi1_ne0`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRealChar
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.DirichletVonMangoldtGen

namespace TDLean.Spectral.CRealCharPos

open Finset
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq)
open TDLean.Spectral.Totient (divisors)
open TDLean.Spectral.DirichletConv (dconv done dconv_as_div)
open TDLean.Spectral.DirichletMult (multiplicative)
open TDLean.Spectral.CRealChar (chz fchi chz_values chz_one chz_mul fchi_mult)

/-! ## Part A — the three geometric sums -/

/-- `sumf (List.range n) g = Σ_{j<n} g j`. -/
theorem sumf_range (n : ℕ) (g : ℕ → ℤ) : sumf (List.range n) g = ∑ j ∈ range n, g j := by
  rw [sumf_eq, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- ORACLE: spectral-theory/CRealCharPos.v : pow_m1. -/
theorem pow_m1 (j : ℕ) : (-1 : ℤ) ^ j = if Even j then 1 else -1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_even_iff_odd.1 h).neg_one_pow

/-- ORACLE: spectral-theory/CRealCharPos.v : gsum_0. -/
theorem gsum_0 (k : ℕ) : sumf (List.range (k + 1)) (fun j => (0 : ℤ) ^ j) = 1 := by
  rw [sumf_range, sum_range_succ']; simp

/-- ORACLE: spectral-theory/CRealCharPos.v : gsum_1. -/
theorem gsum_1 (k : ℕ) : sumf (List.range (k + 1)) (fun j => (1 : ℤ) ^ j) = (k + 1 : ℕ) := by
  rw [sumf_range]; simp

/-- ORACLE: spectral-theory/CRealCharPos.v : gsum_m1. -/
theorem gsum_m1 (k : ℕ) :
    sumf (List.range (k + 1)) (fun j => (-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  rw [sumf_range, neg_one_geom_sum]
  by_cases hk : Even k
  · rw [if_neg (fun h => (Nat.not_even_iff_odd.2 hk.add_one) h), if_pos hk]
  · rw [if_pos (Nat.not_even_iff_odd.1 hk).add_one, if_neg hk]

/-! ## Parts B–E — the section on a real character -/

section RealCharPos

variable (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
  (hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)

include hp hg hord hreal

/-- ORACLE: spectral-theory/CRealCharPos.v : fmult. -/
theorem fmult : multiplicative (fchi p g A) := fchi_mult p g A hp hg hord hreal

/-- ORACLE: spectral-theory/CRealCharPos.v : chz_ppow. `χ(q^j) = χ(q)^j`. -/
theorem chz_ppow (q j : ℕ) : chz p g A (q ^ j) = chz p g A q ^ j := by
  induction j with
  | zero => simp [chz_one p g A hp hg hord hreal]
  | succ j ih => rw [pow_succ', chz_mul p g A hp hg hord hreal, ih, pow_succ']

omit hp hg hord hreal in
/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_div_sum.
`f n = Σ_{d ∣ n} χ(d)` (Rocq assumes `n ≥ 1`; not needed, and no character hypothesis). -/
theorem fchi_div_sum (n : ℕ) (_hn : 1 ≤ n) : fchi p g A n = sumf (divisors n) (chz p g A) := by
  rw [fchi, dconv_as_div]
  simp [done]

/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_ppow.
`f(q^k) = Σ_{j≤k} χ(q)^j` for a prime `q`. -/
theorem fchi_ppow (q k : ℕ) (hq : q.Prime) :
    fchi p g A (q ^ k) = sumf (List.range (k + 1)) (fun j => chz p g A q ^ j) := by
  rw [fchi_div_sum p g A _ (DirichletPPow.ppow_pos q k hq),
    DirichletPPow.divisors_ppow_sum q k _ hq]
  simp only [chz_ppow p g A hp hg hord hreal]

/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_ppow_nonneg. -/
theorem fchi_ppow_nonneg (q k : ℕ) (hq : q.Prime) : 0 ≤ fchi p g A (q ^ k) := by
  rw [fchi_ppow p g A hp hg hord hreal q k hq]
  rcases chz_values p g A q with h | h | h <;> rw [h]
  · rw [gsum_0]; norm_num
  · rw [gsum_1]; positivity
  · rw [gsum_m1]; split_ifs <;> norm_num

/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_ppow_even_ge1. -/
theorem fchi_ppow_even_ge1 (q k : ℕ) (hq : q.Prime) (he : Even k) :
    1 ≤ fchi p g A (q ^ k) := by
  rw [fchi_ppow p g A hp hg hord hreal q k hq]
  rcases chz_values p g A q with h | h | h <;> rw [h]
  · rw [gsum_0]
  · rw [gsum_1]; push_cast; omega
  · rw [gsum_m1, if_pos he]

/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_nonneg.
**`f = χ ∗ 1 ≥ 0`** for a real character, `n ≥ 1` (by `mult_ind`, as in Rocq). -/
theorem fchi_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ fchi p g A n := by
  refine DirichletPeel.mult_ind (fun n => 0 ≤ fchi p g A n) ?_ ?_ n hn
  · change 0 ≤ fchi p g A 1
    rw [(fmult p g A hp hg hord hreal).1]; norm_num
  · intro q v m hq hqm _ hm ih
    have hq' := (DirichletPeel.zprime_natCast_iff q).1 hq
    rw [(fmult p g A hp hg hord hreal).2 (q ^ v) m (DirichletPPow.ppow_pos q v hq') hm
      (DirichletVonMangoldtGen.gcd_ppow_coprime q v m hq hqm)]
    exact mul_nonneg (fchi_ppow_nonneg p g A hp hg hord hreal q v hq') ih

/-- ORACLE: spectral-theory/CRealCharPos.v : fchi_sq_ge1.
**`f(n²) ≥ 1`** for a real character, `n ≥ 1`. -/
theorem fchi_sq_ge1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ fchi p g A (n * n) := by
  refine DirichletPeel.mult_ind (fun n => 1 ≤ fchi p g A (n * n)) ?_ ?_ n hn
  · change 1 ≤ fchi p g A (1 * 1)
    rw [mul_one, (fmult p g A hp hg hord hreal).1]
  · intro q v m hq hqm _ hm ih
    have hq' := (DirichletPeel.zprime_natCast_iff q).1 hq
    have hsplit : q ^ v * m * (q ^ v * m) = q ^ (v + v) * (m * m) := by rw [pow_add]; ring
    have hqmm : ¬ q ∣ m * m := fun hd => (hq'.dvd_mul.1 hd).elim hqm hqm
    rw [hsplit, (fmult p g A hp hg hord hreal).2 (q ^ (v + v)) (m * m)
      (DirichletPPow.ppow_pos q _ hq') (Nat.mul_le_mul hm hm)
      (DirichletVonMangoldtGen.gcd_ppow_coprime q _ _ hq hqmm)]
    exact one_le_mul_of_one_le_of_one_le
      (fchi_ppow_even_ge1 p g A hp hg hord hreal q _ hq' ⟨v, rfl⟩) ih

end RealCharPos

/-! ## Beyond Rocq: every `ℤ`-valued mathlib character -/

/-- An `ℤ`-valued character takes only the values `0, 1, −1`. -/
theorem mulChar_int_values {N : ℕ} (χ : MulChar (ZMod N) ℤ) (a : ZMod N) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · right; exact Int.isUnit_iff.1 (ha.map χ)
  · left; exact χ.map_nonunit ha

/-- The arithmetic function `n ↦ χ(n)` (and `0` at `0`). -/
def chiAF {N : ℕ} (χ : MulChar (ZMod N) ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod N), if_pos rfl⟩

theorem chiAF_apply {N : ℕ} (χ : MulChar (ZMod N) ℤ) {n : ℕ} (hn : n ≠ 0) :
    chiAF χ n = χ (n : ZMod N) := if_neg hn

theorem chiAF_isMultiplicative {N : ℕ} (χ : MulChar (ZMod N) ℤ) :
    (chiAF χ).IsMultiplicative := by
  refine ⟨by simp [chiAF_apply], fun {m n} _ => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [chiAF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [chiAF]
  rw [chiAF_apply χ (Nat.mul_ne_zero hm.ne' hn.ne'), chiAF_apply χ hm.ne', chiAF_apply χ hn.ne',
    Nat.cast_mul, map_mul]

/-- `Σ_{d ∣ q^k} χ(d) = Σ_{j≤k} χ(q)^j` for a prime `q`. -/
theorem sum_divisors_mulChar_prime_pow {N : ℕ} (χ : MulChar (ZMod N) ℤ) (q k : ℕ)
    (hq : q.Prime) :
    ∑ d ∈ (q ^ k).divisors, χ (d : ZMod N) = ∑ j ∈ range (k + 1), χ (q : ZMod N) ^ j := by
  rw [Nat.sum_divisors_prime_pow hq]
  simp [Nat.cast_pow, map_pow]

/-- `Σ_{d ∣ n} χ(d) = ∏_{q^k ∥ n} Σ_{j≤k} χ(q)^j` for `n ≠ 0`. -/
theorem sum_divisors_mulChar_factorization {N : ℕ} (χ : MulChar (ZMod N) ℤ) (n : ℕ)
    (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, χ (d : ZMod N)
      = ∏ q ∈ n.primeFactors, ∑ j ∈ range (n.factorization q + 1), χ (q : ZMod N) ^ j := by
  have hmul := (chiAF_isMultiplicative χ).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hval : ∀ m : ℕ, (chiAF χ * ArithmeticFunction.zeta) m
      = ∑ d ∈ m.divisors, χ (d : ZMod N) := fun m => by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact sum_congr rfl fun d hd => chiAF_apply χ (Nat.pos_of_mem_divisors hd).ne'
  rw [← hval, hmul.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun q hq => ?_
  rw [hval, sum_divisors_mulChar_prime_pow χ q _ (Nat.prime_of_mem_primeFactors hq)]

/-- **Positivity for every real character** (beyond Rocq): `0 ≤ Σ_{d ∣ n} χ(d)` for every
`χ : MulChar (ZMod N) ℤ` and every `n`. -/
theorem sum_divisors_mulChar_nonneg {N : ℕ} (χ : MulChar (ZMod N) ℤ) (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, χ (d : ZMod N) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sum_divisors_mulChar_factorization χ n hn.ne']
  exact prod_nonneg fun q _ =>
    (CRealChar.geom_sum_trichotomy _ (mulChar_int_values χ _) _).1

/-- **`1 ≤ Σ_{d ∣ m²} χ(d)`** for every `χ : MulChar (ZMod N) ℤ` and `m ≠ 0` (beyond Rocq). -/
theorem one_le_sum_divisors_mulChar_sq {N : ℕ} (χ : MulChar (ZMod N) ℤ) (m : ℕ) (hm : m ≠ 0) :
    1 ≤ ∑ d ∈ (m ^ 2).divisors, χ (d : ZMod N) := by
  rw [sum_divisors_mulChar_factorization χ _ (pow_ne_zero 2 hm)]
  refine prod_induction _ (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun q _ => ?_
  refine (CRealChar.geom_sum_trichotomy _ (mulChar_int_values χ _) _).2 ?_
  rw [Nat.factorization_pow]
  exact ⟨m.factorization q, by simp [two_mul]⟩

end TDLean.Spectral.CRealCharPos
