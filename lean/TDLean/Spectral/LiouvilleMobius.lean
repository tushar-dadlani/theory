/-
  TDLean.Spectral.LiouvilleMobius

  ORACLE: spectral-theory/LiouvilleMobius.v

  WHAT IS PROVED. All 13 Rocq results and the 3 definitions (`is_sq`, `sqind`, `Mert`).
  The file is the exact arithmetic identity between Liouville's `λ` and Möbius' `μ`:
  * `lam_conv_one`: `Σ_{d ∣ n} λ(d) = [n is a perfect square]` (`n ≥ 1`);
  * `lam_eq_sq_conv_mu`: `λ = 1_{□} ∗ μ`, i.e. `λ(n) = Σ_{e² ∣ n} μ(n/e²)` (`n ≥ 1`);
  * `L_mertens`: `L(x) = Σ_{d ≤ x} [d square] · M(⌊x/d⌋)`, with `L(x) = Σ_{n≤x} λ(n)` and
    the Mertens function `M(y) = Σ_{n≤y} μ(n)`.
  Supporting: the Boolean square test `is_sq` (`sq_iff`), its behaviour under `p²`, `p`,
  `p^v` (`is_sq_pp`, `is_sq_p_nondvd`, `is_sq_ppow_coprime`), `λ(p^j) = (−1)^j` (`lam_ppow`),
  `Σ_{j≤v} (−1)^j = [v even]` (`sum_neg1`), `Σ_{d ∣ p^v} λ(d) = [v even]` (`lam_ppow_conv`).

  TRANSCRIPTION. `lam` is `LiouvilleConcrete.lam` (`= (−1)^Ω`, `lam_eq_liouville`), `mu` is
  `DirichletConv.mu` (`= ArithmeticFunction.moebius`, `mu_eq_moebius`), `dconv`/`done` are
  `DirichletConv`'s, `multiplicative` is `DirichletMult`'s, `sumf` is `HopfGroupTensor`'s,
  `Rls (seq 1 x)` is `Rls (List.range' 1 x)` (`= ∑ n ∈ Icc 1 x`, `SelbergSum.Rls_seq`).
  Rocq `Nat.even v` is `Even v` (decidable), `seq 0 (S v)` is `List.range (v + 1)`.
  The proofs go through mathlib (via `LiouvilleSign.sum_divisors_liouville`) rather than
  replaying Rocq's `mult_ind` peeling.

  MATHLIB IDENTIFICATIONS.
  * `is_sq_iff_isSquare : is_sq n = true ↔ IsSquare n`; `sqindAF = LiouvilleSign.squareAF`.
  * `liouvilleAF_mul_zeta : λ * ζ = 1_{□}` and `liouvilleAF_eq_squareAF_mul_moebius :
    λ = 1_{□} * μ` as equalities in `ArithmeticFunction ℤ`.
  * `liouville_eq_sum_sq_divisors`: `λ(n) = Σ_{e ∣ n, e square} μ(n/e)` (`n ≠ 0`).
  * Beyond Rocq: `liouvilleAF_mul_absMoebius : λ * |μ| = ε` (so `λ⁻¹ = |μ| = μ²`).
  * `Mert_eq : Mert x = Σ_{n ∈ [1,x]} μ(n)`, and `L_mertens_sqrt`:
    `L(x) = Σ_{e=1}^{⌊√x⌋} M(⌊x/e²⌋)` (the same identity indexed by the square roots).

  FINDINGS. All true as stated, none vacuous. The hypotheses `1 ≤ n` are needed for
  `lam_conv_one` (`dconv _ _ 0 = 0 ≠ 1 = sqind 0`) and for `lam_eq_sq_conv_mu`
  (`lam 0 = 1 ≠ 0`). The file proves an IDENTITY between `L` and `M`; it proves nothing about
  their size. In particular `L(x) = o(x)` and `M(x) = o(x)` (each equivalent to the prime
  number theorem) are NOT proved here or in Rocq, nor is any transfer of such a bound through
  `L_mertens`. Rocq: closed (classical Reals for `Mert`, `L_mertens`); Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LiouvilleConcrete
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.DirichletVonMangoldtGen
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.HopfGroupTensor

namespace TDLean.Spectral.LiouvilleMobius

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.Omega
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq sumf_ext)
open TDLean.Spectral.DirichletConv (dconv done mu mu_eq_moebius dconv_eq_sum_divisors
  dconv_as_div mobius_inversion)
open TDLean.Spectral.DirichletMult (multiplicative)
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_scal IZR_sumf)
open TDLean.Spectral.SelbergSum (Rls_seq hyperbola_swap)
open TDLean.Spectral.VonMangoldtGlobal (nprime nprime_iff_prime nprime_euclid)
open TDLean.Spectral.LiouvilleConcrete (lam lam_eq_liouville lam_mult lam_1 lam_prime_step
  Llam Llam_eq_sum nprime_ge2)
open TDLean.Spectral.LiouvilleSign (liouville liouvilleAF liouvilleAF_apply squareAF
  liouvilleAF_isMultiplicative squareAF_isMultiplicative isSquare_mul_iff_of_coprime
  isSquare_prime_pow_iff sum_divisors_liouville sum_range_neg_one_pow)

/-! ## 1. The perfect-square indicator -/

/-- ORACLE (definition): spectral-theory/LiouvilleMobius.v : is_sq.
`⌊√n⌋² = n`. -/
def is_sq (n : ℕ) : Bool := Nat.sqrt n * Nat.sqrt n == n

/-- ORACLE: spectral-theory/LiouvilleMobius.v : sq_iff. -/
theorem sq_iff (n : ℕ) : is_sq n = true ↔ ∃ r, n = r * r := by
  rw [is_sq, beq_iff_eq, ← Nat.exists_mul_self]
  exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

/-- `is_sq` decides mathlib's `IsSquare`. -/
theorem is_sq_iff_isSquare (n : ℕ) : is_sq n = true ↔ IsSquare n := sq_iff n

/-- ORACLE: spectral-theory/LiouvilleMobius.v : prime_dvd_sq. -/
theorem prime_dvd_sq (p r : ℕ) (hp : nprime p) (h : p ∣ r * r) : p ∣ r :=
  (nprime_euclid p r r hp h).elim id id

theorem is_sq_eq_iff (a b : ℕ) (h : IsSquare a ↔ IsSquare b) : is_sq a = is_sq b := by
  rw [Bool.eq_iff_iff, is_sq_iff_isSquare, is_sq_iff_isSquare]; exact h

/-- ORACLE: spectral-theory/LiouvilleMobius.v : is_sq_pp.
Multiplying by `p²` does not change square-ness. -/
theorem is_sq_pp (p k : ℕ) (hp : nprime p) : is_sq (p * p * k) = is_sq k := by
  have hp' := (nprime_iff_prime p).1 hp
  apply is_sq_eq_iff
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := prime_dvd_sq p s hp ⟨p * k, by rw [← hs]; ring⟩
    refine ⟨t, ?_⟩
    have hpp : 0 < p * p := Nat.mul_pos hp'.pos hp'.pos
    exact Nat.eq_of_mul_eq_mul_left hpp (by rw [← mul_assoc, hs]; ring)
  · rintro ⟨r, rfl⟩; exact ⟨p * r, by ring⟩

/-- ORACLE: spectral-theory/LiouvilleMobius.v : is_sq_p_nondvd.
`p · m` with `p ∤ m` is never a square. -/
theorem is_sq_p_nondvd (p m : ℕ) (hp : nprime p) (hpm : ¬ p ∣ m) : is_sq (p * m) = false := by
  have hp' := (nprime_iff_prime p).1 hp
  rw [Bool.eq_false_iff, ne_eq, is_sq_iff_isSquare,
    isSquare_mul_iff_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp').2 hpm)]
  rintro ⟨h, -⟩
  have := (isSquare_prime_pow_iff hp' (i := 1)).1 (by simpa using h)
  exact absurd this (by decide)

/-- ORACLE: spectral-theory/LiouvilleMobius.v : is_sq_ppow_coprime.
`p^v m` (`p ∤ m`) is a square iff `v` is even and `m` is a square. -/
theorem is_sq_ppow_coprime (p : ℕ) (hp : nprime p) (m : ℕ) (hpm : ¬ p ∣ m) (v : ℕ) :
    is_sq (p ^ v * m) = (decide (Even v) && is_sq m) := by
  have hp' := (nprime_iff_prime p).1 hp
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, is_sq_iff_isSquare,
    is_sq_iff_isSquare, isSquare_mul_iff_of_coprime
      (Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp').2 hpm)),
    isSquare_prime_pow_iff hp']

/-! ## 2. `λ` on prime powers -/

/-- ORACLE (definition): spectral-theory/LiouvilleMobius.v : sqind.
The square indicator, `ℤ`-valued. -/
def sqind (n : ℕ) : ℤ := if is_sq n then 1 else 0

/-- On `n ≥ 1`, `sqind` is mathlib-style `squareAF` (`sqind 0 = 1`, `squareAF 0 = 0`). -/
theorem sqind_eq_squareAF (n : ℕ) (hn : n ≠ 0) : sqind n = squareAF n := by
  have h : (is_sq n = true) ↔ IsSquare n := is_sq_iff_isSquare n
  simp only [sqind, squareAF, coe_mk, hn, ne_eq, not_false_eq_true, true_and]
  by_cases hs : IsSquare n
  · rw [if_pos (h.2 hs), if_pos hs]
  · rw [if_neg (mt h.1 hs), if_neg hs]

theorem toAF_sqind : DirichletConv.toAF sqind = squareAF := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [DirichletConv.toAF_apply_of_pos _ hn, sqind_eq_squareAF n hn.ne']

/-- ORACLE: spectral-theory/LiouvilleMobius.v : lam_mult_pred. -/
theorem lam_mult_pred : multiplicative lam :=
  ⟨lam_1, fun m n hm hn _ => lam_mult m n hm hn⟩

/-- ORACLE: spectral-theory/LiouvilleMobius.v : one_le_pow. -/
theorem one_le_pow (b e : ℕ) (hb : 1 ≤ b) : 1 ≤ b ^ e := Nat.one_le_pow _ _ hb

/-- ORACLE: spectral-theory/LiouvilleMobius.v : lam_ppow. `λ(p^j) = (−1)^j`. -/
theorem lam_ppow (p j : ℕ) (hp : nprime p) : lam (p ^ j) = if Even j then 1 else -1 := by
  have hp' := (nprime_iff_prime p).1 hp
  rw [lam_eq_liouville, liouville, cardFactors_apply_prime_pow hp']
  rcases Nat.even_or_odd j with h | h
  · rw [if_pos h, h.neg_one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]

/-- ORACLE: spectral-theory/LiouvilleMobius.v : sum_neg1.
`Σ_{j=0}^{v} (−1)^j = [v even]`. -/
theorem sum_neg1 (v : ℕ) :
    sumf (List.range (v + 1)) (fun j => if Even j then (1 : ℤ) else -1)
      = if Even v then 1 else 0 := by
  rw [sumf_eq, ← sum_range_neg_one_pow, Finset.sum_range, ← List.sum_ofFn,
    List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rcases Nat.even_or_odd (j : ℕ) with h | h
  · rw [if_pos h, h.neg_one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]

/-- ORACLE: spectral-theory/LiouvilleMobius.v : lam_ppow_conv.
`Σ_{d ∣ p^v} λ(d) = [v even]`. -/
theorem lam_ppow_conv (p v : ℕ) (hp : nprime p) :
    dconv lam done (p ^ v) = if Even v then 1 else 0 := by
  have hp' := (nprime_iff_prime p).1 hp
  rw [dconv_as_div, sumf_ext _ _ lam (fun d _ => by simp [done]),
    DirichletPPow.divisors_ppow_sum p v lam hp',
    sumf_ext _ _ _ (fun j _ => lam_ppow p j hp), sum_neg1]

/-! ## 3. `λ ∗ 1 = 1_{□}`, then Möbius inversion -/

/-- ORACLE: spectral-theory/LiouvilleMobius.v : lam_conv_one.
`Σ_{d ∣ n} λ(d) = [n is a square]` for `n ≥ 1`. -/
theorem lam_conv_one (n : ℕ) (hn : 1 ≤ n) : dconv lam done n = sqind n := by
  rw [dconv_eq_sum_divisors]
  simp only [done, mul_one, lam_eq_liouville]
  rw [sum_divisors_liouville n (by omega), sqind_eq_squareAF n (by omega)]
  simp [squareAF, show n ≠ 0 by omega]

/-- ORACLE: spectral-theory/LiouvilleMobius.v : lam_eq_sq_conv_mu.
`λ = 1_{□} ∗ μ`: `λ(n) = Σ_{e² ∣ n} μ(n/e²)` for `n ≥ 1`. -/
theorem lam_eq_sq_conv_mu (n : ℕ) (hn : 1 ≤ n) : lam n = dconv sqind mu n :=
  mobius_inversion lam sqind (fun m hm => (lam_conv_one m hm).symm) n hn

/-! ### The same identities in `ArithmeticFunction ℤ` -/

theorem toAF_lam : DirichletConv.toAF lam = liouvilleAF := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liouvilleAF]
  · rw [DirichletConv.toAF_apply_of_pos _ hn, liouvilleAF_apply hn.ne', lam_eq_liouville]

/-- **`λ * ζ = 1_{□}`** in `ArithmeticFunction ℤ`. -/
theorem liouvilleAF_mul_zeta : liouvilleAF * (ζ : ArithmeticFunction ℤ) = squareAF := by
  rw [← toAF_lam, ← toAF_sqind, ← DirichletConv.toAF_done, ← DirichletConv.toAF_dconv]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [DirichletConv.toAF_apply_of_pos _ hn, DirichletConv.toAF_apply_of_pos _ hn,
      lam_conv_one n hn]

/-- **`λ = 1_{□} * μ`** in `ArithmeticFunction ℤ`. -/
theorem liouvilleAF_eq_squareAF_mul_moebius :
    liouvilleAF = squareAF * (μ : ArithmeticFunction ℤ) := by
  rw [← liouvilleAF_mul_zeta, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-- `λ(n) = Σ_{e ∣ n, e a square} μ(n/e)` for `n ≠ 0`. -/
theorem liouville_eq_sum_sq_divisors (n : ℕ) (hn : n ≠ 0) :
    liouville n = ∑ e ∈ n.divisors with IsSquare e, (μ (n / e) : ℤ) := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F n) liouvilleAF_eq_squareAF_mul_moebius
  simp only [liouvilleAF_apply hn, mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => squareAF a * (μ : ArithmeticFunction ℤ) b)] at h
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
  simp [squareAF, he0]

/-- The arithmetic function `|μ|` (the squarefree indicator). -/
def absMoebiusAF : ArithmeticFunction ℤ := ⟨fun n => |(μ n : ℤ)|, by simp⟩

theorem absMoebiusAF_isMultiplicative : absMoebiusAF.IsMultiplicative := by
  refine ⟨by simp [absMoebiusAF], fun {m n} hmn => ?_⟩
  simp only [absMoebiusAF, coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn, abs_mul]

/-- **Beyond Rocq: `λ * |μ| = ε`**, i.e. `|μ|` is the Dirichlet inverse of `λ`. -/
theorem liouvilleAF_mul_absMoebius : liouvilleAF * absMoebiusAF = 1 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (liouvilleAF_isMultiplicative.mul absMoebiusAF_isMultiplicative) _
    isMultiplicative_one).2 fun p i hp => ?_
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => liouvilleAF a * absMoebiusAF b),
    Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ j ∈ Finset.range (i + 1), liouvilleAF (p ^ j) * absMoebiusAF (p ^ i / p ^ j)
      = (-1) ^ j * (if i - j ≤ 1 then 1 else 0) := fun j hj => by
    have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [liouvilleAF_apply (pow_ne_zero _ hp.ne_zero), liouville, cardFactors_apply_prime_pow hp,
      Nat.pow_div hji hp.pos]
    congr 1
    simp only [absMoebiusAF, coe_mk]
    rcases Nat.lt_or_ge (i - j) 2 with h | h
    · rw [if_pos (by omega)]
      interval_cases hk : i - j
      · simp
      · simp [moebius_apply_prime hp]
    · rw [if_neg (by omega), moebius_apply_prime_pow hp (by omega), if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl hterm]
  rcases i with _ | i
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj => by
        rw [if_neg (by have := Finset.mem_range.1 hj; omega), mul_zero])]
    have : p ^ i * p ≠ 1 := by
      rw [← pow_succ]; exact (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    simp [pow_succ, one_apply_ne this]

/-! ## 4. The summatory bridge `L(x) = Σ_{d≤x} [d square] M(x/d)` -/

/-- ORACLE (definition): spectral-theory/LiouvilleMobius.v : Mert.
The Mertens function `M(x) = Σ_{n≤x} μ(n)`. -/
noncomputable def Mert (x : ℕ) : ℝ := Rls (List.range' 1 x) (fun n => (mu n : ℝ))

theorem Mert_eq (x : ℕ) : Mert x = ∑ n ∈ Icc 1 x, ((μ n : ℤ) : ℝ) := by
  rw [Mert, Rls_seq]; simp only [mu_eq_moebius]

/-- ORACLE: spectral-theory/LiouvilleMobius.v : L_mertens.
`L(x) = Σ_{d ≤ x} [d square] · M(⌊x/d⌋)`. -/
theorem L_mertens (x : ℕ) :
    Llam x = Rls (List.range' 1 x) (fun d => (sqind d : ℝ) * Mert (x / d)) := by
  rw [Llam, Rls_ext _ (fun n => Rls (VonMangoldtGlobal.divisors n)
      (fun d => (sqind d : ℝ) * (mu (n / d) : ℝ))) (List.range' 1 x)]
  · rw [hyperbola_swap (fun d m => (sqind d : ℝ) * (mu m : ℝ)) x]
    refine Rls_ext _ _ _ fun d _ => ?_
    rw [Mert, Rls_scal]
  · intro n hn
    rw [List.mem_range'_1] at hn
    rw [lam_eq_sq_conv_mu n hn.1, dconv_as_div, IZR_sumf]
    refine Rls_ext _ _ _ fun d _ => ?_
    push_cast; rfl

/-- `L(x) = Σ_{e=1}^{⌊√x⌋} M(⌊x/e²⌋)`: `L_mertens` indexed by square roots. -/
theorem L_mertens_sqrt (x : ℕ) :
    Llam x = ∑ e ∈ Icc 1 (Nat.sqrt x), Mert (x / (e * e)) := by
  rw [L_mertens, Rls_seq]
  have h1 : ∀ d ∈ Icc 1 x, (sqind d : ℝ) * Mert (x / d)
      = if IsSquare d then Mert (x / d) else 0 := fun d _ => by
    by_cases hs : IsSquare d
    · rw [if_pos hs, sqind, if_pos ((is_sq_iff_isSquare d).2 hs)]; simp
    · rw [if_neg hs, sqind, if_neg (mt (is_sq_iff_isSquare d).1 hs)]; simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun e => e * e) (fun d => Nat.sqrt d) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_Icc, mem_filter] at he ⊢
    refine ⟨⟨Nat.mul_pos he.1 he.1 |>.le |> fun h => by nlinarith, ?_⟩, ⟨e, rfl⟩⟩
    exact (Nat.le_sqrt).1 he.2
  · intro d hd
    simp only [mem_Icc, mem_filter] at hd ⊢
    obtain ⟨⟨h1, h2⟩, r, rfl⟩ := hd
    rw [Nat.sqrt_eq]
    exact ⟨by nlinarith, Nat.le_sqrt.2 h2⟩
  · intro e _; simp [Nat.sqrt_eq]
  · intro d hd
    simp only [mem_filter] at hd
    obtain ⟨-, r, rfl⟩ := hd
    change Nat.sqrt (r * r) * Nat.sqrt (r * r) = r * r
    rw [Nat.sqrt_eq]
  · intro e _; rfl

end TDLean.Spectral.LiouvilleMobius
