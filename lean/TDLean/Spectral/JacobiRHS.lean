/-
  TDLean.Spectral.JacobiRHS

  ORACLE: spectral-theory/JacobiRHS.v

  WHAT THE ROCQ FILE PROVES. The right-hand side of Jacobi's two-squares formula, over `ℕ`/`ℤ`
  lists: `chi4` (the non-principal character mod 4, `ℤ`-valued) is completely multiplicative
  (`chi4_mul`); `Sfun n = ∑_{d ∣ n} chi4 d` equals `d1 n − d3 n` (`S_as_d1d3`); `Sfun` is
  multiplicative on coprime arguments (`S_mult`, via the divisor-product permutation
  `divisors_mul_perm`); its prime-power values `Sfun (2^k) = 1`, `Sfun (p^k) = k + 1` for
  `p ≡ 1`, `Sfun (p^k) = [k even]` for `p ≡ 3 (mod 4)`; and a `vm_compute` check
  `r₂(n) = 4·Sfun n` for `1 ≤ n ≤ 200` (`jacobi_upto`). The general identity is explicitly
  deferred in Rocq ("needs Z[i] unique factorisation"). The header also announces
  "`S(n) ≥ 0`, `S(n) > 0 ↔ q3even n`", which the Rocq file does not prove. All 34 Rocq results
  and the definitions `chi4`, `Sfun`, `d1`, `d3`, `jacobi_check` are ported.

  ADDED HERE: JACOBI'S TWO-SQUARES THEOREM, PROVED. `jacobi_two_squares`: for every `n ≥ 1`,
      `r₂(n) = 4 · ∑_{d ∣ n} χ₄(d)`        (`χ₄ = ZMod.χ₄`, mathlib's character mod 4),
  and the equivalent forms `r2_eq_four_mul_Sfun` (`= 4·Sfun n`), `jacobi_two_squares_d1d3`
  (`= 4(d₁(n) − d₃(n))`) and `r2_eq_jacobiCount` (`= R2Count.jacobiCount n`, the function that
  wave 9 only checked for `n ≤ 100`). Proof: strong induction on `n`, splitting off the full
  power of the least prime `p ∣ n`; the count of norm-`n` Gaussian integers obeys
  `cnt (p^k m) = Sfun (p^k) · cnt m` for `p ∤ m` (`GaussianPrimePowerCount.cnt_two_pow_mul`,
  `cnt_p1_pow_mul`, `cnt_p3_pow_mul`: ramified `1+i`, split `p = ππ̄`, inert `p`), `Sfun` is
  multiplicative (`S_mult`), and `cnt 1 = 4`. Consequences: `jacobi_upto` is now a corollary
  of the theorem, not a computation; `Sfun_nonneg` and `Sfun_pos_iff` (`Sfun n > 0 ↔ q3even n`)
  — the header's unproved claims — follow from it and `R2Count.r2_pos_char`.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime` (`Nat.prime_iff_prime_int`); `seq a b`
  is `List.range' a b` (`List.range (k+1)` when `a = 0`); `fold_right Z.add 0` is `List.sum`;
  `Permutation` is `List.Perm`; `list_prod` is `×ˢ`; `Nat.even k` is `Even k`;
  `Nat.divide`/`(_ | _)` is `∣`. `divisors` is wave 1's `Totient.divisors`.

  MATHLIB IDENTIFICATIONS. `chi4_eq_χ₄ : chi4 d = ZMod.χ₄ d`, so `chi4_mul` is `map_mul`;
  `Sfun_eq_sum : Sfun n = ∑ d ∈ n.divisors, χ₄ d`; `div_prime_pow` is `Nat.dvd_prime_pow`;
  `divisors_prime_pow` is `Nat.divisors_prime_pow`; `gcd_prod_l` is `Nat.Coprime.gcd_mul`.

  FINDINGS. All Rocq statements true as stated; nothing vacuous. `jacobi_rhs`'s last conjunct
  is a finite check, now subsumed by the general theorem. Axioms
  `[propext, Classical.choice, Quot.sound]` (Rocq: axiom-free).
-/
import TDLean.Spectral.GaussianPrimePowerCount
import TDLean.Spectral.Totient
import TDLean.Spectral.TwoSquaresFull
import TDLean.Spectral.PrimeFactorizationExists
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Nat.Factorization.Basic

namespace TDLean.Spectral.JacobiRHS

open TDLean.Spectral.Totient (divisors divisors_nodup mem_divisors dsum_eq_sum_divisors
  divisors_toFinset)
open TDLean.Spectral.R2Count (r2 jacobiCount)
open TDLean.Spectral.GaussianPrimePowerCount
open TDLean.Spectral.TwoSquaresFull (q3even prime_mod4)

/-! ## §1 `chi4` and the divisor sum -/

/-- ORACLE (definition): spectral-theory/JacobiRHS.v : chi4. -/
def chi4 (d : ℕ) : ℤ :=
  match d % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- ORACLE (definition): spectral-theory/JacobiRHS.v : Sfun. `∑_{d ∣ n} chi4 d`. -/
def Sfun (n : ℕ) : ℤ := ((divisors n).map chi4).sum

/-- ORACLE (definition): spectral-theory/JacobiRHS.v : d1. -/
def d1 (n : ℕ) : ℕ := ((divisors n).filter fun d => d % 4 == 1).length

/-- ORACLE (definition): spectral-theory/JacobiRHS.v : d3. -/
def d3 (n : ℕ) : ℕ := ((divisors n).filter fun d => d % 4 == 3).length

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_Zadd_perm. -/
theorem fold_Zadd_perm (l l' : List ℤ) (h : l.Perm l') : l.sum = l'.sum := h.sum_eq

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_mod. -/
theorem chi4_mod (d : ℕ) : chi4 (d % 4) = chi4 d := by
  simp only [chi4, Nat.mod_mod]

/-- **`chi4` is mathlib's `χ₄`.** -/
theorem chi4_eq_χ₄ (d : ℕ) : chi4 d = ZMod.χ₄ (d : ZMod 4) := by
  rw [ZMod.χ₄_nat_mod_four, chi4]
  have h := Nat.mod_lt d (by norm_num : 4 > 0)
  generalize d % 4 = r at h ⊢
  interval_cases r <;> decide

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_mul. `chi4` is completely multiplicative
(mathlib: `map_mul` for `ZMod.χ₄`). -/
theorem chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  rw [chi4_eq_χ₄, chi4_eq_χ₄, chi4_eq_χ₄, Nat.cast_mul, map_mul]

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_chi4_d1d3. -/
theorem fold_chi4_d1d3 (l : List ℕ) :
    (l.map chi4).sum = ((l.filter fun d => d % 4 == 1).length : ℤ) -
      ((l.filter fun d => d % 4 == 3).length : ℤ) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons, List.filter_cons]
    have h := Nat.mod_lt d (by norm_num : 4 > 0)
    rw [← chi4_mod]
    generalize d % 4 = r at h ⊢
    interval_cases r <;> simp [chi4] <;> ring

/-- ORACLE: spectral-theory/JacobiRHS.v : S_as_d1d3. `S(n) = d₁(n) − d₃(n)`. -/
theorem S_as_d1d3 (n : ℕ) : Sfun n = (d1 n : ℤ) - (d3 n : ℤ) := fold_chi4_d1d3 _

/-- ORACLE: spectral-theory/JacobiRHS.v : S_1. -/
theorem S_1 : Sfun 1 = 1 := by decide

/-- ORACLE: spectral-theory/JacobiRHS.v : in_divisors. -/
theorem in_divisors (n d : ℕ) : d ∈ divisors n ↔ (1 ≤ d ∧ d ≤ n) ∧ n % d = 0 := by
  simp only [divisors, List.mem_filter, List.mem_range', beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨d - 1, by omega, by omega⟩, h⟩

/-- **`Sfun n = ∑_{d ∣ n} χ₄(d)`.** -/
theorem Sfun_eq_sum (n : ℕ) : Sfun n = ∑ d ∈ n.divisors, (ZMod.χ₄ (d : ZMod 4) : ℤ) := by
  rw [Sfun, dsum_eq_sum_divisors]
  exact Finset.sum_congr rfl fun d _ => chi4_eq_χ₄ d

/-! ## §2 Divisibility bridges and divisors of a prime power -/

/-- ORACLE: spectral-theory/JacobiRHS.v : natdiv_Z. -/
theorem natdiv_Z (a b : ℕ) (h : a ∣ b) : (a : ℤ) ∣ b := Int.natCast_dvd_natCast.2 h

/-- ORACLE: spectral-theory/JacobiRHS.v : Zdiv_nat. -/
theorem Zdiv_nat (a b : ℕ) (h : (a : ℤ) ∣ b) : a ∣ b := Int.natCast_dvd_natCast.1 h

/-- ORACLE: spectral-theory/JacobiRHS.v : nat_prime_divisors. -/
theorem nat_prime_divisors (p e : ℕ) (hp : p.Prime) (he : e ∣ p) : e = 1 ∨ e = p :=
  (Nat.dvd_prime hp).1 he

/-- ORACLE: spectral-theory/JacobiRHS.v : div_prime_pow. (mathlib: `Nat.dvd_prime_pow`.) -/
theorem div_prime_pow (p k d : ℕ) (hp : p.Prime) (hd : d ∣ p ^ k) :
    ∃ j, j ≤ k ∧ d = p ^ j :=
  (Nat.dvd_prime_pow hp).1 hd

/-- ORACLE: spectral-theory/JacobiRHS.v : divisors_prime_pow. -/
theorem divisors_prime_pow (p k : ℕ) (hp : p.Prime) :
    (divisors (p ^ k)).Perm ((List.range (k + 1)).map fun j => p ^ j) := by
  classical
  have hinj : Function.Injective fun j => p ^ j := Nat.pow_right_injective hp.two_le
  refine (List.perm_ext_iff_of_nodup (divisors_nodup _) (List.nodup_range.map hinj)).2 ?_
  intro d
  rw [← List.mem_toFinset, divisors_toFinset, Nat.mem_divisors, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero _ hp.ne_zero⟩

/-! ## §3 Prime-power values of `Sfun` -/

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_add_snoc. -/
theorem fold_add_snoc (l : List ℤ) (x : ℤ) : (l ++ [x]).sum = l.sum + x := by simp

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_map_snoc. -/
theorem fold_map_snoc (f : ℕ → ℤ) (l : List ℕ) (x : ℕ) :
    ((l ++ [x]).map f).sum = (l.map f).sum + f x := by simp

/-- ORACLE: spectral-theory/JacobiRHS.v : Sfun_ppow_eq. -/
theorem Sfun_ppow_eq (p k : ℕ) (hp : p.Prime) :
    Sfun (p ^ k) = ((List.range (k + 1)).map fun j => chi4 (p ^ j)).sum := by
  rw [Sfun, ((divisors_prime_pow p k hp).map chi4).sum_eq, List.map_map]; rfl

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_ppow_step. -/
theorem chi4_ppow_step (p j : ℕ) : chi4 (p ^ (j + 1)) = chi4 p * chi4 (p ^ j) := by
  rw [pow_succ', chi4_mul]

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_ppow_1. -/
theorem chi4_ppow_1 (p : ℕ) (h : chi4 p = 1) (j : ℕ) : chi4 (p ^ j) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chi4_ppow_step, h, ih, mul_one]

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_ones. -/
theorem fold_ones (l : List ℕ) : (l.map fun _ => (1 : ℤ)).sum = l.length := by simp

/-- ORACLE: spectral-theory/JacobiRHS.v : S_prime_pow_1. `S(p^k) = k + 1`, `p ≡ 1 (mod 4)`. -/
theorem S_prime_pow_1 (p k : ℕ) (hp : p.Prime) (hm : p % 4 = 1) :
    Sfun (p ^ k) = ((k + 1 : ℕ) : ℤ) := by
  have hc : chi4 p = 1 := by rw [← chi4_mod, hm]; rfl
  rw [Sfun_ppow_eq p k hp, List.map_congr_left (fun j _ => chi4_ppow_1 p hc j), fold_ones,
    List.length_range]

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_2pow_pos. -/
theorem chi4_2pow_pos (j : ℕ) : chi4 (2 ^ (j + 1)) = 0 := by
  rw [chi4_ppow_step]; simp [chi4]

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_all_zero. -/
theorem fold_all_zero (f : ℕ → ℤ) (l : List ℕ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left h]; simp

/-- ORACLE: spectral-theory/JacobiRHS.v : S_prime_pow_2. `S(2^k) = 1`. -/
theorem S_prime_pow_2 (k : ℕ) : Sfun (2 ^ k) = 1 := by
  rw [Sfun_ppow_eq 2 k Nat.prime_two, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    fold_all_zero]
  · rfl
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact chi4_2pow_pos j

/-- ORACLE: spectral-theory/JacobiRHS.v : chi4_ppow_3. -/
theorem chi4_ppow_3 (p : ℕ) (h : chi4 p = -1) (j : ℕ) :
    chi4 (p ^ j) = if Even j then 1 else -1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chi4_ppow_step, h, ih]
    by_cases hj : Even j
    · simp [hj, Nat.even_add_one]
    · simp [hj, Nat.even_add_one]

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_alt. -/
theorem fold_alt (k : ℕ) :
    ((List.range (k + 1)).map fun j => if Even j then (1 : ℤ) else -1).sum =
      if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, fold_map_snoc, ih]
    by_cases hk : Even k
    · simp [hk, Nat.even_add_one]
    · simp [hk, Nat.even_add_one]

/-- ORACLE: spectral-theory/JacobiRHS.v : S_prime_pow_3. `S(p^k) = [k even]`, `p ≡ 3 (4)`. -/
theorem S_prime_pow_3 (p k : ℕ) (hp : p.Prime) (hm : p % 4 = 3) :
    Sfun (p ^ k) = if Even k then 1 else 0 := by
  have hc : chi4 p = -1 := by rw [← chi4_mod, hm]; rfl
  rw [Sfun_ppow_eq p k hp, List.map_congr_left (fun j _ => chi4_ppow_3 p hc j), fold_alt]

/-! ## §3b `Sfun` is multiplicative on coprimes -/

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_Zadd_app. -/
theorem fold_Zadd_app (l1 l2 : List ℤ) : (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_map_scale. -/
theorem fold_map_scale (f : ℕ → ℤ) (c : ℤ) (l : List ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- ORACLE: spectral-theory/JacobiRHS.v : fold_prod_mul. -/
theorem fold_prod_mul (f g : ℕ → ℤ) (l1 l2 : List ℕ) :
    ((l1 ×ˢ l2).map fun ab => f ab.1 * g ab.2).sum = (l1.map f).sum * (l2.map g).sum := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    rw [List.product_cons, List.map_append, List.sum_append, ih, List.map_map,
      List.map_cons, List.sum_cons, add_mul]
    congr 1
    exact fold_map_scale g (f a) l2

/-- ORACLE: spectral-theory/JacobiRHS.v : gcd_prod_l. (mathlib: `Nat.Coprime.gcd_mul`.) -/
theorem gcd_prod_l (m n a b : ℕ) (hco : Nat.gcd m n = 1) (ham : a ∣ m) (hbn : b ∣ n) :
    Nat.gcd (a * b) m = a := by
  have hab : Nat.Coprime a b :=
    Nat.Coprime.of_dvd ham hbn hco
  have hbm : Nat.Coprime m b := (Nat.Coprime.coprime_dvd_right hbn hco)
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul m hab, hbm, mul_one, Nat.gcd_eq_right ham]

/-- ORACLE: spectral-theory/JacobiRHS.v : in_divisors_mul. -/
theorem in_divisors_mul (m n d : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    d ∈ divisors (m * n) ↔ ∃ a b, a ∈ divisors m ∧ b ∈ divisors n ∧ d = a * b := by
  simp only [mem_divisors]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 h
    exact ⟨a, b, ⟨ha, by omega⟩, ⟨hb, by omega⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, -⟩, ⟨hb, -⟩, rfl⟩
    exact ⟨Nat.mul_dvd_mul ha hb, by positivity⟩

/-- ORACLE: spectral-theory/JacobiRHS.v : divisors_mul_perm. -/
theorem divisors_mul_perm (m n : ℕ) (hco : Nat.gcd m n = 1) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (divisors (m * n)).Perm ((divisors m ×ˢ divisors n).map fun ab => ab.1 * ab.2) := by
  classical
  have hnd : ((divisors m ×ˢ divisors n).map fun ab => ab.1 * ab.2).Nodup := by
    refine ((divisors_nodup m).product (divisors_nodup n)).map_on ?_
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' (e : a * b = a' * b')
    rw [List.mem_product, mem_divisors, mem_divisors] at hab hab'
    have ha : a = a' := by
      rw [← gcd_prod_l m n a b hco hab.1.1 hab.2.1, e, gcd_prod_l m n a' b' hco hab'.1.1 hab'.2.1]
    subst ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hab.1.1 (by omega)
    rw [Nat.mul_left_cancel ha0 e]
  refine (List.perm_ext_iff_of_nodup (divisors_nodup _) hnd).2 fun d => ?_
  rw [in_divisors_mul m n d hm hn, List.mem_map]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨a, b, (List.mem_product.1 hab).1, (List.mem_product.1 hab).2, rfl⟩

/-- ORACLE: spectral-theory/JacobiRHS.v : S_mult. `Sfun` is multiplicative on coprimes. -/
theorem S_mult (m n : ℕ) (hco : Nat.gcd m n = 1) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Sfun (m * n) = Sfun m * Sfun n := by
  rw [Sfun, ((divisors_mul_perm m n hco hm hn).map chi4).sum_eq, List.map_map]
  rw [show (chi4 ∘ fun ab : ℕ × ℕ => ab.1 * ab.2) = fun ab => chi4 (ab.1 * ab.2) from rfl]
  rw [List.map_congr_left (g := fun ab : ℕ × ℕ => chi4 ab.1 * chi4 ab.2)
    (fun ab _ => chi4_mul ab.1 ab.2)]
  exact fold_prod_mul chi4 chi4 _ _

/-! ## §4 Jacobi's two-squares theorem (added: the general identity) -/

/-- `cnt n = 4·Sfun n` for `n ≥ 1`: the number of Gaussian integers of norm `n`. -/
theorem cnt_eq_four_mul_Sfun (n : ℕ) (hn : 0 < n) : (cnt n : ℤ) = 4 * Sfun n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [cnt_one, S_1]; norm_num
  have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) n.minFac
    hp.ne_one
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hnm; omega
    · exact h0
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, one_mul] at hnm
      exact absurd (hnm ▸ Nat.minFac_dvd n) hm
    · exact h0
  have hlt : m < n := by
    rw [hnm]
    have : 1 < n.minFac ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
    nlinarith
  have ihm := ih m hlt hm0
  have hcop : Nat.gcd (n.minFac ^ k) m = 1 :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, S_mult _ _ hcop (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.ne_zero)) hm0]
  rcases prime_mod4 _ hp with h2 | h1 | h3
  · rw [h2, cnt_two_pow_mul, S_prime_pow_2, ihm, one_mul]
  · rw [cnt_p1_pow_mul _ hp h1 m hm, S_prime_pow_1 _ k hp h1, Nat.cast_mul, ihm]; ring
  · rw [cnt_p3_pow_mul _ hp h3 m hm, S_prime_pow_3 _ k hp h3]
    split_ifs <;> simp [ihm]

/-- **`r₂(n) = 4·Sfun n` for every `n ≥ 1`.** -/
theorem r2_eq_four_mul_Sfun (n : ℕ) (hn : 0 < n) : (r2 n : ℤ) = 4 * Sfun n := by
  rw [r2_eq_cnt]; exact cnt_eq_four_mul_Sfun n hn

/-- **Jacobi's two-squares theorem.** For every `n ≥ 1`, the number of `(a, b) ∈ ℤ²` with
`a² + b² = n` is `4 ∑_{d ∣ n} χ₄(d)`. -/
theorem jacobi_two_squares (n : ℕ) (hn : 0 < n) :
    (Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = n} : ℤ) =
      4 * ∑ d ∈ n.divisors, (ZMod.χ₄ (d : ZMod 4) : ℤ) := by
  rw [← R2Count.r2_eq_card, r2_eq_four_mul_Sfun n hn, Sfun_eq_sum]

/-- Jacobi's formula in the form `r₂(n) = 4(d₁(n) − d₃(n))`. -/
theorem jacobi_two_squares_d1d3 (n : ℕ) (hn : 0 < n) :
    (r2 n : ℤ) = 4 * ((d1 n : ℤ) - d3 n) := by
  rw [r2_eq_four_mul_Sfun n hn, S_as_d1d3]

/-- `Sfun n = d₁(n) − d₃(n)` with `Finset` divisor counts. -/
theorem Sfun_eq_card_sub (n : ℕ) :
    Sfun n = ((n.divisors.filter (· % 4 = 1)).card : ℤ) -
      ((n.divisors.filter (· % 4 = 3)).card : ℤ) := by
  rw [Sfun, dsum_eq_sum_divisors, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← chi4_mod]
  have h := Nat.mod_lt d (by norm_num : 4 > 0)
  generalize d % 4 = r at h ⊢
  interval_cases r <;> simp [chi4]

/-- Wave 9's `R2Count.jacobiCount` (checked there for `n ≤ 100`) is `r₂` for every `n ≥ 1`. -/
theorem r2_eq_jacobiCount (n : ℕ) (hn : 0 < n) : (r2 n : ℤ) = jacobiCount n := by
  rw [r2_eq_four_mul_Sfun n hn, Sfun_eq_card_sub, jacobiCount]

/-- The header's claim `S(n) ≥ 0` (not proved in Rocq), from Jacobi. -/
theorem Sfun_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ Sfun n := by
  have := r2_eq_four_mul_Sfun n hn
  omega

/-- The header's claim `S(n) > 0 ↔ q3even n` (not proved in Rocq), from Jacobi and
`R2Count.r2_pos_char`. -/
theorem Sfun_pos_iff (n : ℕ) (hn : 0 < n) : 0 < Sfun n ↔ q3even n := by
  rw [← R2Count.r2_pos_char n (by exact_mod_cast hn)]
  have := r2_eq_four_mul_Sfun n hn
  omega

/-! ## §5 The finite check and the master statement -/

/-- ORACLE (definition): spectral-theory/JacobiRHS.v : jacobi_check. -/
def jacobi_check (N : ℕ) : Bool :=
  (List.range' 1 N).all fun n => decide ((r2 n : ℤ) = 4 * Sfun n)

/-- `jacobi_check N = true` for every `N`: a corollary of `r2_eq_four_mul_Sfun`. -/
theorem jacobi_check_all (N : ℕ) : jacobi_check N = true := by
  rw [jacobi_check, List.all_eq_true]
  intro n hn
  rw [List.mem_range'_1] at hn
  exact decide_eq_true (r2_eq_four_mul_Sfun n (by omega))

/-- ORACLE: spectral-theory/JacobiRHS.v : jacobi_upto. (Rocq: `vm_compute`; here a corollary
of the general theorem.) -/
theorem jacobi_upto : jacobi_check 200 = true := jacobi_check_all 200

/-- ORACLE: spectral-theory/JacobiRHS.v : jacobi_rhs. -/
theorem jacobi_rhs :
    (∀ m n, chi4 (m * n) = chi4 m * chi4 n) ∧
    (∀ n, Sfun n = (d1 n : ℤ) - (d3 n : ℤ)) ∧
    Sfun 1 = 1 ∧
    (∀ m n, Nat.gcd m n = 1 → 1 ≤ m → 1 ≤ n → Sfun (m * n) = Sfun m * Sfun n) ∧
    (∀ k, Sfun (2 ^ k) = 1) ∧
    (∀ p k, p.Prime → p % 4 = 1 → Sfun (p ^ k) = ((k + 1 : ℕ) : ℤ)) ∧
    (∀ p k, p.Prime → p % 4 = 3 → Sfun (p ^ k) = if Even k then 1 else 0) ∧
    jacobi_check 200 = true :=
  ⟨chi4_mul, S_as_d1d3, S_1, S_mult, S_prime_pow_2, S_prime_pow_1, S_prime_pow_3, jacobi_upto⟩

end TDLean.Spectral.JacobiRHS
