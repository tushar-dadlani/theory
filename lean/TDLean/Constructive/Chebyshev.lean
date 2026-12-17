/-
  TDLean.Constructive.Chebyshev -- the Chebyshev bound `θ(N) = Σ_{p ≤ N} log p ≤ 4N`.

  * Own binomials by Pascal's rule (`bin`), with `bin (a+b) a · a! · b! = (a+b)!`
    (`bin_mul_fact`, by recursion on `(a, b)`), `bin n k ≤ 2ⁿ`, `bin n k ≥ 1` for `k ≤ n`.
  * Euclid for primes via `gcd` (`prime_dvd_mul`); a prime `p > k` does not divide `k!`.
  * **Primes in a dyadic block** (`prodP_dvd_bin`): `Π_{n < p ≤ 2n} p ∣ bin (2n) n`, so
    `Π_{n < p ≤ 2n} p ≤ 4ⁿ` (`prodP_le`).
  * `θ(N) = Σ_{p ≤ N} log p` (`R.theta`): `θ(2n) − θ(n) = log Π_{n<p≤2n} p ≤ n log 4`
    (`R.theta_double`), so `θ(2ᵏ) ≤ 2ᵏ log 4` and, with `N ≤ 2ᵏ ≤ 2N`, **`θ(N) ≤ 2N log 4 ≤ 4N`**
    (`R.theta_le`, `R.chebyshev`), using `log 4 ≤ 2` (`e² ≥ 4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaNear
import TDLean.Core.Ring

namespace TDLean.Constructive

/-! ## Factorials and binomials -/

/-- `n!`. -/
def nfact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * nfact n

theorem nfact_succ (n : Nat) : nfact (n + 1) = (n + 1) * nfact n := rfl

theorem nfact_pos : ∀ n, 0 < nfact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (nfact_pos n)

/-- `0 < p ≤ m` gives `p ∣ m!`. -/
theorem dvd_nfact {p : Nat} (hp : 0 < p) : ∀ m, p ≤ m → p ∣ nfact m
  | 0, h => by omega
  | m + 1, h => by
    rw [nfact_succ]
    cases Nat.lt_or_ge p (m + 1) with
    | inl hl => exact Nat.dvd_mul_left_of_dvd (dvd_nfact hp m (by omega)) _
    | inr hg => have : p = m + 1 := by omega
                rw [this]; exact Nat.dvd_mul_right _ _

/-- Pascal's binomial. -/
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => bin n k + bin n (k + 1)

theorem bin_zero_right (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

theorem bin_lt (n : Nat) : ∀ k, n < k → bin n k = 0 := by
  induction n with
  | zero => intro k hk; cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => intro k hk; cases k with
    | zero => omega
    | succ k => change bin n k + bin n (k + 1) = 0; rw [ih k (by omega), ih (k + 1) (by omega)]

theorem bin_self : ∀ n, bin n n = 1
  | 0 => rfl
  | n + 1 => by
    change bin n n + bin n (n + 1) = 1; rw [bin_self n, bin_lt n (n + 1) (by omega)]

theorem bin_le_two_pow : ∀ n k, bin n k ≤ 2 ^ n
  | 0, 0 => Nat.le_refl _
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, 0 => by rw [bin_zero_right]; exact Nat.one_le_two_pow
  | n + 1, k + 1 => by
    change bin n k + bin n (k + 1) ≤ 2 ^ (n + 1)
    have h1 := bin_le_two_pow n k
    have h2 := bin_le_two_pow n (k + 1)
    rw [Nat.pow_succ]; omega

theorem bin_pos : ∀ n k, k ≤ n → 1 ≤ bin n k
  | _, 0, _ => by rw [bin_zero_right]
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    change 1 ≤ bin n k + bin n (k + 1)
    have := bin_pos n k (by omega); omega

/-- **`bin (a+b) a · a! · b! = (a+b)!`.** -/
theorem bin_mul_fact : ∀ a b, bin (a + b) a * nfact a * nfact b =
    nfact (a + b)
  | 0, b => by rw [bin_zero_right, Nat.zero_add]; change 1 * 1 * nfact b = nfact b; omega
  | a + 1, 0 => by rw [Nat.add_zero, bin_self]; change 1 * nfact (a + 1) * 1 = nfact (a + 1); omega
  | a + 1, b + 1 => by
    have h1 := bin_mul_fact a (b + 1)
    have h2 := bin_mul_fact (a + 1) b
    have e1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    have e2 : a + (b + 1) = a + b + 1 := by omega
    have e3 : a + 1 + b = a + b + 1 := by omega
    rw [e2] at h1; rw [e3] at h2; rw [e1]
    change (bin (a + b + 1) a + bin (a + b + 1) (a + 1)) * nfact (a + 1) *
      nfact (b + 1) = nfact (a + b + 1 + 1)
    rw [nfact_succ (a + b + 1)]
    calc (bin (a + b + 1) a + bin (a + b + 1) (a + 1)) * nfact (a + 1) * nfact (b + 1)
        = (a + 1) * (bin (a + b + 1) a * nfact a * nfact (b + 1)) +
          (b + 1) * (bin (a + b + 1) (a + 1) * nfact (a + 1) * nfact b) := by
          rw [nfact_succ a, nfact_succ b]; iring
      _ = (a + 1) * nfact (a + b + 1) + (b + 1) * nfact (a + b + 1) := by rw [h1, h2]
      _ = (a + b + 1 + 1) * nfact (a + b + 1) := by iring

/-! ## Euclid for primes -/

/-- **Euclid**: a prime dividing `a b` divides `a` or `b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : isPrimeB p = true) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hp' := (isPrimeB_iff p).1 hp
  cases Nat.decEq (Nat.gcd p a) p with
  | isTrue e => exact Or.inl (e ▸ Nat.gcd_dvd_right p a)
  | isFalse e =>
    have g1 := Nat.gcd_dvd_left p a
    have gpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left _ (by omega)
    have gle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by omega) g1
    have hg : Nat.gcd p a = 1 := by
      cases Nat.decEq (Nat.gcd p a) 1 with
      | isTrue e1 => exact e1
      | isFalse e1 => exact absurd g1 (hp'.2 _ (by omega) (by omega))
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hg h)

/-- A prime `p > k` does not divide `k!`. -/
theorem prime_not_dvd_fact {p : Nat} (hp : isPrimeB p = true) : ∀ k, k < p →
    ¬ p ∣ nfact k
  | 0, _ => fun h => by
    change p ∣ 1 at h
    have := Nat.le_of_dvd Nat.one_pos h; have := ((isPrimeB_iff p).1 hp).1; omega
  | k + 1, hk => fun h => by
    rw [nfact_succ] at h
    cases prime_dvd_mul hp h with
    | inl h1 => have := Nat.le_of_dvd (by omega) h1; omega
    | inr h1 => exact prime_not_dvd_fact hp k (by omega) h1

/-- **A prime in `(n, 2n]` divides `bin (2n) n`.** -/
theorem prime_dvd_bin {p n : Nat} (hp : isPrimeB p = true) (h1 : n < p) (h2 : p ≤ n + n) :
    p ∣ bin (n + n) n := by
  have hf : p ∣ nfact (n + n) := dvd_nfact (by omega) _ h2
  rw [← bin_mul_fact n n] at hf
  cases prime_dvd_mul hp hf with
  | inl h =>
    cases prime_dvd_mul hp h with
    | inl h' => exact h'
    | inr h' => exact absurd h' (prime_not_dvd_fact hp n h1)
  | inr h => exact absurd h (prime_not_dvd_fact hp n h1)

/-! ## The product of the primes in a block -/

/-- `Π_{k < i} [n+k+1 prime] (n+k+1)`. -/
def prodP (n : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => prodP n i * cond (isPrimeB (n + i + 1)) (n + i + 1) 1

theorem prodP_pos (n : Nat) : ∀ i, 0 < prodP n i
  | 0 => Nat.one_pos
  | i + 1 => by
    change 0 < prodP n i * cond (isPrimeB (n + i + 1)) (n + i + 1) 1
    cases isPrimeB (n + i + 1)
    · exact Nat.mul_pos (prodP_pos n i) Nat.one_pos
    · exact Nat.mul_pos (prodP_pos n i) (Nat.succ_pos _)

/-- A prime `q` beyond the block does not divide its product. -/
theorem prodP_not_dvd {q n : Nat} (hq : isPrimeB q = true) : ∀ i, n + i < q → ¬ q ∣ prodP n i
  | 0, _ => fun h => by
    change q ∣ 1 at h
    have := Nat.le_of_dvd Nat.one_pos h; have := ((isPrimeB_iff q).1 hq).1; omega
  | i + 1, hi => fun h => by
    cases prime_dvd_mul hq h with
    | inl h1 => exact prodP_not_dvd hq i (by omega) h1
    | inr h1 =>
      cases e : isPrimeB (n + i + 1) with
      | false =>
        rw [e] at h1; change q ∣ 1 at h1; have := Nat.le_of_dvd Nat.one_pos h1
        have := ((isPrimeB_iff q).1 hq).1; omega
      | true =>
        rw [e] at h1; change q ∣ n + i + 1 at h1; have := Nat.le_of_dvd (by omega) h1; omega

theorem coprime_of_prime {q m : Nat} (hq : isPrimeB q = true) (h : ¬ q ∣ m) : Nat.Coprime m q := by
  have hq' := (isPrimeB_iff q).1 hq
  have g1 := Nat.gcd_dvd_right m q
  have gpos : 0 < Nat.gcd m q := Nat.gcd_pos_of_pos_right _ (by omega)
  have gle : Nat.gcd m q ≤ q := Nat.le_of_dvd (by omega) g1
  cases Nat.decEq (Nat.gcd m q) 1 with
  | isTrue e => exact e
  | isFalse e =>
    cases Nat.lt_or_ge (Nat.gcd m q) q with
    | inl hl => exact absurd g1 (hq'.2 _ hl (by omega))
    | inr hg =>
      have : Nat.gcd m q = q := by omega
      exact absurd (this ▸ Nat.gcd_dvd_left m q) h

/-- **`Π_{n < p ≤ 2n} p ∣ bin (2n) n`.** -/
theorem prodP_dvd_bin (n : Nat) : ∀ i, i ≤ n → prodP n i ∣ bin (n + n) n
  | 0, _ => Nat.one_dvd _
  | i + 1, hi => by
    change prodP n i * cond (isPrimeB (n + i + 1)) (n + i + 1) 1 ∣ bin (n + n) n
    cases e : isPrimeB (n + i + 1) with
    | false => simp only [cond, Nat.mul_one]; exact prodP_dvd_bin n i (by omega)
    | true =>
      simp only [cond]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_of_prime e (prodP_not_dvd e i (by omega)))
        (prodP_dvd_bin n i (by omega)) (prime_dvd_bin e (by omega) (by omega))

/-- **`Π_{n < p ≤ 2n} p ≤ 4ⁿ`.** -/
theorem prodP_le (n : Nat) : prodP n n ≤ 4 ^ n := by
  have h := Nat.le_of_dvd (bin_pos (n + n) n (by omega)) (prodP_dvd_bin n n (Nat.le_refl n))
  have h2 := bin_le_two_pow (n + n) n
  have e : (2 : Nat) ^ (n + n) = 4 ^ n := by
    rw [show n + n = 2 * n by omega, Nat.pow_mul]
  omega

open Q

/-! ## `log` of natural numbers -/

/-- `log x`, for `x ≥ 1`. -/
def R.lg (x : Nat) : R := R.lnat (x - 1)

theorem R.lg_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    R.Eqv (R.lg (a * b)) (R.lg a + R.lg b) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : (a' + 1) * (b' + 1) - 1 = a' + b' + a' * b' := by
    rw [show (a' + 1) * (b' + 1) = a' + b' + a' * b' + 1 by iring]; rfl
  unfold R.lg; rw [e]; exact R.eqv_symm (R.lnat_add a' b')

theorem R.lg_one : R.Eqv (R.lg 1) (R.ofQ 0) := R.lnat_zero

theorem R.lg_le {a b : Nat} (h : a ≤ b) : R.Le (R.lg a) (R.lg b) := R.lnat_le (by omega)

theorem R.lg_nonneg (a : Nat) : R.Le (R.ofQ 0) (R.lg a) := R.lnat_nonneg _

theorem R.lg_pow4 : ∀ n, R.Eqv (R.lg (4 ^ n)) (R.ofQ (mq n) * R.lg 4)
  | 0 => R.eqv_trans R.lg_one (RE.eqv [R.lg 4] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; simp)
  | n + 1 => by
    rw [Nat.pow_succ]
    refine R.eqv_trans (R.lg_mul (Nat.one_le_pow _ _ (by decide)) (by decide)) (R.eqv_trans
      (R.add_respects (R.lg_pow4 n) (R.eqv_refl _)) ?_)
    exact RE.eqv [R.lg 4] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0))
      (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring)

/-- **`log 4 ≤ 2`**, from `e ≥ 2`. -/
theorem R.lg4_le : R.Le (R.lg 4) (R.ofQ 2) := by
  have he : R.Le (R.ofQ 1 + R.ofQ 1) (R.exp (R.ofQ 1)) :=
    R.one_add_le_exp (R.ofQ_le (by unfold Q.Le; decide))
  have h2 : R.Le (R.ofQ (mq 4)) (R.exp (R.ofQ 2)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq 4)) (e2 := .mul (.add (.const 1)
      (.const 1)) (.add (.const 1) (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide) (R.le_trans (R.mul_le_mul_nonneg he
          (R.ofQ_le (by unfold Q.Le; decide) |> fun h => R.le_of_le_of_eqv h (RE.eqv []
            (e1 := .const 2) (e2 := .add (.const 1) (.const 1)) fun v => by
              simp only [RE.ev]; unfold Q.Eqv; decide)))
          (R.mul_le_mul_left' (R.exp_nonneg _) he)))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv []
        (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))))
  exact R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat 3) h2)

/-! ## `θ(N) = Σ_{p ≤ N} log p` -/

/-- **`θ(N) = Σ_{p ≤ N} log p`.** -/
def R.theta : Nat → R
  | 0 => R.ofQ 0
  | N + 1 => R.theta N + cond (isPrimeB (N + 1)) (R.lnat N) (R.ofQ 0)

theorem R.theta_term_nonneg (N : Nat) :
    R.Le (R.ofQ 0) (cond (isPrimeB (N + 1)) (R.lnat N) (R.ofQ 0)) := by
  cases isPrimeB (N + 1)
  · exact R.le_refl _
  · exact R.lnat_nonneg N

theorem R.theta_mono (N : Nat) : ∀ d, R.Le (R.theta N) (R.theta (N + d))
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (R.theta_mono N d) (R.le_of_eqv_of_le (RE.eqv [R.theta (N + d)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_le_add (R.le_refl _) (R.theta_term_nonneg (N + d))))

/-- `θ(n + i) = θ(n) + log Π_{n < p ≤ n+i} p`. -/
theorem R.theta_shift (n : Nat) : ∀ i, R.Eqv (R.theta (n + i)) (R.theta n + R.lg (prodP n i))
  | 0 => R.eqv_trans (RE.eqv [R.theta n] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_respects (R.eqv_refl _) (R.eqv_symm R.lg_one))
  | i + 1 => by
    have ih := R.theta_shift n i
    have hP := prodP_pos n i
    change R.Eqv (R.theta (n + i) + cond (isPrimeB (n + i + 1)) (R.lnat (n + i)) (R.ofQ 0))
      (R.theta n + R.lg (prodP n i * cond (isPrimeB (n + i + 1)) (n + i + 1) 1))
    cases e : isPrimeB (n + i + 1) with
    | false =>
      simp only [cond, Nat.mul_one]
      exact R.eqv_trans (R.add_respects ih (R.eqv_refl _)) (RE.eqv [R.theta n, R.lg (prodP n i)]
        (e1 := .add (.add (.var 0) (.var 1)) (.const 0)) (e2 := .add (.var 0) (.var 1))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    | true =>
      simp only [cond]
      refine R.eqv_trans (R.add_respects ih (R.eqv_refl _)) (R.eqv_trans ?_
        (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.lg_mul hP (by omega)))))
      exact RE.eqv [R.theta n, R.lg (prodP n i), R.lnat (n + i)]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring

/-- **`θ(2n) ≤ θ(n) + n log 4`.** -/
theorem R.theta_double (n : Nat) :
    R.Le (R.theta (n + n)) (R.theta n + R.ofQ (mq n) * R.lg 4) :=
  R.le_of_eqv_of_le (R.theta_shift n n) (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv
    (R.lg_le (prodP_le n)) (R.lg_pow4 n)))

/-- **`θ(2ᵏ) ≤ 2ᵏ log 4`.** -/
theorem R.theta_pow2 : ∀ k, R.Le (R.theta (2 ^ k)) (R.ofQ (mq (2 ^ k)) * R.lg 4)
  | 0 => by
    have hp : isPrimeB 1 = false := by decide
    change R.Le (R.theta 0 + cond (isPrimeB (0 + 1)) (R.lnat 0) (R.ofQ 0)) _
    rw [hp]
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.lg_nonneg 4))
  | k + 1 => by
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega]
    refine R.le_trans (R.theta_double (2 ^ k)) (R.le_trans (R.add_le_add (R.theta_pow2 k)
      (R.le_refl _)) (R.le_of_eqv ?_))
    exact RE.eqv [R.lg 4] (e1 := .add (.mul (.const (mq (2 ^ k))) (.var 0))
      (.mul (.const (mq (2 ^ k))) (.var 0)))
      (e2 := .mul (.const (mq (2 ^ k + 2 ^ k))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize 2 ^ k = P
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring)

/-- **The Chebyshev bound**: `θ(N) ≤ 2N log 4`. -/
theorem R.theta_le (N : Nat) : R.Le (R.theta N) (R.ofQ (mq (2 * N)) * R.lg 4) := by
  cases Nat.eq_zero_or_pos N with
  | inl h =>
    subst h
    exact R.le_of_eqv_of_le (RE.eqv [R.lg 4] (e1 := .const 0) (e2 := .mul (.const (mq (2 * 0)))
      (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; simp) (R.le_refl _)
  | inr h =>
    have h1 := Nat.lt_log2_self (n := N)
    have h2 := Nat.log2_self_le (n := N) (by omega)
    have h3 : 2 ^ (Nat.log2 N + 1) ≤ 2 * N := by rw [Nat.pow_succ]; omega
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ (Nat.log2 N + 1) = N + d := ⟨2 ^ (Nat.log2 N + 1) - N, by omega⟩
    refine R.le_trans (R.theta_mono N d) (R.le_trans (hd ▸ R.theta_pow2 (Nat.log2 N + 1))
      (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h3))) (R.lg_nonneg 4)))

/-- **The Chebyshev bound, numerically**: `θ(N) ≤ 4N`. -/
theorem R.chebyshev (N : Nat) : R.Le (R.theta N) (R.ofQ (mq (4 * N))) :=
  R.le_trans (R.theta_le N) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    R.lg4_le) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * N))) (.const 2))
      (e2 := .const (mq (4 * N))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring))))

end TDLean.Constructive
