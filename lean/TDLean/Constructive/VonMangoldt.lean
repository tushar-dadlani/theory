/-
  TDLean.Constructive.VonMangoldt -- the von Mangoldt function and `Σ_{d ∣ n} Λ(d) = log n`
  (path B towards `−ζ'/ζ`, by Dirichlet convolution).

  * Finite sums `nsum` (in `Nat`) and `R.fsum` (in `R`), with congruence, additivity, zero tails,
    single nonzero terms and the swap of a double sum — all by induction, no `Finset`.
  * **`Λ(d) = Σ_{p ≤ d prime} log p · #{k : p^{k+1} = d}`** (`R.vonM`): a sum, so no prime has to be
    chosen; it is `log p` on `d = p^{k+1}` and `0` elsewhere.
  * **`v_p(n) = #{k < n : p^{k+1} ∣ n}`** (`vp`), with `v_q(qm) = v_q(m) + 1` by the telescoping
    `[q^{k+1} ∣ qm] = [q^k ∣ m]` (`vp_self`), and `v_p(qm) = v_p(m)` for primes `p ≠ q` by
    coprimality (`vp_other`).
  * **`Σ_{p ≤ n} v_p(n) log p = log n`** (`R.vsum_log`), by strong induction on `n`, splitting off a
    prime factor whose existence is a `Prop` (`exists_prime_dvd`), so nothing is chosen.
  * **`Σ_{d ∣ n} Λ(d) = log n`** (`R.vonM_divisor_sum`), by swapping the sum over `d` with the sum
    over `p` and collapsing `d = p^{k+1}`. Consequences: `0 ≤ Λ(n) ≤ log n` (`R.vonM_nonneg`,
    `R.vonM_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Chebyshev
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings, with numerals and `mq`. -/
macro "qringc" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-! ## Finite sums in `Nat` -/

/-- `[b]` as a natural number. -/
def ind (b : Bool) : Nat := cond b 1 0

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide

/-- `Σ_{i < n} f i` in `Nat`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n

theorem nsum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    ∀ m, m ≤ n → nsum f m = nsum g m
  | 0, _ => rfl
  | m + 1, hm => by
    change nsum f m + f m = nsum g m + g m
    rw [nsum_congr h m (by omega), h m (by omega)]

theorem nsum_add (f g : Nat → Nat) : ∀ n, nsum (fun i => f i + g i) n = nsum f n + nsum g n
  | 0 => rfl
  | n + 1 => by
    change nsum (fun i => f i + g i) n + (f n + g n) = (nsum f n + f n) + (nsum g n + g n)
    rw [nsum_add f g n]; omega

theorem nsum_mul_left (c : Nat) (f : Nat → Nat) : ∀ n, nsum (fun i => c * f i) n = c * nsum f n
  | 0 => by change 0 = c * 0; rw [Nat.mul_zero]
  | n + 1 => by
    change nsum (fun i => c * f i) n + c * f n = c * (nsum f n + f n)
    rw [nsum_mul_left c f n, Nat.mul_add]

theorem nsum_zero {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    ∀ m, m ≤ n → nsum f m = 0
  | 0, _ => rfl
  | m + 1, hm => by
    change nsum f m + f m = 0
    rw [nsum_zero h m (by omega), h m (by omega)]

theorem nsum_tail {f : Nat → Nat} {A : Nat} (h : ∀ i, A ≤ i → f i = 0) :
    ∀ t, nsum f (A + t) = nsum f A
  | 0 => rfl
  | t + 1 => by
    change nsum f (A + t) + f (A + t) = nsum f A
    rw [nsum_tail h t, h (A + t) (Nat.le_add_right _ _), Nat.add_zero]

theorem nsum_tail' {f : Nat → Nat} {A B : Nat} (h : ∀ i, A ≤ i → f i = 0) (hAB : A ≤ B) :
    nsum f B = nsum f A := by
  obtain ⟨t, rfl⟩ : ∃ t, B = A + t := ⟨B - A, by omega⟩
  exact nsum_tail h t

theorem nsum_single {f : Nat → Nat} {q : Nat} :
    ∀ n, q < n → (∀ i, i < n → i ≠ q → f i = 0) → nsum f n = f q
  | 0, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, hq, h => by
    change nsum f n + f n = f q
    cases Nat.decEq q n with
    | isTrue e =>
      subst e
      rw [nsum_zero (n := q) (fun i hi => h i (by omega) (by omega)) q (Nat.le_refl _),
        Nat.zero_add]
    | isFalse e =>
      rw [nsum_single n (by omega) (fun i hi hne => h i (by omega) hne), h n (by omega)
        (fun h' => e h'.symm), Nat.add_zero]

theorem nsum_shift (f : Nat → Nat) : ∀ n, nsum f (n + 1) = f 0 + nsum (fun k => f (k + 1)) n
  | 0 => by change 0 + f 0 = f 0 + 0; omega
  | n + 1 => by
    change nsum f (n + 1) + f (n + 1) = f 0 + (nsum (fun k => f (k + 1)) n + f (n + 1))
    rw [nsum_shift f n]; omega

theorem nsum_swap (f : Nat → Nat → Nat) (B : Nat) : ∀ A,
    nsum (fun a => nsum (fun b => f a b) B) A = nsum (fun b => nsum (fun a => f a b) A) B
  | 0 => (nsum_zero (n := B) (fun _ _ => rfl) B (Nat.le_refl _)).symm
  | A + 1 => by
    change nsum (fun a => nsum (fun b => f a b) B) A + nsum (fun b => f A b) B =
      nsum (fun b => nsum (fun a => f a b) A + f A b) B
    rw [nsum_swap f B A, nsum_add]

/-! ## Primes, powers and divisibility -/

theorem pow_succ_gt {p : Nat} (hp : 2 ≤ p) : ∀ k, k + 1 < p ^ (k + 1)
  | 0 => by rw [Nat.pow_one]; omega
  | k + 1 => by
    have ih := pow_succ_gt hp k
    have h2 : p ^ (k + 1) * 2 ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left _ hp
    rw [Nat.pow_succ]; omega

theorem le_pow_succ {p : Nat} (hp : 2 ≤ p) (k : Nat) : p ≤ p ^ (k + 1) := by
  rw [Nat.pow_succ]
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 * p ≤ p ^ k * p := Nat.mul_le_mul_right _ h1
  omega

theorem prime_two_le {p : Nat} (hp : isPrimeB p = true) : 2 ≤ p := ((isPrimeB_iff p).1 hp).1

theorem prime_dvd_pow {q p : Nat} (hq : isPrimeB q = true) : ∀ k, q ∣ p ^ (k + 1) → q ∣ p
  | 0, h => by rwa [Nat.pow_one] at h
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    cases prime_dvd_mul hq h with
    | inl h1 => exact prime_dvd_pow hq k h1
    | inr h2 => exact h2

theorem prime_eq_of_dvd {q p : Nat} (hq : isPrimeB q = true) (hp : isPrimeB p = true)
    (h : q ∣ p) : q = p := by
  have hp' := (isPrimeB_iff p).1 hp
  have hle := Nat.le_of_dvd (by omega) h
  cases Nat.lt_or_ge q p with
  | inl hl => exact absurd h (hp'.2 q hl (prime_two_le hq))
  | inr hg => omega

/-- `q^{k+1} ∣ q m ↔ q^k ∣ m`. -/
theorem dvd_cancel {q m : Nat} (hq : 0 < q) (k : Nat) : q ^ (k + 1) ∣ q * m ↔ q ^ k ∣ m := by
  rw [Nat.pow_succ, Nat.mul_comm (q ^ k) q]; exact Nat.mul_dvd_mul_iff_left hq

/-- For primes `p ≠ q`: `p^{k+1} ∣ q m ↔ p^{k+1} ∣ m`. -/
theorem dvd_other {p q m : Nat} (hp : isPrimeB p = true) (hq : isPrimeB q = true) (hpq : p ≠ q)
    (k : Nat) : p ^ (k + 1) ∣ q * m ↔ p ^ (k + 1) ∣ m := by
  have hnd : ¬ q ∣ p ^ (k + 1) := fun h => hpq (prime_eq_of_dvd hq hp (prime_dvd_pow hq k h)).symm
  have hc := coprime_of_prime hq hnd
  exact ⟨fun h => hc.dvd_of_dvd_mul_left h, fun h => Nat.dvd_trans h (Nat.dvd_mul_left m q)⟩

/-- Every `n ≥ 2` has a prime factor (as a `Prop`, so nothing is chosen). -/
theorem exists_prime_dvd : ∀ B n, n ≤ B → 2 ≤ n → ∃ q, isPrimeB q = true ∧ q ∣ n
  | 0, n, hB, h2 => absurd h2 (by omega)
  | B + 1, n, hB, h2 => by
    cases hpn : isPrimeB n with
    | true => exact ⟨n, hpn, Nat.dvd_refl n⟩
    | false =>
      have hnot : ¬ ∀ d, d < n → 2 ≤ d → ¬ d ∣ n := fun hall =>
        absurd ((isPrimeB_iff n).2 ⟨h2, hall⟩) (by rw [hpn]; decide)
      have hex : ∃ d, d < n ∧ 2 ≤ d ∧ d ∣ n := by
        have key : ∀ m, m ≤ n → (∀ d, d < m → 2 ≤ d → ¬ d ∣ n) ∨ ∃ d, d < n ∧ 2 ≤ d ∧ d ∣ n := by
          intro m
          induction m with
          | zero => intro _; exact Or.inl fun d hd => absurd hd (Nat.not_lt_zero _)
          | succ m ih =>
            intro hm
            cases ih (by omega) with
            | inr hx => exact Or.inr hx
            | inl hall =>
              cases Nat.decLe 2 m with
              | isFalse h2m =>
                exact Or.inl fun d hd h2d => hall d (by omega) h2d
              | isTrue h2m =>
                cases Nat.decidable_dvd m n |>.em with
                | inl hdv => exact Or.inr ⟨m, by omega, h2m, hdv⟩
                | inr hndv =>
                  exact Or.inl fun d hd h2d => by
                    cases Nat.lt_or_ge d m with
                    | inl hl => exact hall d hl h2d
                    | inr hg => have : d = m := by omega
                                subst this; exact hndv
        cases key n (Nat.le_refl _) with
        | inl hall => exact absurd hall hnot
        | inr hx => exact hx
      obtain ⟨d, hdn, h2d, hdvd⟩ := hex
      obtain ⟨q, hq, hqd⟩ := exists_prime_dvd B d (by omega) h2d
      exact ⟨q, hq, Nat.dvd_trans hqd hdvd⟩

/-! ## Valuations and prime-power counts -/

/-- **`v_p(n) = #{k < n : p^{k+1} ∣ n}`.** -/
def vp (p n : Nat) : Nat := nsum (fun k => ind (decide (p ^ (k + 1) ∣ n))) n

/-- `#{k < d : p^{k+1} = d}` (`1` on a power of `p`, `0` elsewhere). -/
def cntE (p d : Nat) : Nat := nsum (fun k => ind (decide (p ^ (k + 1) = d))) d

/-- The coefficient of `log p` in `Λ(d)`. -/
def lamC (p d : Nat) : Nat := ind (isPrimeB p) * cntE p d

theorem not_dvd_of_lt {a n : Nat} (hn : 1 ≤ n) (h : n < a) : ¬ a ∣ n :=
  fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)

/-- The terms of `v_p(m)` vanish from `k = m` on. -/
theorem vp_term_zero {p m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (k : Nat) (hk : m ≤ k) :
    ind (decide (p ^ (k + 1) ∣ m)) = 0 := by
  rw [decide_eq_false (not_dvd_of_lt hm (by have := pow_succ_gt hp k; omega))]; rfl

theorem vp_extend {p m B : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (hB : m ≤ B) :
    nsum (fun k => ind (decide (p ^ (k + 1) ∣ m))) B = vp p m :=
  nsum_tail' (vp_term_zero hp hm) hB

/-- **`v_q(qm) = v_q(m) + 1`.** -/
theorem vp_self {q m : Nat} (hq : 2 ≤ q) (hm : 1 ≤ m) : vp q (q * m) = vp q m + 1 := by
  have hqm : q * m = (q * m - 1) + 1 := by
    have : 1 * m ≤ q * m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hle : m ≤ q * m - 1 := by
    have : 2 * m ≤ q * m := Nat.mul_le_mul_right _ hq
    omega
  unfold vp
  rw [nsum_congr (g := fun k => ind (decide (q ^ k ∣ m))) (fun k _ => by
    rw [decide_eq_decide.2 (dvd_cancel (by omega) k)]) (q * m) (Nat.le_refl _)]
  rw [hqm, nsum_shift, vp_extend hq hm hle]
  rw [decide_eq_true (by rw [Nat.pow_zero]; exact Nat.one_dvd m)]
  change 1 + vp q m = vp q m + 1
  omega

/-- **`v_p(qm) = v_p(m)`** for primes `p ≠ q`. -/
theorem vp_other {p q m : Nat} (hp : isPrimeB p = true) (hq : isPrimeB q = true) (hpq : p ≠ q)
    (hm : 1 ≤ m) : vp p (q * m) = vp p m := by
  have hle : m ≤ q * m := by
    have : 1 * m ≤ q * m := Nat.mul_le_mul_right _ (by have := prime_two_le hq; omega)
    omega
  unfold vp
  rw [nsum_congr (g := fun k => ind (decide (p ^ (k + 1) ∣ m))) (fun k _ => by
    rw [decide_eq_decide.2 (dvd_other hp hq hpq k)]) (q * m) (Nat.le_refl _)]
  exact vp_extend (prime_two_le hp) hm hle

theorem vp_gt {p m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (h : m < p) : vp p m = 0 :=
  nsum_zero (fun k _ => by
    rw [decide_eq_false (not_dvd_of_lt hm (Nat.lt_of_lt_of_le h (le_pow_succ hp k)))]; rfl)
    m (Nat.le_refl _)

/-- **The prime coefficients of `v(qm)`**: `[p prime] v_p(qm) = [p prime] v_p(m) + [p = q]`. -/
theorem vcoef_mul {q m : Nat} (hq : isPrimeB q = true) (hm : 1 ≤ m) (p : Nat) :
    ind (isPrimeB p) * vp p (q * m) = ind (isPrimeB p) * vp p m + ind (decide (p = q)) := by
  cases hp : isPrimeB p with
  | false =>
    have : p ≠ q := fun e => by rw [e, hq] at hp; exact Bool.noConfusion hp
    rw [decide_eq_false this]
    change 0 * vp p (q * m) = 0 * vp p m + 0
    rw [Nat.zero_mul, Nat.zero_mul]
  | true =>
    cases Nat.decEq p q with
    | isTrue e =>
      subst e
      rw [decide_eq_true rfl, vp_self (prime_two_le hq) hm]
      change 1 * (vp p m + 1) = 1 * vp p m + 1
      omega
    | isFalse e =>
      rw [decide_eq_false e, vp_other hp hq e hm]; rfl

theorem cntE_zero_of_gt {p d : Nat} (hp : 2 ≤ p) (h : d < p) : cntE p d = 0 :=
  nsum_zero (fun k _ => by
    rw [decide_eq_false (by have := le_pow_succ hp k; omega)]; rfl) d (Nat.le_refl _)

theorem lamC_zero_of_gt {p d : Nat} (h : d < p) : lamC p d = 0 := by
  unfold lamC
  cases hp : isPrimeB p with
  | false => exact Nat.zero_mul _
  | true => rw [cntE_zero_of_gt (prime_two_le hp) h]; rfl

/-- `cntE p d = Σ_{k < B} [p^{k+1} = d]` for any `B ≥ d`. -/
theorem cntE_extend {p d B : Nat} (hp : 2 ≤ p) (hB : d ≤ B) :
    cntE p d = nsum (fun k => ind (decide (p ^ (k + 1) = d))) B :=
  (nsum_tail' (fun k hk => by
    rw [decide_eq_false (by have := pow_succ_gt hp k; omega)]; rfl) hB).symm

/-- **Collapsing `d = p^{k+1}`**: `Σ_{d ≤ n} [d ∣ n] #{k : p^{k+1} = d} = v_p(n)`. -/
theorem divisor_count {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    nsum (fun d => ind (decide (d ∣ n)) * cntE p d) (n + 1) = vp p n := by
  rw [nsum_congr (g := fun d => nsum (fun k => ind (decide (d ∣ n)) *
      ind (decide (p ^ (k + 1) = d))) n) (fun d hd => by
    rw [cntE_extend hp (show d ≤ n by omega)]; exact (nsum_mul_left _ _ _).symm)
      (n + 1) (Nat.le_refl _)]
  rw [nsum_swap]
  unfold vp
  refine nsum_congr (fun k _ => ?_) n (Nat.le_refl _)
  cases Nat.decLe (p ^ (k + 1)) n with
  | isTrue hle =>
    rw [nsum_single (q := p ^ (k + 1)) (n + 1) (by omega) (fun i _ hne => by
      rw [decide_eq_false (show p ^ (k + 1) ≠ i from fun e => hne e.symm)]
      exact Nat.mul_zero _)]
    rw [decide_eq_true (rfl : p ^ (k + 1) = p ^ (k + 1))]; exact Nat.mul_one _
  | isFalse hgt =>
    rw [decide_eq_false (not_dvd_of_lt hn (by omega))]
    exact nsum_zero (fun i hi => by
      rw [decide_eq_false (show p ^ (k + 1) ≠ i by omega)]; exact Nat.mul_zero _)
      (n + 1) (Nat.le_refl _)

/-! ## Finite sums in `R` -/

/-- `Σ_{i < n} f i` in `R`. -/
def R.fsum (f : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => R.fsum f n + f n

theorem R.fsum_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → R.Eqv (f i) (g i)) :
    ∀ m, m ≤ n → R.Eqv (R.fsum f m) (R.fsum g m)
  | 0, _ => R.eqv_refl _
  | m + 1, hm => R.add_respects (R.fsum_congr h m (by omega)) (h m (by omega))

theorem R.r4 (A B C D : R) : R.Eqv ((A + B) + (C + D)) ((A + C) + (B + D)) :=
  RE.eqv [A, B, C, D] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring

theorem R.zero_add0 (x : R) : R.Eqv (R.ofQ 0 + x) x :=
  RE.eqv [x] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc

theorem R.add_zero0 (x : R) : R.Eqv (x + R.ofQ 0) x :=
  RE.eqv [x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc

theorem R.fsum_add (f g : Nat → R) : ∀ n,
    R.Eqv (R.fsum (fun i => f i + g i) n) (R.fsum f n + R.fsum g n)
  | 0 => R.eqv_symm (R.zero_add0 _)
  | n + 1 => R.eqv_trans (R.add_respects (R.fsum_add f g n) (R.eqv_refl _)) (R.r4 _ _ _ _)

theorem R.fsum_zero {f : Nat → R} {n : Nat} (h : ∀ i, i < n → R.Eqv (f i) (R.ofQ 0)) :
    ∀ m, m ≤ n → R.Eqv (R.fsum f m) (R.ofQ 0)
  | 0, _ => R.eqv_refl _
  | m + 1, hm => R.eqv_trans (R.add_respects (R.fsum_zero h m (by omega)) (h m (by omega)))
      (R.zero_add0 _)

theorem R.fsum_tail {f : Nat → R} {A : Nat} (h : ∀ i, A ≤ i → R.Eqv (f i) (R.ofQ 0)) :
    ∀ t, R.Eqv (R.fsum f (A + t)) (R.fsum f A)
  | 0 => R.eqv_refl _
  | t + 1 => R.eqv_trans (R.add_respects (R.fsum_tail h t) (h (A + t) (Nat.le_add_right _ _)))
      (R.add_zero0 _)

theorem R.fsum_tail' {f : Nat → R} {A B : Nat} (h : ∀ i, A ≤ i → R.Eqv (f i) (R.ofQ 0))
    (hAB : A ≤ B) : R.Eqv (R.fsum f B) (R.fsum f A) := by
  obtain ⟨t, rfl⟩ : ∃ t, B = A + t := ⟨B - A, by omega⟩
  exact R.fsum_tail h t

theorem R.fsum_single {f : Nat → R} {q : Nat} :
    ∀ n, q < n → (∀ i, i < n → i ≠ q → R.Eqv (f i) (R.ofQ 0)) → R.Eqv (R.fsum f n) (f q)
  | 0, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, hq, h => by
    change R.Eqv (R.fsum f n + f n) (f q)
    cases Nat.decEq q n with
    | isTrue e =>
      subst e
      exact R.eqv_trans (R.add_respects (R.fsum_zero (n := q) (fun i hi => h i (by omega)
        (by omega)) q (Nat.le_refl _)) (R.eqv_refl _)) (R.zero_add0 _)
    | isFalse e =>
      exact R.eqv_trans (R.add_respects (R.fsum_single n (by omega) (fun i hi hne =>
        h i (by omega) hne)) (h n (by omega) (fun h' => e h'.symm))) (R.add_zero0 _)

theorem R.fsum_swap (f : Nat → Nat → R) (B : Nat) : ∀ A,
    R.Eqv (R.fsum (fun a => R.fsum (fun b => f a b) B) A)
      (R.fsum (fun b => R.fsum (fun a => f a b) A) B)
  | 0 => R.eqv_symm (R.fsum_zero (n := B) (fun _ _ => R.eqv_refl _) B (Nat.le_refl _))
  | A + 1 => R.eqv_trans (R.add_respects (R.fsum_swap f B A) (R.eqv_refl _))
      (R.eqv_symm (R.fsum_add (fun b => R.fsum (fun a => f a b) A) (fun b => f A b) B))

theorem R.fsum_natmul (c : Nat → Nat) (w : R) : ∀ n,
    R.Eqv (R.fsum (fun i => R.ofQ (mq (c i)) * w) n) (R.ofQ (mq (nsum c n)) * w)
  | 0 => RE.eqv [w] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc
  | n + 1 => R.eqv_trans (R.add_respects (R.fsum_natmul c w n) (R.eqv_refl _))
      (RE.eqv [w] (e1 := .add (.mul (.const (mq (nsum c n))) (.var 0)) (.mul (.const (mq (c n)))
        (.var 0))) (e2 := .mul (.const (mq (nsum c n + c n))) (.var 0)) fun v => by qringc)

theorem R.fsum_smul (c : R) (f : Nat → R) : ∀ n,
    R.Eqv (c * R.fsum f n) (R.fsum (fun i => c * f i) n)
  | 0 => RE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc
  | n + 1 => R.eqv_trans (RE.eqv [c, R.fsum f n, f n] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring)
      (R.add_respects (R.fsum_smul c f n) (R.eqv_refl _))

theorem R.fsum_nonneg {f : Nat → R} (h : ∀ i, R.Le (R.ofQ 0) (f i)) :
    ∀ n, R.Le (R.ofQ 0) (R.fsum f n)
  | 0 => R.le_refl _
  | n + 1 => R.le_of_eqv_of_le (R.eqv_symm (R.zero_add0 _)) (R.add_le_add (R.fsum_nonneg h n) (h n))

theorem R.fsum_ge {f : Nat → R} (h : ∀ i, R.Le (R.ofQ 0) (f i)) {q : Nat} :
    ∀ n, q < n → R.Le (f q) (R.fsum f n)
  | 0, hq => absurd hq (Nat.not_lt_zero _)
  | n + 1, hq => by
    change R.Le (f q) (R.fsum f n + f n)
    cases Nat.decEq q n with
    | isTrue e =>
      subst e
      exact R.le_of_eqv_of_le (R.eqv_symm (R.zero_add0 _)) (R.add_le_add (R.fsum_nonneg h q)
        (R.le_refl _))
    | isFalse e =>
      exact R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add
        (R.fsum_ge h n (by omega)) (h n))

/-! ## `Σ_p v_p(n) log p = log n` -/

/-- `V(n) = Σ_{p ≤ n} [p prime] v_p(n) log p`. -/
def R.vsum (n : Nat) : R :=
  R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * vp p n)) * R.lg p) (n + 1)

theorem R.mq_add_mul (a b : Nat) (w : R) :
    R.Eqv (R.ofQ (mq (a + b)) * w) (R.ofQ (mq a) * w + R.ofQ (mq b) * w) :=
  RE.eqv [w] (e1 := .mul (.const (mq (a + b))) (.var 0))
    (e2 := .add (.mul (.const (mq a)) (.var 0)) (.mul (.const (mq b)) (.var 0))) fun v => by qringc

theorem R.mq_zero_mul (w : R) : R.Eqv (R.ofQ (mq 0) * w) (R.ofQ 0) :=
  RE.eqv [w] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0) fun v => by qringc

theorem R.mq_one_mul (w : R) : R.Eqv (R.ofQ (mq 1) * w) w :=
  RE.eqv [w] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qringc

theorem R.mq_mul_mul (a b : Nat) (w : R) :
    R.Eqv (R.ofQ (mq a) * (R.ofQ (mq b) * w)) (R.ofQ (mq (a * b)) * w) :=
  RE.eqv [w] (e1 := .mul (.const (mq a)) (.mul (.const (mq b)) (.var 0)))
    (e2 := .mul (.const (mq (a * b))) (.var 0)) fun v => by qringc

/-- **`V(qm) = V(m) + log q`** for a prime `q`. -/
theorem R.vsum_mul {q m : Nat} (hq : isPrimeB q = true) (hm : 1 ≤ m) :
    R.Eqv (R.vsum (q * m)) (R.vsum m + R.lg q) := by
  have hq2 := prime_two_le hq
  have h2m : 2 * m ≤ q * m := Nat.mul_le_mul_right _ hq2
  have hqm : q ≤ q * m := Nat.le_mul_of_pos_right _ hm
  have e1 : R.Eqv (R.vsum (q * m)) (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * vp p m)) *
      R.lg p + R.ofQ (mq (ind (decide (p = q)))) * R.lg p) (q * m + 1)) :=
    R.fsum_congr (fun p _ => by
      rw [vcoef_mul hq hm p]; exact R.mq_add_mul _ _ _) _ (Nat.le_refl _)
  have e2 := R.fsum_add (fun p => R.ofQ (mq (ind (isPrimeB p) * vp p m)) * R.lg p)
    (fun p => R.ofQ (mq (ind (decide (p = q)))) * R.lg p) (q * m + 1)
  have e3 : R.Eqv (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * vp p m)) * R.lg p) (q * m + 1))
      (R.vsum m) :=
    R.fsum_tail' (fun p hp => by
      have hz : ind (isPrimeB p) * vp p m = 0 := by
        cases hpr : isPrimeB p with
        | false => exact Nat.zero_mul _
        | true => rw [vp_gt (prime_two_le hpr) hm (by omega)]; rfl
      change R.Eqv (R.ofQ (mq (ind (isPrimeB p) * vp p m)) * R.lg p) _
      rw [hz]; exact R.mq_zero_mul _) (by omega)
  have e4 : R.Eqv (R.fsum (fun p => R.ofQ (mq (ind (decide (p = q)))) * R.lg p) (q * m + 1))
      (R.lg q) := by
    refine R.eqv_trans (R.fsum_single (q := q) _ (by omega) (fun p _ hne => by
      rw [decide_eq_false hne]; exact R.mq_zero_mul _)) ?_
    change R.Eqv (R.ofQ (mq (ind (decide (q = q)))) * R.lg q) _
    rw [decide_eq_true (rfl : q = q)]; exact R.mq_one_mul _
  exact R.eqv_trans e1 (R.eqv_trans e2 (R.add_respects e3 e4))

theorem R.vsum_one : R.Eqv (R.vsum 1) (R.ofQ 0) := by
  unfold R.vsum
  refine R.fsum_zero (fun p hp => ?_) 2 (Nat.le_refl _)
  have : isPrimeB p = false := by
    cases p with
    | zero => decide
    | succ p => cases p with
      | zero => decide
      | succ p => omega
  change R.Eqv (R.ofQ (mq (ind (isPrimeB p) * vp p 1)) * R.lg p) _
  rw [this, show ind false * vp p 1 = 0 from Nat.zero_mul _]; exact R.mq_zero_mul _

/-- **`Σ_{p ≤ n} v_p(n) log p = log n`** for `n ≥ 1`. -/
theorem R.vsum_log : ∀ B n, 1 ≤ n → n ≤ B → R.Eqv (R.vsum n) (R.lg n)
  | 0, n, h1, hB => absurd h1 (by omega)
  | B + 1, n, h1, hB => by
    cases Nat.decEq n 1 with
    | isTrue e => subst e; exact R.eqv_trans R.vsum_one (R.eqv_symm R.lg_one)
    | isFalse e =>
      obtain ⟨q, hq, m, rfl⟩ := exists_prime_dvd n n (Nat.le_refl _) (by omega)
      have hq2 := prime_two_le hq
      have hm : 1 ≤ m := by
        cases m with
        | zero => rw [Nat.mul_zero] at h1; omega
        | succ m => omega
      have hmB : m ≤ B := by
        have : 2 * m ≤ q * m := Nat.mul_le_mul_right _ hq2
        omega
      exact R.eqv_trans (R.vsum_mul hq hm) (R.eqv_trans (R.add_respects
        (R.vsum_log B m hm hmB) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.lg m, R.lg q]
          (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring)
          (R.eqv_symm (R.lg_mul (by omega) hm))))

/-! ## The von Mangoldt function -/

/-- **`Λ(d) = Σ_{p ≤ d prime} log p · #{k : p^{k+1} = d}`**: `log p` on `d = p^{k+1}`, else `0`. -/
def R.vonM (d : Nat) : R := R.fsum (fun p => R.ofQ (mq (lamC p d)) * R.lg p) (d + 1)

theorem R.mq_lg_nonneg (a p : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq a) * R.lg p) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lg_nonneg p)

theorem R.vonM_nonneg (d : Nat) : R.Le (R.ofQ 0) (R.vonM d) :=
  R.fsum_nonneg (fun p => R.mq_lg_nonneg _ p) _

/-- **`Σ_{d ∣ n} Λ(d) = log n`** for `n ≥ 1`. -/
theorem R.vonM_divisor_sum {n : Nat} (hn : 1 ≤ n) :
    R.Eqv (R.fsum (fun d => R.ofQ (mq (ind (decide (d ∣ n)))) * R.vonM d) (n + 1)) (R.lg n) := by
  -- push `[d ∣ n]` inside and extend the inner range to `p ≤ n`
  have h1 : R.Eqv (R.fsum (fun d => R.ofQ (mq (ind (decide (d ∣ n)))) * R.vonM d) (n + 1))
      (R.fsum (fun d => R.fsum (fun p => R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p)
        (n + 1)) (n + 1)) :=
    R.fsum_congr (fun d hd => R.eqv_trans (R.fsum_smul _ _ _) (R.eqv_trans (R.fsum_congr
      (g := fun p => R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p)
      (fun p _ => R.mq_mul_mul _ _ _) _ (Nat.le_refl _)) (R.eqv_symm (R.fsum_tail'
        (f := fun p => R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p) (fun p hp => by
          have hz : ind (decide (d ∣ n)) * lamC p d = 0 := by
            rw [lamC_zero_of_gt (by omega), Nat.mul_zero]
          change R.Eqv (R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p) _
          rw [hz]; exact R.mq_zero_mul _) (by omega)))))
      _ (Nat.le_refl _)
  have h2 := R.fsum_swap (fun d p => R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p)
    (n + 1) (n + 1)
  have h3 : ∀ p, p < n + 1 → R.Eqv
      (R.fsum (fun d => R.ofQ (mq (ind (decide (d ∣ n)) * lamC p d)) * R.lg p) (n + 1))
      (R.ofQ (mq (ind (isPrimeB p) * vp p n)) * R.lg p) := fun p _ => by
    refine R.eqv_trans (R.fsum_natmul (fun d => ind (decide (d ∣ n)) * lamC p d) (R.lg p) _) ?_
    have hN : nsum (fun d => ind (decide (d ∣ n)) * lamC p d) (n + 1) =
        ind (isPrimeB p) * vp p n := by
      unfold lamC
      cases hp : isPrimeB p with
      | false =>
        rw [nsum_zero (n := n + 1) (fun d _ => by
          change ind (decide (d ∣ n)) * (0 * cntE p d) = 0
          rw [Nat.zero_mul, Nat.mul_zero]) _ (Nat.le_refl _)]
        exact (Nat.zero_mul _).symm
      | true =>
        rw [nsum_congr (g := fun d => ind (decide (d ∣ n)) * cntE p d) (fun d _ => by
          change ind (decide (d ∣ n)) * (1 * cntE p d) = _; rw [Nat.one_mul]) _ (Nat.le_refl _),
          divisor_count (prime_two_le hp) hn]
        exact (Nat.one_mul _).symm
    rw [hN]; exact R.eqv_refl _
  exact R.eqv_trans h1 (R.eqv_trans h2 (R.eqv_trans (R.fsum_congr h3 _ (Nat.le_refl _))
    (R.vsum_log n n hn (Nat.le_refl _))))

/-- **`Λ(n) ≤ log n`.** -/
theorem R.vonM_le {n : Nat} (hn : 1 ≤ n) : R.Le (R.vonM n) (R.lg n) := by
  refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (R.eqv_symm (R.mq_one_mul _)))
    (R.le_trans (R.le_of_eqv ?_) (R.fsum_ge (f := fun d => R.ofQ (mq (ind (decide (d ∣ n)))) *
      R.vonM d) (fun d => R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.vonM_nonneg d)) (n + 1)
        (Nat.lt_succ_self n)))) (R.vonM_divisor_sum hn)
  change R.Eqv (R.ofQ (mq 1) * R.vonM n) (R.ofQ (mq (ind (decide (n ∣ n)))) * R.vonM n)
  rw [decide_eq_true (Nat.dvd_refl n)]; exact R.eqv_refl _

end TDLean.Constructive
