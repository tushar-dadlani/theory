import TDLean.Millennium.BSD17Coeff

/-!
# BSD (`y² = x³ − 17x`): the Jacobsthal sum `φ(−17)` modulo `p`, choice-free

For a prime `p = 4m + 1`:

* `binom17`: the binomial theorem over `ℤ` with the hand-rolled `sumZ`;
* **`powsum17`**: `Σ_{x<p} x^k ≡ 0 (mod p)` for `k ≤ p − 2` (telescoping + binomial theorem +
  strong induction), and `powsum17_poly`: `Σ_{x<p} x^k (1 − x)^j ≡ 0` for `k + j ≤ p − 2`;
* **`phi_cong17`**: `φ(c) ≡ −C(2m, m) c^m (mod p)` (Euler's criterion and `powsum17`);
* `ap_W17_phi`: `a_p(W17) = −φ(−17)`, and **`ap_W17_cong`**: `a_p(W17) ≡ a_p(W32) · 17^m`;
* `jacobsthal17`: `φ(−1)² + φ(n)² = 4p` for a given non-residue `n`;
* **`ap_W17_pin`**: `a_p(W17) ∈ {±2a, ±2b}` for the primary `p = a² + b²`, and two distinct values
  of this set are incongruent mod `p`; so a congruence `a_p(W17) ≡ T` with `T ∈ {±2a, ±2b}`
  forces `a_p(W17) = T`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Sums: shift, telescoping, divisibility, binomial theorem -/

theorem sumZ_shift17 (g : ℕ → ℤ) : ∀ m, sumZ g (m + 1) = g 0 + sumZ (fun j => g (j + 1)) m
  | 0 => by rw [sumZ_succ]; show 0 + g 0 = g 0 + 0; ring
  | m + 1 => by rw [sumZ_succ, sumZ_shift17 g m, sumZ_succ]; ring

theorem sumZ_tele17 (f : ℕ → ℤ) : ∀ m, sumZ (fun x => f (x + 1) - f x) m = f m - f 0
  | 0 => by show (0 : ℤ) = f 0 - f 0; ring
  | m + 1 => by rw [sumZ_succ, sumZ_tele17 f m]; ring

theorem sumZ_dvd17 {d : ℤ} (g : ℕ → ℤ) : ∀ m, (∀ y, y < m → d ∣ g y) → d ∣ sumZ g m
  | 0, _ => ⟨0, by show (0 : ℤ) = d * 0; ring⟩
  | m + 1, H => by
    rw [sumZ_succ]
    exact Int.dvd_add (sumZ_dvd17 g m fun y hy => H y (by omega)) (H m (by omega))

theorem sumZ_dvd_sub17 {d : ℤ} (g h : ℕ → ℤ) (m : ℕ) (H : ∀ y, y < m → d ∣ g y - h y) :
    d ∣ sumZ g m - sumZ h m := by
  rw [← sumZ_sub]; exact sumZ_dvd17 _ m H

theorem choose_self17 : ∀ n : ℕ, n.choose n = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.choose_succ_succ', choose_self17 n, Nat.choose_succ_self]

theorem choose_succ_self_right17 : ∀ n : ℕ, (n + 1).choose n = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.choose_succ_succ', choose_succ_self_right17 n, choose_self17]

/-- **Binomial theorem**: `(A + B)^n = Σ_{j ≤ n} C(n, j) A^j B^{n−j}`. -/
theorem binom17 (A B : ℤ) : ∀ n : ℕ,
    (A + B) ^ n = sumZ (fun j => (n.choose j : ℤ) * A ^ j * B ^ (n - j)) (n + 1)
  | 0 => by
    rw [sumZ_succ]
    show (A + B) ^ 0 = 0 + ((Nat.choose 0 0 : ℕ) : ℤ) * A ^ 0 * B ^ (0 - 0)
    rw [choose_self17]; push_cast; ring
  | n + 1 => by
    have ih := binom17 A B n
    have e1 : sumZ (fun j => ((n + 1).choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n + 1 - (j + 1)))
        (n + 1) = A * sumZ (fun j => (n.choose j : ℤ) * A ^ j * B ^ (n - j)) (n + 1)
          + sumZ (fun j => (n.choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n - j)) n := by
      rw [sumZ_congr (n + 1) (h := fun j => A * ((n.choose j : ℤ) * A ^ j * B ^ (n - j))
          + (n.choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n - j)) (fun j _ => by
            rw [Nat.choose_succ_succ', show n + 1 - (j + 1) = n - j by omega]; push_cast; ring),
        sumZ_add, sumZ_mul_left, sumZ_succ (fun j => (n.choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n - j)),
        Nat.choose_succ_self]
      push_cast; ring
    have e2 := sumZ_shift17 (fun j => (n.choose j : ℤ) * A ^ j * B ^ (n - j)) n
    have e3 : sumZ (fun j => B * ((n.choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n - (j + 1)))) n
        = sumZ (fun j => (n.choose (j + 1) : ℤ) * A ^ (j + 1) * B ^ (n - j)) n := by
      refine sumZ_congr n fun j hj => ?_
      rw [show n - j = n - (j + 1) + 1 by omega]; ring
    rw [sumZ_mul_left] at e3
    rw [sumZ_shift17 _ (n + 1), e1, pow_succ, ih]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one] at e2 ⊢
    linear_combination B * e2 + e3

/-! ## 2. Power sums mod `p` -/

section Pow

variable {p : ℕ} (hp : IsPrime p)
include hp

/-- **`Σ_{x<p} x^k ≡ 0 (mod p)` for `0 ≤ k ≤ p − 2`.** -/
theorem powsum17 : ∀ k, k + 2 ≤ p → (p : ℤ) ∣ sumZ (fun x => (x : ℤ) ^ k) p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk
  -- telescoping
  have tel := sumZ_tele17 (fun x => (x : ℤ) ^ (k + 1)) p
  have hzero : ((0 : ℕ) : ℤ) ^ (k + 1) = 0 := by rw [Int.natCast_zero, Int.zero_pow (by omega)]
  simp only at tel
  rw [hzero, Int.sub_zero] at tel
  -- expansion of each difference
  have hexp : ∀ x : ℕ, ((x + 1 : ℕ) : ℤ) ^ (k + 1) - (x : ℤ) ^ (k + 1)
      = sumZ (fun j => ((k + 1).choose j : ℤ) * (x : ℤ) ^ j) (k + 1) := by
    intro x
    have b := binom17 (x : ℤ) 1 (k + 1)
    rw [sumZ_succ, choose_self17, Nat.sub_self] at b
    push_cast
    rw [b]
    have : sumZ (fun j => ((k + 1).choose j : ℤ) * (x : ℤ) ^ j * 1 ^ (k + 1 - j)) (k + 1)
        = sumZ (fun j => ((k + 1).choose j : ℤ) * (x : ℤ) ^ j) (k + 1) :=
      sumZ_congr _ fun j _ => by rw [one_pow, Int.mul_one]
    rw [this]; push_cast; ring
  rw [sumZ_congr p (fun x _ => hexp x), sumZ_swap] at tel
  have e : sumZ (fun j => sumZ (fun x => ((k + 1).choose j : ℤ) * (x : ℤ) ^ j) p) (k + 1)
      = sumZ (fun j => ((k + 1).choose j : ℤ) * sumZ (fun x => (x : ℤ) ^ j) p) k
        + ((k + 1 : ℕ) : ℤ) * sumZ (fun x => (x : ℤ) ^ k) p := by
    rw [sumZ_succ, sumZ_mul_left, choose_succ_self_right17]
    congr 1
    exact sumZ_congr k fun j _ => sumZ_mul_left _ _ p
  rw [e] at tel
  have hlow : (p : ℤ) ∣ sumZ (fun j => ((k + 1).choose j : ℤ) * sumZ (fun x => (x : ℤ) ^ j) p) k :=
    sumZ_dvd17 _ k fun j hj => Int.dvd_trans (IH j hj (by omega)) (Int.dvd_mul_left _ _)
  have hpk : (p : ℤ) ∣ ((k + 1 : ℕ) : ℤ) * sumZ (fun x => (x : ℤ) ^ k) p := by
    obtain ⟨u, hu⟩ := hlow
    exact ⟨(p : ℤ) ^ k - u, by linear_combination tel - hu⟩
  rcases zdvd_mul hp _ _ hpk with h | h
  · exact absurd h (not_dvd_of_lt (by omega) (by omega))
  · exact h

/-- `Σ_{x<p} x^k (1 − x)^j ≡ 0 (mod p)` for `k + j ≤ p − 2`. -/
theorem powsum17_poly : ∀ k j, k + j + 2 ≤ p →
    (p : ℤ) ∣ sumZ (fun x => (x : ℤ) ^ k * (1 - (x : ℤ)) ^ j) p := by
  intro k j hkj
  have hexp : ∀ x : ℕ, (x : ℤ) ^ k * (1 - (x : ℤ)) ^ j
      = sumZ (fun i => ((j.choose i : ℤ) * (-1) ^ i) * (x : ℤ) ^ (k + i)) (j + 1) := by
    intro x
    rw [show (1 - (x : ℤ)) = -(x : ℤ) + 1 by ring, binom17, ← sumZ_mul_left]
    refine sumZ_congr _ fun i _ => ?_
    rw [one_pow, neg_pow]; ring
  rw [sumZ_congr p (fun x _ => hexp x), sumZ_swap]
  refine sumZ_dvd17 _ (j + 1) fun i hi => ?_
  rw [sumZ_mul_left]
  exact Int.dvd_trans (powsum17 hp (k + i) (by omega)) (Int.dvd_mul_left _ _)

/-- `Σ_{x<p} x^{p−1} ≡ −1 (mod p)`. -/
theorem fsum17 : (p : ℤ) ∣ sumZ (fun x => (x : ℤ) ^ (p - 1)) p + 1 := by
  have hp2 := hp.1
  rw [sumZ_remove _ 0 p (by omega)]
  have h0 : ((0 : ℕ) : ℤ) ^ (p - 1) = 0 := by rw [Int.natCast_zero, Int.zero_pow (by omega)]
  rw [h0]
  have hs : (p : ℤ) ∣ sumZ (fun y => if y = 0 then 0 else (y : ℤ) ^ (p - 1)) p
      - sumZ (fun y => if y = 0 then 0 else 1) p := by
    refine sumZ_dvd_sub17 _ _ p fun y hy => ?_
    by_cases h : y = 0
    · rw [if_pos h, if_pos h]; exact ⟨0, by ring⟩
    · rw [if_neg h, if_neg h]; exact flt_unit hp _ (not_dvd_of_lt (by omega) hy)
  have hc : sumZ (fun y => if y = 0 then (0 : ℤ) else 1) p + 1 = p := by
    have := sumZ_remove (fun _ => (1 : ℤ)) 0 p (by omega)
    rw [sumZ_const, Int.mul_one] at this
    rw [this]
  obtain ⟨u, hu⟩ := hs
  exact ⟨u + 1, by linear_combination hu + hc⟩

/-- `x^{p+s} ≡ x^{1+s} (mod p)`. -/
theorem flt_shift17 (x : ℤ) (s : ℕ) : (p : ℤ) ∣ x ^ (p + s) - x ^ (1 + s) := by
  obtain ⟨u, hu⟩ := flt hp x
  exact ⟨x ^ s * u, by rw [pow_add, pow_add]; linear_combination x ^ s * hu⟩

end Pow

/-! ## 3. `φ(c) ≡ −C(2m, m) c^m (mod p)` -/

/-- **`φ(c) ≡ −C(2m, m) c^m (mod p)`** for `p = 4m + 1` prime. -/
theorem phi_cong17 {p m : ℕ} (hp : IsPrime p) (hm : p = 4 * m + 1) (c : ℤ) :
    (p : ℤ) ∣ phi p c + (((2 * m).choose m : ℕ) : ℤ) * c ^ m := by
  have hp2 := hp.1
  have h3 : 3 ≤ p := by omega
  have hhalf : (p - 1) / 2 = 2 * m := by omega
  -- Euler
  have hA : (p : ℤ) ∣ phi p c - sumZ (fun x => ((x : ℤ) * ((x : ℤ) ^ 2 + c)) ^ (2 * m)) p := by
    unfold phi
    refine sumZ_dvd_sub17 _ _ p fun x _ => ?_
    obtain ⟨u, hu⟩ := euler_leg hp h3 ((x : ℤ) * ((x : ℤ) ^ 2 + c))
    rw [hhalf] at hu
    exact ⟨-u, by linear_combination -hu⟩
  -- binomial expansion
  let T : ℕ → ℤ := fun j => sumZ (fun x => (x : ℤ) ^ (2 * m + 2 * j)) p
  have hB : sumZ (fun x => ((x : ℤ) * ((x : ℤ) ^ 2 + c)) ^ (2 * m)) p
      = sumZ (fun j => (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j) * T j) (2 * m + 1) := by
    have hx : ∀ x : ℕ, ((x : ℤ) * ((x : ℤ) ^ 2 + c)) ^ (2 * m) = sumZ (fun j =>
        (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j) * (x : ℤ) ^ (2 * m + 2 * j)) (2 * m + 1) := by
      intro x
      rw [mul_pow, binom17, ← sumZ_mul_left]
      refine sumZ_congr _ fun j _ => ?_
      rw [pow_add, pow_mul, pow_mul]; ring
    rw [sumZ_congr p (fun x _ => hx x), sumZ_swap]
    exact sumZ_congr _ fun j _ => sumZ_mul_left _ _ p
  -- the power sums
  have hT : ∀ j, j < 2 * m + 1 → (p : ℤ) ∣ T j + (if j = m then 1 else 0) := by
    intro j hj
    rcases Nat.lt_trichotomy j m with hjm | hjm | hjm
    · rw [if_neg (by omega), Int.add_zero]
      exact powsum17 hp (2 * m + 2 * j) (by omega)
    · rw [if_pos hjm]
      have e : T j = sumZ (fun x => (x : ℤ) ^ (p - 1)) p :=
        sumZ_congr p fun x _ => by rw [show 2 * m + 2 * j = p - 1 by omega]
      rw [e]; exact fsum17 hp
    · rw [if_neg (by omega), Int.add_zero]
      have hd : (p : ℤ) ∣ T j - sumZ (fun x => (x : ℤ) ^ (2 * j - 2 * m)) p := by
        refine sumZ_dvd_sub17 _ _ p fun x _ => ?_
        have := flt_shift17 hp (x : ℤ) (2 * j - 2 * m - 1)
        rwa [show p + (2 * j - 2 * m - 1) = 2 * m + 2 * j by omega,
          show 1 + (2 * j - 2 * m - 1) = 2 * j - 2 * m by omega] at this
      obtain ⟨u, hu⟩ := hd
      obtain ⟨v, hv⟩ := powsum17 hp (2 * j - 2 * m) (by omega)
      exact ⟨u + v, by linear_combination hu + hv⟩
  have hD : (p : ℤ) ∣ sumZ (fun j => (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j) *
      (T j + (if j = m then 1 else 0))) (2 * m + 1) :=
    sumZ_dvd17 _ _ fun j hj => Int.dvd_trans (hT j hj) (Int.dvd_mul_left _ _)
  have hS : sumZ (fun j => (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j) *
      (T j + (if j = m then 1 else 0))) (2 * m + 1)
      = sumZ (fun j => (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j) * T j) (2 * m + 1)
        + (((2 * m).choose m : ℕ) : ℤ) * c ^ m := by
    have hs := sumZ_single (fun j => (((2 * m).choose j : ℕ) : ℤ) * c ^ (2 * m - j)) m
      (2 * m + 1) (by omega)
    simp only at hs
    rw [show 2 * m - m = m by omega] at hs
    rw [← hs, ← sumZ_add]
    refine sumZ_congr _ fun j _ => ?_
    by_cases h : j = m
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [hS, ← hB] at hD
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hD
  exact ⟨u + v, by linear_combination hu + hv⟩

/-! ## 4. `a_p(W17) = −φ(−17)` and `a_p(W17) ≡ a_p(W32) · 17^m` -/

theorem cntY_W17phi (p : ℕ) (x : ℤ) : cntY W17 p x = sqc p (x ^ 3 - 17 * x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, W17]; ring

theorem ap_W17_phi (p : ℕ) : apZ W17 p = -phi p (-17) := by
  have hc : (cntW W17 p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 17 * x) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 - 17 * x))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_W17phi p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - 17 * x) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + phi p (-17) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -17) = (x : ℤ) ^ 3 - 17 * x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

/-- **`a_p(W17) ≡ a_p(W32) · 17^m (mod p)`** for `p = 4m + 1` prime. -/
theorem ap_W17_cong {p m : ℕ} (hp : IsPrime p) (hm : p = 4 * m + 1) :
    (p : ℤ) ∣ apZ W17 p - apZ W32 p * 17 ^ m := by
  obtain ⟨u, hu⟩ := phi_cong17 hp hm (-17)
  obtain ⟨v, hv⟩ := phi_cong17 hp hm (-1)
  have e : (-17 : ℤ) ^ m = (-1) ^ m * 17 ^ m := by
    rw [show (-17 : ℤ) = -1 * 17 by rfl, mul_pow]
  rw [ap_W17_phi, ap_eq_phi hp]
  exact ⟨-u + 17 ^ m * v, by
    linear_combination -hu + 17 ^ m * hv + (((2 * m).choose m : ℕ) : ℤ) * e⟩

/-! ## 5. Jacobsthal with a given non-residue, and pinning down `a_p(W17)` -/

/-- **Jacobsthal's identity** with the non-residue `n` given. -/
theorem jacobsthal17 {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (n : ℕ) (hn0 : 0 < n)
    (hn : n < p) (hln : leg p n = -1) :
    phi p (-1) * phi p (-1) + phi p n * phi p n = 4 * p := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  let R : ℕ → Bool := fun c => sqc p (c : ℤ) == 2
  let Nn : ℕ → Bool := fun c => sqc p (c : ℤ) == 0
  have hcls : ∀ c, c < p → 0 < c → (R c = true ∧ Nn c = false ∧ leg p c = 1)
      ∨ (R c = false ∧ Nn c = true ∧ leg p c = -1) := by
    intro c hc h0
    rcases sqc_unit hp h3 c (not_dvd_of_lt h0 hc) with h | h
    · right
      refine ⟨?_, ?_, ?_⟩
      · change (sqc p (c : ℤ) == 2) = false; rw [h]; rfl
      · change (sqc p (c : ℤ) == 0) = true; rw [h]; rfl
      · unfold leg; rw [h]; rfl
    · left
      refine ⟨?_, ?_, ?_⟩
      · change (sqc p (c : ℤ) == 2) = true; rw [h]; rfl
      · change (sqc p (c : ℤ) == 0) = false; rw [h]; rfl
      · unfold leg; rw [h]; rfl
  have hR0 : R 0 = false := by
    change (sqc p ((0 : ℕ) : ℤ) == 2) = false
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl
  have hN0 : Nn 0 = false := by
    change (sqc p ((0 : ℕ) : ℤ) == 0) = false
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl
  let Q := sumZ (fun c => if R c then 1 else 0) p
  let N := sumZ (fun c => if Nn c then 1 else 0) p
  have hQ : (p : ℤ) = 1 + 2 * Q := by
    have e := sumZ_cast (fun c => sqc p (c : ℤ)) p
    rw [sqc_sum hp0] at e
    rw [← e, sumZ_remove _ 0 p hp0]
    change _ = 1 + 2 * sumZ (fun c => if R c then 1 else 0) p
    rw [← sumZ_mul_left, show ((sqc p ((0 : ℕ) : ℤ) : ℕ) : ℤ) = 1 by
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl]
    rw [sumZ_remove (fun c => 2 * if R c then (1 : ℤ) else 0) 0 p hp0, hR0]
    change _ = 1 + (_ + 2 * 0)
    rw [Int.mul_zero, Int.add_zero, Int.add_comm]
    congr 1
    refine sumZ_congr p fun c hc => ?_
    by_cases h0 : c = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      rcases hcls c hc (by omega) with ⟨hr, _, hl⟩ | ⟨hr, _, hl⟩
      · rw [hr]; unfold leg at hl; change _ = 2 * 1; omega
      · rw [hr]; unfold leg at hl; change _ = 2 * 0; omega
  have hQN : (p : ℤ) = 1 + Q + N := by
    have e := sumZ_const (1 : ℤ) p
    rw [Int.mul_one] at e
    rw [← e, sumZ_remove _ 0 p hp0]
    change _ = 1 + sumZ (fun c => if R c then 1 else 0) p + sumZ (fun c => if Nn c then 1 else 0) p
    rw [Int.add_assoc, ← sumZ_add, sumZ_remove (fun c => (if R c then (1 : ℤ) else 0) + if Nn c then 1 else 0)
      0 p hp0, hR0, hN0]
    change _ = 1 + (_ + (0 + 0))
    rw [Int.add_zero, Int.add_zero, Int.add_comm]
    congr 1
    refine sumZ_congr p fun c hc => ?_
    by_cases h0 : c = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      rcases hcls c hc (by omega) with ⟨hr, hnn, _⟩ | ⟨hr, hnn, _⟩
      · rw [hr, hnn]; rfl
      · rw [hr, hnn]; rfl
  have hsplit : sumZ (fun c => phi p c * phi p c) p
      = Q * (phi p (-1) * phi p (-1)) + N * (phi p n * phi p n) := by
    change _ = sumZ (fun c => if R c then 1 else 0) p * _
      + sumZ (fun c => if Nn c then 1 else 0) p * _
    rw [← sumZ_mul_right, ← sumZ_mul_right, ← sumZ_add]
    refine sumZ_congr p fun c hc => ?_
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      rw [hR0, hN0, show ((0 : ℕ) : ℤ) = 0 by rfl, phi_zero hp h3]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · rcases hcls c hc h0 with ⟨hr, hnn, hl⟩ | ⟨hr, hnn, hl⟩
      · rw [hr, hnn, phi_sq_res hp h1 c (not_dvd_of_lt h0 hc) hl]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [hr, hnn, phi_sq_non hp h3 n hn0 hn hln c (not_dvd_of_lt h0 hc) hl]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hsum := sum_phi_sq hp h1
  rw [hsplit] at hsum
  have hNQ : N = Q := by omega
  rw [hNQ] at hsum
  have hQ0 : Q ≠ 0 := by omega
  have e : Q * (phi p (-1) * phi p (-1) + phi p n * phi p n) = Q * (4 * p) := by
    have : 2 * (p : ℤ) * (p - 1) = Q * (4 * p) := by rw [hQ]; ring
    linear_combination hsum + this
  exact Int.eq_of_mul_eq_mul_left hQ0 e

theorem sq_eq17 {X Y : ℤ} (h : X * X = Y * Y) : X = Y ∨ X = -Y := by
  have : (X - Y) * (X + Y) = 0 := by linear_combination h
  rcases Int.mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem one_le_sq17 {k : ℤ} (hk : k ≠ 0) : 1 ≤ k * k := by
  rcases Int.lt_or_le 0 k with h | h
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.le_of_lt h)
    omega
  · have : 1 ≤ (-k) * (-k) := by
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -k by omega) (show 0 ≤ -k by omega)
      omega
    rw [Int.neg_mul_neg] at this; exact this

theorem ndvd_small17 {p : ℕ} {s : ℤ} (h0 : s ≠ 0) (hs : s * s < (p : ℤ) * p) :
    ¬ (p : ℤ) ∣ s := by
  intro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by intro h; subst h; apply h0; rw [hk, Int.mul_zero]
  have h1 := one_le_sq17 hk0
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (Int.natCast_nonneg p)
    (Int.natCast_nonneg p))
  have e : s * s = (p : ℤ) * p * (k * k) := by rw [hk]; ring
  rw [← e, Int.mul_one] at h2
  omega

theorem dvd_neg_or17 {p : ℕ} {X D : ℤ} (h : D = X ∨ D = -X) (hd : (p : ℤ) ∣ D) : (p : ℤ) ∣ X := by
  obtain ⟨k, hk⟩ := hd
  rcases h with h | h
  · exact ⟨k, by rw [← h, hk]⟩
  · exact ⟨-k, by linear_combination h - hk⟩

/-- **Pinning down `a_p(W17)`**: for `p ≡ 1 (mod 4)` prime, `p ≠ 17`, primary `p = a² + b²`,
`a_p(W17) ∈ {±2a, ±2b}`; so a congruence mod `p` with one of these values is an equality. -/
theorem ap_W17_pin {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (h17 : p ≠ 17) (a b T : ℤ)
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1)
    (hT : T = 2 * a ∨ T = -(2 * a) ∨ T = 2 * b ∨ T = -(2 * b))
    (hd : (p : ℤ) ∣ apZ W17 p - T) : apZ W17 p = T := by
  have h3 := p3 hp h1
  have hp2 := hp.1
  -- the residue `n ≡ −17` in `(0, p)`
  have h17m : 17 % p ≠ 0 := by
    intro h
    rcases isPrime17.2 p (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hlt : 17 % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨q, hq⟩ := cast_nat_mod 17 p
  have hn : (p : ℤ) ∣ ((p - 17 % p : ℕ) : ℤ) - (-17) :=
    ⟨1 + q, by
      have : ((p - 17 % p : ℕ) : ℤ) = (p : ℤ) - ((17 % p : ℕ) : ℤ) := by omega
      rw [this, hq]; push_cast; ring⟩
  have hn0 : 0 < p - 17 % p := by omega
  have hnp : p - 17 % p < p := by omega
  have hnd : ¬ (p : ℤ) ∣ (-17 : ℤ) := by
    intro ⟨k, hk⟩; apply not_dvd_of_lt hn0 hnp
    obtain ⟨l, hl⟩ := hn
    exact ⟨l + k, by linear_combination hl + hk⟩
  -- `a_p(W32) = 2a`
  have hg := gauss_formula hp h1 a b hab hb h4
  rw [ap_eq_phi hp] at hg
  have hA : apZ W17 p = 2 * a ∨ apZ W17 p = -(2 * a) ∨ apZ W17 p = 2 * b ∨ apZ W17 p = -(2 * b) := by
    rw [ap_W17_phi]
    rcases leg_unit hp h3 (-17) hnd with hl | hl
    · have e := phi_sq_res hp h1 (-17) hnd hl
      have e' : (-phi p (-17)) * (-phi p (-17)) = (2 * a) * (2 * a) := by
        linear_combination e - (phi p (-1) - 2 * a) * hg
      rcases sq_eq17 e' with h | h
      · left; exact h
      · right; left; exact h
    · have hln : leg p ((p - 17 % p : ℕ) : ℤ) = -1 := by rw [leg_congr p hn, hl]
      have e := phi_sq_non hp h3 _ hn0 hnp hln (-17) hnd hl
      have j := jacobsthal17 hp h1 _ hn0 hnp hln
      have e' : (-phi p (-17)) * (-phi p (-17)) = (2 * b) * (2 * b) := by
        linear_combination e + j + 4 * hab + (phi p (-1) - 2 * a) * hg
      rcases sq_eq17 e' with h | h
      · right; right; left; exact h
      · right; right; right; exact h
  -- non-divisibilities
  have hpa : ¬ (p : ℤ) ∣ a := not_dvd_two_sq hp h3 hab
  have hpb : ¬ (p : ℤ) ∣ b := not_dvd_two_sq hp h3 (by rw [hab]; ring)
  have hp2' : ¬ (p : ℤ) ∣ 2 := not_dvd_small h3 (by decide) (by decide)
  have nd2 : ∀ X : ℤ, ¬ (p : ℤ) ∣ X → ¬ (p : ℤ) ∣ 2 * X := fun X hX h =>
    (zdvd_mul hp _ _ h).elim hp2' hX
  have hsq : ∀ s t : ℤ, (s + t) * (s + t) ≤ 2 * (s ^ 2 + t ^ 2) := by
    intro s t
    have : 0 ≤ (s - t) * (s - t) := by
      rcases Int.le_total 0 (s - t) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have e : 2 * (s ^ 2 + t ^ 2) = (s + t) * (s + t) + (s - t) * (s - t) := by ring
    omega
  have hpp : 2 * (p : ℤ) < (p : ℤ) * p := by
    have := Int.mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ p by omega) (Int.natCast_nonneg p)
    omega
  have hpP : ¬ (p : ℤ) ∣ a + b := ndvd_small17 (by omega)
    (by have := hsq a b; rw [← hab] at this; omega)
  have hpM : ¬ (p : ℤ) ∣ a - b := ndvd_small17 (by omega)
    (by have := hsq a (-b); rw [show (-b) ^ 2 = b ^ 2 by ring, ← hab] at this
        rw [show a - b = a + -b by ring]; omega)
  have nA := nd2 _ (nd2 _ hpa)
  have nB := nd2 _ (nd2 _ hpb)
  have nP := nd2 _ hpP
  have nM := nd2 _ hpM
  rcases hA with hA | hA | hA | hA <;> rcases hT with hT | hT | hT | hT <;> subst hT <;>
    rw [hA] at hd ⊢ <;>
    first
    | exact (nA (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nB (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nP (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nM (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim

end TDLean.Millennium.BSD.CF
