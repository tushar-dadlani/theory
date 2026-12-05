import TDLean.Millennium.BSDp1BCCong

/-!
# Every prime `p ≡ 1 (mod 8)` is `x² + 8y²`, choice-free

* `exists_sqrt_neg_two`: `−2` is a square mod `p` (`(−2/p) = (−1/p)(2/p) = 1`);
* **`desc`** (Euler's descent for `x² + 2y²`): `m p = a² + 2b²` with `0 < m < p` ⟹
  `p = x² + 2y²`. Reduce `a, b` to `a', b'` with `|a'|, |b'| ≤ m/2`; then `a'² + 2b'² = m r` with
  `0 < r < m` (`r = 0` would give `m ∣ p`), and
  `(a² + 2b²)(a'² + 2b'²) = (aa' + 2bb')² + 2(ab' − a'b)²` with both terms divisible by `m`, so
  `r p = U² + 2V²`;
* **`rep_x2_8y2`**: `p = x² + 8y²` with `x, y ∈ ℕ` (`p = X² + 2Y²` forces `Y` even mod 8).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.BC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.P1 (three_leP1 leg_two_p1)

/-- `−2` is a square mod a prime `p ≡ 1 (mod 8)`. -/
theorem exists_sqrt_neg_two {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∃ s : ℕ, s < p ∧ (p : ℤ) ∣ (s : ℤ) ^ 2 + 2 := by
  have h3 := three_leP1 hp h8
  have hl : leg p (-2) = 1 := by
    rw [show (-2 : ℤ) = -1 * 2 by rfl, leg_mul hp h3, leg_neg_one hp (by omega),
      leg_two_p1 hp h8]; rfl
  have hs : sqc p (-2) ≠ 0 := by
    intro h; unfold leg at hl; rw [h] at hl; exact absurd hl (by decide)
  obtain ⟨s, hs, hz⟩ := sumN_witness _ p hs
  obtain ⟨c, hc⟩ := (zmodz_iff p _).mp hz
  exact ⟨s, hs, ⟨c, by linear_combination hc⟩⟩

theorem sq_nonneg' (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [show a ^ 2 = a * a by ring]
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem eq_zero_of_sq {a : ℤ} (h : a ^ 2 = 0) : a = 0 := by
  rw [show a ^ 2 = a * a by ring] at h
  exact (Int.mul_eq_zero.mp h).elim id id

/-- `4a² ≤ M²` from `−M ≤ 2a ≤ M`. -/
theorem four_sq_le {M a : ℤ} (h1 : -M ≤ 2 * a) (h2 : 2 * a ≤ M) : 4 * a ^ 2 ≤ M ^ 2 := by
  have := Int.mul_nonneg (show 0 ≤ M - 2 * a by omega) (show 0 ≤ M + 2 * a by omega)
  rw [show (M - 2 * a) * (M + 2 * a) = M ^ 2 - 4 * a ^ 2 by ring] at this
  omega

/-- The centred residue: `a = a' + M q` with `−M ≤ 2a' ≤ M`. -/
theorem centred (a M : ℤ) (hM : 0 < M) : ∃ a' q : ℤ, a = a' + M * q ∧ -M ≤ 2 * a' ∧ 2 * a' ≤ M := by
  have e := Int.emod_add_mul_ediv (a + M / 2) M
  have h0 := Int.emod_nonneg (a + M / 2) (show M ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (a + M / 2) hM
  refine ⟨(a + M / 2) % M - M / 2, (a + M / 2) / M, ?_, ?_, ?_⟩
  · generalize M * ((a + M / 2) / M) = T at e ⊢
    omega
  · omega
  · omega

/-- **Euler's descent for `x² + 2y²`.** -/
theorem desc {p : ℕ} (hp : IsPrime p) :
    ∀ m : ℕ, 0 < m → m < p → ∀ a b : ℤ, (m : ℤ) * p = a ^ 2 + 2 * b ^ 2 →
      ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0 hmp a b hab
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨a, b, by rw [← hab]; push_cast; ring⟩
    have hm2 : 2 ≤ m := by omega
    generalize hM : (m : ℤ) = M at hab
    have hMpos : 0 < M := by omega
    obtain ⟨a', qa, ha, ha1, ha2⟩ := centred a M hMpos
    obtain ⟨b', qb, hb, hb1, hb2⟩ := centred b M hMpos
    subst ha hb
    have hA := four_sq_le ha1 ha2
    have hB := four_sq_le hb1 hb2
    -- `a'² + 2b'² = M r`
    generalize hr : (p : ℤ) - 2 * a' * qa - M * qa ^ 2 - 4 * b' * qb - 2 * M * qb ^ 2 = r
    have h1 : M * r = a' ^ 2 + 2 * b' ^ 2 := by rw [← hr]; linear_combination hab
    have hpa := sq_nonneg' a'
    have hpb := sq_nonneg' b'
    -- `0 ≤ r` and `4 r ≤ 3 M`
    have hr0 : 0 ≤ r := by
      rcases Int.lt_or_le r 0 with h | h
      · have := Int.mul_neg_of_pos_of_neg hMpos h; omega
      · exact h
    have hr3 : 4 * r ≤ 3 * M := by
      have e : M * (3 * M - 4 * r) = 3 * M ^ 2 - 4 * (a' ^ 2 + 2 * b' ^ 2) := by
        rw [← h1]; ring
      rcases Int.lt_or_le (3 * M - 4 * r) 0 with h | h
      · have := Int.mul_neg_of_pos_of_neg hMpos h; omega
      · omega
    -- `r ≠ 0`, else `M ∣ p`
    have hrne : r ≠ 0 := by
      intro e0
      rw [e0, Int.mul_zero] at h1
      have ea : a' = 0 := eq_zero_of_sq (by omega)
      have eb : b' = 0 := eq_zero_of_sq (by omega)
      subst ea eb
      have e2 : M * p = M * (M * (qa ^ 2 + 2 * qb ^ 2)) := by linear_combination hab
      have e3 := Int.eq_of_mul_eq_mul_left (by omega) e2
      have hd : (m : ℤ) ∣ (p : ℤ) := ⟨qa ^ 2 + 2 * qb ^ 2, by rw [hM]; exact e3⟩
      rcases hp.2 m (Int.ofNat_dvd.mp hd) with e | e <;> omega
    -- `r p = U² + 2V²`
    have h2 : M * (r + qa * a' + 2 * qb * b') = (a' + M * qa) * a' + 2 * ((b' + M * qb) * b') := by
      linear_combination h1
    have h3 : M * (qa * b' - qb * a') = (a' + M * qa) * b' - a' * (b' + M * qb) := by ring
    generalize r + qa * a' + 2 * qb * b' = U at h2
    generalize qa * b' - qb * a' = V at h3
    have h4 : M * M * (r * p) = M * M * (U ^ 2 + 2 * V ^ 2) := by
      linear_combination (M * p) * h1 + (a' ^ 2 + 2 * b' ^ 2) * hab
        - (M * U + ((a' + M * qa) * a' + 2 * ((b' + M * qb) * b'))) * h2
        - 2 * (M * V + ((a' + M * qa) * b' - a' * (b' + M * qb))) * h3
    have h5 := Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega) (by omega)) h4
    have hrn : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    exact ih r.toNat (by omega) (by omega) (by omega) U V (by rw [hrn, ← h5, Int.mul_comm])

theorem sq8_mod : ∀ r, r < 8 → r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by decide
theorem sq8_odd : ∀ r, r < 8 → r % 2 = 1 → r ^ 2 % 8 = 1 := by decide

theorem natAbs_sq_eq (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  rw [Nat.cast_pow, Int.natAbs_sq]

/-- **Every prime `p ≡ 1 (mod 8)` is `x² + 8y²`.** -/
theorem rep_x2_8y2 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∃ x y : ℕ, p = x ^ 2 + 8 * y ^ 2 := by
  have h3 := three_leP1 hp h8
  obtain ⟨s, hs, ⟨m, hm⟩⟩ := exists_sqrt_neg_two hp h8
  -- `s² + 2 = m p` with `0 < m < p`
  have hm0 : 0 < m := by
    rcases Int.lt_or_le m 1 with h | h
    · exfalso
      have := Int.mul_le_mul_of_nonneg_left (show m ≤ 0 by omega) (show (0 : ℤ) ≤ p by omega)
      have := sq_nonneg' (s : ℤ)
      omega
    · omega
  have hmp : m < p := by
    rcases Int.lt_or_le m p with h | h
    · exact h
    · exfalso
      have e1 := Int.mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ p by omega)
      have e2 : (s : ℤ) ^ 2 ≤ ((p : ℤ) - 1) ^ 2 := by
        have := Int.mul_le_mul (show (s : ℤ) ≤ p - 1 by omega) (show (s : ℤ) ≤ p - 1 by omega)
          (by omega) (by omega)
        rw [show (s : ℤ) ^ 2 = s * s by ring, show ((p : ℤ) - 1) ^ 2 = (p - 1) * (p - 1) by ring]
        exact this
      rw [show ((p : ℤ) - 1) ^ 2 = p * p - 2 * p + 1 by ring] at e2
      generalize (p : ℤ) * p = P2 at e1 e2
      generalize (p : ℤ) * m = Pm at e1 hm
      omega
  have hmn : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  obtain ⟨X, Y, hXY⟩ := desc hp m.toNat (by omega) (by omega) s 1
    (by rw [hmn, Int.mul_comm, ← hm]; ring)
  -- to `ℕ`
  have hN : p = X.natAbs ^ 2 + 2 * Y.natAbs ^ 2 := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_add, Nat.cast_mul, natAbs_sq_eq, natAbs_sq_eq, hXY]; rfl
  generalize X.natAbs = x at hN
  generalize Y.natAbs = y at hN
  -- `y` is even
  have hy : y % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one y with e | e
    · exact e
    · exfalso
      have ey : y ^ 2 % 8 = 1 := by
        rw [Nat.pow_mod]; exact sq8_odd _ (Nat.mod_lt _ (by decide)) (by omega)
      have ex := sq8_mod (x % 8) (Nat.mod_lt _ (by decide))
      rw [← Nat.pow_mod] at ex
      omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
  exact ⟨x, t, by rw [hN]; ring⟩

end TDLean.Millennium.BSD.BC
