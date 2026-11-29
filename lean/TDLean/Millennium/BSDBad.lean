import TDLean.Millennium.BSDCount

/-!
# `|a_p| ≤ 1` at every bad prime, choice-free

At a prime `p ∣ Δ` the reduction is singular and `a_p ∈ {−1, 0, 1}` (split / non-split
multiplicative, additive). Tier `[propext, Quot.sound]`.

* `p ≥ 5` (`apZ_bad_five`): the short model `X³ + AX + B` has `p ∣ 4A³ + 27B²`, so it is
  `(X − r)²(X + 2r)` mod `p` (`singular_factor`, with `r = −3B/(2A)`, or `r = 0` if `p ∣ A`).
  Writing `q(u) = #{Y : Y² ≡ u}`: `q(c²u) = q(u)` for `p ∤ c` (`sqc_mul_sq`, by `reindex`),
  `q(0) = 1`, `Σ_u q(u) = p` (`sqc_sum`), so `Σ_X q(f(X)) = p + 1 − q(3r)`
  (`sum_sqc_singular`) and **`a_p = q(3r) − 1`**, with `0 ≤ q ≤ 2`.
* `p = 2, 3` (`apZ_bad_small`): the count and `Δ` only depend on the coefficients mod `p`
  (`cntW_red`, `disc_red`, with hand-made congruence lemmas `cg_*`, since mathlib's
  `Int.ModEq` lemmas carry `Classical.choice`); every singular curve over `𝔽₂`, `𝔽₃` is then
  checked by `decide +kernel` (`small_bad_two`, `small_bad_three`, tier `[propext]`).
* **`apZ_bad`**: `−1 ≤ a_p ≤ 1` at every bad prime.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Counting square roots mod `p` -/

section Squares

/-- `#{Y < p : Y² ≡ u (mod p)}`. -/
def sqc (p : ℕ) (u : ℤ) : ℕ := sumN (fun Y => ind (zmodz p ((Y : ℤ) ^ 2 - u))) p

theorem sqc_congr (p : ℕ) {u v : ℤ} (h : (p : ℤ) ∣ u - v) : sqc p u = sqc p v :=
  sumN_congr p fun Y _ => congrArg ind (zmodz_congr p (by
    obtain ⟨k, hk⟩ := h; exact ⟨-k, by linear_combination -hk⟩))

/-- The curve `y² = u` (all other coefficients `0`), to reuse `cntY_le_two`. -/
def Wsq (u : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, u⟩

theorem sqc_eq_cntY (p : ℕ) (u : ℤ) : sqc p u = cntY (Wsq u) p 0 :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, Wsq]; ring

theorem sqc_le_two {p : ℕ} (hp : IsPrime p) (u : ℤ) : sqc p u ≤ 2 := by
  rw [sqc_eq_cntY]; exact cntY_le_two _ hp 0

/-- Any `c` with `p ∤ c` is invertible mod a prime `p` (Bezout). -/
theorem exists_inv' {p : ℕ} (hp : IsPrime p) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ∃ c' : ℤ, (c * c') % p = 1 := by
  have hp2 := hp.1
  have hg : Nat.gcd c.natAbs p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right c.natAbs p) with h | h
    · exact h
    · exfalso; apply hc
      have hd : p ∣ c.natAbs := h ▸ Nat.gcd_dvd_left c.natAbs p
      exact Int.natAbs_dvd_natAbs.mp hd
  have hb := Nat.gcd_eq_gcd_ab c.natAbs p
  rw [hg] at hb
  rcases Int.natAbs_eq c with hc' | hc'
  · refine ⟨Nat.gcdA c.natAbs p, ?_⟩
    have : c * Nat.gcdA c.natAbs p = 1 + p * (-(Nat.gcdB c.natAbs p)) := by
      linear_combination (Nat.gcdA c.natAbs p : ℤ) * hc' - hb
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  · refine ⟨-(Nat.gcdA c.natAbs p), ?_⟩
    have : c * -(Nat.gcdA c.natAbs p) = 1 + p * (-(Nat.gcdB c.natAbs p)) := by
      linear_combination (-(Nat.gcdA c.natAbs p : ℤ)) * hc' - hb
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by decide) (by omega)

/-- `#{Y : Y² ≡ c²u} = #{Y : Y² ≡ u}` for `p ∤ c`. -/
theorem sqc_mul_sq {p : ℕ} (hp : IsPrime p) (c u : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    sqc p (c ^ 2 * u) = sqc p u := by
  obtain ⟨c', hc'⟩ := exists_inv' hp c hc
  have hp0 : 0 < p := by have := hp.1; omega
  let g : ℤ → ℕ := fun Y => ind (zmodz p (Y ^ 2 - c ^ 2 * u))
  have hg : ∀ z, g z = g (z % p) := fun z => by
    change ind _ = ind _
    congr 1; apply zmodz_congr
    obtain ⟨k, hk⟩ := dvd_sub_emod p z
    exact ⟨k * (z + z % p), by linear_combination (z + z % p) * hk⟩
  have h1 := reindex p hp0 g hg c c' 0 hc'
  unfold sqc
  rw [← h1]
  refine sumN_congr p fun Y _ => ?_
  change ind _ = ind _
  congr 1
  apply zmodz_eq_of_iff
  have e : (c * Y + 0) ^ 2 - c ^ 2 * u = c ^ 2 * ((Y : ℤ) ^ 2 - u) := by ring
  rw [e]
  constructor
  · intro h
    rcases zdvd_mul hp _ _ h with h | h
    · exfalso; apply hc
      rcases zdvd_mul hp c c (by rwa [sq] at h) with h' | h' <;> exact h'
    · exact h
  · intro h; exact Int.dvd_trans h (Int.dvd_mul_left _ _)

/-- `#{Y : Y² ≡ 0} = 1`. -/
theorem sqc_zero {p : ℕ} (hp : IsPrime p) : sqc p 0 = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  unfold sqc
  rw [sumN_congr p (h := fun Y => if Y = 0 then (fun _ => 1) Y else 0) fun Y hY => ?_]
  · exact sumN_single _ 0 p hp0
  · change ind _ = if Y = 0 then 1 else 0
    by_cases h0 : Y = 0
    · subst h0; rw [if_pos rfl]
      have : zmodz p (((0 : ℕ) : ℤ) ^ 2 - 0) = true := (zmodz_iff p _).mpr ⟨0, by simp⟩
      rw [this]; rfl
    · rw [if_neg h0]
      cases hz : zmodz p ((Y : ℤ) ^ 2 - 0)
      · rfl
      · exfalso
        have h := (zmodz_iff p _).mp hz
        rw [sub_zero, sq] at h
        rcases zdvd_mul hp _ _ h with h | h <;>
        · obtain ⟨k, hk⟩ := h
          have : (Y : ℤ) < p := by omega
          have : 0 < (Y : ℤ) := by omega
          rcases Int.lt_or_le k 1 with hk1 | hk1
          · have : k ≤ 0 := by omega
            have := Int.mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ p by omega)
            omega
          · have := Int.mul_le_mul_of_nonneg_left hk1 (show (0 : ℤ) ≤ p by omega)
            omega

theorem sumN_one : ∀ m, sumN (fun _ => 1) m = m
  | 0 => rfl
  | m + 1 => by change sumN (fun _ => 1) m + 1 = m + 1; rw [sumN_one m]

/-- `Σ_{u<p} #{Y : Y² ≡ u} = p`: each `Y` has exactly one square residue. -/
theorem sqc_sum {p : ℕ} (hp : 0 < p) : sumN (fun u => sqc p u) p = p := by
  unfold sqc
  rw [sumN_swap]
  have : ∀ Y, Y < p → sumN (fun u => ind (zmodz p ((Y : ℤ) ^ 2 - (u : ℕ)))) p = 1 := by
    intro Y _
    rw [sumN_congr p (h := fun u => if u = (((Y : ℤ) ^ 2) % p).toNat then (fun _ => 1) u else 0)
      fun u hu => ?_]
    · exact sumN_single _ _ p (by
        have h1 := Int.emod_lt_of_pos ((Y : ℤ) ^ 2) (show (0 : ℤ) < p by omega)
        have h2 := Int.emod_nonneg ((Y : ℤ) ^ 2) (show (p : ℤ) ≠ 0 by omega)
        omega)
    · have hc := cast_toNat_emod hp ((Y : ℤ) ^ 2)
      have key : zmodz p ((Y : ℤ) ^ 2 - (u : ℕ)) = true ↔ u = (((Y : ℤ) ^ 2) % p).toNat := by
        rw [zmodz_iff]
        constructor
        · intro h
          have := (emod_eq_iff p ((Y : ℤ) ^ 2) (u : ℤ) (by omega) (by omega)).mpr h
          omega
        · intro h
          have e : ((u : ℕ) : ℤ) = ((Y : ℤ) ^ 2) % p := by rw [h, hc]
          rw [e]; exact dvd_sub_emod p _
      change ind _ = if u = (((Y : ℤ) ^ 2) % p).toNat then 1 else 0
      by_cases h : u = (((Y : ℤ) ^ 2) % p).toNat
      · rw [if_pos h, key.mpr h]; rfl
      · rw [if_neg h]
        cases hz : zmodz p ((Y : ℤ) ^ 2 - (u : ℕ))
        · rfl
        · exact absurd (key.mp hz) h
  rw [sumN_congr p (h := fun _ => 1) this, sumN_one]

end Squares

/-! ## 2. A singular short cubic is `(X − r)²(X + 2r)` -/

/-- **Singular factorisation**: if `p ≥ 5` divides `4A³ + 27B²`, then
`X³ + AX + B ≡ (X − r)²(X + 2r) (mod p)` for some `r`. -/
theorem singular_factor {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (A B : ℤ)
    (hd : (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2) :
    ∃ r : ℤ, ∀ X : ℤ, (p : ℤ) ∣ (X ^ 3 + A * X + B) - (X - r) ^ 2 * (X + 2 * r) := by
  suffices H : ∃ r : ℤ, (p : ℤ) ∣ A + 3 * r ^ 2 ∧ (p : ℤ) ∣ B - 2 * r ^ 3 by
    obtain ⟨r, ⟨m1, h1⟩, ⟨m2, h2⟩⟩ := H
    exact ⟨r, fun X => ⟨m1 * X + m2, by linear_combination X * h1 + h2⟩⟩
  obtain ⟨m, hm⟩ := hd
  by_cases hA : (p : ℤ) ∣ A
  · refine ⟨0, by simpa using hA, ?_⟩
    obtain ⟨a, ha⟩ := hA
    have hB2 : (p : ℤ) ∣ 2 ^ 0 * 3 ^ 3 * (B * B) :=
      ⟨m - 4 * p ^ 2 * a ^ 3, by rw [ha] at hm; linear_combination hm⟩
    have hBB := dvd_cancel_smooth hp h5 0 3 _ hB2
    rcases zdvd_mul hp _ _ hBB with h | h <;> simpa using h
  · have h2A : ¬ (p : ℤ) ∣ 2 * A := fun h => by
      rcases zdvd_mul hp _ _ h with h | h
      · exact not_dvd_smooth hp h5 1 0 (by simpa using h)
      · exact hA h
    obtain ⟨t, ht⟩ := exists_inv' hp (2 * A) h2A
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * A * t = 1 + p * k :=
      ⟨2 * A * t / p, by have := Int.emod_add_mul_ediv (2 * A * t) p; linear_combination -this + ht⟩
    refine ⟨-3 * B * t, ?_, ?_⟩
    · have h4 : (p : ℤ) ∣ 2 ^ 2 * 3 ^ 0 * (A * (A * (A + 3 * (-3 * B * t) ^ 2))) :=
        ⟨m + 27 * B ^ 2 * (2 * k + p * k ^ 2), by
          linear_combination hm + 27 * B ^ 2 * (2 * A * t + 1 + p * k) * hk⟩
      have := dvd_cancel_smooth hp h5 2 0 _ h4
      exact (zdvd_mul hp _ _ ((zdvd_mul hp _ _ this).resolve_left hA)).resolve_left hA
    · have h8 : (p : ℤ) ∣ 2 ^ 3 * 3 ^ 0 * (A * (A * (A * (B - 2 * (-3 * B * t) ^ 3)))) :=
        ⟨2 * B * m + 54 * B ^ 3 * (3 * k + 3 * p * k ^ 2 + p ^ 2 * k ^ 3), by
          linear_combination 2 * B * hm + 54 * B ^ 3 *
            ((2 * A * t) ^ 2 + 2 * A * t * (1 + p * k) + (1 + p * k) ^ 2) * hk⟩
      have := dvd_cancel_smooth hp h5 3 0 _ h8
      have := (zdvd_mul hp _ _ this).resolve_left hA
      have := (zdvd_mul hp _ _ this).resolve_left hA
      exact (zdvd_mul hp _ _ this).resolve_left hA

/-! ## 3. The count on a singular cubic -/

/-- Replacing one term of a sum. -/
theorem sumN_replace (g h : ℕ → ℕ) (X0 : ℕ) : ∀ m, X0 < m → (∀ X, X < m → X ≠ X0 → g X = h X) →
    sumN g m + h X0 = sumN h m + g X0
  | 0, hX, _ => absurd hX (Nat.not_lt_zero _)
  | m + 1, hX, H => by
    change sumN g m + g m + h X0 = sumN h m + h m + g X0
    by_cases hm : m = X0
    · subst hm
      rw [sumN_congr m (g := g) (h := h) fun X hX => H X (by omega) (by omega)]
      omega
    · have ih := sumN_replace g h X0 m (by omega) fun X hX hX0 => H X (by omega) hX0
      rw [H m (by omega) hm]
      omega

/-- **The count on a singular cubic**: if `f(X) ≡ (X − r)²(X + 2r)`, then
`Σ_{X<p} #{Y : Y² ≡ f(X)} = p + 1 − #{Y : Y² ≡ 3r}`. -/
theorem sum_sqc_singular {p : ℕ} (hp : IsPrime p) (f : ℤ → ℤ) (r : ℤ)
    (hf : ∀ X, (p : ℤ) ∣ f X - (X - r) ^ 2 * (X + 2 * r)) :
    sumN (fun X => sqc p (f X)) p + sqc p (3 * r) = p + 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  set X0 : ℕ := (r % p).toNat
  have hX0 : ((X0 : ℕ) : ℤ) = r % p := cast_toNat_emod hp0 r
  have hX0p : X0 < p := by
    have h1 := Int.emod_lt_of_pos r (show (0 : ℤ) < p by omega); omega
  have hdX0 : (p : ℤ) ∣ (X0 : ℤ) - r := by
    rw [hX0]; obtain ⟨k, hk⟩ := dvd_sub_emod p r; exact ⟨-k, by linear_combination -hk⟩
  -- off `X0`, the factor `(X − r)²` is a nonzero square
  have hoff : ∀ X, X < p → X ≠ X0 → sqc p (f X) = sqc p ((X : ℤ) + 2 * r) := by
    intro X hX hne
    have hnd : ¬ (p : ℤ) ∣ (X : ℤ) - r := by
      intro h
      apply hne
      have := (emod_eq_iff p r (X : ℤ) (by omega) (by omega)).mpr
        (by obtain ⟨k, hk⟩ := h; exact ⟨-k, by linear_combination -hk⟩)
      omega
    rw [sqc_congr p (hf X), sqc_mul_sq hp _ _ hnd]
  have hg0 : sqc p (f X0) = 1 := by
    rw [sqc_congr p (u := f X0) (v := 0) ?_, sqc_zero hp]
    obtain ⟨k, hk⟩ := hdX0
    obtain ⟨l, hl⟩ := hf X0
    exact ⟨l + k ^ 2 * p * ((X0 : ℤ) + 2 * r), by rw [sub_zero]; linear_combination hl +
      ((X0 : ℤ) + 2 * r) * ((X0 : ℤ) - r + p * k) * hk⟩
  have hh0 : sqc p ((X0 : ℤ) + 2 * r) = sqc p (3 * r) :=
    sqc_congr p (by obtain ⟨k, hk⟩ := hdX0; exact ⟨k, by linear_combination hk⟩)
  have hsum : sumN (fun X => sqc p ((X : ℤ) + 2 * r)) p = p := by
    have hper : ∀ z, sqc p z = sqc p (z % p) := fun z => sqc_congr p (by
      obtain ⟨k, hk⟩ := dvd_sub_emod p z; exact ⟨k, hk⟩)
    have h11 : ((1 : ℤ) * 1) % p = 1 := by
      have := hp.1; rw [Int.one_mul]; exact Int.emod_eq_of_lt (by decide) (by omega)
    have := reindex p hp0 (sqc p) hper 1 1 (2 * r) h11
    calc sumN (fun X => sqc p ((X : ℤ) + 2 * r)) p
        = sumN (fun y => sqc p (1 * (y : ℤ) + 2 * r)) p :=
          sumN_congr p fun X _ => by rw [Int.one_mul]
      _ = sumN (fun y => sqc p (y : ℤ)) p := this
      _ = p := sqc_sum hp0
  have := sumN_replace (fun X => sqc p (f X)) (fun X => sqc p ((X : ℤ) + 2 * r)) X0 p hX0p hoff
  simp only at this
  rw [hsum, hg0, hh0] at this
  exact this

/-! ## 4. `|a_p| ≤ 1` at bad primes `p ≥ 5` -/

/-- **At a bad prime `p ≥ 5`, `a_p = #{Y : Y² ≡ 3r} − 1 ∈ {−1, 0, 1}`.** -/
theorem apZ_bad_five (W : WeierstrassCurve ℤ) {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (hbad : (p : ℤ) ∣ W.Δ) : -1 ≤ apZ W p ∧ apZ W p ≤ 1 := by
  have hd : (p : ℤ) ∣ 4 * (-27 * W.c₄) ^ 3 + 27 * (-54 * W.c₆) ^ 2 := by
    rw [short_disc]; obtain ⟨k, hk⟩ := hbad
    exact ⟨2 ^ 8 * 3 ^ 12 * (-k), by rw [hk]; ring⟩
  obtain ⟨r, hr⟩ := singular_factor hp h5 _ _ hd
  have hc := sum_sqc_singular hp (fS W) r (fun X => by
    have := hr X; simp only [fS]; exact this)
  have hW := cntW_eq_sumS W hp h5
  have h2 := sqc_le_two hp (3 * r)
  have e : sumN (fun X => cntS W p X) p = sumN (fun X => sqc p (fS W X)) p := rfl
  rw [← e, ← hW] at hc
  unfold apZ
  constructor <;> omega

/-! ## 5. `p = 2, 3`: reduce the coefficients and check every curve -/

section Small

/-- Congruence mod `p`, as divisibility of the difference. -/
def Cg (p : ℕ) (x y : ℤ) : Prop := (p : ℤ) ∣ x - y

theorem cg_refl (p : ℕ) (x : ℤ) : Cg p x x := ⟨0, by ring⟩
theorem cg_add {p : ℕ} {x y x' y' : ℤ} (h : Cg p x x') (h' : Cg p y y') :
    Cg p (x + y) (x' + y') := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; exact ⟨a + b, by linear_combination ha + hb⟩
theorem cg_sub {p : ℕ} {x y x' y' : ℤ} (h : Cg p x x') (h' : Cg p y y') :
    Cg p (x - y) (x' - y') := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; exact ⟨a - b, by linear_combination ha - hb⟩
theorem cg_neg {p : ℕ} {x x' : ℤ} (h : Cg p x x') : Cg p (-x) (-x') := by
  obtain ⟨a, ha⟩ := h; exact ⟨-a, by linear_combination -ha⟩
theorem cg_mul {p : ℕ} {x y x' y' : ℤ} (h : Cg p x x') (h' : Cg p y y') :
    Cg p (x * y) (x' * y') := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
  exact ⟨a * y + x' * b, by linear_combination y * ha + x' * hb⟩
theorem cg_pow {p : ℕ} {x x' : ℤ} (h : Cg p x x') : ∀ n : ℕ, Cg p (x ^ n) (x' ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact cg_refl p 1
  | n + 1 => by rw [pow_succ, pow_succ]; exact cg_mul (cg_pow h n) h
theorem cg_emod (p : ℕ) (x : ℤ) : Cg p x (x % p) := dvd_sub_emod p x

/-- The coefficients reduced into `[0, p)`. -/
def red (W : WeierstrassCurve ℤ) (p : ℕ) : WeierstrassCurve ℤ :=
  ⟨W.a₁ % p, W.a₂ % p, W.a₃ % p, W.a₄ % p, W.a₆ % p⟩

theorem cntW_red (W : WeierstrassCurve ℤ) (p : ℕ) : cntW W p = cntW (red W p) p := by
  refine sumN_congr p fun x _ => sumN_congr p fun y _ => congrArg ind (zmodz_congr p ?_)
  have h := cg_sub (cg_add (cg_add (cg_pow (cg_refl p (y : ℤ)) 2)
    (cg_mul (cg_mul (cg_emod p W.a₁) (cg_refl p (x : ℤ))) (cg_refl p (y : ℤ))))
    (cg_mul (cg_emod p W.a₃) (cg_refl p (y : ℤ))))
    (cg_add (cg_add (cg_add (cg_pow (cg_refl p (x : ℤ)) 3)
      (cg_mul (cg_emod p W.a₂) (cg_pow (cg_refl p (x : ℤ)) 2)))
      (cg_mul (cg_emod p W.a₄) (cg_refl p (x : ℤ)))) (cg_emod p W.a₆))
  exact h

theorem apZ_red (W : WeierstrassCurve ℤ) (p : ℕ) : apZ W p = apZ (red W p) p := by
  unfold apZ; rw [cntW_red]

theorem disc_red (W : WeierstrassCurve ℤ) (p : ℕ) : Cg p W.Δ (red W p).Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, red]
  have h1 := cg_emod p W.a₁
  have h2 := cg_emod p W.a₂
  have h3 := cg_emod p W.a₃
  have h4 := cg_emod p W.a₄
  have h6 := cg_emod p W.a₆
  repeat' first
    | exact cg_refl p _
    | assumption
    | apply cg_add
    | apply cg_sub
    | apply cg_mul
    | apply cg_neg
    | apply cg_pow

/-- The curve with coefficients `(a₁, a₂, a₃, a₄, a₆)`. -/
def mkW (a₁ a₂ a₃ a₄ a₆ : ℕ) : WeierstrassCurve ℤ := ⟨a₁, a₂, a₃, a₄, a₆⟩

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- Every singular Weierstrass curve over `𝔽₂` has `|a₂| ≤ 1`. -/
theorem small_bad_two : ∀ a₁, a₁ < 2 → ∀ a₂, a₂ < 2 → ∀ a₃, a₃ < 2 → ∀ a₄, a₄ < 2 →
    ∀ a₆, a₆ < 2 → zmodz 2 (mkW a₁ a₂ a₃ a₄ a₆).Δ = true →
      -1 ≤ apZ (mkW a₁ a₂ a₃ a₄ a₆) 2 ∧ apZ (mkW a₁ a₂ a₃ a₄ a₆) 2 ≤ 1 := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- Every singular Weierstrass curve over `𝔽₃` has `|a₃| ≤ 1`. -/
theorem small_bad_three : ∀ a₁, a₁ < 3 → ∀ a₂, a₂ < 3 → ∀ a₃, a₃ < 3 → ∀ a₄, a₄ < 3 →
    ∀ a₆, a₆ < 3 → zmodz 3 (mkW a₁ a₂ a₃ a₄ a₆).Δ = true →
      -1 ≤ apZ (mkW a₁ a₂ a₃ a₄ a₆) 3 ∧ apZ (mkW a₁ a₂ a₃ a₄ a₆) 3 ≤ 1 := by
  decide +kernel

theorem red_eq_mkW (W : WeierstrassCurve ℤ) {p : ℕ} (hp : 0 < p) :
    red W p = mkW (W.a₁ % p).toNat (W.a₂ % p).toNat (W.a₃ % p).toNat (W.a₄ % p).toNat
      (W.a₆ % p).toNat := by
  unfold red mkW
  rw [cast_toNat_emod hp, cast_toNat_emod hp, cast_toNat_emod hp, cast_toNat_emod hp,
    cast_toNat_emod hp]

theorem toNat_emod_lt {p : ℕ} (hp : 0 < p) (u : ℤ) : (u % p).toNat < p := by
  have h1 := Int.emod_lt_of_pos u (show (0 : ℤ) < p by omega)
  have h2 := Int.emod_nonneg u (show (p : ℤ) ≠ 0 by omega)
  omega

theorem apZ_bad_small (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p = 2 ∨ p = 3)
    (hbad : (p : ℤ) ∣ W.Δ) : -1 ≤ apZ W p ∧ apZ W p ≤ 1 := by
  have hp0 : 0 < p := by omega
  have hd : zmodz p (red W p).Δ = true := by
    rw [zmodz_iff]
    obtain ⟨k, hk⟩ := disc_red W p
    obtain ⟨m, hm⟩ := hbad
    exact ⟨m - k, by linear_combination hm - hk⟩
  rw [apZ_red]
  rw [red_eq_mkW W hp0] at hd ⊢
  rcases hp with rfl | rfl
  · exact small_bad_two _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _)
      _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _) hd
  · exact small_bad_three _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _)
      _ (toNat_emod_lt hp0 _) _ (toNat_emod_lt hp0 _) hd

/-- **`|a_p| ≤ 1` at every bad prime.** -/
theorem apZ_bad {W : WeierstrassCurve ℤ} {p : ℕ} (hp : IsPrime p) (hbad : (p : ℤ) ∣ W.Δ) :
    -1 ≤ apZ W p ∧ apZ W p ≤ 1 := by
  by_cases h5 : 5 ≤ p
  · exact apZ_bad_five W hp h5 hbad
  · have h2 := hp.1
    have h4 : p ≠ 4 := by
      intro h; subst h
      rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> exact absurd h (by decide)
    exact apZ_bad_small W (by omega) hbad

end Small

end TDLean.Millennium.BSD.CF
