import TDLean.Millennium.BSDBad
import TDLean.PureReal.PFp

/-!
# BSD-3: Gauss's formula for `a_p` of `y² = x³ − x`, choice-free

The curve `E : y² = x³ − x` (conductor 32, complex multiplication by `ℤ[i]`) has, by Gauss
(1814): `a_p = 0` for `p ≡ 3 (mod 4)`, and for `p ≡ 1 (mod 4)`, writing `p = a² + b²` with `b`
even and `a + b ≡ 1 (mod 4)`, **`a_p = 2a`**. The coefficients are the choice-free `CF.apZ`
(`= p + 1 − #Ẽ(𝔽_p)`; `BSDCountBridge` identifies them with `BSD.ap`). Tier
`[propext, Quot.sound]`.

* `flt`: Fermat's little theorem `p ∣ yᵖ − y` over `ℤ`, from PureReal's axiom-free `Fp.fermat`.
* `neg_one_not_sq`: `−1` is not a square mod `p ≡ 3 (mod 4)` (else `yᵖ ≡ −y`).
* `sqc_pm`: for such `p` and every `u`, `#{Y : Y² ≡ u} + #{Y : Y² ≡ −u} = 2`. At most one of
  `u`, `−u` is a nonzero square, each count is at most `2`, and the total over `u` is `2p`
  (`sqc_sum`, reindexed by `u ↦ −u`), so every term is exactly `2`.
* **`ap_W32_three`**: `a_p = 0` for every prime `p ≡ 3 (mod 4)`. `f(x) = x³ − x` is odd, so
  `2 · #E = Σ_x (q(f x) + q(−f x)) = 2p`.
* **`gauss_small`**: Gauss's formula `a_p = 2a` for every prime `p ≡ 1 (mod 4)` below `100`,
  for **every** representation `p = a² + b²` with `b` even and `a + b ≡ 1 (mod 4)` (`GaussAt`),
  checked by `decide +kernel`; `gauss_reps_small`: such a representation exists.

The general case `p ≡ 1 (mod 4)` is `gauss_formula` (`BSDGaussMain.lean`), via Jacobsthal's
identity `a_p² + B² = 4p` (`BSDGaussJac.lean`) and `a_p ≡ 3 − p (mod 8)` (`BSDGaussMod8.lean`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Fermat's little theorem over `ℤ` -/

theorem pw_eq_pow (q a : ℕ) : ∀ n, (TDLean.PureReal.Fp.fpCR q).pw a n = a ^ n
  | 0 => rfl
  | n + 1 => by
    change (TDLean.PureReal.Fp.fpCR q).pw a n * a = a ^ (n + 1)
    rw [pw_eq_pow q a n]; rfl

theorem flt_nat {p : ℕ} (hp : IsPrime p) (a : ℕ) : (p : ℤ) ∣ (a : ℤ) ^ p - a := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k, l, h⟩ := TDLean.PureReal.Fp.fermat q hp a
  rw [pw_eq_pow] at h
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h'
  refine ⟨(l : ℤ) - k, ?_⟩
  push_cast
  linear_combination h'

/-- **Fermat's little theorem** over `ℤ`: `p ∣ yᵖ − y`. -/
theorem flt {p : ℕ} (hp : IsPrime p) (y : ℤ) : (p : ℤ) ∣ y ^ p - y := by
  have hp0 : 0 < p := by have := hp.1; omega
  have e : y % p = ((y % p).toNat : ℤ) := (cast_toNat_emod hp0 y).symm
  obtain ⟨c, hc⟩ := cg_emod p y
  obtain ⟨a, ha⟩ := cg_pow (cg_emod p y) p
  obtain ⟨b, hb⟩ := flt_nat hp (y % p).toNat
  rw [← e] at hb
  exact ⟨a + b - c, by linear_combination ha + hb - hc⟩

/-! ## 2. `−1` is not a square mod `p ≡ 3 (mod 4)` -/

theorem not_dvd_small {p : ℕ} (h3 : 3 ≤ p) {n : ℤ} (hn0 : 0 < n) (hn : n < 3) :
    ¬ (p : ℤ) ∣ n := by
  intro ⟨c, hc⟩
  rcases Int.lt_or_le c 1 with h | h
  · have h' : c ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonneg_left h' (show (0 : ℤ) ≤ p by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ p by omega)
    omega

theorem neg_one_pow_odd (k : ℕ) : ((-1 : ℤ)) ^ (2 * k + 1) = -1 := by
  rw [Int.pow_succ, Int.pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow, Int.one_mul]

/-- **`−1` is not a square mod a prime `p ≡ 3 (mod 4)`.** -/
theorem neg_one_not_sq {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (w : ℤ) :
    ¬ (p : ℤ) ∣ w ^ 2 + 1 := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  obtain ⟨c, hc⟩ := h
  have hw2 : Cg p (w ^ 2) (-1) := ⟨c, by linear_combination hc⟩
  obtain ⟨d, hd⟩ := cg_pow hw2 (2 * k + 1)
  rw [neg_one_pow_odd] at hd
  obtain ⟨f, hf⟩ := flt hp w
  have hpow : w ^ p = w * (w ^ 2) ^ (2 * k + 1) := by rw [hk]; ring
  rw [hpow] at hf
  have h2w : (p : ℤ) ∣ 2 * w := ⟨w * d - f, by linear_combination w * hd - hf⟩
  rcases zdvd_mul hp 2 w h2w with h2 | hw
  · exact not_dvd_small (n := 2) (by omega) (by decide) (by decide) h2
  · obtain ⟨e, he⟩ := hw
    exact not_dvd_small (p := p) (n := 1) (by omega) (by decide) (by decide)
      ⟨c - (p : ℤ) * e * e, by rw [he] at hc; linear_combination hc⟩

/-! ## 3. Squares and their negatives -/

/-- At most one of `u`, `−u` is a nonzero square mod `p ≡ 3 (mod 4)`. -/
theorem sqc_pm_zero {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    sqc p u = 0 ∨ sqc p (-u) = 0 := by
  by_cases h1 : sqc p u = 0
  · exact Or.inl h1
  by_cases h2 : sqc p (-u) = 0
  · exact Or.inr h2
  exfalso
  obtain ⟨Y, _, hY⟩ := sumN_witness _ p h1
  obtain ⟨Z, _, hZ⟩ := sumN_witness _ p h2
  obtain ⟨a1, ha1⟩ := (zmodz_iff p _).mp hY
  obtain ⟨a2, ha2⟩ := (zmodz_iff p _).mp hZ
  have hY0 : ¬ (p : ℤ) ∣ (Y : ℤ) := by
    intro ⟨e, he⟩
    exact hu ⟨p * e * e - a1, by rw [he] at ha1; linear_combination -ha1⟩
  obtain ⟨c, hc⟩ := exists_inv' hp _ hY0
  have ht : (Y : ℤ) * c = 1 + p * ((Y : ℤ) * c / p) := by
    have := Int.emod_add_mul_ediv ((Y : ℤ) * c) p
    rw [hc] at this; linear_combination -this
  generalize (Y : ℤ) * c / p = t at ht
  exact neg_one_not_sq hp h3 ((Z : ℤ) * c)
    ⟨c ^ 2 * a1 + c ^ 2 * a2 - 2 * t - p * t ^ 2, by
      linear_combination c ^ 2 * ha2 + c ^ 2 * ha1 - ((Y : ℤ) * c + 1 + p * t) * ht⟩

theorem sqc_pm_le {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (u : ℤ) :
    sqc p u + sqc p (-u) ≤ 2 := by
  by_cases hu : (p : ℤ) ∣ u
  · have e : sqc p u + sqc p (-u) = 2 := by
      rw [sqc_congr p (v := 0) (by rw [Int.sub_zero]; exact hu),
        sqc_congr p (u := -u) (v := 0) (by rw [Int.sub_zero]; exact Int.dvd_neg.mpr hu),
        sqc_zero hp]
    exact Nat.le_of_eq e
  · rcases sqc_pm_zero hp h3 u hu with h | h
    · rw [h, Nat.zero_add]; exact sqc_le_two hp _
    · rw [h, Nat.add_zero]; exact sqc_le_two hp _

theorem sumN_eq_bound (g : ℕ → ℕ) (c : ℕ) : ∀ m, (∀ y, y < m → g y ≤ c) →
    sumN g m = m * c → ∀ y, y < m → g y = c
  | 0, _, _, y, hy => absurd hy (Nat.not_lt_zero _)
  | m + 1, H, hs, y, hy => by
    change sumN g m + g m = (m + 1) * c at hs
    rw [Nat.succ_mul] at hs
    have h1 := sumN_le_mul c m (fun z hz => H z (by omega))
    have h2 := H m (by omega)
    have hgm : g m = c := by omega
    have hsm : sumN g m = m * c := by omega
    by_cases hym : y = m
    · rw [hym]; exact hgm
    · exact sumN_eq_bound g c m (fun z hz => H z (by omega)) hsm y (by omega)

theorem sqc_periodic (p : ℕ) (z : ℤ) : sqc p z = sqc p (z % p) :=
  sqc_congr p (dvd_sub_emod p z)

theorem neg_inv {p : ℕ} (hp : IsPrime p) : ((-1 : ℤ) * -1) % p = 1 := by
  have := hp.1
  exact Int.emod_eq_of_lt (by decide) (by omega)

/-- **`#{Y : Y² ≡ u} + #{Y : Y² ≡ −u} = 2`** for every `u`, `p ≡ 3 (mod 4)`. -/
theorem sqc_pm {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (u : ℤ) :
    sqc p u + sqc p (-u) = 2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hneg : sumN (fun v => sqc p (-(v : ℤ))) p = p := by
    have h := reindex p hp0 (sqc p) (sqc_periodic p) (-1) (-1) 0 (neg_inv hp)
    rw [sqc_sum hp0] at h
    exact Eq.trans (sumN_congr p fun v _ => by congr 1; ring) h
  have htot : sumN (fun v => sqc p (v : ℤ) + sqc p (-(v : ℤ))) p = p * 2 := by
    rw [sumN_add, sqc_sum hp0, hneg, Nat.mul_two]
  have hall := sumN_eq_bound _ 2 p (fun v _ => sqc_pm_le hp h3 v) htot
  have e := cast_toNat_emod hp0 u
  have hlt : (u % p).toNat < p := toNat_emod_lt hp0 u
  have h := hall _ hlt
  rw [e, ← sqc_periodic] at h
  rw [sqc_congr p (u := -u) (v := -(u % p)) (by
    obtain ⟨k, hk⟩ := dvd_sub_emod p u; exact ⟨-k, by linear_combination -hk⟩)]
  exact h

theorem sumN_const (c : ℕ) : ∀ m, sumN (fun _ => c) m = m * c
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by
    change sumN (fun _ => c) m + c = (m + 1) * c
    rw [sumN_const c m, Nat.succ_mul]

/-! ## 4. `a_p = 0` at `p ≡ 3 (mod 4)` -/

/-- `y² = x³ − x`. -/
def W32 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

theorem cntY_W32 (p : ℕ) (x : ℤ) : cntY W32 p x = sqc p (x ^ 3 - x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, W32]; ring

/-- **`a_p = 0` for `y² = x³ − x` at every prime `p ≡ 3 (mod 4)`** (supersingular primes). -/
theorem ap_W32_three {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) : apZ W32 p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hS : cntW W32 p = sumN (fun x => sqc p ((x : ℤ) ^ 3 - x)) p :=
    sumN_congr p fun x _ => cntY_W32 p x
  have hper : ∀ z : ℤ, sqc p (z ^ 3 - z) = sqc p ((z % p) ^ 3 - z % p) := fun z =>
    sqc_congr p (cg_sub (cg_pow (cg_emod p z) 3) (cg_emod p z))
  have hrefl : sumN (fun x => sqc p (-((x : ℤ) ^ 3 - x))) p
      = sumN (fun x => sqc p ((x : ℤ) ^ 3 - x)) p := by
    rw [← reindex p hp0 (fun z => sqc p (z ^ 3 - z)) hper (-1) (-1) 0 (neg_inv hp)]
    exact sumN_congr p fun x _ => by congr 1; ring
  have h2 : sumN (fun x => sqc p ((x : ℤ) ^ 3 - x) + sqc p (-((x : ℤ) ^ 3 - x))) p = p * 2 := by
    rw [sumN_congr p (h := fun _ => 2) fun x _ => sqc_pm hp h3 _]
    exact sumN_const 2 p
  rw [sumN_add, hrefl] at h2
  have hc : cntW W32 p = p := by rw [hS]; omega
  unfold apZ
  rw [hc, Int.sub_self]

/-! ## 5. Gauss's formula at `p ≡ 1 (mod 4)`, checked below `100` -/

/-- **Gauss's formula at `p`**: for every `p = a² + b²` with `b` even and `a + b ≡ 1 (mod 4)`,
`a_p = 2a`. -/
def GaussAt (p : ℕ) : Prop :=
  ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → b % 2 = 0 → (a + b) % 4 = 1 → apZ W32 p = 2 * a

/-- The finite check of `GaussAt p` over `−p ≤ a, b ≤ p`, given the value `ap` of `a_p`. -/
def gaussChk (p : ℕ) (ap : ℤ) : Bool :=
  (List.range (2 * p + 1)).all fun i => (List.range (2 * p + 1)).all fun j =>
    !((((i : ℤ) - p) ^ 2 + ((j : ℤ) - p) ^ 2 == (p : ℤ)) && (((j : ℤ) - p) % 2 == 0)
      && (((i : ℤ) - p + ((j : ℤ) - p)) % 4 == 1)) || (ap == 2 * ((i : ℤ) - p))

theorem le_sq (a : ℤ) : a ≤ a ^ 2 ∧ -a ≤ a ^ 2 := by
  have e : a ^ 2 = a * a := by ring
  rw [e]
  rcases Int.le_total a 0 with h | h
  · have h1 : 0 ≤ a * a := Int.mul_nonneg_of_nonpos_of_nonpos h h
    rcases Int.le_total a (-1) with h' | h'
    · have := Int.mul_le_mul_of_nonpos_left h h'
      constructor <;> omega
    · have : a = 0 ∨ a = -1 := by omega
      rcases this with rfl | rfl <;> constructor <;> decide
  · rcases Int.le_total a 0 with h' | h'
    · have : a = 0 := by omega
      subst this; constructor <;> decide
    · rcases Int.le_total 1 a with h1 | h1
      · have := Int.mul_le_mul_of_nonneg_left h1 h
        constructor <;> omega
      · have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl <;> constructor <;> decide

theorem gaussAt_of_chk (p : ℕ) (h : gaussChk p (apZ W32 p) = true) : GaussAt p := by
  intro a b hab hb h4
  have ha := le_sq a
  have hb' := le_sq b
  have ha2 : 0 ≤ a ^ 2 := by omega
  have hb2 : 0 ≤ b ^ 2 := by omega
  have hi : (a + p).toNat < 2 * p + 1 := by omega
  have hj : (b + p).toNat < 2 * p + 1 := by omega
  have ei : (((a + p).toNat : ℕ) : ℤ) - p = a := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have ej : (((b + p).toNat : ℕ) : ℤ) - p = b := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have H := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hi)) _
    (List.mem_range.mpr hj)
  beta_reduce at H
  rw [ei, ej] at H
  have hx : (a ^ 2 + b ^ 2 == (p : ℤ)) = true := beq_iff_eq.mpr hab.symm
  have hy : (b % 2 == 0) = true := beq_iff_eq.mpr hb
  have hz : ((a + b) % 4 == 1) = true := beq_iff_eq.mpr h4
  rw [hx, hy, hz] at H
  exact beq_iff_eq.mp H

/-- **Gauss's formula `a_p = 2a` for `y² = x³ − x` at every prime `p ≡ 1 (mod 4)` below `100`.**
-/
theorem gauss_small :
    GaussAt 5 ∧ GaussAt 13 ∧ GaussAt 17 ∧ GaussAt 29 ∧ GaussAt 37 ∧ GaussAt 41 ∧ GaussAt 53 ∧
    GaussAt 61 ∧ GaussAt 73 ∧ GaussAt 89 ∧ GaussAt 97 :=
  ⟨gaussAt_of_chk 5 (by decide +kernel), gaussAt_of_chk 13 (by decide +kernel),
   gaussAt_of_chk 17 (by decide +kernel), gaussAt_of_chk 29 (by decide +kernel),
   gaussAt_of_chk 37 (by decide +kernel), gaussAt_of_chk 41 (by decide +kernel),
   gaussAt_of_chk 53 (by decide +kernel), gaussAt_of_chk 61 (by decide +kernel),
   gaussAt_of_chk 73 (by decide +kernel), gaussAt_of_chk 89 (by decide +kernel),
   gaussAt_of_chk 97 (by decide +kernel)⟩

/-- The representations exist, so `gauss_small` is not vacuous: `(p, a, b)` with
`p = a² + b²`, `b` even, `a + b ≡ 1 (mod 4)`, and `a_p = 2a`. -/
theorem gauss_reps_small :
    [(5, -1, 2), (13, 3, 2), (17, 1, 4), (29, -5, 2), (37, -1, 6), (41, 5, 4), (53, 7, 2),
      (61, -5, 6), (73, -3, 8), (89, 5, 8), (97, 9, 4)].all
      (fun (r : ℕ × ℤ × ℤ) => ((r.1 : ℤ) == r.2.1 ^ 2 + r.2.2 ^ 2) && (r.2.2 % 2 == 0)
        && ((r.2.1 + r.2.2) % 4 == 1) && (apZ W32 r.1 == 2 * r.2.1)) = true := by
  decide +kernel

end TDLean.Millennium.BSD.CF
