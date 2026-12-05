import TDLean.Millennium.HeckeC5NT

/-!
# Hecke C5-1 / C5-4: `μ₄`-orbit sums on CRT labels

Pieces **C5-1** and **C5-4** of `docs/c5_scoping.md` (§1.4, §4). Pure finite-sum algebra over an
arbitrary commutative ring `A`; no analysis, no division, no decidable equality in `A`. All case
splits are on `ℕ` labels mod `p`.

## Setting

`p` prime, `p ≡ 1 (mod 8)`; `r < p` with `r² ≡ −1 (mod p)`, `r' = p − r`. On CRT labels
`(x, y) ∈ [0, p)²` the `μ₄`-action `[i]` is `σ(x, y) = (r·x mod p, r'·y mod p)`; its orbit through
`(x, y)` is `(x, y), (rx, r'y), ((p−1)x, (p−1)y), (r'x, ry)` (all mod `p`).

* **Orbit transversal.** `sm v = [1 ≤ v ∧ 2v < p]` and `ind x = sm x · sm (r·x mod p)`
  (`x` and `rx` both in the lower half). For `x ≠ 0` exactly one of the four points
  `x, rx, −x, −rx` of a `μ₄`-orbit in `𝔽_p^×` satisfies `ind` (`ind_orbit`), so
  (`trans1`) `Σ_{x<p} [x≠0]·f(x) = Σ_{x<p} ind(x)·(f(x) + f(rx) + f((p−1)x) + f(r'x))`.
* **(ORB) as an input** (`OrbHyp`): for every nonzero label,
  `e(v) + e(σv) + e(σ²v) + e(σ³v) = 2·w(v)`.

## Results

* **C5-4** (`sH_eq`, `Upi_eq`, `Upib_eq`), from (ORB):
  `s_H = T2 (qr·qr) e = 2·W_H`, `U_π = 2·W_π`, `U_π̄ = 2·W_π̄` with
  `W_H = Σ_{x,y} ind(x)·qr(x)·qr(y)·w(x,y)`, `W_π = Σ_x ind(x)·(x/p)·w(x,0)`,
  `W_π̄ = Σ_y ind'(y)·(y/p)·w(0,y)` (`ind'` the transversal for `r'`). These are the doc's
  `Σ_{O ⊂ H} w_O`, `Σ_{O ⊂ E[π]∖0} (x/p) w_O`, `Σ_{O ⊂ E[π̄]∖0} (y/p) w_O`: the transversal picks
  one representative per orbit. Characters are constant on orbits because
  `(r/p) = ((p−1)/p) = (r'/p) = 1` (`HeckeC5NT.leg_r`, `leg_pm1`, `leg_r'`).
* **C5-1** (`orbit4`, `orb_of_cocycle`): (ORB) is **derived**, with
  `w(v) = (1+i)(X_v² − 1)·s_v`, from the following per-label inputs (all at nonzero labels):
  - the cocycle at `u₂` in division-free form
    `(X_v − i)·(e(v) − e(0,0) − E(v)) = Y_v − (1 − i)` (i.e. `e(v) = E(u₂) + E(v) + slope(u₂, v)`);
  - `E(u₂) = (1 + i)/2` as `2·e(0,0) = 1 + i`;
  - the `[i]`-action `E(σv) = −i·E(v)`, `X(σv) = −X(v)`, `Y(σv) = i·Y(v)`;
  - an inverse `s_v` of `X_v² + 1`.
  The `y`-coordinate and `E(v)` cancel in the orbit sum; the right side is the expression of
  `LemniscateIntegralMu4.orbit_sum_eq` / `w_sq`.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5Orbit

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add rsum_mul_left rsum_zero)
open TDLean.Millennium.HeckeC5Split (chi nz qr T2 Upi Upib nz_zero nz_succ chi_zero rsum_mulc
  p_pos)
open TDLean.Millennium.BSD.CF (leg leg_mul leg_dvd leg_periodic)
open TDLean.Millennium.HeckeC5NT

variable {A : Type*} [CommRing A]

/-! ## 1. The orbit identity (C5-1) -/

/-- **The `μ₄`-orbit sum from the cocycle at `u₂`** (pure ring algebra). With
`X_{j+1} = −X_j`, `Y_{j+1} = i·Y_j`, `E_{j+1} = −i·E_j`, the division-free cocycle
`(X_j − i)(e_j − e₀₀ − E_j) = Y_j − (1 − i)`, `2e₀₀ = 1 + i` and `(X₀² + 1)·s = 1`:
`e₀ + e₁ + e₂ + e₃ = 2·(1 + i)(X₀² − 1)·s`. -/
theorem orbit4 {i e00 E0 E1 E2 E3 X0 X1 X2 X3 Y0 Y1 Y2 Y3 e0 e1 e2 e3 s : A}
    (hi : i ^ 2 = -1) (h2e : 2 * e00 = 1 + i)
    (hX1 : X1 = -X0) (hX2 : X2 = -X1) (hX3 : X3 = -X2)
    (hY1 : Y1 = i * Y0) (hY2 : Y2 = i * Y1) (hY3 : Y3 = i * Y2)
    (hE1 : E1 = -i * E0) (hE2 : E2 = -i * E1) (hE3 : E3 = -i * E2)
    (hc0 : (X0 - i) * (e0 - e00 - E0) = Y0 - (1 - i))
    (hc1 : (X1 - i) * (e1 - e00 - E1) = Y1 - (1 - i))
    (hc2 : (X2 - i) * (e2 - e00 - E2) = Y2 - (1 - i))
    (hc3 : (X3 - i) * (e3 - e00 - E3) = Y3 - (1 - i))
    (hs : (X0 ^ 2 + 1) * s = 1) :
    e0 + e1 + e2 + e3 = 2 * ((1 + i) * (X0 ^ 2 - 1) * s) := by
  subst hX3 hX2 hX1 hY3 hY2 hY1 hE3 hE2 hE1
  have key : ∀ X Y E e' : A, (X ^ 2 + 1) * s = 1 → (X - i) * (e' - e00 - E) = Y - (1 - i) →
      e' - e00 - E = (Y - (1 - i)) * (X + i) * s := by
    intro X Y E e' hs' hc
    linear_combination (X + i) * s * hc - (e' - e00 - E) * hs' + (e' - e00 - E) * s * hi
  have l0 := key _ _ _ _ hs hc0
  have l1 := key _ _ _ _ (by linear_combination hs) hc1
  have l2 := key _ _ _ _ (by linear_combination hs) hc2
  have l3 := key _ _ _ _ (by linear_combination hs) hc3
  linear_combination l0 + l1 + l2 + l3 + 2 * h2e
    + (E0 * (1 - i) + s * ((1 - i) * X0 * Y0 + i * (1 + i) * Y0 + 4)) * hi
    - 2 * (1 + i) * hs

/-! ## 2. The transversal indicator -/

/-- `[1 ≤ v ∧ 2v < p]` (the lower half of `𝔽_p^×`). -/
def sm (p v : ℕ) : A := if v = 0 then 0 else if 2 * v < p then 1 else 0

/-- The orbit transversal: `x` and `r·x mod p` both in the lower half. -/
def ind (p r x : ℕ) : A := sm p x * sm p (r * x % p)

theorem sm_zero (p : ℕ) : (sm p 0 : A) = 0 := if_pos rfl

theorem ind_zero (p r : ℕ) : (ind p r 0 : A) = 0 := by
  unfold ind; rw [sm_zero, zero_mul]

theorem mul_zero_mod (p m : ℕ) : m * 0 % p = 0 := by rw [Nat.mul_zero, Nat.zero_mod]

/-- `(p−1)·v ≡ p − v`. -/
theorem neg_mod {p v : ℕ} (hv0 : v ≠ 0) (hv : v < p) : (p - 1) * v % p = p - v := by
  have hp0 : 0 < p := by omega
  rw [mod_of_dvd hp0 (b := p - v) ⟨v - 1, by
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hv.le,
        Nat.cast_one]; ring⟩,
    Nat.mod_eq_of_lt (by omega)]

/-- `sm(−v) = 1 − sm(v)` for `v ∈ [1, p)`, `p` odd. -/
theorem sm_neg {p v : ℕ} (hodd : p % 2 = 1) (hv0 : v ≠ 0) (hv : v < p) :
    (sm p ((p - 1) * v % p) : A) = 1 - sm p v := by
  rw [neg_mod hv0 hv]
  unfold sm
  rw [if_neg (show p - v ≠ 0 by omega), if_neg hv0]
  by_cases h : 2 * v < p
  · rw [if_neg (show ¬ 2 * (p - v) < p by omega), if_pos h]; ring
  · rw [if_pos (show 2 * (p - v) < p by omega), if_neg h]; ring

section transversal

variable {p r : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hrp : r < p)
  (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
include hp h8 hrp hr

/-- **Exactly one point of each `μ₄`-orbit is in the transversal**:
`ind z + ind (r'z) + ind ((p−1)z) + ind (rz) = [z ≠ 0]`. -/
theorem ind_orbit {z : ℕ} (hz : z < p) :
    (ind p r z : A) + ind p r ((p - r) * z % p) + ind p r ((p - 1) * z % p)
      + ind p r (r * z % p) = nz z := by
  have hp0 : 0 < p := p_pos hp
  have hodd : p % 2 = 1 := by omega
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero_mod, mul_zero_mod, mul_zero_mod, ind_zero, nz_zero]; ring
  · have hb := mul_mod_ne_zero hp (not_dvd_r hp hr) hz0 hz
    have hbp : r * z % p < p := Nat.mod_lt _ hp0
    have e1 : (p - r) * z % p = (p - 1) * (r * z % p) % p := (mm_red hp0 (cg_m1r hrp hr) z).symm
    have e2 : r * ((p - r) * z % p) % p = z := by
      rw [mm_red hp0 (cg_rr' hrp hr) z, one_mul_mod hz]
    have e3 : r * ((p - 1) * z % p) % p = (p - 1) * (r * z % p) % p := by
      rw [mm_red hp0 (cg_rm1 hrp hr) z, e1]
    have e4 : r * (r * z % p) % p = (p - 1) * z % p := mm_red hp0 (cg_rr hrp hr) z
    unfold ind
    rw [e2, e3, e4, e1, sm_neg hodd hb hbp, sm_neg hodd hz0 hz]
    unfold nz
    rw [if_neg hz0]; ring

/-- Reindexing by a unit `m` (inverse `m'`) under a weight `g`. -/
theorem reindex {m m' : ℕ} (hm : ¬ (p : ℤ) ∣ (m : ℤ)) (hmm : (p : ℤ) ∣ (m' : ℤ) * m - (1 : ℕ))
    (g f : ℕ → A) :
    rsum (fun x => g x * f (m * x % p)) p = rsum (fun z => g (m' * z % p) * f z) p := by
  have hp0 : 0 < p := p_pos hp
  rw [← rsum_mulc hp hm (fun z => g (m' * z % p) * f z)]
  refine rsum_congr p fun x hx => ?_
  beta_reduce
  rw [mm_red hp0 hmm x, one_mul_mod hx]

/-- **The 1-D orbit transversal**:
`Σ_{x<p} [x≠0]·f(x) = Σ_{x<p} ind(x)·(f(x) + f(rx) + f((p−1)x) + f(r'x))`. -/
theorem trans1 (f : ℕ → A) :
    rsum (fun x => nz x * f x) p
      = rsum (fun x => ind p r x * (f x + f (r * x % p) + f ((p - 1) * x % p)
          + f ((p - r) * x % p))) p := by
  have hrd := not_dvd_r hp hr
  have hr'd := not_dvd_r hp (r'_sq hrp hr)
  have hm1 := not_dvd_pm1 hp
  have e1 : rsum (fun x => ind p r x * (f x + f (r * x % p) + f ((p - 1) * x % p)
          + f ((p - r) * x % p))) p
      = rsum (fun x => ind p r x * f x) p + rsum (fun x => ind p r x * f (r * x % p)) p
        + rsum (fun x => ind p r x * f ((p - 1) * x % p)) p
        + rsum (fun x => ind p r x * f ((p - r) * x % p)) p := by
    rw [← rsum_add, ← rsum_add, ← rsum_add]
    exact rsum_congr p fun x _ => by ring
  rw [e1, reindex hp h8 hrp hr hrd (cg_r'r hrp hr) (ind p r) f,
    reindex hp h8 hrp hr hm1 (cg_m1m1 hrp hr) (ind p r) f,
    reindex hp h8 hrp hr hr'd (cg_rr' hrp hr) (ind p r) f, ← rsum_add, ← rsum_add, ← rsum_add]
  refine rsum_congr p fun z hz => ?_
  beta_reduce
  rw [← ind_orbit hp h8 hrp hr hz]; ring

/-! ## 3. Characters are constant on orbits -/

theorem leg_mulmod {m : ℕ} (hm : leg p (m : ℤ) = 1) (t : ℕ) :
    leg p ((m * t % p : ℕ) : ℤ) = leg p (t : ℤ) := by
  have h3 := prime3 hp h8
  rw [Int.natCast_emod, ← leg_periodic, Nat.cast_mul, leg_mul hp h3, hm, one_mul]

theorem qr_mulmod {m : ℕ} (hm : leg p (m : ℤ) = 1) (t : ℕ) :
    (qr p (m * t % p) : A) = qr p t := by
  unfold qr; rw [leg_mulmod hp h8 hrp hr hm]

theorem chi_mulmod {m : ℕ} (hm : leg p (m : ℤ) = 1) (t : ℕ) :
    (chi p (m * t % p) : A) = chi p t := by
  unfold chi; rw [leg_mulmod hp h8 hrp hr hm]

end transversal

theorem qr_zero {p : ℕ} (hp : IsPrime p) : (qr p 0 : A) = 0 := by
  unfold qr; rw [if_neg (by rw [Nat.cast_zero, leg_dvd hp (dvd_zero _)]; decide)]

/-! ## 4. Orbit sums: `s_H = 2 W_H`, `U_π = 2 W_π`, `U_π̄ = 2 W_π̄` (C5-4) -/

/-- **(ORB)** on all nonzero labels, with orbit units `w`. -/
def OrbHyp (p r : ℕ) (e w : ℕ → ℕ → A) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    e x y + e (r * x % p) ((p - r) * y % p) + e ((p - 1) * x % p) ((p - 1) * y % p)
      + e ((p - r) * x % p) (r * y % p) = 2 * w x y

/-- `W_H = Σ_{x,y} ind(x)·qr(x)·qr(y)·w(x,y)` (`Σ_{O ⊂ H} w_O`). -/
def WH (p r : ℕ) (w : ℕ → ℕ → A) : A :=
  rsum (fun x => rsum (fun y => ind p r x * (qr p x * (qr p y * w x y))) p) p

/-- `W_π = Σ_x ind(x)·(x/p)·w(x, 0)`. -/
def Wpi (p r : ℕ) (w : ℕ → ℕ → A) : A := rsum (fun x => ind p r x * (chi p x * w x 0)) p

/-- `W_π̄ = Σ_y ind'(y)·(y/p)·w(0, y)`, `ind'` the transversal for `r' = p − r`. -/
def Wpib (p r : ℕ) (w : ℕ → ℕ → A) : A :=
  rsum (fun y => ind p (p - r) y * (chi p y * w 0 y)) p

section sums

variable {p r : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hrp : r < p)
  (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) {e w : ℕ → ℕ → A} (hO : OrbHyp p r e w)
include hp h8 hrp hr hO

theorem r_pos : 0 < r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exact absurd (by rw [h, Nat.cast_zero]; exact dvd_zero _) (not_dvd_r hp hr)
  · exact h

/-- **`s_H = 2·W_H`.** -/
theorem sH_eq : T2 p (fun x y => qr p x * qr p y) e = 2 * WH p r w := by
  have hp0 : 0 < p := p_pos hp
  have h3 := prime3 hp h8
  have lr := leg_r hp h8 hr
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  set f : ℕ → A := fun x => rsum (fun y => qr p x * qr p y * e x y) p with hf
  have hT : T2 p (fun x y => qr p x * qr p y) e = rsum f p := rfl
  -- `f(m·x) = Σ_y qr x · qr y · e(m x, m' y)`
  have hfm : ∀ {m m' : ℕ}, leg p (m : ℤ) = 1 → leg p (m' : ℤ) = 1 → ∀ x,
      f (m * x % p) = rsum (fun y => qr p x * qr p y * e (m * x % p) (m' * y % p)) p := by
    intro m m' hm hm' x
    have hm'd := not_dvd_of_leg_one hp hm'
    rw [hf]; beta_reduce
    rw [← rsum_mulc hp hm'd (fun y => qr p (m * x % p) * qr p y * e (m * x % p) y)]
    refine rsum_congr p fun y _ => ?_
    beta_reduce
    rw [qr_mulmod hp h8 hrp hr hm, qr_mulmod hp h8 hrp hr hm']
  have hf0 : f 0 = 0 := by
    rw [hf]; beta_reduce
    rw [rsum_congr p (h := fun _ => (0 : A)) (fun y _ => by rw [qr_zero hp]; ring), rsum_zero]
  rw [hT, rsum_congr p (h := fun x => nz x * f x) (fun x _ => by
      beta_reduce
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h, hf0, nz_zero, zero_mul]
      · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        rw [nz_succ, one_mul]),
    trans1 hp h8 hrp hr f, WH, ← rsum_mul_left]
  refine rsum_congr p fun x hx => ?_
  beta_reduce
  rw [hfm lr lr' x, hfm lm1 lm1 x, hfm lr' lr x, hf]
  beta_reduce
  rw [← rsum_add, ← rsum_add, ← rsum_add, ← rsum_mul_left, ← rsum_mul_left]
  refine rsum_congr p fun y hy => ?_
  by_cases hx0 : x = 0
  · subst hx0; rw [ind_zero]; ring
  · have ho := hO x y hx hy (Or.inl hx0)
    linear_combination ind p r x * qr p x * qr p y * ho

/-- **`U_π = 2·W_π`.** -/
theorem Upi_eq : Upi p e = 2 * Wpi p r w := by
  have lr := leg_r hp h8 hr
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  unfold Upi Wpi
  rw [rsum_congr p (h := fun x => nz x * (chi p x * e x 0)) (fun x _ => by
      beta_reduce
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h, chi_zero hp, nz_zero]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        rw [nz_succ, one_mul]),
    trans1 hp h8 hrp hr (fun x => chi p x * e x 0), ← rsum_mul_left]
  refine rsum_congr p fun x hx => ?_
  beta_reduce
  rw [chi_mulmod hp h8 hrp hr lr, chi_mulmod hp h8 hrp hr lm1, chi_mulmod hp h8 hrp hr lr']
  by_cases hx0 : x = 0
  · subst hx0; rw [ind_zero]; ring
  · have ho := hO x 0 hx (p_pos hp) (Or.inl hx0)
    rw [mul_zero_mod, mul_zero_mod, mul_zero_mod] at ho
    linear_combination ind p r x * chi p x * ho

/-- **`U_π̄ = 2·W_π̄`** (the transversal for `r' = p − r`). -/
theorem Upib_eq : Upib p e = 2 * Wpib p r w := by
  have hr0 := r_pos hp h8 hrp hr hO
  have hr'p : p - r < p := by omega
  have hr' := r'_sq hrp hr
  have hrr : p - (p - r) = r := Nat.sub_sub_self hrp.le
  have lr := leg_r hp h8 hr
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  unfold Upib Wpib
  rw [rsum_congr p (h := fun y => nz y * (chi p y * e 0 y)) (fun y _ => by
      beta_reduce
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h, chi_zero hp, nz_zero]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
        rw [nz_succ, one_mul]),
    trans1 hp h8 hr'p hr' (fun y => chi p y * e 0 y), ← rsum_mul_left]
  refine rsum_congr p fun y hy => ?_
  beta_reduce
  rw [hrr, chi_mulmod hp h8 hrp hr lr, chi_mulmod hp h8 hrp hr lm1,
    chi_mulmod hp h8 hrp hr lr']
  by_cases hy0 : y = 0
  · subst hy0; rw [ind_zero]; ring
  · have ho := hO 0 y (p_pos hp) hy (Or.inr hy0)
    rw [mul_zero_mod, mul_zero_mod, mul_zero_mod] at ho
    linear_combination ind p (p - r) y * chi p y * ho

end sums

/-! ## 5. (ORB) from the cocycle at `u₂` and the `[i]`-action (C5-1 on labels) -/

section cocycle

variable {p r : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hrp : r < p)
  (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
  {i : A} (hi : i ^ 2 = -1) {e Ev X Y s : ℕ → ℕ → A}
  (h2e : 2 * e 0 0 = 1 + i)
  (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    (X x y - i) * (e x y - e 0 0 - Ev x y) = Y x y - (1 - i))
  (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    Ev (r * x % p) ((p - r) * y % p) = -i * Ev x y)
  (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    X (r * x % p) ((p - r) * y % p) = -X x y)
  (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    Y (r * x % p) ((p - r) * y % p) = i * Y x y)
  (hs : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → (X x y ^ 2 + 1) * s x y = 1)
include hp h8 hrp hr hi h2e hcoc hEσ hXσ hYσ hs

/-- **(ORB) from the cocycle data**, with `w(v) = (1 + i)(X_v² − 1)·s_v`. -/
theorem orb_of_cocycle : OrbHyp p r e (fun x y => (1 + i) * (X x y ^ 2 - 1) * s x y) := by
  intro x y hx hy hnz
  have hp0 : 0 < p := p_pos hp
  have hrd := not_dvd_r hp hr
  have hr'd := not_dvd_r hp (r'_sq hrp hr)
  have hm1 := not_dvd_pm1 hp
  -- the four orbit points and their bounds / nonvanishing
  have b1x : r * x % p < p := Nat.mod_lt _ hp0
  have b1y : (p - r) * y % p < p := Nat.mod_lt _ hp0
  have b2x : (p - 1) * x % p < p := Nat.mod_lt _ hp0
  have b2y : (p - 1) * y % p < p := Nat.mod_lt _ hp0
  have n1 : r * x % p ≠ 0 ∨ (p - r) * y % p ≠ 0 :=
    hnz.imp (fun h => mul_mod_ne_zero hp hrd h hx) (fun h => mul_mod_ne_zero hp hr'd h hy)
  have n2 : (p - 1) * x % p ≠ 0 ∨ (p - 1) * y % p ≠ 0 :=
    hnz.imp (fun h => mul_mod_ne_zero hp hm1 h hx) (fun h => mul_mod_ne_zero hp hm1 h hy)
  -- `σ² v` and `σ³ v` in closed form
  have s2x : r * (r * x % p) % p = (p - 1) * x % p := mm_red hp0 (cg_rr hrp hr) x
  have s2y : (p - r) * ((p - r) * y % p) % p = (p - 1) * y % p :=
    mm_red hp0 (cg_r'r' hrp hr) y
  have s3x : r * ((p - 1) * x % p) % p = (p - r) * x % p := mm_red hp0 (cg_rm1 hrp hr) x
  have s3y : (p - r) * ((p - 1) * y % p) % p = r * y % p := mm_red hp0 (cg_r'm1 hrp hr) y
  have hX1 := hXσ x y hx hy hnz
  have hX2 := hXσ _ _ b1x b1y n1
  have hX3 := hXσ _ _ b2x b2y n2
  have hY1 := hYσ x y hx hy hnz
  have hY2 := hYσ _ _ b1x b1y n1
  have hY3 := hYσ _ _ b2x b2y n2
  have hE1 := hEσ x y hx hy hnz
  have hE2 := hEσ _ _ b1x b1y n1
  have hE3 := hEσ _ _ b2x b2y n2
  rw [s2x, s2y] at hX2 hY2 hE2
  rw [s3x, s3y] at hX3 hY3 hE3
  have n3 : (p - r) * x % p ≠ 0 ∨ r * y % p ≠ 0 := by
    rw [← s3x, ← s3y]
    exact n2.imp (fun h => mul_mod_ne_zero hp hrd h b2x) (fun h => mul_mod_ne_zero hp hr'd h b2y)
  exact orbit4 hi h2e hX1 hX2 hX3 hY1 hY2 hY3 hE1 hE2 hE3 (hcoc x y hx hy hnz)
    (hcoc _ _ b1x b1y n1) (hcoc _ _ b2x b2y n2)
    (hcoc _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) n3) (hs x y hx hy hnz)

end cocycle

end TDLean.Millennium.HeckeC5Orbit

/-- info: 'TDLean.Millennium.HeckeC5Orbit.orbit4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.orbit4
/-- info: 'TDLean.Millennium.HeckeC5Orbit.ind_orbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.ind_orbit
/-- info: 'TDLean.Millennium.HeckeC5Orbit.trans1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.trans1
/-- info: 'TDLean.Millennium.HeckeC5Orbit.sH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.sH_eq
/-- info: 'TDLean.Millennium.HeckeC5Orbit.Upi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.Upi_eq
/-- info: 'TDLean.Millennium.HeckeC5Orbit.Upib_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.Upib_eq
/-- info: 'TDLean.Millennium.HeckeC5Orbit.orb_of_cocycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Orbit.orb_of_cocycle
