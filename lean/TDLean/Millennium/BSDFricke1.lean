/-
  TDLean.Millennium.BSDFricke1 -- **`κ` on all of `ℙ¹(ℚ)` and its two functional equations**, choice-free.

  `K41.kapO` computes the cusp value `κ(p/q)` of the Eichler integral of `32a2` by the nearest-integer
  recursion `κ(x) = iᵏ (1 − κ(−1/(2y)))`, `x = k + y`, `|y| ≤ 1/2` (ties `y = 1/2` rounded up). Here
  `kq p q` is that value on an arbitrary integer pair (fuel `|q| + 2`, `kq (−p) (−q) = kq p q`,
  `kq p 0 = 0 = κ(∞)`), and we prove, for **every** pair:

  * `kq_shift`: `κ(x + b) = iᵇ κ(x)` (the rule `F(τ + 1/4) = i F(τ)`);
  * `kq_scale`: `κ(mp/mq) = κ(p/q)`, `m ≠ 0`;
  * **`kq_W`**: `κ(−1/(2x)) = 1 − κ(x)` for `(p, q) ≠ (0, 0)` (the Fricke rule `F(−1/(32τ)) = Φ − F(τ)`).

  The recursion only applies the Fricke rule when `|x| ≤ 1/2`; for `1/2 < |x| < 1` the rule is a relation
  between two independent expansions, proved by strong induction on the denominator (the order-4 relation
  `(TW)⁴ = 1` of `Γ₀(2)⁺` in disguise).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41Kappa
import Mathlib.Tactic.Ring

namespace TDLean.Millennium.BSD.Fricke

open TDLean.Millennium.BSD.K41 (GI ipow gmul rnd kapO)

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.multiGoal false

/-! ## 1. Gaussian-integer helpers -/

/-- `1 − z`. -/
def onem (z : GI) : GI := (1 - z.1, -z.2)

theorem onem_onem (z : GI) : onem (onem z) = z := by
  unfold onem; ext <;> simp only [] <;> ring

theorem gmul_assoc (a b c : GI) : gmul (gmul a b) c = gmul a (gmul b c) := by
  unfold gmul; ext <;> simp only [] <;> ring

theorem gmul_one (z : GI) : gmul (1, 0) z = z := by
  unfold gmul; ext <;> simp only [] <;> ring

theorem gmul_zero (z : GI) : gmul z (0, 0) = (0, 0) := by
  unfold gmul; ext <;> simp only [] <;> ring

theorem ipow_zero : ipow 0 = (1, 0) := rfl
theorem ipow_one : ipow 1 = (0, 1) := rfl
theorem ipow_neg_one : ipow (-1) = (0, -1) := rfl

theorem emod4_cases (a : Int) : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by
  have h0 := Int.emod_nonneg a (show (4 : Int) ≠ 0 by decide)
  have h4 := Int.emod_lt_of_pos a (show (0 : Int) < 4 by decide)
  rcases Int.lt_or_le (a % 4) 1 with h | h
  · exact Or.inl (by omega)
  rcases Int.lt_or_le (a % 4) 2 with h' | h'
  · exact Or.inr (Or.inl (by omega))
  rcases Int.lt_or_le (a % 4) 3 with h'' | h''
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- `i^{a+b} = iᵃ iᵇ`. -/
theorem ipow_add (a b : Int) : ipow (a + b) = gmul (ipow a) (ipow b) := by
  unfold ipow
  rw [Int.add_emod]
  rcases emod4_cases a with ha | ha | ha | ha <;> rcases emod4_cases b with hb | hb | hb | hb <;>
    rw [ha, hb] <;> rfl

/-- `i^k` only depends on `k mod 4`. -/
theorem ipow_per (k c : Int) : ipow (k + 4 * c) = ipow k := by
  unfold ipow
  rw [Int.add_mul_emod_self_left]

theorem ipow_congr {j k : Int} (h : (4 : Int) ∣ j - k) : ipow j = ipow k := by
  obtain ⟨c, hc⟩ := h
  rw [show j = k + 4 * c by omega, ipow_per]

/-! ## 2. Rounding -/

theorem rnd_bd (p q : Int) (hq : 0 < q) : -q ≤ 2 * (p - rnd p q * q) ∧ 2 * (p - rnd p q * q) < q := by
  unfold rnd
  have e := Int.emod_add_mul_ediv (2 * p + q) (2 * q)
  have h0 := Int.emod_nonneg (2 * p + q) (show 2 * q ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (2 * p + q) (show 0 < 2 * q by omega)
  generalize (2 * p + q) / (2 * q) = k at e ⊢
  generalize (2 * p + q) % (2 * q) = t at e h0 h1
  have e2 : 2 * q * k = 2 * (k * q) := by ring
  rw [e2] at e
  generalize k * q = u at e ⊢
  constructor <;> omega

/-- `rnd p q = k` from the defining bounds. -/
theorem rnd_eq (p q k : Int) (hq : 0 < q) (h1 : 2 * q * k ≤ 2 * p + q) (h2 : 2 * p + q < 2 * q * k + 2 * q) :
    rnd p q = k := by
  unfold rnd
  rw [show 2 * p + q = (2 * p + q - 2 * q * k) + 2 * q * k by ring, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

theorem rnd_shift (p q b : Int) (hq : 0 < q) : rnd (p + b * q) q = rnd p q + b := by
  unfold rnd
  rw [show 2 * (p + b * q) + q = (2 * p + q) + 2 * q * b by ring]
  exact Int.add_mul_ediv_left _ _ (by omega)

theorem rnd_scale (m p q : Int) (hm : 0 < m) : rnd (m * p) (m * q) = rnd p q := by
  unfold rnd
  rw [show 2 * (m * p) + m * q = m * (2 * p + q) by ring, show 2 * (m * q) = m * (2 * q) by ring]
  exact Int.mul_ediv_mul_of_pos _ _ hm

/-! ## 3. Fuel -/

theorem kapO_fuel : ∀ f p q v, kapO f p q = some v → kapO (f + 1) p q = some v
  | 0, _, _, _, h => by simp only [kapO] at h; exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  | f + 1, p, q, v, h => by
    rw [K41.kapO.eq_2] at h
    rw [K41.kapO.eq_2]
    generalize rnd p q = k at h ⊢
    generalize p - k * q = r at h ⊢
    by_cases h0 : r = 0
    · simp only [h0, ↓reduceIte] at h ⊢; exact h
    · simp only [h0, ↓reduceIte] at h ⊢
      by_cases hp : 0 < r
      · simp only [hp, ↓reduceIte] at h ⊢
        cases hz : kapO f (-q) (2 * r) with
        | none => rw [hz] at h; exact absurd h (by simp only [Option.map_none, reduceCtorEq, not_false_eq_true])
        | some w => rw [kapO_fuel f _ _ w hz]; rw [hz] at h; exact h
      · simp only [hp, ↓reduceIte] at h ⊢
        cases hz : kapO f q (-2 * r) with
        | none => rw [hz] at h; exact absurd h (by simp only [Option.map_none, reduceCtorEq, not_false_eq_true])
        | some w => rw [kapO_fuel f _ _ w hz]; rw [hz] at h; exact h

theorem kapO_fuel_add (f p q v) (h : kapO f p q = some v) : ∀ d, kapO (f + d) p q = some v
  | 0 => h
  | d + 1 => kapO_fuel _ _ _ _ (kapO_fuel_add f p q v h d)

theorem kapO_fuel_le {f g : Nat} {p q : Int} {v : GI} (h : kapO f p q = some v) (hfg : f ≤ g) :
    kapO g p q = some v := by
  have := kapO_fuel_add f p q v h (g - f)
  rwa [show f + (g - f) = g by omega] at this

theorem rnd_self (Q : Int) (hQ : 0 < Q) : rnd Q Q = 1 :=
  rnd_eq Q Q 1 hQ (by omega) (by omega)

theorem kapO_self (f : Nat) (Q : Int) (hQ : 0 < Q) : kapO (f + 1) Q Q = some (ipow 1) := by
  rw [K41.kapO.eq_2]
  simp only [rnd_self Q hQ, Int.one_mul, Int.sub_self, ↓reduceIte]

/-- **Termination**: `kapO f p q = some _` for `0 < q`, `f ≥ q + 1`. -/
theorem kapO_some : ∀ n : Nat, ∀ f : Nat, n + 2 ≤ f → ∀ p : Int, (kapO f p ((n : Int) + 1)).isSome = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf p
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hb := rnd_bd p ((n : Int) + 1) (by omega)
    rw [K41.kapO.eq_2]
    generalize rnd p ((n : Int) + 1) = k at hb ⊢
    generalize p - k * ((n : Int) + 1) = r at hb ⊢
    by_cases h0 : r = 0
    · rw [if_pos h0]; rfl
    rw [if_neg h0]
    by_cases hpos : 0 < r
    · rw [if_pos hpos]
      have hn' : (2 * r - 1).toNat < n := by omega
      have hw := ih _ hn' f' (by omega) (-((n : Int) + 1))
      rw [show (((2 * r - 1).toNat : Nat) : Int) + 1 = 2 * r by omega] at hw
      cases hz : kapO f' (-((n : Int) + 1)) (2 * r) with
      | none => rw [hz] at hw; exact absurd hw (by decide)
      | some w => rfl
    · rw [if_neg hpos]
      by_cases htie : -2 * r = (n : Int) + 1
      · rw [htie]
        obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
        rw [kapO_self f'' _ (by omega)]; rfl
      · have hn' : (-2 * r - 1).toNat < n := by omega
        have hw := ih _ hn' f' (by omega) ((n : Int) + 1)
        rw [show (((-2 * r - 1).toNat : Nat) : Int) + 1 = -2 * r by omega] at hw
        cases hz : kapO f' ((n : Int) + 1) (-2 * r) with
        | none => rw [hz] at hw; exact absurd hw (by decide)
        | some w => rfl

/-- **Scaling** of the recursion. -/
theorem kapO_sc (m : Int) (hm : 0 < m) : ∀ f p q, 0 < q → kapO f (m * p) (m * q) = kapO f p q
  | 0, _, _, _ => rfl
  | f + 1, p, q, hq => by
    rw [K41.kapO.eq_2, K41.kapO.eq_2, rnd_scale m p q hm]
    have hr : m * p - rnd p q * (m * q) = m * (p - rnd p q * q) := by ring
    rw [hr]
    generalize rnd p q = k
    generalize p - k * q = r
    by_cases h0 : r = 0
    · subst h0
      simp only [Int.mul_zero, ↓reduceIte]
    · have h0' : ¬ m * r = 0 := Int.mul_ne_zero (by omega) h0
      simp only [h0, h0', ↓reduceIte]
      by_cases hp : 0 < r
      · have hp' : 0 < m * r := Int.mul_pos hm hp
        simp only [hp, hp', ↓reduceIte]
        rw [show -(m * q) = m * (-q) by ring, show 2 * (m * r) = m * (2 * r) by ring,
          kapO_sc m hm f (-q) (2 * r) (by omega)]
      · have hle : m * r ≤ m * 0 := Int.mul_le_mul_of_nonneg_left (show r ≤ 0 by omega) (Int.le_of_lt hm)
        rw [Int.mul_zero] at hle
        have hp' : ¬ 0 < m * r := by omega
        simp only [hp, hp', ↓reduceIte]
        rw [show -2 * (m * r) = m * (-2 * r) by ring, kapO_sc m hm f q (-2 * r) (by omega)]

/-! ## 4. `κ` on integer pairs -/

/-- **`κ(p/q)` on an arbitrary integer pair**: fuel `|q| + 2`, sign-normalised, `κ(p/0) = 0`. -/
def kq (p q : Int) : GI :=
  if 0 < q then (kapO (q.toNat + 2) p q).getD (0, 0)
  else if q < 0 then (kapO ((-q).toNat + 2) (-p) (-q)).getD (0, 0) else (0, 0)

theorem kq_pos (p q : Int) (hq : 0 < q) : kq p q = (kapO (q.toNat + 2) p q).getD (0, 0) := by
  unfold kq; rw [if_pos hq]

theorem kq_zero_den (p : Int) : kq p 0 = (0, 0) := by
  unfold kq; simp only [Int.lt_irrefl, ↓reduceIte]

theorem kq_neg (p q : Int) : kq (-p) (-q) = kq p q := by
  unfold kq
  rcases Int.lt_trichotomy q 0 with h | h | h
  · have h1 : 0 < -q := by omega
    have h2 : ¬ 0 < q := by omega
    simp only [h1, h2, h, ↓reduceIte, Int.neg_neg]
  · subst h; simp only [Int.neg_zero, Int.lt_irrefl, ↓reduceIte]
  · have h1 : ¬ 0 < -q := by omega
    have h2 : -q < 0 := by omega
    simp only [h1, h2, h, ↓reduceIte, Int.neg_neg]

/-- With enough fuel the recursion returns `kq`. -/
theorem kq_spec (p q : Int) (hq : 0 < q) {f : Nat} (hf : q.toNat + 2 ≤ f) : kapO f p q = some (kq p q) := by
  have hs := kapO_some (q - 1).toNat (q.toNat + 2) (by omega) p
  rw [show (((q - 1).toNat : Nat) : Int) + 1 = q by omega] at hs
  rw [kq_pos p q hq]
  cases hz : kapO (q.toNat + 2) p q with
  | none => rw [hz] at hs; exact absurd hs (by decide)
  | some v => exact kapO_fuel_le hz hf

theorem kq_self (Q : Int) (hQ : 0 < Q) : kq Q Q = ipow 1 := by
  have h := kq_spec Q Q hQ (f := Q.toNat + 2) (Nat.le_refl _)
  rw [show Q.toNat + 2 = (Q.toNat + 1) + 1 by omega, kapO_self _ _ hQ] at h
  exact (Option.some.inj h).symm

/-- **The recursion for `kq`**: `κ(p/q) = iᵏ` if `r = 0`, else `iᵏ (1 − κ(−q/(2r)))`, `k = rnd p q`,
`r = p − kq`. -/
theorem kq_unfold (p q : Int) (hq : 0 < q) :
    kq p q = if p - rnd p q * q = 0 then ipow (rnd p q)
      else gmul (ipow (rnd p q)) (onem (kq (-q) (2 * (p - rnd p q * q)))) := by
  have hb := rnd_bd p q hq
  have h := kq_spec p q hq (f := q.toNat + 2) (Nat.le_refl _)
  rw [show q.toNat + 2 = (q.toNat + 1) + 1 by omega, K41.kapO.eq_2] at h
  generalize rnd p q = k at hb h ⊢
  generalize p - k * q = r at hb h ⊢
  by_cases h0 : r = 0
  · rw [if_pos h0] at h ⊢; exact (Option.some.inj h).symm
  rw [if_neg h0] at h ⊢
  by_cases hpos : 0 < r
  · rw [if_pos hpos] at h
    rw [kq_spec (-q) (2 * r) (by omega) (f := q.toNat + 1) (by omega)] at h
    exact (Option.some.inj h).symm
  · rw [if_neg hpos] at h
    have e : kq (-q) (2 * r) = kq q (-2 * r) := by
      rw [← kq_neg q (-2 * r), show -(-2 * r) = 2 * r by ring]
    rw [e]
    by_cases htie : -2 * r = q
    · rw [htie] at h ⊢
      rw [kapO_self _ _ hq] at h
      rw [kq_self q hq]
      exact (Option.some.inj h).symm
    · rw [kq_spec q (-2 * r) (by omega) (f := q.toNat + 1) (by omega)] at h
      exact (Option.some.inj h).symm

/-! ## 5. Shift and scaling -/

/-- **The translation rule** `κ(x + b) = iᵇ κ(x)` on every pair. -/
theorem kq_shift (p q b : Int) : kq (p + b * q) q = gmul (ipow b) (kq p q) := by
  rcases Int.lt_trichotomy q 0 with h | h | h
  · -- reduce to a positive denominator
    have h1 : 0 < -q := by omega
    rw [← kq_neg (p + b * q) q, ← kq_neg p q]
    rw [show -(p + b * q) = -p + b * (-q) by ring]
    generalize -q = Q at h1 ⊢
    generalize -p = P
    rw [kq_unfold _ _ h1, kq_unfold _ _ h1, rnd_shift _ _ _ h1,
      show P + b * Q - (rnd P Q + b) * Q = P - rnd P Q * Q by ring]
    by_cases h0 : P - rnd P Q * Q = 0
    · rw [if_pos h0, if_pos h0, Int.add_comm, ipow_add]
    · rw [if_neg h0, if_neg h0, Int.add_comm, ipow_add, gmul_assoc]
  · subst h; rw [kq_zero_den, kq_zero_den, gmul_zero]
  · rw [kq_unfold _ _ h, kq_unfold _ _ h, rnd_shift _ _ _ h,
      show p + b * q - (rnd p q + b) * q = p - rnd p q * q by ring]
    by_cases h0 : p - rnd p q * q = 0
    · rw [if_pos h0, if_pos h0, Int.add_comm, ipow_add]
    · rw [if_neg h0, if_neg h0, Int.add_comm, ipow_add, gmul_assoc]

theorem kq_scale_pos (m p q : Int) (hm : 0 < m) : kq (m * p) (m * q) = kq p q := by
  rcases Int.lt_trichotomy q 0 with h | h | h
  · rw [← kq_neg (m * p) (m * q), ← kq_neg p q, show -(m * p) = m * (-p) by ring,
      show -(m * q) = m * (-q) by ring]
    have h1 : 0 < -q := by omega
    generalize -q = Q at h1 ⊢
    generalize -p = P
    have hle : Q ≤ m * Q := by
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (Int.le_of_lt h1)
      rwa [Int.one_mul] at this
    have h2 := kq_spec (m * P) (m * Q) (Int.mul_pos hm h1) (f := (m * Q).toNat + 2) (Nat.le_refl _)
    rw [kapO_sc m hm _ _ _ h1, kq_spec P Q h1 (by omega)] at h2
    exact (Option.some.inj h2).symm
  · subst h; rw [Int.mul_zero, kq_zero_den, kq_zero_den]
  · have hle : q ≤ m * q := by
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (Int.le_of_lt h)
      rwa [Int.one_mul] at this
    have h2 := kq_spec (m * p) (m * q) (Int.mul_pos hm h) (f := (m * q).toNat + 2) (Nat.le_refl _)
    rw [kapO_sc m hm _ _ _ h, kq_spec p q h (by omega)] at h2
    exact (Option.some.inj h2).symm

/-- **Scaling** `κ(mp/mq) = κ(p/q)`, `m ≠ 0`. -/
theorem kq_scale (m p q : Int) (hm : m ≠ 0) : kq (m * p) (m * q) = kq p q := by
  rcases Int.lt_or_lt_of_ne hm with h | h
  · rw [← kq_neg (m * p) (m * q), show -(m * p) = (-m) * p by ring, show -(m * q) = (-m) * q by ring]
    exact kq_scale_pos _ _ _ (by omega)
  · exact kq_scale_pos _ _ _ h

theorem kq_zero_num (q : Int) (hq : q ≠ 0) : kq 0 q = (1, 0) := by
  rcases Int.lt_or_lt_of_ne hq with h | h
  · rw [← kq_neg 0 q, Int.neg_zero, kq_unfold 0 (-q) (by omega), rnd_eq 0 (-q) 0 (by omega) (by omega) (by omega),
      if_pos (by ring)]
    rfl
  · rw [kq_unfold 0 q h, rnd_eq 0 q 0 h (by omega) (by omega), if_pos (by ring)]
    rfl

/-! ## 6. The Fricke rule -/

/-- The unfolding when `rnd = k` is known and `r ≠ 0`. -/
theorem kq_step (p q k : Int) (hq : 0 < q) (hk : rnd p q = k) (hr : p - k * q ≠ 0) :
    kq p q = gmul (ipow k) (onem (kq (-q) (2 * (p - k * q)))) := by
  rw [kq_unfold p q hq, hk, if_neg hr]

theorem alg5 (K : GI) :
    gmul (0, -1) (onem (gmul (0, -1) (onem (gmul (0, -1) K)))) = onem (gmul (0, 1) (onem K)) := by
  unfold gmul onem; ext <;> simp only [] <;> ring

theorem alg6 (K : GI) :
    gmul (0, 1) (onem (gmul (0, 1) (onem (gmul (0, 1) K)))) = onem (gmul (0, -1) (onem K)) := by
  unfold gmul onem; ext <;> simp only [] <;> ring

/-- The Fricke rule for a positive denominator, by strong induction on it. -/
theorem kq_W_pos : ∀ n : Nat, ∀ p q : Int, 0 < q → q ≤ n → kq (-q) (2 * p) = onem (kq p q) := by
  intro n
  induction n with
  | zero => intro p q h1 h2; omega
  | succ n ih =>
    intro p q hq hqn
    -- (i) `p ≥ q`
    rcases Int.lt_or_le p q with hpq | hpq
    swap
    · rw [kq_step (-q) (2 * p) 0 (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
        ipow_zero, gmul_one, show -(2 * p) = 2 * (-p) by ring, show 2 * (-q - 0 * (2 * p)) = 2 * (-q) by ring,
        kq_scale 2 _ _ (by decide), kq_neg]
    -- (ii) `p < −q`
    rcases Int.lt_or_le p (-q) with hpq' | hpq'
    · rw [← kq_neg (-q) (2 * p), Int.neg_neg,
        kq_step q (-(2 * p)) 0 (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
        ipow_zero, gmul_one, show -(-(2 * p)) = 2 * p by ring, show 2 * (q - 0 * -(2 * p)) = 2 * q by ring,
        kq_scale 2 _ _ (by decide)]
    -- (iii) `p = −q`
    rcases Int.lt_or_le (-q) p with hpq'' | hpq''
    swap
    · have e : p = -q := by omega
      subst e
      rw [← kq_neg (-q) (2 * -q), Int.neg_neg, show -(2 * -q) = 2 * q by ring,
        kq_step q (2 * q) 1 (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
        show -(2 * q) = -2 * q by ring, show 2 * (q - 1 * (2 * q)) = -2 * q by ring,
        kq_scale (-2) q q (by decide), kq_self q hq,
        kq_unfold (-q) q hq, rnd_eq (-q) q (-1) hq (by omega) (by omega), if_pos (by ring)]
      rfl
    -- now `−q < p < q`
    -- (iv) `−q ≤ 2p < q`: `k = 0`
    rcases Int.lt_or_le (2 * p) q with h2 | h2
    · rcases Int.lt_or_le (2 * p) (-q) with h3 | h3
      swap
      · by_cases hp0 : p = 0
        · subst hp0
          rw [Int.mul_zero, kq_zero_den, kq_zero_num q (by omega)]; rfl
        · rw [kq_step p q 0 hq (rnd_eq _ _ _ hq (by omega) (by omega)) (by omega), ipow_zero, gmul_one,
            onem_onem, show p - 0 * q = p by ring]
      -- (vi) `−2q < 2p < −q`: `k = −1`
      · -- s = −p, q/2 < s < q
        have hIH := ih (q - 2 * (-p)) (2 * (q - (-p))) (by omega) (by omega)
        rw [kq_step p q (-1) hq (rnd_eq _ _ _ hq (by omega) (by omega)) (by omega), ipow_neg_one,
          show 2 * (p - -1 * q) = 2 * (q - (-p)) by ring]
        rw [← kq_neg (-q) (2 * p), Int.neg_neg,
          kq_step q (-(2 * p)) 1 (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
          ipow_one]
        -- inner: κ(2p / (2(q + 2p))) = κ(s/(2s − q))
        have e1 : kq (-(-(2 * p))) (2 * (q - 1 * -(2 * p))) = kq (-p) (2 * (-p) - q) := by
          rw [show -(-(2 * p)) = (-2) * (-p) by ring, show 2 * (q - 1 * -(2 * p)) = (-2) * (2 * (-p) - q) by ring,
            kq_scale (-2) _ _ (by decide)]
        rw [e1]
        have e2 : kq (-p) (2 * (-p) - q) = gmul (ipow 1) (kq (q - (-p)) (2 * (-p) - q)) := by
          rw [← kq_shift, show q - -p + 1 * (2 * -p - q) = -p by ring]
        rw [e2, ipow_one]
        have e3 : kq (q - (-p)) (2 * (-p) - q) = kq (-(2 * (q - (-p)))) (2 * (q - 2 * (-p))) := by
          rw [show -(2 * (q - (-p))) = (-2) * (q - (-p)) by ring,
            show 2 * (q - 2 * (-p)) = (-2) * (2 * (-p) - q) by ring, kq_scale (-2) _ _ (by decide)]
        rw [e3, hIH]
        have e4 : kq (q - 2 * (-p)) (2 * (q - (-p))) = gmul (ipow 1) (kq (-q) (2 * (q - (-p)))) := by
          rw [← kq_shift, show -q + 1 * (2 * (q - -p)) = q - 2 * -p by ring]
        rw [e4, ipow_one]
        exact alg6 _
    -- (v) `q ≤ 2p < 2q`: `k = 1`
    · rcases Int.lt_or_le q (2 * p) with h4 | h4
      swap
      · -- the tie `x = 1/2`
        have e : q = 2 * p := by omega
        subst e
        have hp : 0 < p := by omega
        rw [kq_step p (2 * p) 1 (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
          show -(2 * p) = -2 * p by ring, show 2 * (p - 1 * (2 * p)) = -2 * p by ring,
          kq_scale (-2) p p (by decide), kq_self p hp,
          kq_unfold (-2 * p) (2 * p) (by omega), rnd_eq (-2 * p) (2 * p) (-1) (by omega) (by omega) (by omega),
          if_pos (by ring)]
        rfl
      · have hIH := ih (2 * p - q) (2 * (q - p)) (by omega) (by omega)
        rw [kq_step p q 1 hq (rnd_eq _ _ _ hq (by omega) (by omega)) (by omega), ipow_one,
          show -q = -q from rfl,
          show 2 * (p - 1 * q) = 2 * (p - q) by ring]
        have e0 : kq (-q) (2 * (p - q)) = kq q (2 * (q - p)) := by
          rw [← kq_neg q (2 * (q - p)), show -(2 * (q - p)) = 2 * (p - q) by ring]
        rw [e0]
        rw [kq_step (-q) (2 * p) (-1) (by omega) (rnd_eq _ _ _ (by omega) (by omega) (by omega)) (by omega),
          ipow_neg_one]
        have e1 : kq (-(2 * p)) (2 * (-q - -1 * (2 * p))) = kq (-p) (2 * p - q) := by
          rw [show -(2 * p) = 2 * (-p) by ring, show 2 * (-q - -1 * (2 * p)) = 2 * (2 * p - q) by ring,
            kq_scale 2 _ _ (by decide)]
        rw [e1]
        have e2 : kq (-p) (2 * p - q) = gmul (ipow (-1)) (kq (p - q) (2 * p - q)) := by
          rw [← kq_shift, show p - q + -1 * (2 * p - q) = -p by ring]
        rw [e2, ipow_neg_one]
        have e3 : kq (p - q) (2 * p - q) = kq (-(2 * (q - p))) (2 * (2 * p - q)) := by
          rw [show -(2 * (q - p)) = 2 * (p - q) by ring, kq_scale 2 _ _ (by decide)]
        rw [e3, hIH]
        have e4 : kq (2 * p - q) (2 * (q - p)) = gmul (ipow (-1)) (kq q (2 * (q - p))) := by
          rw [← kq_shift, show q + -1 * (2 * (q - p)) = 2 * p - q by ring]
        rw [e4, ipow_neg_one]
        exact alg5 _

/-- **The Fricke rule** `κ(−1/(2x)) = 1 − κ(x)` for every nonzero pair. -/
theorem kq_W (p q : Int) (h : p ≠ 0 ∨ q ≠ 0) : kq (-q) (2 * p) = onem (kq p q) := by
  rcases Int.lt_trichotomy q 0 with hq | hq | hq
  · have := kq_W_pos (-q).toNat (-p) (-q) (by omega) (by omega)
    rw [Int.neg_neg, kq_neg] at this
    rw [← this, ← kq_neg q (2 * -p), show -(2 * -p) = 2 * p by ring]
  · subst hq
    have hp : p ≠ 0 := by
      rcases h with h | h
      · exact h
      · exact absurd rfl h
    rw [Int.neg_zero, kq_zero_num _ (by omega), kq_zero_den]; rfl
  · exact kq_W_pos q.toNat p q hq (by omega)

/-- Compatibility: `K41.kappa a n = κ(4a/n)`. -/
theorem kappa_eq_kq (a n : Nat) (hn : 0 < n) : K41.kappa a n = kq (4 * (a : Int)) n := by
  unfold K41.kappa
  rw [kq_spec _ _ (by omega) (f := n + 2) (by omega)]
  rfl

end TDLean.Millennium.BSD.Fricke
