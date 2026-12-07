import TDLean.Millennium.BSDQGauss1

/-!
# Quartic twists, Gauss sums II: the local Gauss sums of the quartic symbols at an odd prime,
choice-free

At an odd prime `ℓ` the local quartic symbol of `BSDQChar` without its `(−1/α)₄` factor is

    χ'_ℓ = chiL1 ℓ J_ℓ  (ℓ ≡ 1 mod 4),    χ'_ℓ = chiL3 ℓ  (ℓ ≡ 3 mod 4),

a character of `(ℤ[i]/ℓ)ˣ` of exact order `4` (`chiO`). For `v ∈ {1, 2, 3}` the function
`λ = conj(χ'_ℓ^v)` (`lamO ℓ v`) satisfies the hypotheses `LocChar` of `BSDQGauss1`
(`lamO_loc`): periodic, multiplicative (`chiL1_mul`, `chiL3_mul`), trivial on rational integers
(`χ'(k) = 1`), zero exactly on `ℓ ∣ N α`, unit-valued elsewhere, and primitive: an element of order
`4` exists (a quadratic non-residue `g` gives `χ'(γ) = χ_ℓ(g) = ±i` for `ℓ ≡ 1`, through
`chiG17_sq`; a `γ = y + i` with `((y² + 1)/ℓ) = −1` gives `χ'(γ)² ≡ (N γ/ℓ) = −1` for `ℓ ≡ 3`,
through Frobenius `γ^ℓ ≡ γ̄`), and for `ℓ ≡ 1` the unit `γ` may be chosen `≡ 1` at the prime
dividing `β̄`.

Hence (`lamO_gauss`) **`λ̂(β) = ℓ λ(i) λ(β)`** for every `β` mod `ℓ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-- The local symbol at an odd prime, without the `(−1/α)₄` factor. -/
def chiO (l : ℕ) (x y : ℤ) : GaussianInt := if l % 4 = 1 then chiL1 l (sqm1 l) x y else chiL3 l x y

/-- `λ = conj(χ'^v)`. -/
def lamO (l v : ℕ) (x y : ℤ) : GaussianInt := cj17 (chiO l x y ^ v)

/-! ## Finite facts about the units -/

theorem iU_mul4 : ∀ a, a < 4 → ∀ b, b < 4 → iU17 a * iU17 b = iU17 ((a + b) % 4) := by decide +kernel
theorem iU_cj4 : ∀ a, a < 4 → cj17 (iU17 a) = iU17 ((4 - a) % 4) := by decide +kernel
theorem iU_cjmul : ∀ a, a < 4 → iU17 a * cj17 (iU17 a) = 1 := by decide +kernel
theorem iU_pow_ne : ∀ c, c < 4 → c % 2 = 1 → ∀ v, v < 4 → 1 ≤ v → cj17 (iU17 c ^ v) ≠ 1 := by
  decide +kernel
theorem iU_sq_odd : ∀ c, c < 4 → iU17 c ^ 2 = -1 → c % 2 = 1 := by decide +kernel
theorem iU_pow_unit : ∀ c, c < 4 → ∀ v, v < 4 → ∃ d, d < 4 ∧ cj17 (iU17 c ^ v) = iU17 d := by
  decide +kernel
theorem iU4_pow : ∀ v, 1 ≤ v → v < 4 → cj17 (iU17 4 ^ v) = 0 := by decide +kernel
theorem iU_cjpow_mul (z w : GaussianInt) (v : ℕ) : cj17 ((z * w) ^ v) = cj17 (z ^ v) * cj17 (w ^ v) := by
  rw [mul_pow, cj17_mul]

theorem iU17_eq_four : iU17 4 = 0 := rfl

/-! ## A negative Legendre value exists -/

theorem exists_neg_of_sum {g : ℕ → ℤ} (hg : ∀ u, -1 ≤ g u) :
    ∀ n, (∃ u, u < n ∧ g u = -1) ∨ 0 ≤ sumZ g n
  | 0 => Or.inr (Int.le_refl _)
  | n + 1 => by
    rcases exists_neg_of_sum hg n with ⟨u, hu, e⟩ | h
    · exact Or.inl ⟨u, by omega, e⟩
    · rcases Int.lt_or_le (g n) 0 with h' | h'
      · exact Or.inl ⟨n, by omega, by have := hg n; omega⟩
      · refine Or.inr ?_
        rw [sumZ_succ]; omega

theorem exists_neg_of_sum1 {g : ℕ → ℤ} (hg : ∀ u, -1 ≤ g u) (h1 : g 1 = 1) :
    ∀ n, (∃ u, u < n ∧ g u = -1) ∨ (0 ≤ sumZ g n ∧ (2 ≤ n → 1 ≤ sumZ g n))
  | 0 => Or.inr ⟨Int.le_refl _, fun h => absurd h (by decide)⟩
  | n + 1 => by
    rcases exists_neg_of_sum1 hg h1 n with ⟨u, hu, e⟩ | ⟨h, h2⟩
    · exact Or.inl ⟨u, by omega, e⟩
    · rcases Int.lt_or_le (g n) 0 with h' | h'
      · exact Or.inl ⟨n, by omega, by have := hg n; omega⟩
      · refine Or.inr ⟨by rw [sumZ_succ]; omega, fun hn => ?_⟩
        rw [sumZ_succ]
        rcases Nat.lt_or_ge n 2 with hn2 | hn2
        · have : n = 1 := by omega
          subst this; rw [h1]; omega
        · have := h2 hn2; omega

/-- A quadratic non-residue mod an odd prime. -/
theorem exists_nonres {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) : ∃ g : ℤ, leg l g = -1 := by
  rcases exists_neg_of_sum1 (g := fun u => leg l (u : ℤ)) (fun u => (leg_le hl h3 _).1)
      (leg_one hl h3) l with ⟨u, _, e⟩ | ⟨_, h2⟩
  · exact ⟨u, e⟩
  · exfalso; have := h2 (by omega); rw [sum_leg hl] at this; omega

/-- `y² + 1` is a non-residue for some `y`, at an odd prime. -/
theorem exists_nonres_sq {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) : ∃ y : ℤ, leg l (y ^ 2 + 1) = -1 := by
  rcases exists_neg_of_sum (g := fun y => leg l ((y : ℤ) ^ 2 + 1)) (fun u => (leg_le hl h3 _).1) l with
    ⟨u, _, e⟩ | h
  · exact ⟨u, e⟩
  · have hs := Cx.sum_leg_sqP hl h3 1 (not_dvd_small h3 (by decide) (by decide))
    rw [hs] at h; exfalso; omega

theorem dvd_of_leg_neg {l : ℕ} (hl : IsPrime l) {u : ℤ} (h : leg l u = -1) : ¬ (l : ℤ) ∣ u := fun hd => by
  rw [leg_dvd hl hd] at h; exact absurd h (by decide)

/-! ## `ℓ ≡ 1 (mod 4)` -/

section L1

variable {l : ℕ} (hl : IsPrime l) (h1 : l % 4 = 1)
include hl h1

theorem h3_of1 : 3 ≤ l := by have := hl.1; omega

theorem chiG_unit {t : ℤ} (ht : ¬ (l : ℤ) ∣ t) : ∃ c, c < 4 ∧ chiG17 l (sqm1 l) t = iU17 c :=
  ⟨_, (chiK17_spec hl h1 (sqm1_spec hl h1) ht).1, rfl⟩

theorem chiG_zero {t : ℤ} (ht : (l : ℤ) ∣ t) : chiG17 l (sqm1 l) t = 0 := by
  unfold chiG17; rw [chiK17_dvd ht]; rfl

theorem chiL1_rat (k : ℤ) (hk : ¬ (l : ℤ) ∣ k) : chiL1 l (sqm1 l) k 0 = 1 := by
  unfold chiL1
  rw [show k + 0 * sqm1 l = k by ring, show k - 0 * sqm1 l = k by ring]
  obtain ⟨c, hc, e⟩ := chiG_unit hl h1 hk
  rw [e]; exact iU_cjmul c hc

theorem norm_split (x y : ℤ) : (x + y * sqm1 l) * (x - y * sqm1 l) = x ^ 2 + y ^ 2 - y ^ 2 * (sqm1 l ^ 2 + 1) := by
  ring

theorem chiL1_zero (x y : ℤ) (h : (l : ℤ) ∣ x ^ 2 + y ^ 2) : chiL1 l (sqm1 l) x y = 0 := by
  have hs := sqm1_spec hl h1
  have hd : (l : ℤ) ∣ (x + y * sqm1 l) * (x - y * sqm1 l) := by
    rw [norm_split hl h1]; exact Int.dvd_sub h (Dvd.dvd.mul_left hs _)
  unfold chiL1
  rcases zdvd_mul hl _ _ hd with h' | h'
  · rw [chiG_zero hl h1 h', zero_mul]
  · rw [chiG_zero hl h1 h', show cj17 0 = 0 from rfl, mul_zero]

theorem chiL1_unit (x y : ℤ) (h : ¬ (l : ℤ) ∣ x ^ 2 + y ^ 2) : ∃ c, c < 4 ∧ chiL1 l (sqm1 l) x y = iU17 c := by
  have hs := sqm1_spec hl h1
  have hn : ∀ t : ℤ, (l : ℤ) ∣ t → (t = x + y * sqm1 l ∨ t = x - y * sqm1 l) → False := by
    intro t ht e
    apply h
    have hd : (l : ℤ) ∣ (x + y * sqm1 l) * (x - y * sqm1 l) := by
      rcases e with e | e <;> rw [← e]
      · exact Dvd.dvd.mul_right ht _
      · exact Dvd.dvd.mul_left ht _
    rw [norm_split hl h1] at hd
    have := Int.dvd_add hd (Dvd.dvd.mul_left hs (y ^ 2))
    rwa [show x ^ 2 + y ^ 2 - y ^ 2 * (sqm1 l ^ 2 + 1) + y ^ 2 * (sqm1 l ^ 2 + 1) = x ^ 2 + y ^ 2 by ring] at this
  obtain ⟨a, ha, ea⟩ := chiG_unit hl h1 (t := x + y * sqm1 l) fun d => hn _ d (Or.inl rfl)
  obtain ⟨b, hb, eb⟩ := chiG_unit hl h1 (t := x - y * sqm1 l) fun d => hn _ d (Or.inr rfl)
  unfold chiL1
  rw [ea, eb, iU_cj4 b hb, iU_mul4 a ha _ (Nat.mod_lt _ (by decide))]
  exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩

/-- An element of order `4`, `≡ 1` at the prime `x − yJ` (`first = true`) or at `x + yJ`. -/
theorem chiL1_wit (k m : ℤ) (hk : (l : ℤ) ∣ k ^ 2 + m ^ 2) :
    ∃ g1 g2 : ℤ, ¬ (l : ℤ) ∣ g1 ^ 2 + g2 ^ 2 ∧ (∃ c, c < 4 ∧ c % 2 = 1 ∧ chiL1 l (sqm1 l) g1 g2 = iU17 c) ∧
      (l : ℤ) ∣ (g1 - 1) * k + g2 * m ∧ (l : ℤ) ∣ (g1 - 1) * m - g2 * k := by
  have h3 := h3_of1 hl h1
  have hs := sqm1_spec hl h1
  obtain ⟨t, ht⟩ := hs
  set J := sqm1 l with hJ
  obtain ⟨g, hg⟩ := exists_nonres hl h3
  have hgn := dvd_of_leg_neg hl hg
  have hsq := chiG17_sq hl h1 (sqm1_spec hl h1) g
  rw [hg] at hsq
  obtain ⟨c, hc, ec⟩ := chiG_unit hl h1 hgn
  have hco : c % 2 = 1 := iU_sq_odd c hc (by rw [← ec, hsq]; rfl)
  obtain ⟨q, hq⟩ : ∃ q, l = 2 * q + 1 := ⟨l / 2, by omega⟩
  have hq' : (l : ℤ) = 2 * q + 1 := by rw [hq]; push_cast; ring
  -- `h2 = q + 1 = 2⁻¹ mod ℓ`
  have hd : (l : ℤ) ∣ (k - m * J) * (k + m * J) := by
    have e : (k - m * J) * (k + m * J) = k ^ 2 + m ^ 2 - m ^ 2 * (J ^ 2 + 1) := by ring
    rw [e]; exact Int.dvd_sub hk (Dvd.dvd.mul_left ⟨t, ht⟩ _)
  -- the unit with `ρ₊ = a`, `ρ₋ = b`
  have key : ∀ a b : ℤ, ∃ g1 g2 : ℤ, (l : ℤ) ∣ g1 + g2 * J - a ∧ (l : ℤ) ∣ g1 - g2 * J - b ∧
      g1 = (q + 1) * (a + b) ∧ g2 = -J * (q + 1) * (a - b) := fun a b =>
    ⟨(q + 1) * (a + b), -J * (q + 1) * (a - b),
      ⟨a - t * (q + 1) * (a - b), by linear_combination (-((q : ℤ) + 1) * (a - b)) * ht - a * hq'⟩,
      ⟨b + t * (q + 1) * (a - b), by linear_combination (((q : ℤ) + 1) * (a - b)) * ht - b * hq'⟩,
      rfl, rfl⟩
  -- norms: `N γ ≡ ρ₊ ρ₋`
  have hN : ∀ g1 g2 : ℤ, g1 ^ 2 + g2 ^ 2 = (g1 + g2 * J) * (g1 - g2 * J) + g2 ^ 2 * (J ^ 2 + 1) := fun _ _ => by ring
  rcases zdvd_mul hl _ _ hd with hkm | hkm
  · -- `k ≡ mJ`: take `ρ₊ γ = g`, `ρ₋ γ = 1`
    obtain ⟨g1, g2, e1, e2, rfl, rfl⟩ := key g 1
    obtain ⟨u1, hu1⟩ := e1
    obtain ⟨u2, hu2⟩ := e2
    obtain ⟨s, hs'⟩ := hkm
    refine ⟨(q + 1) * (g + 1), -J * (q + 1) * (g - 1), ?_, ⟨c, hc, hco, ?_⟩, ?_, ?_⟩
    · intro hd'
      apply hgn
      rw [hN] at hd'
      have h2 := Int.dvd_sub hd' (Dvd.dvd.mul_left ⟨t, ht⟩ ((-J * (q + 1) * (g - 1)) ^ 2))
      rw [show ((q + 1) * (g + 1) + -J * (q + 1) * (g - 1) * J) * ((q + 1) * (g + 1) - -J * (q + 1) * (g - 1) * J) +
        (-J * (q + 1) * (g - 1)) ^ 2 * (J ^ 2 + 1) - (-J * (q + 1) * (g - 1)) ^ 2 * (J ^ 2 + 1) =
        (g + l * u1) * (1 + l * u2) by rw [show (q + 1) * (g + 1) + -J * (q + 1) * (g - 1) * J = g + l * u1 by linear_combination hu1,
          show (q + 1) * (g + 1) - -J * (q + 1) * (g - 1) * J = 1 + l * u2 by linear_combination hu2]; ring] at h2
      rcases zdvd_mul hl _ _ h2 with h' | h'
      · exact (Int.dvd_add_right (Dvd.intro u1 rfl)).mp (by rwa [Int.add_comm] at h')
      · exfalso
        have h1' : (l : ℤ) ∣ 1 := (Int.dvd_add_left (Dvd.intro u2 rfl)).mp h'
        have := Int.le_of_dvd (by decide) h1'; omega
    · unfold chiL1
      rw [chiG17_congr hl h1 (sqm1_spec hl h1) (t := (q + 1) * (g + 1) + -J * (q + 1) * (g - 1) * J) (t' := g)
          ⟨u1, by linear_combination hu1⟩,
        chiG17_congr hl h1 (sqm1_spec hl h1) (t := (q + 1) * (g + 1) - -J * (q + 1) * (g - 1) * J) (t' := 1)
          ⟨u2, by linear_combination hu2⟩,
        chiG17_one hl h1 (sqm1_spec hl h1), ec]
      show iU17 c * cj17 1 = iU17 c
      rw [show cj17 1 = 1 from rfl, mul_one]
    · refine ⟨m * J + ((q + 1) * (g + 1) - 1) * s, ?_⟩
      linear_combination ((q + 1) * (g + 1) - 1) * hs' - (m * J) * hq'
    · refine ⟨m + m * t * (q + 1) * (g - 1) - (-J * (q + 1) * (g - 1)) * s, ?_⟩
      linear_combination (-(-J * (q + 1) * (g - 1))) * hs' + (m * (q + 1) * (g - 1)) * ht - m * hq'
  · -- `k ≡ −mJ`: take `ρ₊ γ = 1`, `ρ₋ γ = g`
    obtain ⟨g1, g2, e1, e2, rfl, rfl⟩ := key 1 g
    obtain ⟨u1, hu1⟩ := e1
    obtain ⟨u2, hu2⟩ := e2
    obtain ⟨s, hs'⟩ := hkm
    refine ⟨(q + 1) * (1 + g), -J * (q + 1) * (1 - g), ?_, ⟨(4 - c) % 4, Nat.mod_lt _ (by decide),
      by omega, ?_⟩, ?_, ?_⟩
    · intro hd'
      apply hgn
      rw [hN] at hd'
      have h2 := Int.dvd_sub hd' (Dvd.dvd.mul_left ⟨t, ht⟩ ((-J * (q + 1) * (1 - g)) ^ 2))
      rw [show ((q + 1) * (1 + g) + -J * (q + 1) * (1 - g) * J) * ((q + 1) * (1 + g) - -J * (q + 1) * (1 - g) * J) +
        (-J * (q + 1) * (1 - g)) ^ 2 * (J ^ 2 + 1) - (-J * (q + 1) * (1 - g)) ^ 2 * (J ^ 2 + 1) =
        (1 + l * u1) * (g + l * u2) by rw [show (q + 1) * (1 + g) + -J * (q + 1) * (1 - g) * J = 1 + l * u1 by linear_combination hu1,
          show (q + 1) * (1 + g) - -J * (q + 1) * (1 - g) * J = g + l * u2 by linear_combination hu2]; ring] at h2
      rcases zdvd_mul hl _ _ h2 with h' | h'
      · exfalso
        have h1' : (l : ℤ) ∣ 1 := (Int.dvd_add_left (Dvd.intro u1 rfl)).mp h'
        have := Int.le_of_dvd (by decide) h1'; omega
      · exact (Int.dvd_add_right (Dvd.intro u2 rfl)).mp (by rwa [Int.add_comm] at h')
    · unfold chiL1
      rw [chiG17_congr hl h1 (sqm1_spec hl h1) (t := (q + 1) * (1 + g) + -J * (q + 1) * (1 - g) * J) (t' := 1)
          ⟨u1, by linear_combination hu1⟩,
        chiG17_congr hl h1 (sqm1_spec hl h1) (t := (q + 1) * (1 + g) - -J * (q + 1) * (1 - g) * J) (t' := g)
          ⟨u2, by linear_combination hu2⟩,
        chiG17_one hl h1 (sqm1_spec hl h1), ec, iU_cj4 c hc, one_mul]
    · refine ⟨-(m * J) + ((q + 1) * (1 + g) - 1) * s, ?_⟩
      linear_combination ((q + 1) * (1 + g) - 1) * hs' + (m * J) * hq'
    · refine ⟨m - m * t * (q + 1) * (1 - g) - (-J * (q + 1) * (1 - g)) * s, ?_⟩
      linear_combination (-(-J * (q + 1) * (1 - g))) * hs' - (m * (q + 1) * (1 - g)) * ht - m * hq'

end L1

/-! ## `ℓ ≡ 3 (mod 4)` -/

section L3

variable {l : ℕ} (hl : IsPrime l) (h3m : l % 4 = 3)
include hl h3m

theorem h3_of3 : 3 ≤ l := by have := hl.1; omega

theorem chiL3_zero (x y : ℤ) (h : (l : ℤ) ∣ x ^ 2 + y ^ 2) : chiL3 l x y = 0 := by
  unfold chiL3; rw [chiK3_four hl h3m (z := ⟨x, y⟩) h]; rfl

theorem chiL3_unit (x y : ℤ) (h : ¬ (l : ℤ) ∣ x ^ 2 + y ^ 2) : ∃ c, c < 4 ∧ chiL3 l x y = iU17 c :=
  ⟨_, (chiK3_spec hl h3m (z := ⟨x, y⟩) h).1, rfl⟩

theorem gdvd_ofInt {k : ℤ} (h : (l : ℤ) ∣ k) : GDvd l (k : GaussianInt) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(c : GaussianInt), by rw [hc]; push_cast; ring⟩

theorem chiL3_rat (k : ℤ) (hk : ¬ (l : ℤ) ∣ k) : chiL3 l k 0 = 1 := by
  have h3 := h3_of3 hl h3m
  unfold chiL3
  have hz : (⟨k, 0⟩ : GaussianInt) = (k : GaussianInt) := Zsqrtd.ext (by simp) (by simp)
  have hN : gN ⟨k, 0⟩ = k ^ 2 := by unfold gN; ring
  have e : b3 l ⟨k, 0⟩ = ((k ^ (l - 1) : ℤ) : GaussianInt) := by
    unfold b3
    rw [hN, hz]
    push_cast
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have G : GDvd l (b3 l ⟨k, 0⟩ - iU17 0) := by
    rw [e, show iU17 0 = ((1 : ℤ) : GaussianInt) from rfl, ← Int.cast_sub]
    exact gdvd_ofInt hl h3m (flt_unit hl k hk)
  rw [chiK3_of h3 (by decide) G]; rfl

/-- `b3(z)² ≡ (N z / ℓ)`. -/
theorem b3_sq (z : GaussianInt) : GDvd l (b3 l z ^ 2 - (leg l (gN z) : GaussianInt)) := by
  have h3 := h3_of3 hl h3m
  obtain ⟨w, hw⟩ := gi_frob3 hl h3m z
  have h1 : z ^ (l + 1) = (gN z : GaussianInt) + (l : GaussianInt) * (z * w) := by
    rw [pow_succ, ← mul_cj]; linear_combination z * hw
  obtain ⟨e, he⟩ := euler_leg hl h3 (gN z)
  have e2 : b3 l z ^ 2 = z ^ (l + 1) * (gN z : GaussianInt) ^ ((l - 3) / 2) := by
    unfold b3
    rw [mul_pow, ← pow_mul, ← pow_mul, show (l + 1) / 2 * 2 = l + 1 by omega,
      show (l - 3) / 4 * 2 = (l - 3) / 2 by omega]
  have e3 : (gN z : GaussianInt) * (gN z : GaussianInt) ^ ((l - 3) / 2) = ((gN z ^ ((l - 1) / 2) : ℤ) : GaussianInt) := by
    push_cast
    rw [← pow_succ']; congr 1; omega
  have e4 : ((gN z ^ ((l - 1) / 2) : ℤ) : GaussianInt) = (leg l (gN z) : GaussianInt) + (l : GaussianInt) * (e : GaussianInt) := by
    rw [show gN z ^ ((l - 1) / 2) = leg l (gN z) + l * e by linear_combination he]; push_cast; ring
  refine ⟨z * w * (gN z : GaussianInt) ^ ((l - 3) / 2) + (e : GaussianInt), ?_⟩
  rw [e2, h1]
  linear_combination e3 + e4

theorem chiL3_wit : ∃ g1 g2 : ℤ, ¬ (l : ℤ) ∣ g1 ^ 2 + g2 ^ 2 ∧
    ∃ c, c < 4 ∧ c % 2 = 1 ∧ chiL3 l g1 g2 = iU17 c := by
  have h3 := h3_of3 hl h3m
  obtain ⟨y, hy⟩ := exists_nonres_sq hl h3
  have hn : ¬ (l : ℤ) ∣ y ^ 2 + 1 ^ 2 := by rw [one_pow]; exact dvd_of_leg_neg hl hy
  refine ⟨y, 1, hn, ?_⟩
  obtain ⟨hc, G⟩ := chiK3_spec hl h3m (z := ⟨y, 1⟩) hn
  refine ⟨_, hc, ?_, rfl⟩
  have hN : gN ⟨y, 1⟩ = y ^ 2 + 1 := by unfold gN; ring
  have hB := b3_sq hl h3m ⟨y, 1⟩
  rw [hN, hy] at hB
  -- `b3² ≡ i^{2c}` and `≡ −1 = i²`
  obtain ⟨w, hw⟩ := G
  have hsq : GDvd l (iU17 ((chiK3 l ⟨y, 1⟩ + chiK3 l ⟨y, 1⟩) % 4) - iU17 2) := by
    rw [← iU_mul4 _ hc _ hc]
    obtain ⟨u, hu⟩ := hB
    refine ⟨-(w * w * l) - 2 * w * iU17 (chiK3 l ⟨y, 1⟩) + u, ?_⟩
    rw [show b3 l ⟨y, 1⟩ = iU17 (chiK3 l ⟨y, 1⟩) + l * w by linear_combination hw] at hu
    rw [show iU17 2 = ((-1 : ℤ) : GaussianInt) from rfl]
    linear_combination hu
  have := iU_inj3 h3 (Nat.mod_lt _ (by decide)) (by decide) hsq
  omega

end L3

/-! ## The character `λ = conj(χ'^v)` satisfies `LocChar` -/

theorem chiO_props {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) :
    (∀ x y x' y' : ℤ, (l : ℤ) ∣ x - x' → (l : ℤ) ∣ y - y' → chiO l x y = chiO l x' y') ∧
    (∀ x y u v : ℤ, chiO l (x * u - y * v) (x * v + y * u) = chiO l x y * chiO l u v) ∧
    (∀ k : ℤ, ¬ (l : ℤ) ∣ k → chiO l k 0 = 1) ∧
    (∀ x y : ℤ, (l : ℤ) ∣ x ^ 2 + y ^ 2 → chiO l x y = 0) ∧
    (∀ x y : ℤ, ¬ (l : ℤ) ∣ x ^ 2 + y ^ 2 → ∃ c, c < 4 ∧ chiO l x y = iU17 c) ∧
    (∀ k m : ℤ, (l : ℤ) ∣ k ^ 2 + m ^ 2 → ∃ g1 g2 : ℤ, ¬ (l : ℤ) ∣ g1 ^ 2 + g2 ^ 2 ∧
      (∃ c, c < 4 ∧ c % 2 = 1 ∧ chiO l g1 g2 = iU17 c) ∧
      (l : ℤ) ∣ (g1 - 1) * k + g2 * m ∧ (l : ℤ) ∣ (g1 - 1) * m - g2 * k) := by
  have hodd := prime_odd hl h3
  rcases Nat.lt_or_ge (l % 4) 2 with h4 | h4
  · have h1 : l % 4 = 1 := by omega
    unfold chiO
    simp only [if_pos h1]
    exact ⟨fun x y x' y' hx hy => chiL1_congr hx hy, chiL1_mul hl h1 (sqm1_spec hl h1),
      chiL1_rat hl h1, chiL1_zero hl h1, chiL1_unit hl h1, chiL1_wit hl h1⟩
  · have h1 : l % 4 = 3 := by omega
    have hn : ¬ l % 4 = 1 := by omega
    unfold chiO
    simp only [if_neg hn]
    refine ⟨fun x y x' y' hx hy => chiL3_congr hx hy, chiL3_mul hl h1, chiL3_rat hl h1, chiL3_zero hl h1,
      chiL3_unit hl h1, fun k m hkm => ?_⟩
    obtain ⟨dk, dm⟩ := sq_dvd3 hl h1 hkm
    obtain ⟨g1, g2, hg, hc⟩ := chiL3_wit hl h1
    exact ⟨g1, g2, hg, hc, Int.dvd_add (Dvd.dvd.mul_left dk _) (Dvd.dvd.mul_left dm _),
      Int.dvd_sub (Dvd.dvd.mul_left dm _) (Dvd.dvd.mul_left dk _)⟩

/-- **`λ = conj(χ'_ℓ^v)` is a primitive character mod `ℓ`** for `v ∈ {1, 2, 3}`. -/
theorem lamO_loc {l v : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (hv1 : 1 ≤ v) (hv3 : v ≤ 3) :
    LocChar l (lamO l v) := by
  obtain ⟨hc, hm, hr, hz, hu, hw⟩ := chiO_props hl h3
  refine ⟨fun x y x' y' hx hy => by unfold lamO; rw [hc x y x' y' hx hy],
    fun x y u w => by unfold lamO; rw [hm, iU_cjpow_mul],
    fun k hk => by unfold lamO; rw [hr k hk, one_pow]; rfl,
    fun x y h => by unfold lamO; rw [hz x y h, zero_pow (by omega)]; rfl,
    fun x y h => ?_, fun k m h => ?_⟩
  · obtain ⟨c, hc4, e⟩ := hu x y h
    unfold lamO; rw [e]
    exact iU_pow_unit c hc4 v (by omega)
  · obtain ⟨g1, g2, hg, ⟨c, hc4, hco, e⟩, d1, d2⟩ := hw k m h
    refine ⟨g1, g2, hg, ?_, d1, d2⟩
    unfold lamO; rw [e]
    exact iU_pow_ne c hc4 hco v (by omega) hv1

/-- **The local Gauss sum of `conj(χ'_ℓ^v)`**: `λ̂(β) = ℓ λ(i) λ(β)`. -/
theorem lamO_gauss {P v : ℕ} (hl : IsPrime (P + 1)) (h3 : 3 ≤ P + 1) (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (k m : ℕ) :
    Cx.Eqv (dftG P (lamO (P + 1) v) k m)
      (Cx.ofZ ((P + 1 : ℕ) : ℤ) * (ofG (lamO (P + 1) v 0 1) * ofG (lamO (P + 1) v k m))) :=
  locGauss hl h3 (lamO_loc hl h3 hv1 hv3) k m

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.lamO_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.lamO_loc

/-- info: 'TDLean.Millennium.BSD.QG.lamO_gauss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.lamO_gauss
