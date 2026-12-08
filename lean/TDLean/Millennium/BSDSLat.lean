import TDLean.Millennium.BSDSChar
import TDLean.Millennium.BSDSApZ
import TDLean.Millennium.BSDQHecke

/-!
# Sextic twists: lattice sums over primary Eisenstein integers, choice-free

The `ℤ[ω]` analogue of the Gaussian lattice layer of `BSDThetaCoeff` / `BSD17CoeffHecke`. For a
weight `W : ℤ → ℤ → ℤ` and `n : ℕ`,

    Σ_{α primary, N α = n} W(α) = tcBox n (tsW n W)

where `α = x + yω`, `N α = x² − xy + y²`, *primary* = `α ≡ 1 (mod 3)` (`x ≡ 1`, `y ≡ 0`), and
`tcBox n` is the box sum over `[−n, n]²` of `BSDThetaCoeff` (every lattice point of norm `n` lies in
it: `nbox`). For any weight:

* **`tsW_scale`**: `Σ_{N β = k²m, k ∣ β} W(β) = Σ_{N α = m} W(kα)` for `k ≡ 1 (mod 3)`;
* **`tsW_pi`**: for a primary `π = a + bω` of prime norm `p ≥ 5` and `w` with `p ∣ w² + w + 1`,
  `p ∣ a + bw` (so `π ∣ β ⟺ p ∣ ρ_w(β) = x + yw`):
  `Σ_{N β = pm, π ∣ β} W(β) = Σ_{N α = m} W(πα)`;
* **`tsW_split`**: `[π ∣ β] + [π̄ ∣ β] = 1 + [p ∣ β]` on primary `β` of norm `pm`
  (`π̄ ∣ β ⟺ p ∣ ρ_{−1−w}(β)`);
* **`inert_xy`**: at an inert prime `p ≡ 2 (mod 3)`, `p ∣ N β` forces `p ∣ β`;
* `prim_norm`: a primary element has norm `≡ 1 (mod 3)`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (tcBox tcIn tcBox_reindex tcBox_congr tcBox_add tcBox_mul
  tcBox_zero zdvd_of_emod emod_of_zdvd)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. The primary lattice term -/

/-- The primary-lattice term of norm `n` with weight `W`: `x + yω ≡ 1 (mod 3)`, `N = n`. -/
def tsW (n : ℕ) (W : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  if x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ) then W x y else 0

theorem tsW_ne {n : ℕ} {W : ℤ → ℤ → ℤ} {x y : ℤ} (h : tsW n W x y ≠ 0) :
    x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ) := by
  unfold tsW at h
  by_cases hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ)
  · exact hc
  · rw [if_neg hc] at h; exact absurd rfl h

theorem tsW_pos {n : ℕ} {W : ℤ → ℤ → ℤ} {x y : ℤ}
    (h : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ)) : tsW n W x y = W x y := by
  unfold tsW; rw [if_pos h]

theorem tsW_congr {n : ℕ} {W V : ℤ → ℤ → ℤ}
    (h : ∀ x y, x % 3 = 1 → y % 3 = 0 → x ^ 2 - x * y + y ^ 2 = (n : ℤ) → W x y = V x y) :
    tcBox n (tsW n W) = tcBox n (tsW n V) :=
  tcBox_congr fun x y _ _ => by
    unfold tsW
    by_cases hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ)
    · rw [if_pos hc, if_pos hc]; exact h x y hc.1 hc.2.1 hc.2.2
    · rw [if_neg hc, if_neg hc]

theorem tsW_add (n : ℕ) (W V : ℤ → ℤ → ℤ) :
    tcBox n (tsW n fun x y => W x y + V x y) = tcBox n (tsW n W) + tcBox n (tsW n V) := by
  rw [← tcBox_add]
  exact tcBox_congr fun x y _ _ => by
    unfold tsW
    by_cases hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ)
    · rw [if_pos hc, if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, if_neg hc]; rfl

theorem tsW_mul (n : ℕ) (c : ℤ) (W : ℤ → ℤ → ℤ) :
    tcBox n (tsW n fun x y => c * W x y) = c * tcBox n (tsW n W) := by
  rw [← tcBox_mul]
  exact tcBox_congr fun x y _ _ => by
    unfold tsW
    by_cases hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (n : ℤ)
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]; exact (Int.mul_zero c).symm

/-! ## 2. The box -/

theorem three_sq_le (x y : ℤ) : 3 * (x * x) ≤ 4 * (x ^ 2 - x * y + y ^ 2) := by
  have := CF.sq_nonneg' (2 * y - x)
  have e : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * y - x) * (2 * y - x) + 3 * (x * x) := by ring
  rw [e]; omega

theorem small3 {x n : ℤ} (h : 3 * (x * x) ≤ 4 * n) : -n ≤ x ∧ x ≤ n := by
  rcases Int.lt_or_le x 2 with h1 | h1
  · rcases Int.lt_or_le x (-1) with h2 | h2
    · have h3 : (-x) * 2 ≤ (-x) * (-x) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e : (-x) * (-x) = x * x := by ring
      rw [e] at h3
      generalize x * x = X at *
      constructor <;> omega
    · rcases Int.lt_or_le x 0 with h3 | h3
      · have e : x = -1 := by omega
        subst e; constructor <;> omega
      · rcases Int.lt_or_le x 1 with h4 | h4
        · have e : x = 0 := by omega
          subst e; constructor <;> omega
        · have e : x = 1 := by omega
          subst e; constructor <;> omega
  · have h3 : x * 2 ≤ x * x := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    generalize x * x = X at *
    constructor <;> omega

/-- **Every lattice point of norm `n` lies in the box `[−n, n]²`.** -/
theorem nbox {x y : ℤ} {n : ℕ} (h : x ^ 2 - x * y + y ^ 2 = (n : ℤ)) : tcIn n x ∧ tcIn n y := by
  have h1 := three_sq_le x y
  have h2 := three_sq_le y x
  rw [h] at h1
  rw [show y ^ 2 - y * x + x ^ 2 = x ^ 2 - x * y + y ^ 2 by ring, h] at h2
  exact ⟨small3 h1, small3 h2⟩

/-! ## 3. Primary elements -/

theorem prim_xy {x y u v : ℤ} (h1 : x % 3 = 1) (h2 : y % 3 = 0) (h3 : u % 3 = 1)
    (h4 : v % 3 = 0) : (x * u - y * v) % 3 = 1 ∧ (x * v + y * u - y * v) % 3 = 0 :=
  prim_mul (z := ⟨x, y⟩) (u := ⟨u, v⟩) ⟨h1, h2⟩ ⟨h3, h4⟩

/-- Scaling by `k ≡ 1 (mod 3)` preserves and reflects primarity. -/
theorem prim_scale3 {k u v : ℤ} (hk : k % 3 = 1) :
    (u % 3 = 1 ∧ v % 3 = 0) ↔ ((k * u) % 3 = 1 ∧ (k * v) % 3 = 0) := by
  have hj : k = 3 * (k / 3) + 1 := by omega
  generalize k / 3 = j at hj
  have E1 : k * u = u + 3 * (j * u) := by rw [hj]; ring
  have E2 : k * v = v + 3 * (j * v) := by rw [hj]; ring
  rw [E1, E2]
  generalize j * u = A
  generalize j * v = B
  constructor
  · intro ⟨a1, a2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨a1, a2⟩; exact ⟨by omega, by omega⟩

/-- A primary element has norm `≡ 1 (mod 3)`. -/
theorem prim_norm {x y : ℤ} (h1 : x % 3 = 1) (h2 : y % 3 = 0) :
    (x ^ 2 - x * y + y ^ 2) % 3 = 1 := by
  have ex : x = 3 * (x / 3) + 1 := by omega
  have ey : y = 3 * (y / 3) := by omega
  generalize x / 3 = s at ex
  generalize y / 3 = t at ey
  have e : x ^ 2 - x * y + y ^ 2 = 3 * (3 * s * s + 2 * s - 3 * s * t - t + 3 * t * t) + 1 := by
    rw [ex, ey]; ring
  rw [e]
  generalize 3 * s * s + 2 * s - 3 * s * t - t + 3 * t * t = K
  omega

/-! ## 4. Scalars -/

/-- **Scalars, any weight**: `Σ_{N β = k²m, k ∣ β} W β = Σ_{N α = m} W(kα)`, `k ≡ 1 (mod 3)`. -/
theorem tsW_scale (W : ℤ → ℤ → ℤ) {k : ℤ} (hk : k % 3 = 1) (hk0 : k ≠ 0) {q : ℕ}
    (hq : (q : ℤ) = k * k) (m : ℕ) :
    tcBox (q * m) (fun x y => if x % k = 0 ∧ y % k = 0 then tsW (q * m) W x y else 0)
      = tcBox m (tsW m fun u v => W (k * u) (k * v)) := by
  symm
  refine tcBox_reindex (fun u _ => k * u) (fun _ v => k * v) (fun x _ => x / k) (fun _ y => y / k)
    (fun u v hF => ?_) (fun x y hG => ?_)
  · obtain ⟨c1, c2, c3⟩ := tsW_ne hF
    have hN : (k * u) ^ 2 - (k * u) * (k * v) + (k * v) ^ 2 = ((q * m : ℕ) : ℤ) := by
      push_cast; rw [hq, ← c3]; ring
    obtain ⟨b1, b2⟩ := nbox hN
    obtain ⟨p1, p2⟩ := (prim_scale3 hk).mp ⟨c1, c2⟩
    refine ⟨b1, b2, Int.mul_ediv_cancel_left u hk0, Int.mul_ediv_cancel_left v hk0, ?_⟩
    show (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tsW (q * m) W (k * u) (k * v)
      else 0) = tsW m (fun u v => W (k * u) (k * v)) u v
    rw [if_pos ⟨Int.mul_emod_right k u, Int.mul_emod_right k v⟩, tsW_pos ⟨p1, p2, hN⟩,
      tsW_pos ⟨c1, c2, c3⟩]
  · have hc : x % k = 0 ∧ y % k = 0 := by
      by_cases h : x % k = 0 ∧ y % k = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tsW (q * m) W x y ≠ 0 := by
      intro h; apply hG; show (if _ then _ else _) = _; rw [if_pos hc, h]
    obtain ⟨c1, c2, c3⟩ := tsW_ne hQ
    have ex : k * (x / k) = x := Int.mul_ediv_cancel' (zdvd_of_emod hc.1)
    have ey : k * (y / k) = y := Int.mul_ediv_cancel' (zdvd_of_emod hc.2)
    generalize x / k = u at ex
    generalize y / k = v at ey
    subst ex ey
    have hkk : k * k ≠ 0 := Int.mul_ne_zero hk0 hk0
    have hN : u ^ 2 - u * v + v ^ 2 = (m : ℤ) := by
      refine Int.eq_of_mul_eq_mul_left hkk ?_
      have : ((q * m : ℕ) : ℤ) = k * k * m := by push_cast; rw [hq]
      rw [← this, ← c3]; ring
    obtain ⟨b1, b2⟩ := nbox hN
    obtain ⟨p1, p2⟩ := (prim_scale3 hk).mpr ⟨c1, c2⟩
    have d1 : k * u / k = u := Int.mul_ediv_cancel_left u hk0
    have d2 : k * v / k = v := Int.mul_ediv_cancel_left v hk0
    dsimp only
    rw [d1, d2]
    refine ⟨b1, b2, rfl, rfl, ?_⟩
    show tsW m (fun u v => W (k * u) (k * v)) u v =
      (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tsW (q * m) W (k * u) (k * v) else 0)
    rw [if_pos hc, tsW_pos ⟨c1, c2, c3⟩, tsW_pos ⟨p1, p2, hN⟩]

/-! ## 5. Split primes -/

section Split

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h5 hw

theorem not_dvd_2w1 : ¬ (p : ℤ) ∣ 2 * w + 1 := by
  intro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := hw
  have h3 : (p : ℤ) ∣ 3 := ⟨4 * d - p * c * c, by linear_combination 4 * hd - (2 * w + 1 + p * c) * hc⟩
  have := Int.le_of_dvd (by decide) h3
  omega

theorem hp_prime : ∀ a b : ℤ, (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  fun a b h => CF.zdvd_mul hp a b h

theorem hw' : (p : ℤ) ∣ (-1 - w) ^ 2 + (-1 - w) + 1 := by
  obtain ⟨c, hc⟩ := hw; exact ⟨c, by linear_combination hc⟩

/-- `p ∣ ρ_w(β)` and `p ∣ ρ_{−1−w}(β)` force `p ∣ β`. -/
theorem both_dvd {x y : ℤ} (h1 : (p : ℤ) ∣ x + y * w) (h2 : (p : ℤ) ∣ x + y * (-1 - w)) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y :=
  wdvd_iff.mp (wdvd_of_rho (z := ⟨x, y⟩) (hp_prime hp h5 hw) (not_dvd_2w1 hp h5 hw) h1 h2)

/-- `p ∣ N β` gives `p ∣ ρ_w(β)` or `p ∣ ρ_{−1−w}(β)`. -/
theorem one_dvd {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2) :
    (p : ℤ) ∣ x + y * w ∨ (p : ℤ) ∣ x + y * (-1 - w) := by
  obtain ⟨c, hc⟩ := hw
  refine CF.zdvd_mul hp _ _ ?_
  obtain ⟨d, hd⟩ := h
  exact ⟨d - y * y * c, by linear_combination hd - y * y * hc⟩

/-- `[π ∣ β] + [π̄ ∣ β] = 1 + [p ∣ β]` on primary `β` of norm `pm`, any weight. -/
theorem tsW_split (W : ℤ → ℤ → ℤ) (m : ℕ) (x y : ℤ) :
    (if (x + y * w) % p = 0 then tsW (p * m) W x y else 0) +
      (if (x + y * (-1 - w)) % p = 0 then tsW (p * m) W x y else 0) =
      tsW (p * m) W x y +
        (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tsW (p * m) W x y else 0) := by
  by_cases hQ : tsW (p * m) W x y = 0
  · rw [hQ, ite_self, ite_self, ite_self]
  obtain ⟨-, -, c3⟩ := tsW_ne hQ
  have hN : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
  by_cases d1 : (x + y * w) % p = 0 <;> by_cases d2 : (x + y * (-1 - w)) % p = 0
  · obtain ⟨hx, hy⟩ := both_dvd hp h5 hw (zdvd_of_emod d1) (zdvd_of_emod d2)
    rw [if_pos d1, if_pos d2, if_pos ⟨emod_of_zdvd hx, emod_of_zdvd hy⟩]
  · have hn : ¬ (x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0) := fun ⟨e1, e2⟩ => by
      obtain ⟨u, hu⟩ := zdvd_of_emod e1
      obtain ⟨v, hv⟩ := zdvd_of_emod e2
      exact d2 (emod_of_zdvd ⟨u + v * (-1 - w), by rw [hu, hv]; ring⟩)
    rw [if_pos d1, if_neg d2, if_neg hn]
  · have hn : ¬ (x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0) := fun ⟨e1, e2⟩ => by
      obtain ⟨u, hu⟩ := zdvd_of_emod e1
      obtain ⟨v, hv⟩ := zdvd_of_emod e2
      exact d1 (emod_of_zdvd ⟨u + v * w, by rw [hu, hv]; ring⟩)
    rw [if_neg d1, if_pos d2, if_neg hn, Int.zero_add, Int.add_zero]
  · exfalso
    rcases one_dvd hp h5 hw hN with h | h
    · exact d1 (emod_of_zdvd h)
    · exact d2 (emod_of_zdvd h)

variable {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) (hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ))
  (hπ : (p : ℤ) ∣ a + b * w)
include ha hb hab hπ

/-- **Multiplication by `π = a + bω`, any weight**:
`Σ_{N β = pm, π ∣ β} W β = Σ_{N α = m} W(πα)` (`π ∣ β ⟺ p ∣ x + yw`). -/
theorem tsW_pi (W : ℤ → ℤ → ℤ) (m : ℕ) :
    tcBox (p * m) (fun x y => if (x + y * w) % p = 0 then tsW (p * m) W x y else 0)
      = tcBox m (tsW m fun u v => W (a * u - b * v) (a * v + b * u - b * v)) := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  symm
  refine tcBox_reindex (fun u v => a * u - b * v) (fun u v => a * v + b * u - b * v)
    (fun x y => (x * (a - b) + y * b) / p) (fun x y => (y * a - x * b) / p)
    (fun u v hF => ?_) (fun x y hG => ?_)
  · obtain ⟨c1, c2, c3⟩ := tsW_ne hF
    have hN : (a * u - b * v) ^ 2 - (a * u - b * v) * (a * v + b * u - b * v) +
        (a * v + b * u - b * v) ^ 2 = ((p * m : ℕ) : ℤ) := by
      push_cast; rw [← hab, ← c3]; ring
    obtain ⟨b1, b2⟩ := nbox hN
    obtain ⟨p1, p2⟩ := prim_xy ha hb c1 c2
    have e1 : (a * u - b * v) * (a - b) + (a * v + b * u - b * v) * b = p * u := by
      rw [← hab]; ring
    have e2 : (a * v + b * u - b * v) * a - (a * u - b * v) * b = p * v := by
      rw [← hab]; ring
    have hdv : (a * u - b * v + (a * v + b * u - b * v) * w) % p = 0 := by
      obtain ⟨c, hc⟩ := hπ
      obtain ⟨d, hd⟩ := hw
      exact emod_of_zdvd ⟨c * (u + v * w) - b * v * d, by
        linear_combination (u + v * w) * hc - b * v * hd⟩
    refine ⟨b1, b2, ?_, ?_, ?_⟩
    · show ((a * u - b * v) * (a - b) + (a * v + b * u - b * v) * b) / p = u
      rw [e1]; exact Int.mul_ediv_cancel_left u hp0
    · show ((a * v + b * u - b * v) * a - (a * u - b * v) * b) / p = v
      rw [e2]; exact Int.mul_ediv_cancel_left v hp0
    · show (if (a * u - b * v + (a * v + b * u - b * v) * w) % p = 0 then
        tsW (p * m) W (a * u - b * v) (a * v + b * u - b * v) else 0) =
        tsW m (fun u v => W (a * u - b * v) (a * v + b * u - b * v)) u v
      rw [if_pos hdv, tsW_pos ⟨p1, p2, hN⟩, tsW_pos ⟨c1, c2, c3⟩]
  · have hc : (x + y * w) % p = 0 := by
      by_cases h : (x + y * w) % p = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tsW (p * m) W x y ≠ 0 := by
      intro h; apply hG; show (if _ then _ else _) = _; rw [if_pos hc, h]
    obtain ⟨c1, c2, c3⟩ := tsW_ne hQ
    -- `β · conj π ∈ p ℤ[ω]`
    have hz : WDvd p (⟨x, y⟩ * cjW ⟨a, b⟩) := by
      refine wdvd_of_rho (hp_prime hp h5 hw) (not_dvd_2w1 hp h5 hw) ?_ ?_
      · obtain ⟨r, hr⟩ := rhoW_mul hw ⟨x, y⟩ (cjW ⟨a, b⟩)
        obtain ⟨s, hs⟩ := zdvd_of_emod hc
        refine ⟨r + s * rhoW w (cjW ⟨a, b⟩), ?_⟩
        have e : rhoW w ⟨x, y⟩ = x + y * w := rfl
        rw [e] at hr; linear_combination hr + rhoW w (cjW ⟨a, b⟩) * hs
      · obtain ⟨r, hr⟩ := rhoW_mul (hw' hp h5 hw) ⟨x, y⟩ (cjW ⟨a, b⟩)
        obtain ⟨s, hs⟩ := hπ
        have e : rhoW (-1 - w) (cjW ⟨a, b⟩) = a + b * w := by
          rw [rhoW_cj]; unfold rhoW; ring
        rw [e] at hr
        exact ⟨r + rhoW (-1 - w) ⟨x, y⟩ * s, by linear_combination hr + rhoW (-1 - w) ⟨x, y⟩ * hs⟩
    obtain ⟨d1, d2⟩ := wdvd_iff.mp hz
    have f1 : (⟨x, y⟩ * cjW ⟨a, b⟩ : ZW).re = x * (a - b) + y * b := by
      show x * (a - b) - y * (-b) = _; ring
    have f2 : (⟨x, y⟩ * cjW ⟨a, b⟩ : ZW).im = y * a - x * b := by
      show x * (-b) + y * (a - b) - y * (-b) = _; ring
    rw [f1] at d1
    rw [f2] at d2
    have eu : (p : ℤ) * ((x * (a - b) + y * b) / p) = x * (a - b) + y * b := Int.mul_ediv_cancel' d1
    have ev : (p : ℤ) * ((y * a - x * b) / p) = y * a - x * b := Int.mul_ediv_cancel' d2
    dsimp only
    generalize (x * (a - b) + y * b) / p = u at eu ⊢
    generalize (y * a - x * b) / p = v at ev ⊢
    have s1 : a * u - b * v = x := by
      refine Int.eq_of_mul_eq_mul_left hp0 ?_
      linear_combination a * eu - b * ev + x * hab
    have s2 : a * v + b * u - b * v = y := by
      refine Int.eq_of_mul_eq_mul_left hp0 ?_
      linear_combination a * ev + b * eu - b * ev + y * hab
    have hpp : (p : ℤ) * p ≠ 0 := Int.mul_ne_zero hp0 hp0
    have hN : u ^ 2 - u * v + v ^ 2 = (m : ℤ) := by
      refine Int.eq_of_mul_eq_mul_left hpp ?_
      have h' : x ^ 2 - x * y + y ^ 2 = (p : ℤ) * m := by rw [c3]; push_cast; rfl
      rw [← s1, ← s2] at h'
      have h'' : (p : ℤ) * ((a * u - b * v) ^ 2 - (a * u - b * v) * (a * v + b * u - b * v) +
          (a * v + b * u - b * v) ^ 2) = p * (p * m) := by rw [h']
      have e : (a * u - b * v) ^ 2 - (a * u - b * v) * (a * v + b * u - b * v) +
          (a * v + b * u - b * v) ^ 2 = (a ^ 2 - a * b + b ^ 2) * (u ^ 2 - u * v + v ^ 2) := by ring
      rw [e, hab] at h''
      linear_combination h''
    obtain ⟨b1, b2⟩ := nbox hN
    have q1 : u % 3 = 1 ∧ v % 3 = 0 := by
      have ea : a = 3 * (a / 3) + 1 := by omega
      have eb : b = 3 * (b / 3) := by omega
      generalize a / 3 = a' at ea
      generalize b / 3 = b' at eb
      have g1 : x = u + 3 * (a' * u - b' * v) := by rw [← s1, ea, eb]; ring
      have g2 : y = v + 3 * (a' * v + b' * u - b' * v) := by rw [← s2, ea, eb]; ring
      generalize a' * u - b' * v = A at g1
      generalize a' * v + b' * u - b' * v = B at g2
      exact ⟨by omega, by omega⟩
    refine ⟨b1, b2, s1, s2, ?_⟩
    show tsW m (fun u v => W (a * u - b * v) (a * v + b * u - b * v)) u v =
      (if (x + y * w) % p = 0 then tsW (p * m) W x y else 0)
    rw [if_pos hc, tsW_pos ⟨q1.1, q1.2, hN⟩, tsW_pos ⟨c1, c2, c3⟩]
    show W (a * u - b * v) (a * v + b * u - b * v) = W x y
    rw [s1, s2]

end Split

/-! ## 6. Inert primes -/

/-- At an inert prime `p ≡ 2 (mod 3)`, `p ∣ N β` forces `p ∣ β`. -/
theorem inert_xy {p : ℕ} (hp : IsPrime p) (h2 : p % 3 = 2) {x y : ℤ}
    (h : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y :=
  wdvd_iff.mp (inert_dvd_norm hp h2 (z := ⟨x, y⟩) h)

/-- `p ∣ x, y` and `x² − xy + y² = pm` give `p ∣ m`. -/
theorem dvd_m_of3 {p m : ℕ} (hp2 : 2 ≤ p) {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y)
    (h : x ^ 2 - x * y + y ^ 2 = ((p * m : ℕ) : ℤ)) : p ∣ m := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have e : (p : ℤ) * (p * (u ^ 2 - u * v + v ^ 2)) = p * m := by push_cast at h; rw [← h]; ring
  have e1 := Int.eq_of_mul_eq_mul_left hp0 e
  exact Int.ofNat_dvd.mp ⟨_, e1.symm⟩

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.nbox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.nbox

/-- info: 'TDLean.Millennium.BSD.SX.tsW_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.tsW_scale

/-- info: 'TDLean.Millennium.BSD.SX.tsW_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.tsW_pi

/-- info: 'TDLean.Millennium.BSD.SX.tsW_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.tsW_split

/-- info: 'TDLean.Millennium.BSD.SX.inert_xy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.inert_xy
