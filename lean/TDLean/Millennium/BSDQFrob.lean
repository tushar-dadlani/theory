import TDLean.Millennium.BSD17CoeffMain

/-!
# Quartic twists `y² = x³ − Dx`: Frobenius mod a symbolic prime, choice-free

The fixed-17 Frobenius `frob17_sum` (`BSD17CoeffGR`) generalised to every prime `ℓ`, and the
arithmetic of `ℤ[i]` modulo a rational prime `ℓ ≡ 3 (mod 4)`:

* `binomQ`: the binomial theorem over any commutative ring, with the hand-rolled sum `gs17`
  (mathlib's `add_pow` uses `Classical.choice`);
* `choose_dvdQ`: `ℓ ∣ C(ℓ, k)` for `0 < k < ℓ`; **`frobQ_sum`**: `(Σ xᵢ)^ℓ ≡ Σ xᵢ^ℓ (mod ℓ)`;
* `GDvd ℓ z` (`z ∈ ℓ ℤ[i]`), `gdvd_iff`; **`gi_frob3`**: `z^ℓ ≡ z̄ (mod ℓ)` for `ℓ ≡ 3 (mod 4)`;
* **`gdvd_mul3`**: Euclid's lemma for the inert prime `ℓ` in `ℤ[i]` (via norms and `sq_dvd3`);
* **`unit_of_pow3`**: `β = α^{(ℓ+1)/2} N(α)^{(ℓ−3)/4}` is `≡ i^c (mod ℓ)` for `ℓ ∤ N(α)`
  (`β⁴ ≡ N(α)^{ℓ−1} ≡ 1` and `X⁴ − 1 = (X − 1)(X + 1)(X − i)(X + i)`), with `c` unique
  (`iU_inj3`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false

/-! ## 1. The binomial theorem and Frobenius -/

theorem gs17_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, gs17 f (n + 1) = f 0 + gs17 (fun i => f (i + 1)) n
  | 0 => by show (0 : M) + f 0 = f 0 + 0; rw [zero_add, add_zero]
  | n + 1 => by
    show gs17 f (n + 1) + f (n + 1) = f 0 + (gs17 (fun i => f (i + 1)) n + f (n + 1))
    rw [gs17_shift f n, add_assoc]

theorem gs17_exists_dvd {R : Type*} [CommRing R] (c : R) (f g : ℕ → R) :
    ∀ n, (∀ k, k < n → ∃ z, f k = g k + c * z) → ∃ z, gs17 f n = gs17 g n + c * z
  | 0, _ => ⟨0, by show (0 : R) = 0 + c * 0; ring⟩
  | n + 1, h => by
    obtain ⟨z, hz⟩ := gs17_exists_dvd c f g n (fun k hk => h k (by omega))
    obtain ⟨w, hw⟩ := h n (by omega)
    exact ⟨z + w, by show gs17 f n + f n = (gs17 g n + g n) + c * (z + w); rw [hz, hw]; ring⟩

/-- **The binomial theorem** with `gs17`. -/
theorem binomQ {R : Type*} [CommRing R] (x y : R) : ∀ n : ℕ,
    (x + y) ^ n = gs17 (fun k => ((n.choose k : ℕ) : R) * x ^ k * y ^ (n - k)) (n + 1)
  | 0 => by
    rw [pow_zero]
    show (1 : R) = 0 + ((Nat.choose 0 0 : ℕ) : R) * x ^ 0 * y ^ (0 - 0)
    simp only [choose_self17, Nat.cast_one, pow_zero, Nat.sub_self]; ring
  | n + 1 => by
    have hA : (x + y) ^ (n + 1) =
        x * gs17 (fun k => ((n.choose k : ℕ) : R) * x ^ k * y ^ (n - k)) (n + 1) +
        y * gs17 (fun k => ((n.choose k : ℕ) : R) * x ^ k * y ^ (n - k)) (n + 1) := by
      rw [pow_succ, binomQ x y n]; ring
    have hx : x * gs17 (fun k => ((n.choose k : ℕ) : R) * x ^ k * y ^ (n - k)) (n + 1) =
        gs17 (fun i => ((n.choose i : ℕ) : R) * x ^ (i + 1) * y ^ (n - i)) (n + 1) := by
      rw [← gs17_mul_left]
      exact gs17_congr _ fun i _ => by rw [pow_succ]; ring
    have hy : y * gs17 (fun k => ((n.choose k : ℕ) : R) * x ^ k * y ^ (n - k)) (n + 1) =
        y ^ (n + 1) + gs17 (fun i => ((n.choose (i + 1) : ℕ) : R) * x ^ (i + 1) * y ^ (n - i))
          (n + 1) := by
      rw [gs17_shift _ n, mul_add, ← gs17_mul_left]
      show _ = _ + (gs17 _ n + ((n.choose (n + 1) : ℕ) : R) * x ^ (n + 1) * y ^ (n - n))
      rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
      rw [gs17_congr n fun i hi => show y * (((n.choose (i + 1) : ℕ) : R) * x ^ (i + 1) *
        y ^ (n - (i + 1))) = ((n.choose (i + 1) : ℕ) : R) * x ^ (i + 1) * y ^ (n - i) by
          rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]; ring]
      rw [pow_succ]; ring
    have hT : gs17 (fun k => (((n + 1).choose k : ℕ) : R) * x ^ k * y ^ (n + 1 - k)) (n + 1 + 1) =
        y ^ (n + 1) + (gs17 (fun i => ((n.choose i : ℕ) : R) * x ^ (i + 1) * y ^ (n - i)) (n + 1)
          + gs17 (fun i => ((n.choose (i + 1) : ℕ) : R) * x ^ (i + 1) * y ^ (n - i)) (n + 1)) := by
      rw [gs17_shift _ (n + 1), ← gs17_add]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
      congr 1
      refine gs17_congr (n + 1) fun i _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, show n + 1 - (i + 1) = n - i by omega]; ring
    rw [hA, hx, hy, hT]; ring

/-- `ℓ ∣ C(ℓ, k)` for a prime `ℓ` and `0 < k < ℓ`. -/
theorem choose_dvdQ {l : ℕ} (hl : IsPrime l) {k : ℕ} (hk0 : 0 < k) (hkl : k < l) :
    (l : ℤ) ∣ ((l.choose k : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e := Nat.add_one_mul_choose_eq n j
  have h : ((n + 1 : ℕ) : ℤ) ∣ (((n + 1).choose (j + 1) : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) :=
    ⟨((n.choose j : ℕ) : ℤ), by rw [← Nat.cast_mul, ← Nat.cast_mul, ← e]⟩
  rcases zdvd_mul hl _ _ h with h' | h'
  · exact h'
  · exfalso
    have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h')
    omega

/-- `(x + y)^ℓ = x^ℓ + y^ℓ + ℓ F`. -/
theorem frobQ_two {R : Type*} [CommRing R] {l : ℕ} (hl : IsPrime l) (x y : R) :
    ∃ F : R, (x + y) ^ l = x ^ l + y ^ l + (l : R) * F := by
  have hl2 := hl.1
  rw [binomQ x y l]
  obtain ⟨z, hz⟩ := gs17_exists_dvd (l : R) (fun k => ((l.choose k : ℕ) : R) * x ^ k * y ^ (l - k))
    (fun k => (if k = 0 then y ^ l else 0) + (if k = l then x ^ l else 0)) (l + 1) fun k hk => by
      dsimp only
      by_cases h0 : k = 0
      · subst h0
        refine ⟨0, ?_⟩
        rw [if_pos rfl, if_neg (by omega)]; simp only [Nat.choose_zero_right, Nat.cast_one,
          pow_zero, Nat.sub_zero]; ring
      by_cases hL : k = l
      · subst hL
        refine ⟨0, ?_⟩
        rw [if_neg h0, if_pos rfl, choose_self17, Nat.sub_self]; simp only [Nat.cast_one,
          pow_zero]; ring
      obtain ⟨c, hc⟩ := choose_dvdQ hl (by omega) (show k < l by omega)
      refine ⟨(c : R) * x ^ k * y ^ (l - k), ?_⟩
      rw [if_neg h0, if_neg hL]
      have hc' : ((l.choose k : ℕ) : R) = (l : R) * (c : R) := by
        have := congrArg (fun z : ℤ => (z : R)) hc
        simp only [Int.cast_natCast, Int.cast_mul] at this
        exact this
      rw [hc']; ring
  refine ⟨z, ?_⟩
  rw [hz, gs17_add]
  rw [gs17_one (i0 := 0) (l + 1) (by omega) fun i _ hi => by rw [if_neg hi],
    gs17_one (i0 := l) (l + 1) (by omega) fun i _ hi => by rw [if_neg hi]]
  rw [if_pos rfl, if_pos rfl]; ring

/-- **Frobenius mod `ℓ`**: `(Σ xᵢ)^ℓ ≡ Σ xᵢ^ℓ (mod ℓ)`. -/
theorem frobQ_sum {R : Type*} [CommRing R] {l : ℕ} (hl : IsPrime l) (f : ℕ → R) :
    ∀ n, ∃ z : R, gs17 f n ^ l = gs17 (fun i => f i ^ l) n + (l : R) * z
  | 0 => ⟨0, by
      show (0 : R) ^ l = 0 + (l : R) * 0
      rw [zero_pow (by have := hl.1; omega)]; ring⟩
  | n + 1 => by
    obtain ⟨z, hz⟩ := frobQ_sum hl f n
    obtain ⟨F, hF⟩ := frobQ_two hl (gs17 f n) (f n)
    refine ⟨z + F, ?_⟩
    show (gs17 f n + f n) ^ l = (gs17 (fun i => f i ^ l) n + f n ^ l) + _
    rw [hF, hz]; ring

/-! ## 2. `ℤ[i]` modulo a rational prime -/

/-- `z ∈ ℓ ℤ[i]`. -/
def GDvd (l : ℕ) (z : GaussianInt) : Prop := ∃ w : GaussianInt, z = (l : GaussianInt) * w

theorem gdvd_iff {l : ℕ} {z : GaussianInt} : GDvd l z ↔ (l : ℤ) ∣ z.re ∧ (l : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    exact ⟨⟨w.re, by ring⟩, ⟨w.im, by ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, Zsqrtd.ext ?_ ?_⟩
    · rw [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, ha]; ring
    · rw [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, hb]; ring

theorem gdvd_add {l : ℕ} {z w : GaussianInt} (h1 : GDvd l z) (h2 : GDvd l w) : GDvd l (z + w) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [ha, hb]; ring⟩

theorem gdvd_sub {l : ℕ} {z w : GaussianInt} (h1 : GDvd l z) (h2 : GDvd l w) : GDvd l (z - w) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a - b, by rw [ha, hb]; ring⟩

theorem gdvd_mul_left {l : ℕ} (c : GaussianInt) {z : GaussianInt} (h : GDvd l z) : GDvd l (c * z) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨c * a, by rw [ha]; ring⟩

theorem gdvd_zero (l : ℕ) : GDvd l 0 := ⟨0, by ring⟩

theorem gdvd_natCast (l : ℕ) : GDvd l (l : GaussianInt) := ⟨1, by ring⟩

/-- `i^4 = 1`. -/
theorem gI_sq : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by decide

theorem gI_pow3 (q : ℕ) : (⟨0, 1⟩ : GaussianInt) ^ (4 * q + 3) = ⟨0, -1⟩ := by
  rw [pow_add, pow_mul, show (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 by decide, one_pow, one_mul]
  decide

theorem gI_pow1 (q : ℕ) : (⟨0, 1⟩ : GaussianInt) ^ (4 * q + 1) = ⟨0, 1⟩ := by
  rw [pow_add, pow_mul, show (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 by decide, one_pow, one_mul, pow_one]

/-- Complex conjugation (as in `BSD17CoeffJac.cj17`). -/
theorem cj_def (z : GaussianInt) : cj17 z = ⟨z.re, -z.im⟩ := rfl

theorem int_pow_cast (a : ℤ) (n : ℕ) : ((a ^ n : ℤ) : GaussianInt) = (a : GaussianInt) ^ n := by
  push_cast; rfl

/-- Fermat in `ℤ` lifted to `ℤ[i]`: `a^ℓ ≡ a`. -/
theorem gdvd_flt {l : ℕ} (hl : IsPrime l) (a : ℤ) : GDvd l ((a : GaussianInt) ^ l - a) := by
  obtain ⟨r, hr⟩ := flt hl a
  refine ⟨(r : GaussianInt), ?_⟩
  rw [← int_pow_cast, show ((l : ℕ) : GaussianInt) = (((l : ℤ)) : GaussianInt) by push_cast; rfl,
    ← Int.cast_mul, ← hr]; push_cast; ring

theorem gi_decomp (z : GaussianInt) : z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ :=
  Zsqrtd.ext (by simp only [Zsqrtd.re_add, Zsqrtd.re_intCast, Zsqrtd.re_mul, Zsqrtd.im_intCast]; ring)
    (by simp only [Zsqrtd.im_add, Zsqrtd.im_intCast, Zsqrtd.im_mul, Zsqrtd.re_intCast]; ring)

/-- **Frobenius on `ℤ[i]` at an inert prime**: `z^ℓ ≡ z̄ (mod ℓ)` for `ℓ ≡ 3 (mod 4)`. -/
theorem gi_frob3 {l : ℕ} (hl : IsPrime l) (h3 : l % 4 = 3) (z : GaussianInt) :
    GDvd l (z ^ l - cj17 z) := by
  obtain ⟨F, hF⟩ := frobQ_two hl (z.re : GaussianInt) ((z.im : GaussianInt) * ⟨0, 1⟩)
  have hI : (⟨0, 1⟩ : GaussianInt) ^ l = ⟨0, -1⟩ := by
    rw [show l = 4 * (l / 4) + 3 by omega]; exact gI_pow3 _
  have hc : cj17 z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, -1⟩ :=
    Zsqrtd.ext (by simp only [cj17, Zsqrtd.re_add, Zsqrtd.re_intCast, Zsqrtd.re_mul,
      Zsqrtd.im_intCast]; ring)
      (by simp only [cj17, Zsqrtd.im_add, Zsqrtd.im_intCast, Zsqrtd.im_mul, Zsqrtd.re_intCast]; ring)
  obtain ⟨u, hu⟩ := gdvd_flt hl z.re
  obtain ⟨v, hv⟩ := gdvd_flt hl z.im
  refine ⟨F + u + v * ⟨0, -1⟩, ?_⟩
  have hz : z ^ l = ((z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩) ^ l := by
    rw [← gi_decomp z]
  rw [hc, hz, hF, mul_pow, hI]
  linear_combination hu + (⟨0, -1⟩ : GaussianInt) * hv

/-- The norm `N(x + iy) = x² + y²`. -/
def gN (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

theorem gN_mul (z w : GaussianInt) : gN (z * w) = gN z * gN w := by
  unfold gN; rw [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

theorem mul_cj (z : GaussianInt) : z * cj17 z = (gN z : GaussianInt) :=
  Zsqrtd.ext (by rw [Zsqrtd.re_mul, Zsqrtd.re_intCast]; unfold gN cj17; ring)
    (by rw [Zsqrtd.im_mul, Zsqrtd.im_intCast]; unfold cj17; ring)

/-- **Euclid's lemma for an inert prime in `ℤ[i]`.** -/
theorem gdvd_mul3 {l : ℕ} (hl : IsPrime l) (h3 : l % 4 = 3) {z w : GaussianInt}
    (h : GDvd l (z * w)) : GDvd l z ∨ GDvd l w := by
  obtain ⟨h1, h2⟩ := gdvd_iff.mp h
  have hN : (l : ℤ) ∣ gN z * gN w := by
    rw [← gN_mul]; unfold gN
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
    exact ⟨l * a ^ 2 + l * b ^ 2, by rw [ha, hb]; ring⟩
  rcases zdvd_mul hl _ _ hN with h' | h'
  · exact Or.inl (gdvd_iff.mpr (sq_dvd3 hl h3 h'))
  · exact Or.inr (gdvd_iff.mpr (sq_dvd3 hl h3 h'))

theorem gdvd_pow_sub {l : ℕ} {z w : GaussianInt} (h : GDvd l (z - w)) :
    ∀ n : ℕ, GDvd l (z ^ n - w ^ n) := fun n => by
  obtain ⟨c, hc⟩ := gpow_sub_dvd17 z w n
  obtain ⟨a, ha⟩ := h
  exact ⟨a * c, by rw [hc, ha]; ring⟩

/-- Distinct units are distinct mod `ℓ ≥ 3`. -/
theorem iU_diff : ∀ c, c < 4 → ∀ c', c' < 4 → c ≠ c' →
    ((iU17 c - iU17 c').re = 1 ∨ (iU17 c - iU17 c').re = -1 ∨ (iU17 c - iU17 c').re = 2 ∨
      (iU17 c - iU17 c').re = -2 ∨ (iU17 c - iU17 c').im = 2 ∨ (iU17 c - iU17 c').im = -2) := by
  decide +kernel

theorem iU_inj3 {l : ℕ} (h3 : 3 ≤ l) {c c' : ℕ} (hc : c < 4) (hc' : c' < 4)
    (h : GDvd l (iU17 c - iU17 c')) : c = c' := by
  by_cases e : c = c'
  · exact e
  exfalso
  obtain ⟨h1, h2⟩ := gdvd_iff.mp h
  have n1 : ¬ (l : ℤ) ∣ 1 := not_dvd_small h3 (by decide) (by decide)
  have n2 : ¬ (l : ℤ) ∣ 2 := not_dvd_small h3 (by decide) (by decide)
  rcases iU_diff c hc c' hc' e with k | k | k | k | k | k
  · rw [k] at h1; exact n1 h1
  · rw [k] at h1; exact n1 (Int.dvd_neg.mp h1)
  · rw [k] at h1; exact n2 h1
  · rw [k] at h1; exact n2 (Int.dvd_neg.mp h1)
  · rw [k] at h2; exact n2 h2
  · rw [k] at h2; exact n2 (Int.dvd_neg.mp h2)

theorem iU_ne_zero_mod {l : ℕ} (h3 : 3 ≤ l) {c : ℕ} (hc : c < 4) : ¬ GDvd l (iU17 c) := by
  intro h
  obtain ⟨h1, h2⟩ := gdvd_iff.mp h
  have n1 : ¬ (l : ℤ) ∣ 1 := not_dvd_small h3 (by decide) (by decide)
  match c, hc with
  | 0, _ => exact n1 h1
  | 1, _ => exact n1 h2
  | 2, _ => exact n1 (Int.dvd_neg.mp h1)
  | 3, _ => exact n1 (Int.dvd_neg.mp h2)

/-- **`β⁴ ≡ 1 (mod ℓ)` forces `β ≡ i^c`**, `ℓ ≡ 3 (mod 4)`. -/
theorem unit_of_four3 {l : ℕ} (hl : IsPrime l) (h3 : l % 4 = 3) {β : GaussianInt}
    (h : GDvd l (β ^ 4 - 1)) : ∃ c, c < 4 ∧ GDvd l (β - iU17 c) := by
  have e : β ^ 4 - 1 = (β - iU17 0) * (β - iU17 2) * ((β - iU17 1) * (β - iU17 3)) := by
    have hI := gI_sq
    show _ = (β - 1) * (β - -1) * ((β - ⟨0, 1⟩) * (β - ⟨0, -1⟩))
    rw [show (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ by decide]
    linear_combination (β ^ 2 - 1) * hI
  rw [e] at h
  rcases gdvd_mul3 hl h3 h with h' | h'
  · rcases gdvd_mul3 hl h3 h' with h'' | h''
    · exact ⟨0, by decide, h''⟩
    · exact ⟨2, by decide, h''⟩
  · rcases gdvd_mul3 hl h3 h' with h'' | h''
    · exact ⟨1, by decide, h''⟩
    · exact ⟨3, by decide, h''⟩

/-- The exponent pair of the symbol at an inert prime. -/
def b3 (l : ℕ) (z : GaussianInt) : GaussianInt := z ^ ((l + 1) / 2) * (gN z : GaussianInt) ^ ((l - 3) / 4)

theorem b3_mul (l : ℕ) (z w : GaussianInt) : b3 l (z * w) = b3 l z * b3 l w := by
  unfold b3; rw [gN_mul, Int.cast_mul]; ring

/-- **`β = α^{(ℓ+1)/2} N(α)^{(ℓ−3)/4}` is a unit mod `ℓ`** when `ℓ ∤ N(α)`. -/
theorem unit_of_pow3 {l : ℕ} (hl : IsPrime l) (h3 : l % 4 = 3) {z : GaussianInt}
    (hN : ¬ (l : ℤ) ∣ gN z) : ∃ c, c < 4 ∧ GDvd l (b3 l z - iU17 c) := by
  refine unit_of_four3 hl h3 ?_
  have hl3 : 3 ≤ l := by have := hl.1; omega
  -- `z^{ℓ+1} ≡ N z`
  obtain ⟨w, hw⟩ := gi_frob3 hl h3 z
  have h1 : z ^ (l + 1) = (gN z : GaussianInt) + (l : GaussianInt) * (z * w) := by
    rw [pow_succ, mul_comm, ← mul_cj]; linear_combination z * hw
  -- Fermat: `N^{ℓ−1} ≡ 1`
  have hf : (l : ℤ) ∣ gN z ^ (l - 1) - 1 := by
    have hf := flt hl (gN z)
    have e : gN z ^ l = gN z * gN z ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e, show gN z * gN z ^ (l - 1) - gN z = gN z * (gN z ^ (l - 1) - 1) by ring] at hf
    exact (zdvd_mul hl _ _ hf).resolve_left hN
  obtain ⟨r, hr⟩ := hf
  have e4 : b3 l z ^ 4 = (z ^ (l + 1)) ^ 2 * (gN z : GaussianInt) ^ (l - 3) := by
    unfold b3
    rw [mul_pow, ← pow_mul, ← pow_mul, show (l + 1) / 2 * 4 = (l + 1) * 2 by omega,
      show (l - 3) / 4 * 4 = l - 3 by omega, pow_mul]
  rw [e4, h1]
  have eN : (gN z : GaussianInt) ^ 2 * (gN z : GaussianInt) ^ (l - 3) = 1 + (l : GaussianInt) * r := by
    rw [← pow_add, show 2 + (l - 3) = l - 1 by omega, ← int_pow_cast,
      show gN z ^ (l - 1) = 1 + l * r by linear_combination hr]
    push_cast; ring
  refine ⟨r + (2 * (gN z : GaussianInt) * (z * w) + (l : GaussianInt) * (z * w) ^ 2) *
    (gN z : GaussianInt) ^ (l - 3), ?_⟩
  linear_combination eN

/-- info: 'TDLean.Millennium.BSD.QT.binomQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms binomQ

/-- info: 'TDLean.Millennium.BSD.QT.frobQ_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms frobQ_sum

/-- info: 'TDLean.Millennium.BSD.QT.gi_frob3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gi_frob3

/-- info: 'TDLean.Millennium.BSD.QT.gdvd_mul3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gdvd_mul3

/-- info: 'TDLean.Millennium.BSD.QT.iU_inj3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms iU_inj3

/-- info: 'TDLean.Millennium.BSD.QT.unit_of_pow3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unit_of_pow3

end TDLean.Millennium.BSD.QT
