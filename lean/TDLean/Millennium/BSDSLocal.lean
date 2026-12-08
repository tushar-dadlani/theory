import TDLean.Millennium.BSDSGauss
import TDLean.Millennium.QRChoiceFree

/-!
# Sextic twists: the cubic local symbols `χ_ℓ` at the rational primes `ℓ ≠ 3`, choice-free

For a rational prime `ℓ ≠ 3` and `z ∈ ℤ[ω]` the symbol `χ_ℓ(z) ∈ {0} ∪ μ₃` is the product of the
cubic residue symbols of `z` at the primes of `ℤ[ω]` above `ℓ` (`(z/ℓ)₃`):

* `ℓ ≡ 2 (mod 3)` (inert, `ℓ = 2` included): **`chiI ℓ z`**, the cube root of unity
  `≡ z^{(ℓ+1)/3} N(z)^{(ℓ−2)/3} (mod ℓ)` (`bI`), from the inert arithmetic
  (`inert_dvd_norm`: `ℓ ∣ N z ⇒ ℓ ∣ z`; `frob_inert`: `z^ℓ ≡ z̄`; `unit_of_cube`);
* `ℓ ≡ 1 (mod 3)` (split, `ℓ ∣ w² + w + 1`): **`chiS ℓ w z = c(ρ_w z) · conj c(ρ_{−1−w} z)`**,
  `c = (chi6 ℓ w)²` the cubic character mod `ℓ`; `wS ℓ` is a root of `w² + w + 1` mod `ℓ`
  (`wS_spec`, from `(−3/ℓ) = 1`, quadratic reciprocity).

`chiL ℓ` is the one or the other. It is multiplicative (`chiL_mul`), `ℓ`-periodic (`chiL_congr`),
`1` on rational integers prime to `ℓ` (`chiL_int`), `0` on multiples of `ℓ` (`chiL_dvd`), and
**`chiL_lam`**, **`chiL_uW1`**: `χ_ℓ(1 − ω) = χ_ℓ(1 + ω) = ω^{2 e₉(ℓ)}` with `e₉` depending on
`ℓ mod 9` only (`e9`: `±1 ↦ 0`, `±2 ↦ 1`, `±4 ↦ 2`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 0. Generic facts -/

theorem nW_intCast (n : ℤ) : nW (n : ZW) = n * n := by
  unfold nW; rw [re_intCast, im_intCast]; ring

theorem wdvd_norm {l : ℤ} {z : ZW} (h : WDvd l z) : l * l ∣ nW z := by
  obtain ⟨u, rfl⟩ := h
  rw [nW_mul, nW_intCast]; exact ⟨nW u, rfl⟩

theorem wdvd_pow_sub {l : ℤ} {z z' : ZW} (h : WDvd l (z - z')) : ∀ n : ℕ, WDvd l (z ^ n - z' ^ n)
  | 0 => ⟨0, by ring⟩
  | n + 1 => by
    obtain ⟨a, ha⟩ := wdvd_pow_sub h n
    obtain ⟨b, hb⟩ := h
    exact ⟨z ^ n * b + a * z', by
      rw [show z ^ (n + 1) - z' ^ (n + 1) = z ^ n * (z - z') + (z ^ n - z' ^ n) * z' by ring, ha, hb]
      ring⟩

theorem wdvd_intCast {l n : ℤ} (h : l ∣ n) : WDvd l (n : ZW) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c, by push_cast; ring⟩

theorem wdvd_mul_right {l : ℤ} {z : ZW} (c : ZW) (h : WDvd l z) : WDvd l (z * c) := by
  rw [mul_comm]; exact wdvd_mul_left c h

theorem nW_sub_dvd {l : ℤ} {z z' : ZW} (h : WDvd l (z - z')) : l ∣ nW z - nW z' := by
  obtain ⟨u, hu⟩ := h
  have e : z = z' + (l : ZW) * u := by rw [← hu]; ring
  rw [e]
  unfold nW
  rw [re_add, im_add, re_mul, im_mul, re_intCast, im_intCast]
  exact ⟨2 * z'.re * u.re - z'.re * u.im - z'.im * u.re + 2 * z'.im * u.im +
    l * (u.re ^ 2 - u.re * u.im + u.im ^ 2), by ring⟩

theorem uW_eq_ofZ : ∀ k, k < 7 → uW k = ⟨(uW k).re, (uW k).im⟩ := fun _ _ => rfl

/-- `ω^j` as a unit `uW (2j mod 6)`. -/
def om (j : ℕ) : ZW := uW ((2 * j) % 6)

theorem om_mod (j : ℕ) : om (j % 3) = om j := by
  unfold om; congr 1; omega

theorem om_add (i j : ℕ) : om (i + j) = om i * om j := by
  unfold om
  rw [← uW_mul _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem om_zero : om 0 = 1 := rfl

theorem om_cj : ∀ j, j < 3 → cjW (om j) = om (2 * j) := by decide +kernel

theorem om_mul_cj : ∀ j, j < 3 → om j * cjW (om j) = 1 := by decide +kernel

theorem om_three (j : ℕ) : om j ^ 3 = 1 := by
  rw [← om_mod]
  have : j % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize j % 3 = i at this
  revert i; decide +kernel

theorem sq_ndvd {l n : ℕ} (h0 : 0 < n) (hlt : n < l * l) (h : (l : ℤ) * l ∣ (n : ℤ)) : False :=
  not_dvd_of_lt (p := l * l) h0 hlt (by push_cast; exact h)

theorem sq_ge4 {l : ℕ} (h : 2 ≤ l) : 4 ≤ l * l := Nat.mul_le_mul h h

theorem sq_ge25 {l : ℕ} (h : 5 ≤ l) : 25 ≤ l * l := Nat.mul_le_mul h h

/-! ## 1. Arithmetic modulo an inert prime `ℓ ≡ 2 (mod 3)` -/

section Inert

variable {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2)
include hl hl2

theorem ndvd3_inert : ¬ (l : ℤ) ∣ 3 := by
  intro h
  have h2 := hl.1
  rcases Nat.lt_or_ge l 4 with h4 | h4
  · have : l = 2 := by omega
    subst this
    obtain ⟨c, hc⟩ := h
    omega
  · exact not_dvd_of_lt (x := 3) (by decide) (by omega) h

/-- `w² + w + 1` has no root mod `ℓ ≡ 2 (mod 3)`. -/
theorem no_root_inert (s : ℤ) : ¬ (l : ℤ) ∣ s ^ 2 + s + 1 := by
  intro h
  have hs : ¬ (l : ℤ) ∣ s := fun hs => by
    have h2 := hl.1
    have : (l : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := hs
      exact ⟨a - b * s - b, by linear_combination ha - (s + 1) * hb⟩
    exact not_dvd_of_lt (x := 1) (by decide) (by omega) this
  obtain ⟨c, hc⟩ := flt_unit hl s hs
  obtain ⟨d, hd⟩ := pow_sub_dvd17 (s ^ 3) 1 (l / 3)
  obtain ⟨e, he⟩ := h
  have hl1 : l - 1 = 3 * (l / 3) + 1 := by omega
  rw [hl1, pow_succ, pow_mul] at hc
  rw [one_pow] at hd
  -- `s^{ℓ−1} ≡ s`, so `ℓ ∣ s − 1`, so `ℓ ∣ 3`
  have h3 : (l : ℤ) ∣ s - 1 := ⟨c - s * (s - 1) * e * d, by
    have e3 : s ^ 3 - 1 = (s - 1) * (s ^ 2 + s + 1) := by ring
    rw [e3, he] at hd
    linear_combination hc - s * hd⟩
  obtain ⟨f, hf⟩ := h3
  exact ndvd3_inert hl hl2 ⟨e - 3 * f - l * f * f, by
    have hs1 : s = 1 + l * f := by linear_combination hf
    rw [hs1] at he; linear_combination he⟩

/-- **`ℓ ∣ N z ⇒ ℓ ∣ z`** for an inert prime `ℓ`. -/
theorem inert_dvd_norm {z : ZW} (h : (l : ℤ) ∣ nW z) : WDvd l z := by
  unfold nW at h
  by_cases hb : (l : ℤ) ∣ z.im
  · have ha : (l : ℤ) ∣ z.re * z.re := by
      obtain ⟨c, hc⟩ := h; obtain ⟨d, hd⟩ := hb
      exact ⟨c + z.re * d - d * d * l, by rw [hd] at hc; linear_combination hc⟩
    exact wdvd_iff.mpr ⟨(zdvd_mul hl _ _ ha).elim id id, hb⟩
  · exfalso
    obtain ⟨c, hc⟩ := flt_unit hl z.im hb
    have e : z.im ^ (l - 1) = z.im * z.im ^ (l - 2) := by
      obtain ⟨r, hr⟩ : ∃ r, l = r + 2 := ⟨l - 2, by have := hl.1; omega⟩
      rw [hr, show r + 2 - 1 = r + 1 by omega, Nat.add_sub_cancel]; ring
    rw [e] at hc
    set u := z.im ^ (l - 2)
    obtain ⟨d, hd⟩ := h
    refine no_root_inert hl hl2 (-(z.re * u)) ⟨d * u ^ 2 + (z.re * u - 1 - z.im * u) * c, ?_⟩
    linear_combination u ^ 2 * hd + (z.re * u - 1 - z.im * u) * hc

theorem not_wdvd_one : ¬ WDvd (l : ℤ) 1 := fun h => by
  have h2 := hl.1
  exact not_dvd_of_lt (x := 1) (by decide) (by omega) (wdvd_iff.mp h).1

/-- **Euclid's lemma** for the inert prime `ℓ`. -/
theorem inert_euclid {z u : ZW} (h : WDvd l (z * u)) : WDvd l z ∨ WDvd l u := by
  have hn := wdvd_norm h
  rw [nW_mul] at hn
  have : (l : ℤ) ∣ nW z * nW u := Int.dvd_trans (Int.dvd_mul_right _ _) hn
  rcases zdvd_mul hl _ _ this with h' | h'
  · exact Or.inl (inert_dvd_norm hl hl2 h')
  · exact Or.inr (inert_dvd_norm hl hl2 h')

theorem omW_pow_inert : omW ^ l = cjW omW := by
  have e : l = 3 * (l / 3) + 2 := by omega
  have h3 : omW ^ 3 = 1 := by decide
  rw [e, pow_add, pow_mul, h3, one_pow, one_mul]; decide

/-- **Frobenius at an inert prime**: `z^ℓ ≡ z̄ (mod ℓ)`. -/
theorem frob_inert (z : ZW) : WDvd l (z ^ l - cjW z) := by
  obtain ⟨x, y⟩ := z
  have ez : (⟨x, y⟩ : ZW) = (x : ZW) + (y : ZW) * omW := ZW.ext (by
      rw [re_add, re_mul, re_intCast, re_intCast, im_intCast]; show x = x + (y * 0 - 0 * 1); ring)
    (by rw [im_add, im_mul, im_intCast, re_intCast, im_intCast]; show y = 0 + (y * 1 + 0 * 0 - 0 * 1); ring)
  obtain ⟨F, hF⟩ := QT.frobQ_two hl (x : ZW) ((y : ZW) * omW)
  obtain ⟨a, ha⟩ := flt hl x
  obtain ⟨b, hb⟩ := flt hl y
  rw [ez, cjW_add, cjW_mul, cjW_intCast, cjW_intCast]
  refine ⟨(a : ZW) + (b : ZW) * cjW omW + F, ?_⟩
  rw [hF, mul_pow, omW_pow_inert hl hl2]
  have ea : (x : ZW) ^ l = (x : ZW) + (l : ZW) * a := by
    rw [← Int.cast_pow, show x ^ l = x + l * a by linear_combination ha]; push_cast; ring
  have eb : (y : ZW) ^ l = (y : ZW) + (l : ZW) * b := by
    rw [← Int.cast_pow, show y ^ l = y + l * b by linear_combination hb]; push_cast; ring
  rw [ea, eb]; push_cast; ring

end Inert

/-- `β = z^{(ℓ+1)/3} N(z)^{(ℓ−2)/3}`. -/
def bI (l : ℕ) (z : ZW) : ZW := z ^ ((l + 1) / 3) * (nW z : ZW) ^ ((l - 2) / 3)

theorem bI_mul (l : ℕ) (z u : ZW) : bI l (z * u) = bI l z * bI l u := by
  unfold bI; rw [mul_pow, nW_mul]; push_cast; ring

theorem cube_factor (β : ZW) : β ^ 3 - 1 = (β - uW 0) * (β - uW 2) * (β - uW 4) := by
  have h : uW 4 = -1 - omW := by decide
  rw [h, show uW 0 = 1 from rfl, show uW 2 = omW from rfl]
  linear_combination (β - 1) * omW_sq

theorem uW_diff3 : ∀ j, j < 6 → ∀ k, k < 6 → j ≠ k → j % 2 = k % 2 → nW (uW j - uW k) = 3 := by
  decide +kernel

section Inert2

variable {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2)
include hl hl2

theorem bI_cube (z : ZW) : WDvd l (bI l z ^ 3 - (nW z : ZW) ^ (l - 1)) := by
  have h2 := hl.1
  unfold bI
  have e1 : (z ^ ((l + 1) / 3) * (nW z : ZW) ^ ((l - 2) / 3)) ^ 3 =
      z ^ l * z * (nW z : ZW) ^ (l - 2) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, show (l + 1) / 3 * 3 = l + 1 by omega,
      show (l - 2) / 3 * 3 = l - 2 by omega]
  have e2 : (nW z : ZW) ^ (l - 1) = cjW z * z * (nW z : ZW) ^ (l - 2) := by
    rw [mul_comm (cjW z), mul_cjW, ← pow_succ', show l - 2 + 1 = l - 1 by omega]
  rw [e1, e2]
  obtain ⟨c, hc⟩ := frob_inert hl hl2 z
  exact ⟨c * z * (nW z : ZW) ^ (l - 2), by
    rw [show z ^ l * z * (nW z : ZW) ^ (l - 2) - cjW z * z * (nW z : ZW) ^ (l - 2) =
      (z ^ l - cjW z) * z * (nW z : ZW) ^ (l - 2) by ring, hc]; ring⟩

theorem unit_diff_ndvd {j k : ℕ} (hj : j < 6) (hk : k < 6) (hjk : j ≠ k) (hj2 : j % 2 = k % 2) :
    ¬ WDvd l (uW j - uW k) := fun h => by
  have hn := wdvd_norm h
  rw [uW_diff3 j hj k hk hjk hj2] at hn
  exact sq_ndvd (n := 3) (by decide) (by have := sq_ge4 hl.1; omega) hn

theorem unit_ndvd {k : ℕ} (hk : k < 6) : ¬ WDvd l (uW k) := fun h => by
  have hn := wdvd_norm h
  rw [uW_norm k hk] at hn
  exact sq_ndvd (n := 1) (by decide) (by have := sq_ge4 hl.1; omega) hn

theorem unit_of_cube {β : ZW} (h : WDvd l (β ^ 3 - 1)) :
    ∃ j, (j = 0 ∨ j = 2 ∨ j = 4) ∧ WDvd l (β - uW j) := by
  rw [cube_factor] at h
  rcases inert_euclid hl hl2 h with h' | h'
  · rcases inert_euclid hl hl2 h' with h'' | h''
    · exact ⟨0, Or.inl rfl, h''⟩
    · exact ⟨2, Or.inr (Or.inl rfl), h''⟩
  · exact ⟨4, Or.inr (Or.inr rfl), h'⟩

end Inert2

theorem cond_iff {l : ℤ} {x : ZW} : (x.re % l = 0 ∧ x.im % l = 0) ↔ WDvd l x := by
  rw [wdvd_iff]
  exact ⟨fun h => ⟨Int.dvd_of_emod_eq_zero h.1, Int.dvd_of_emod_eq_zero h.2⟩,
    fun h => ⟨Int.emod_eq_zero_of_dvd h.1, Int.emod_eq_zero_of_dvd h.2⟩⟩

/-- The index `k ∈ {0, 2, 4}` with `β ≡ uW k (mod ℓ)`, or `6`. -/
def chiKI (l : ℕ) (z : ZW) : ℕ :=
  if (bI l z - uW 0).re % (l : ℤ) = 0 ∧ (bI l z - uW 0).im % (l : ℤ) = 0 then 0
  else if (bI l z - uW 2).re % (l : ℤ) = 0 ∧ (bI l z - uW 2).im % (l : ℤ) = 0 then 2
  else if (bI l z - uW 4).re % (l : ℤ) = 0 ∧ (bI l z - uW 4).im % (l : ℤ) = 0 then 4 else 6

/-- **The cubic symbol at an inert prime** `ℓ ≡ 2 (mod 3)`. -/
def chiI (l : ℕ) (z : ZW) : ZW := uW (chiKI l z)

theorem uW_diff_odd : ∀ j, j < 6 → ∀ k, k < 6 → j % 2 ≠ k % 2 →
    nW (uW j - uW k) = 1 ∨ nW (uW j - uW k) = 4 := by decide +kernel

theorem uW_neg : ∀ k, k < 6 → -uW k = uW ((k + 3) % 6) := by decide +kernel

theorem om_pow (j : ℕ) : om j = omW ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [om_add, ih, pow_succ]; rfl

theorem om_lt (j : ℕ) : (2 * j) % 6 < 6 := Nat.mod_lt _ (by decide)

theorem om_even (j : ℕ) : (2 * j) % 6 = 0 ∨ (2 * j) % 6 = 2 ∨ (2 * j) % 6 = 4 := by omega

section Inert3

variable {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2)
include hl hl2

theorem bI_dvd {z : ZW} (hz : WDvd l z) : WDvd l (bI l z) := by
  unfold bI
  obtain ⟨k, hk⟩ : ∃ k, (l + 1) / 3 = k + 1 := ⟨(l + 1) / 3 - 1, by have := hl.1; omega⟩
  rw [hk, pow_succ]
  exact wdvd_mul_right _ (wdvd_mul_left _ hz)

theorem chiKI_spec {z : ZW} (hz : ¬ WDvd l z) :
    (chiKI l z = 0 ∨ chiKI l z = 2 ∨ chiKI l z = 4) ∧ WDvd l (bI l z - uW (chiKI l z)) := by
  have hN : ¬ (l : ℤ) ∣ nW z := fun h => hz (inert_dvd_norm hl hl2 h)
  have h1 : WDvd l (bI l z ^ 3 - 1) := by
    have a := bI_cube hl hl2 z
    have b : WDvd l ((nW z : ZW) ^ (l - 1) - 1) := by
      have := wdvd_intCast (flt_unit hl (nW z) hN); push_cast at this; exact this
    have := wdvd_add a b
    rwa [show bI l z ^ 3 - (nW z : ZW) ^ (l - 1) + ((nW z : ZW) ^ (l - 1) - 1) = bI l z ^ 3 - 1 by ring]
      at this
  obtain ⟨j, hj, hd⟩ := unit_of_cube hl hl2 h1
  unfold chiKI
  by_cases c0 : (bI l z - uW 0).re % (l : ℤ) = 0 ∧ (bI l z - uW 0).im % (l : ℤ) = 0
  · rw [if_pos c0]; exact ⟨Or.inl rfl, cond_iff.mp c0⟩
  rw [if_neg c0]
  by_cases c2 : (bI l z - uW 2).re % (l : ℤ) = 0 ∧ (bI l z - uW 2).im % (l : ℤ) = 0
  · rw [if_pos c2]; exact ⟨Or.inr (Or.inl rfl), cond_iff.mp c2⟩
  rw [if_neg c2]
  by_cases c4 : (bI l z - uW 4).re % (l : ℤ) = 0 ∧ (bI l z - uW 4).im % (l : ℤ) = 0
  · rw [if_pos c4]; exact ⟨Or.inr (Or.inr rfl), cond_iff.mp c4⟩
  exfalso
  rcases hj with rfl | rfl | rfl
  · exact c0 (cond_iff.mpr hd)
  · exact c2 (cond_iff.mpr hd)
  · exact c4 (cond_iff.mpr hd)

theorem chiKI_dvd {z : ZW} (hz : WDvd l z) : chiKI l z = 6 := by
  have hb := bI_dvd hl hl2 hz
  have hn : ∀ k, k < 6 → ¬ ((bI l z - uW k).re % (l : ℤ) = 0 ∧ (bI l z - uW k).im % (l : ℤ) = 0) :=
    fun k hk h => unit_ndvd hl hl2 hk (by
      have := wdvd_sub hb (cond_iff.mp h)
      rwa [show bI l z - (bI l z - uW k) = uW k by ring] at this)
  unfold chiKI
  rw [if_neg (hn 0 (by decide)), if_neg (hn 2 (by decide)), if_neg (hn 4 (by decide))]

theorem chiKI_of {z : ZW} {k : ℕ} (hk : k = 0 ∨ k = 2 ∨ k = 4) (h : WDvd l (bI l z - uW k)) :
    chiKI l z = k := by
  have hk6 : k < 6 := by omega
  have hz : ¬ WDvd l z := fun hz => unit_ndvd hl hl2 hk6 (by
    have := wdvd_sub (bI_dvd hl hl2 hz) h
    rwa [show bI l z - (bI l z - uW k) = uW k by ring] at this)
  obtain ⟨hk', hd⟩ := chiKI_spec hl hl2 hz
  by_cases e : chiKI l z = k
  · exact e
  · exfalso
    refine unit_diff_ndvd hl hl2 (j := k) (k := chiKI l z) hk6 (by omega) (Ne.symm e) (by omega) ?_
    have := wdvd_sub hd h
    rwa [show bI l z - uW (chiKI l z) - (bI l z - uW k) = uW k - uW (chiKI l z) by ring] at this

theorem wdvd_dec (z : ZW) : WDvd l z ∨ ¬ WDvd l z := by
  by_cases h : z.re % (l : ℤ) = 0 ∧ z.im % (l : ℤ) = 0
  · exact Or.inl (cond_iff.mp h)
  · exact Or.inr fun h' => h (cond_iff.mpr h')

theorem chiI_dvd {z : ZW} (hz : WDvd l z) : chiI l z = 0 := by
  unfold chiI; rw [chiKI_dvd hl hl2 hz]; rfl

theorem chiI_mul (z u : ZW) : chiI l (z * u) = chiI l z * chiI l u := by
  rcases wdvd_dec hl hl2 z with hz | hz
  · rw [chiI_dvd hl hl2 hz, chiI_dvd hl hl2 (wdvd_mul_right _ hz), zero_mul]
  rcases wdvd_dec hl hl2 u with hu | hu
  · rw [chiI_dvd hl hl2 hu, chiI_dvd hl hl2 (wdvd_mul_left _ hu), mul_zero]
  obtain ⟨k1, d1⟩ := chiKI_spec hl hl2 hz
  obtain ⟨k2, d2⟩ := chiKI_spec hl hl2 hu
  unfold chiI
  rw [← uW_mul _ (by omega) _ (by omega)]
  congr 1
  refine chiKI_of hl hl2 (by omega) ?_
  rw [bI_mul, uW_mul _ (by omega) _ (by omega)]
  obtain ⟨a, ha⟩ := d1; obtain ⟨b, hb⟩ := d2
  exact ⟨a * bI l u + uW (chiKI l z) * b, by
    rw [show bI l z * bI l u - uW (chiKI l z) * uW (chiKI l u) =
      (bI l z - uW (chiKI l z)) * bI l u + uW (chiKI l z) * (bI l u - uW (chiKI l u)) by ring, ha, hb]
    ring⟩

theorem bI_sub {z z' : ZW} (h : WDvd l (z - z')) : WDvd l (bI l z - bI l z') := by
  unfold bI
  have h1 := wdvd_pow_sub h ((l + 1) / 3)
  have h2 : WDvd l ((nW z : ZW) - (nW z' : ZW)) := by
    have := wdvd_intCast (nW_sub_dvd h); push_cast at this; exact this
  have h3 := wdvd_pow_sub h2 ((l - 2) / 3)
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h3
  exact ⟨a * (nW z : ZW) ^ ((l - 2) / 3) + z' ^ ((l + 1) / 3) * b, by
    rw [show z ^ ((l + 1) / 3) * (nW z : ZW) ^ ((l - 2) / 3) - z' ^ ((l + 1) / 3) * (nW z' : ZW) ^ ((l - 2) / 3)
      = (z ^ ((l + 1) / 3) - z' ^ ((l + 1) / 3)) * (nW z : ZW) ^ ((l - 2) / 3) +
        z' ^ ((l + 1) / 3) * ((nW z : ZW) ^ ((l - 2) / 3) - (nW z' : ZW) ^ ((l - 2) / 3)) by ring, ha, hb]
    ring⟩

theorem chiI_congr {z z' : ZW} (h : WDvd l (z - z')) : chiI l z = chiI l z' := by
  rcases wdvd_dec hl hl2 z with hz | hz
  · have hz' : WDvd l z' := by
      have := wdvd_sub hz h; rwa [show z - (z - z') = z' by ring] at this
    rw [chiI_dvd hl hl2 hz, chiI_dvd hl hl2 hz']
  obtain ⟨k1, d1⟩ := chiKI_spec hl hl2 hz
  unfold chiI
  rw [chiKI_of hl hl2 (z := z') k1 (by
    have := wdvd_add (bI_sub hl hl2 (z := z') (z' := z) (by
      obtain ⟨u, hu⟩ := h; exact ⟨-u, by rw [show z' - z = -(z - z') by ring, hu]; ring⟩)) d1
    rwa [show bI l z' - bI l z + (bI l z - uW (chiKI l z)) = bI l z' - uW (chiKI l z) by ring] at this)]

theorem chiI_int {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) : chiI l (n : ZW) = 1 := by
  have h2 := hl.1
  unfold chiI
  rw [chiKI_of hl hl2 (k := 0) (Or.inl rfl)]
  · rfl
  unfold bI
  rw [nW_intCast]
  have e : (n : ZW) ^ ((l + 1) / 3) * ((n * n : ℤ) : ZW) ^ ((l - 2) / 3) = ((n ^ (l - 1) : ℤ) : ZW) := by
    push_cast
    rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
  rw [e]
  have := wdvd_intCast (flt_unit hl n hn)
  push_cast at this ⊢
  exact this

end Inert3

/-- `e₉(n)`: `ω^{e₉(ℓ)} = χ_ℓ(ω)` depends on `ℓ mod 9` (`±1 ↦ 0`, `±2 ↦ 1`, `±4 ↦ 2`). -/
def e9 (n : ℤ) : ℕ :=
  if n % 9 = 1 ∨ n % 9 = 8 then 0 else if n % 9 = 2 ∨ n % 9 = 7 then 1
  else if n % 9 = 4 ∨ n % 9 = 5 then 2 else 0

theorem e9_inert {l : ℕ} (h : l % 6 = 5) : ((l + 1) / 6) % 3 = (2 * e9 l) % 3 := by
  unfold e9
  by_cases c1 : (l : ℤ) % 9 = 1 ∨ (l : ℤ) % 9 = 8
  · rw [if_pos c1]; omega
  rw [if_neg c1]
  by_cases c2 : (l : ℤ) % 9 = 2 ∨ (l : ℤ) % 9 = 7
  · rw [if_pos c2]; omega
  rw [if_neg c2]
  by_cases c3 : (l : ℤ) % 9 = 4 ∨ (l : ℤ) % 9 = 5
  · rw [if_pos c3]; omega
  rw [if_neg c3]; omega

theorem e9_split {l : ℕ} (h : l % 6 = 1) : (l / 6) % 3 = e9 l % 3 := by
  unfold e9
  by_cases c1 : (l : ℤ) % 9 = 1 ∨ (l : ℤ) % 9 = 8
  · rw [if_pos c1]; omega
  rw [if_neg c1]
  by_cases c2 : (l : ℤ) % 9 = 2 ∨ (l : ℤ) % 9 = 7
  · rw [if_pos c2]; omega
  rw [if_neg c2]
  by_cases c3 : (l : ℤ) % 9 = 4 ∨ (l : ℤ) % 9 = 5
  · rw [if_pos c3]; omega
  rw [if_neg c3]; omega

theorem e9_two : e9 2 = 1 := by decide

theorem uW1_sq : uW 1 ^ 2 = omW := by decide

theorem lam_sq : (⟨1, -1⟩ : ZW) ^ 2 = ((-3 : ℤ) : ZW) * omW := by decide

theorem nW_lam : nW ⟨1, -1⟩ = 3 := by decide

theorem nW_uW1 : nW (uW 1) = 1 := by decide

theorem chiI_two_uW1 : chiI 2 (uW 1) = uW 4 := by
  unfold chiI
  rw [chiKI_of (l := 2) ⟨by decide, fun d hd => by
      have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> simp_all⟩ (by decide)
    (Or.inr (Or.inr rfl)) ⟨⟨1, 1⟩, by decide⟩]

theorem isPrime2 : IsPrime 2 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> simp_all⟩

theorem chiI_two_lam : chiI 2 ⟨1, -1⟩ = uW 4 := by
  unfold chiI
  rw [chiKI_of isPrime2 (by decide) (Or.inr (Or.inr rfl)) ⟨⟨1, 0⟩, by decide⟩]

section Inert4

variable {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2)
include hl hl2

/-- **`χ_ℓ(1 + ω) = ω^{2e₉(ℓ)}`** at an inert prime. -/
theorem chiI_uW1 : chiI l (uW 1) = om (2 * e9 l) := by
  have h2 := hl.1
  by_cases hl2' : l = 2
  · subst hl2'; rw [chiI_two_uW1]; decide
  have h6 : l % 6 = 5 := by have := prime_odd hl (by omega); omega
  have hb : bI l (uW 1) = om ((l + 1) / 6) := by
    unfold bI
    rw [nW_uW1, Int.cast_one, one_pow, mul_one, om_pow, show (l + 1) / 3 = 2 * ((l + 1) / 6) by omega,
      pow_mul, uW1_sq]
  unfold chiI
  rw [chiKI_of hl hl2 (om_even ((l + 1) / 6)) (by rw [hb]; exact ⟨0, by unfold om; ring⟩)]
  show om ((l + 1) / 6) = _
  rw [← om_mod, e9_inert h6, om_mod]

/-- **`χ_ℓ(1 − ω) = ω^{2e₉(ℓ)}`** at an inert prime. -/
theorem chiI_lam : chiI l ⟨1, -1⟩ = om (2 * e9 l) := by
  have h2 := hl.1
  by_cases hl2' : l = 2
  · subst hl2'; rw [chiI_two_lam]; decide
  have h6 : l % 6 = 5 := by have := prime_odd hl (by omega); omega
  set m := (l + 1) / 6 with hm
  set c : ℤ := (-3) ^ m * 3 ^ (2 * m - 1) with hc
  have hb : bI l ⟨1, -1⟩ = (c : ZW) * om m := by
    unfold bI
    rw [nW_lam, om_pow, show (l + 1) / 3 = 2 * m by omega, show (l - 2) / 3 = 2 * m - 1 by omega,
      pow_mul, lam_sq, hc]
    push_cast; ring
  have hc2 : (l : ℤ) ∣ c * c - 1 := by
    have e : c * c = 3 ^ (l - 1) := by
      have e1 : ((-3 : ℤ) ^ m * 3 ^ (2 * m - 1)) * ((-3) ^ m * 3 ^ (2 * m - 1)) =
          ((-3) * (-3)) ^ m * 3 ^ (2 * m - 1 + (2 * m - 1)) := by rw [mul_pow, pow_add]; ring
      rw [e1, show ((-3 : ℤ) * (-3)) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    rw [e]; exact flt_unit hl 3 (ndvd3_inert hl hl2)
  have hpm : (l : ℤ) ∣ c - 1 ∨ (l : ℤ) ∣ c + 1 :=
    zdvd_mul hl _ _ (by rw [show (c - 1) * (c + 1) = c * c - 1 by ring]; exact hc2)
  have hz : ¬ WDvd l ⟨1, -1⟩ := fun h => by
    have := wdvd_norm h; rw [nW_lam] at this
    exact sq_ndvd (n := 3) (by decide) (by have := sq_ge25 (l := l) (by omega); omega) this
  obtain ⟨hk, hd⟩ := chiKI_spec hl hl2 hz
  rw [hb] at hd
  rcases hpm with hp1 | hp1
  · unfold chiI
    rw [chiKI_of hl hl2 (z := ⟨1, -1⟩) (om_even m) (by
      rw [hb]
      have := wdvd_mul_right (om m) (wdvd_intCast hp1)
      rw [show ((c - 1 : ℤ) : ZW) * om m = (c : ZW) * om m - om m by push_cast; ring] at this
      exact this)]
    show om m = _
    rw [← om_mod, e9_inert h6, om_mod]
  · exfalso
    have hd' : WDvd l (uW (((2 * m) % 6 + 3) % 6) - uW (chiKI l ⟨1, -1⟩)) := by
      have := wdvd_sub hd (wdvd_mul_right (om m) (wdvd_intCast hp1))
      rw [← uW_neg _ (om_lt m)]
      rwa [show (c : ZW) * om m - uW (chiKI l ⟨1, -1⟩) - ((c + 1 : ℤ) : ZW) * om m =
        -uW ((2 * m) % 6) - uW (chiKI l ⟨1, -1⟩) by unfold om; push_cast; ring] at this
    have hn := wdvd_norm hd'
    have h25 := sq_ge25 (l := l) (by omega)
    rcases uW_diff_odd (((2 * m) % 6 + 3) % 6) (Nat.mod_lt _ (by decide)) (chiKI l ⟨1, -1⟩) (by omega)
      (fun h => by omega) with e | e <;> rw [e] at hn
    · exact sq_ndvd (n := 1) (by decide) (by omega) hn
    · exact sq_ndvd (n := 4) (by decide) (by omega) hn

end Inert4

/-! ## 2. The split primes `ℓ ≡ 1 (mod 3)` -/

/-- The cubic character `c = (chi6 ℓ w)²` mod `ℓ`, on integers. -/
def c3 (l : ℕ) (w : ℤ) (t : ℤ) : ZW := chi6 l w t ^ 2

/-- **The cubic symbol at a split prime**: `χ_ℓ(z) = c(ρ_w z) · conj c(ρ_{−1−w} z)`. -/
def chiS (l : ℕ) (w : ℤ) (z : ZW) : ZW := c3 l w (rhoW w z) * cjW (c3 l w (rhoW (-1 - w) z))

theorem uW_sq_cj : ∀ k, k < 6 → uW k ^ 2 * cjW (uW k ^ 2) = 1 := by decide +kernel

theorem om_cj' (k : ℕ) : cjW (om k) = om (2 * k) := by
  rw [← om_mod k, om_cj _ (Nat.mod_lt _ (by decide)), ← om_mod (2 * (k % 3)), ← om_mod (2 * k)]
  congr 1; omega

theorem om_sq (k : ℕ) : om k ^ 2 = om (2 * k) := by rw [sq, ← om_add, two_mul]

theorem hw_bar {l w : ℤ} (hw : l ∣ w ^ 2 + w + 1) : l ∣ (-1 - w) ^ 2 + (-1 - w) + 1 := by
  rw [show (-1 - w) ^ 2 + (-1 - w) + 1 = w ^ 2 + w + 1 by ring]; exact hw

section Split

variable {l : ℕ} {w : ℤ} (hl : IsPrime l) (hl1 : l % 3 = 1) (hw : (l : ℤ) ∣ w ^ 2 + w + 1)
include hl hl1 hw

theorem c3_mul (s t : ℤ) : c3 l w (s * t) = c3 l w s * c3 l w t := by
  unfold c3; rw [chi6_mul hl hl1 hw, mul_pow]

theorem c3_congr {s t : ℤ} (h : (l : ℤ) ∣ s - t) : c3 l w s = c3 l w t := by
  unfold c3; rw [chi6_congr hl hl1 hw h]

theorem c3_dvd {t : ℤ} (h : (l : ℤ) ∣ t) : c3 l w t = 0 := by
  unfold c3 chi6; rw [chiK6_dvd h]; decide

theorem c3_cj {t : ℤ} (h : ¬ (l : ℤ) ∣ t) : c3 l w t * cjW (c3 l w t) = 1 := by
  unfold c3 chi6; exact uW_sq_cj _ (chi6_unit hl hl1 hw h)

theorem c3_rho_mul {v : ℤ} (hv : (l : ℤ) ∣ v ^ 2 + v + 1) (z u : ZW) :
    c3 l w (rhoW v (z * u)) = c3 l w (rhoW v z) * c3 l w (rhoW v u) := by
  rw [c3_congr hl hl1 hw (rhoW_mul hv z u), c3_mul hl hl1 hw]

theorem chiS_mul (z u : ZW) : chiS l w (z * u) = chiS l w z * chiS l w u := by
  unfold chiS
  rw [c3_rho_mul hl hl1 hw hw, c3_rho_mul hl hl1 hw (hw_bar hw), cjW_mul]; ring

theorem chiS_congr {z z' : ZW} (h : WDvd l (z - z')) : chiS l w z = chiS l w z' := by
  unfold chiS
  rw [c3_congr hl hl1 hw (t := rhoW w z') (by rw [← rhoW_sub]; exact rhoW_wdvd h),
    c3_congr hl hl1 hw (s := rhoW (-1 - w) z) (t := rhoW (-1 - w) z') (by rw [← rhoW_sub]; exact rhoW_wdvd h)]

theorem chiS_int {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) : chiS l w (n : ZW) = 1 := by
  unfold chiS; rw [rhoW_intCast, rhoW_intCast]; exact c3_cj hl hl1 hw hn

theorem chiS_dvdN {z : ZW} (h : (l : ℤ) ∣ nW z) : chiS l w z = 0 := by
  have h' : (l : ℤ) ∣ rhoW w z * rhoW (-1 - w) z := by
    obtain ⟨a, ha⟩ := rhoW_norm hw z; obtain ⟨b, hb⟩ := h
    exact ⟨a + b, by linear_combination ha + hb⟩
  unfold chiS
  rcases zdvd_mul hl _ _ h' with h1 | h1
  · rw [c3_dvd hl hl1 hw h1, zero_mul]
  · rw [c3_dvd hl hl1 hw h1, show cjW 0 = 0 by decide, mul_zero]

theorem w_ndvd : ¬ (l : ℤ) ∣ w := fun h => by
  have h7 := p7_of' hl hl1
  refine not_dvd_of_lt (p := l) (x := 1) (by decide) (by omega) ?_
  obtain ⟨a, ha⟩ := hw; obtain ⟨b, hb⟩ := h
  exact ⟨a - b * w - b, by push_cast; linear_combination ha - (w + 1) * hb⟩

theorem chi6_w : chi6 l w w = om (l / 6) := by
  unfold chi6
  rw [chiK6_of hl hl1 hw (w_ndvd hl hl1 hw) (om_lt (l / 6))]
  · rfl
  rw [← rhoW_uW]
  show (l : ℤ) ∣ w ^ (l / 6) - rhoW w (om (l / 6))
  rw [om_pow]
  obtain ⟨a, ha⟩ := rhoW_pow hw omW (l / 6)
  have e : rhoW w omW = w := by unfold rhoW omW; ring
  rw [e] at ha
  exact ⟨-a, by linear_combination -ha⟩

theorem c3_w : c3 l w w = om (2 * (l / 6)) := by
  unfold c3; rw [chi6_w hl hl1 hw, om_sq]

theorem c3_neg_one : c3 l w (-1) = 1 := by
  unfold c3; rw [sq, ← chi6_mul hl hl1 hw, show (-1 : ℤ) * -1 = 1 by norm_num, chi6_one hl hl1 hw]


theorem chiS_uW1 : chiS l w (uW 1) = om (2 * e9 l) := by
  have h6 : l % 6 = 1 := p6_of hl hl1
  unfold chiS
  have r1 : rhoW w (uW 1) = 1 + w := by unfold rhoW; show (1 : ℤ) + 1 * w = _; ring
  have r2 : rhoW (-1 - w) (uW 1) = -1 * w := by unfold rhoW; show (1 : ℤ) + 1 * (-1 - w) = _; ring
  rw [r1, r2]
  have e1 : c3 l w (1 + w) = om (4 * (l / 6)) := by
    rw [c3_congr hl hl1 hw (t := -1 * (w * w))
        (by rw [show (1 + w) - -1 * (w * w) = w ^ 2 + w + 1 by ring]; exact hw),
      c3_mul hl hl1 hw, c3_mul hl hl1 hw, c3_neg_one hl hl1 hw, c3_w hl hl1 hw, one_mul, ← om_add]
    congr 1; ring
  have e2 : c3 l w (-1 * w) = om (2 * (l / 6)) := by
    rw [c3_mul hl hl1 hw, c3_neg_one hl hl1 hw, c3_w hl hl1 hw, one_mul]
  rw [e1, e2, om_cj', ← om_add, ← om_mod, ← om_mod (2 * e9 l)]
  congr 1; have := e9_split h6; omega

theorem chiS_lam : chiS l w ⟨1, -1⟩ = om (2 * e9 l) := by
  have h6 : l % 6 = 1 := p6_of hl hl1
  have h7 := p7_of' hl hl1
  unfold chiS
  have r1 : rhoW w ⟨1, -1⟩ = 1 - w := by unfold rhoW; show (1 : ℤ) + -1 * w = _; ring
  have r2 : rhoW (-1 - w) ⟨1, -1⟩ = 2 + w := by unfold rhoW; show (1 : ℤ) + -1 * (-1 - w) = _; ring
  rw [r1, r2]
  have hnd : ¬ (l : ℤ) ∣ 1 - w := fun h => by
    refine not_dvd_of_lt (p := l) (x := 3) (by decide) (by omega) ?_
    obtain ⟨a, ha⟩ := hw; obtain ⟨b, hb⟩ := h
    exact ⟨a + b * (w + 2), by push_cast; linear_combination ha + (w + 2) * hb⟩
  have e2 : c3 l w (2 + w) = om (4 * (l / 6)) * c3 l w (1 - w) := by
    obtain ⟨a, ha⟩ := id hw
    rw [c3_congr hl hl1 hw (t := -1 * (w * w) * (1 - w)) ⟨a * (2 - w), by linear_combination (2 - w) * ha⟩,
      c3_mul hl hl1 hw, c3_mul hl hl1 hw, c3_mul hl hl1 hw, c3_neg_one hl hl1 hw, c3_w hl hl1 hw,
      one_mul, ← om_add]
    congr 2; ring
  rw [e2, cjW_mul, show c3 l w (1 - w) * (cjW (om (4 * (l / 6))) * cjW (c3 l w (1 - w))) =
    (c3 l w (1 - w) * cjW (c3 l w (1 - w))) * cjW (om (4 * (l / 6))) by ring, c3_cj hl hl1 hw hnd,
    one_mul, om_cj', ← om_mod, ← om_mod (2 * e9 l)]
  congr 1; have := e9_split h6; omega

end Split

/-! ## 3. A root of `w² + w + 1` modulo a split prime -/

/-- The largest `j < n` with `ℓ ∣ j² + j + 1` (or `0`). -/
def wSAux (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if ((j : ℤ) ^ 2 + j + 1) % (l : ℤ) = 0 then j else wSAux l j

/-- A root of `w² + w + 1` mod `ℓ`. -/
def wS (l : ℕ) : ℤ := (wSAux l l : ℕ)

theorem wSAux_spec (l : ℕ) : ∀ n : ℕ, (∃ j : ℕ, j < n ∧ (l : ℤ) ∣ (j : ℤ) ^ 2 + j + 1) →
    (l : ℤ) ∣ ((wSAux l n : ℕ) : ℤ) ^ 2 + (wSAux l n : ℕ) + 1
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | n + 1, ⟨j, hj, hd⟩ => by
    unfold wSAux
    by_cases h : ((n : ℤ) ^ 2 + n + 1) % (l : ℤ) = 0
    · rw [if_pos h]; exact Int.dvd_of_emod_eq_zero h
    · rw [if_neg h]
      refine wSAux_spec l n ⟨j, ?_, hd⟩
      rcases Nat.lt_or_ge j n with h' | h'
      · exact h'
      · exfalso; have : j = n := by omega
        subst this; exact h (Int.emod_eq_zero_of_dvd hd)

theorem neg_one_pow_sq (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

theorem neg_one_pow_cases (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; norm_num
    · left; rw [pow_succ, h]; norm_num

/-- `(−3/ℓ) = 1` for a prime `ℓ ≡ 1 (mod 3)`. -/
theorem leg_neg3 {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) : leg l (-3) = 1 := by
  have h7 := p7_of' hl hl1
  have h3 : 3 ≤ l := by omega
  have hq := QRCF.qr hl isPrime3 h3 (le_refl 3) (by omega)
  have h31 : leg 3 (l : ℤ) = 1 := by
    rw [leg_congr 3 (v := 1) ⟨((l : ℤ) - 1) / 3, by omega⟩]; exact leg_one isPrime3 (le_refl 3)
  rw [h31, Int.mul_one, show (3 - 1) / 2 = 1 by rfl, Nat.mul_one, show ((3 : ℕ) : ℤ) = 3 from rfl] at hq
  have hm1 : leg l (-1) = (-1) ^ ((l - 1) / 2) := by
    obtain ⟨c, hc⟩ := euler_leg hl h3 (-1)
    have l1 := leg_le hl h3 (-1)
    rcases neg_one_pow_cases ((l - 1) / 2) with e | e <;> rw [e] at hc ⊢
    · have := small_zero h3 (d := 1 - leg l (-1)) (by omega) (by omega) ⟨c, hc⟩; omega
    · have := small_zero h3 (d := -1 - leg l (-1)) (by omega) (by omega) ⟨c, hc⟩; omega
  rw [show (-3 : ℤ) = -1 * 3 by norm_num, leg_mul hl h3, hm1, hq, neg_one_pow_sq]

theorem exists_w {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) :
    ∃ j : ℕ, j < l ∧ (l : ℤ) ∣ (j : ℤ) ^ 2 + j + 1 := by
  have h7 := p7_of' hl hl1
  have hodd : l % 2 = 1 := prime_odd hl (by omega)
  have hs : sqc l (-3) ≠ 0 := by
    intro h; have := leg_neg3 hl hl1; unfold leg at this; rw [h] at this; exact absurd this (by decide)
  obtain ⟨Y, hY, hz⟩ := sumN_witness _ l hs
  obtain ⟨c, hc⟩ := (zmodz_iff l _).mp hz
  obtain ⟨Z, hZ1, hZl, hZ⟩ : ∃ Z : ℕ, Z % 2 = 1 ∧ Z ≤ l ∧ (l : ℤ) ∣ (Z : ℤ) ^ 2 + 3 := by
    rcases Nat.lt_or_ge (Y % 2) 1 with hY2 | hY2
    · refine ⟨l - Y, by omega, by omega, ⟨c + l - 2 * Y, ?_⟩⟩
      rw [Nat.cast_sub (by omega)]; linear_combination hc
    · exact ⟨Y, by omega, by omega, ⟨c, by linear_combination hc⟩⟩
  refine ⟨(Z - 1) / 2, by omega, ?_⟩
  have e : (Z : ℤ) = 2 * (((Z - 1) / 2 : ℕ) : ℤ) + 1 := by omega
  have h4 : (l : ℤ) ∣ 4 * ((((Z - 1) / 2 : ℕ) : ℤ) ^ 2 + (((Z - 1) / 2 : ℕ) : ℤ) + 1) := by
    obtain ⟨d, hd⟩ := hZ
    exact ⟨d, by rw [e] at hd; linear_combination hd⟩
  rcases zdvd_mul hl _ _ h4 with h | h
  · exact absurd h (not_dvd_of_lt (p := l) (x := 4) (by decide) (by omega))
  · exact h

theorem wS_spec {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) : (l : ℤ) ∣ wS l ^ 2 + wS l + 1 :=
  wSAux_spec l l (exists_w hl hl1)

/-! ## 4. The local symbol `χ_ℓ`, `ℓ ≠ 3` -/

/-- **The cubic local symbol** `χ_ℓ(z) = (z/ℓ)₃` at a prime `ℓ ≠ 3`. -/
def chiL (l : ℕ) (z : ZW) : ZW :=
  if l % 3 = 1 then chiS l (wS l) z else if l % 3 = 2 then chiI l z else 1

section Local

variable {l : ℕ} (hl : IsPrime l) (hl3 : l ≠ 3)
include hl hl3

theorem l_mod3 : l % 3 = 1 ∨ l % 3 = 2 := by
  rcases Nat.lt_or_ge (l % 3) 1 with h | h
  · exfalso
    rcases hl.2 3 (Nat.dvd_of_mod_eq_zero (by omega)) with e | e
    · exact absurd e (by decide)
    · exact hl3 e.symm
  · rcases Nat.lt_or_ge (l % 3) 2 with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem chiL_mul (z u : ZW) : chiL l (z * u) = chiL l z * chiL l u := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h, if_pos h, if_pos h]; exact chiS_mul hl h (wS_spec hl h) z u
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_neg h', if_neg h', if_pos h, if_pos h, if_pos h]
    exact chiI_mul hl h z u

theorem chiL_congr {z z' : ZW} (hz : WDvd l (z - z')) : chiL l z = chiL l z' := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h, if_pos h]; exact chiS_congr hl h (wS_spec hl h) hz
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_neg h', if_pos h, if_pos h]
    exact chiI_congr hl h hz

theorem chiL_int {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) : chiL l (n : ZW) = 1 := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]; exact chiS_int hl h (wS_spec hl h) hn
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_pos h]; exact chiI_int hl h hn

theorem chiL_dvdN {z : ZW} (hz : (l : ℤ) ∣ nW z) : chiL l z = 0 := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]; exact chiS_dvdN hl h (wS_spec hl h) hz
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_pos h]; exact chiI_dvd hl h (inert_dvd_norm hl h hz)

/-- **`χ_ℓ(1 + ω) = ω^{2e₉(ℓ)}`.** -/
theorem chiL_uW1 : chiL l (uW 1) = om (2 * e9 l) := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]; exact chiS_uW1 hl h (wS_spec hl h)
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_pos h]; exact chiI_uW1 hl h

/-- **`χ_ℓ(1 − ω) = ω^{2e₉(ℓ)}`.** -/
theorem chiL_lam : chiL l ⟨1, -1⟩ = om (2 * e9 l) := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]; exact chiS_lam hl h (wS_spec hl h)
  · have h' : ¬ l % 3 = 1 := fun e => by omega
    rw [if_neg h', if_pos h]; exact chiI_lam hl h

end Local

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.chiI_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiI_mul

/-- info: 'TDLean.Millennium.BSD.SX.chiS_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiS_mul

/-- info: 'TDLean.Millennium.BSD.SX.wS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.wS_spec

/-- info: 'TDLean.Millennium.BSD.SX.chiL_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_mul

/-- info: 'TDLean.Millennium.BSD.SX.chiL_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_congr

/-- info: 'TDLean.Millennium.BSD.SX.chiL_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_int

/-- info: 'TDLean.Millennium.BSD.SX.chiL_dvdN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_dvdN

/-- info: 'TDLean.Millennium.BSD.SX.chiL_uW1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_uW1

/-- info: 'TDLean.Millennium.BSD.SX.chiL_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiL_lam
