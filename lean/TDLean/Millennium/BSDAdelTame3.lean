import TDLean.Millennium.BSDAdelTame2

/-!
# Adelic-lite layer over `ℤ[ω]`, P1 part III: the tame local data of the sextic characters,
choice-free

For a prime `ℓ ≥ 5` (inert `ℓ ≡ 2` or split `ℓ ≡ 1 (mod 3)`) the **tame component** of the finite Hecke
character `λ_D = conj χ_D` (`BSDSChar.chiD`) at `ℓ ∥^e D` is

    λ_{ℓ,e}(z) = tameF ℓ z ^ e,        tameF ℓ z = (N z / ℓ) · χ_ℓ(z)      (`lamT`),

(`χ_ℓ = chiL ℓ`, the cubic symbol at `ℓ`; `(·/ℓ)` the Legendre symbol). It has order `6/(e, 6)`
(orders `2, 3, 6`), conductor exponent `[6 ∤ e]`, and is trivial on `ℤ_ℓ^×`. Here (`BSDAdelFE`
`docs/adelic_scoping.md` §4.1, cost item P1):

* **`lamT_tame`**: `TameW ℓ (lamT ℓ e)` for every prime `ℓ ≥ 5` and `6 ∤ e`; the primitivity witnesses
  are the power-sum witnesses of `BSDAdelTame2` (inert: `ν` with `χ_ℓ(ν) ≠ 1` or `(Nν/ℓ) = −1`; split: the
  CRT elements `nuS t` at `π` and at `π̄`, with `t ∈ 𝔽_ℓ^×`, `c₃(t) ≠ 1` or `(t/ℓ) = −1`);
* **`locT ℓ e : LocD`**: the local datum `(q, κ, f, λ, W) = (ℓ, 1, ℓ, λ_{ℓ,e}, ℓ)`, and **`locT_tau`:
  `τ_ℓ = +f̄_ℓ`** (`W = conj f`), with `locT_box`: `L_ℓ(γ) = ℓ · conj λ_{ℓ,e}(γ)` for every `γ`.

For the cube sums `λ_p = conj χ_p = χ_p²` at an inert `p` is `lamT p 2` (`lamT_two`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- `tameF ℓ z = (Nz/ℓ) · χ_ℓ(z)`. -/
def tameF (l : ℕ) (z : ZW) : ZW := ((leg l (nW z) : ℤ) : ZW) * chiL l z

/-- **The tame local character** `λ_{ℓ,e} = tameF ℓ ^ e`. -/
def lamT (l e : ℕ) (z : ZW) : ZW := tameF l z ^ e

/-! ## 1. Finite facts about units -/

/-- A cube root of unity `uW k`, `k ∈ {0, 2, 4}`. -/
def M3 (u : ZW) : Prop := ∃ k, (k = 0 ∨ k = 2 ∨ k = 4) ∧ u = uW k

theorem m3_sq : ∀ k, k < 6 → M3 (uW k ^ 2) := by
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩

theorem m3_cj {u : ZW} (h : M3 u) : M3 (cjW u) := by
  obtain ⟨k, hk, rfl⟩ := h
  rcases hk with rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩

theorem fin_ne (s k r : ℕ) (hs : s = 0 ∨ s = 3) (hk : k = 0 ∨ k = 2 ∨ k = 4) (hr : r < 6)
    (h : (r % 3 ≠ 0 ∧ k ≠ 0) ∨ (r % 2 = 1 ∧ s = 3)) : (uW s * uW k) ^ r ≠ 1 := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hs with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | (exfalso; omega)

theorem fin_six : ∀ s, s < 6 → ∀ k, k < 6 → (uW s * uW k) ^ 6 = 1 := by decide +kernel

theorem pow_ne {s k e : ℕ} (hs : s = 0 ∨ s = 3) (hk : k = 0 ∨ k = 2 ∨ k = 4)
    (h : (e % 3 ≠ 0 ∧ k ≠ 0) ∨ (e % 2 = 1 ∧ s = 3)) : (uW s * uW k) ^ e ≠ 1 := by
  have e6 : (uW s * uW k) ^ e = (uW s * uW k) ^ (e % 6) := by
    conv_lhs => rw [← Nat.div_add_mod e 6, pow_add, _root_.pow_mul,
      fin_six s (by omega) k (by omega), one_pow, one_mul]
  rw [e6]
  refine fin_ne s k (e % 6) hs hk (Nat.mod_lt _ (by decide)) ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun h0 => h1 (by omega), h2⟩
  · exact Or.inr ⟨by omega, h2⟩

theorem leg_uW {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) {u : ℤ} (hu : ¬ (l : ℤ) ∣ u) :
    ∃ s, (s = 0 ∨ s = 3) ∧ ((leg l u : ℤ) : ZW) = uW s ∧ (s = 3 ↔ leg l u = -1) := by
  rcases leg_unit hl h3 u hu with h | h
  · exact ⟨0, Or.inl rfl, by rw [h]; rfl, by rw [h]; constructor <;> intro e <;> exact absurd e (by decide)⟩
  · exact ⟨3, Or.inr rfl, by rw [h]; rfl, by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- **`λ_{ℓ,e}(ν) ≠ 1`** for a unit `ν` with `χ_ℓ(ν) ∈ μ₃` and either `χ_ℓ(ν) ≠ 1` (`3 ∤ e`) or
`(Nν/ℓ) = −1` (`e` odd). -/
theorem lamT_ne_one {l e : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) {ν : ZW} (hN : ¬ (l : ℤ) ∣ nW ν)
    (hc : M3 (chiL l ν))
    (h : (e % 3 ≠ 0 ∧ chiL l ν ≠ 1) ∨ (e % 2 = 1 ∧ leg l (nW ν) = -1)) : lamT l e ν ≠ 1 := by
  obtain ⟨s, hs, hsv, hs3⟩ := leg_uW hl h3 hN
  obtain ⟨k, hk, hkv⟩ := hc
  unfold lamT tameF
  rw [hsv, hkv]
  refine pow_ne hs hk ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun e => h2 (by rw [hkv, e]; rfl)⟩
  · exact Or.inr ⟨h1, hs3.2 h2⟩

/-! ## 2. Generic properties of `λ_{ℓ,e}` -/

theorem uz_uW7 : ∀ k, k < 7 → UZ (uW k) := by
  intro k hk
  rcases Nat.lt_or_ge k 6 with h | h
  · exact Or.inr ⟨k, h, rfl⟩
  · exact Or.inl (by rw [show k = 6 by omega]; rfl)

theorem uz_cj {u : ZW} (h : UZ u) : UZ (cjW u) := by
  rcases h with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl rfl
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, by decide, rfl⟩
    · exact Or.inr ⟨5, by decide, rfl⟩
    · exact Or.inr ⟨4, by decide, rfl⟩
    · exact Or.inr ⟨3, by decide, rfl⟩
    · exact Or.inr ⟨2, by decide, rfl⟩
    · exact Or.inr ⟨1, by decide, rfl⟩

theorem uz_pow {u : ZW} (h : UZ u) : ∀ n, UZ (u ^ n)
  | 0 => Or.inr ⟨0, by decide, rfl⟩
  | n + 1 => by rw [pow_succ]; exact uz_mul (uz_pow h n) h

theorem uz_leg {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (u : ℤ) : UZ ((leg l u : ℤ) : ZW) := by
  by_cases hu : (l : ℤ) ∣ u
  · exact Or.inl (by rw [leg_dvd hl hu]; rfl)
  · obtain ⟨s, hs, hv, -⟩ := leg_uW hl h3 hu
    rw [hv]; exact Or.inr ⟨s, by omega, rfl⟩

theorem uz_chiL {l : ℕ} (hl : IsPrime l) (hl3 : l ≠ 3) (z : ZW) : UZ (chiL l z) := by
  unfold chiL
  rcases l_mod3 hl hl3 with h | h
  · rw [if_pos h]
    unfold chiS c3 chi6
    exact uz_mul (uz_pow (uz_uW7 _ (chiK6_lt _ _ _)) 2) (uz_cj (uz_pow (uz_uW7 _ (chiK6_lt _ _ _)) 2))
  · rw [if_neg (by omega), if_pos h]
    unfold chiI
    exact uz_uW7 _ (by unfold chiKI; split_ifs <;> decide)

section Gen

variable {l : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l)
include hl h5

theorem l_ne3 : l ≠ 3 := by omega

theorem tameF_mul (z u : ZW) : tameF l (z * u) = tameF l z * tameF l u := by
  unfold tameF
  rw [nW_mul, leg_mul hl (by omega), chiL_mul hl (l_ne3 hl h5), Int.cast_mul]; ring

theorem tameF_congr {z z' : ZW} (h : WDvd l (z - z')) : tameF l z = tameF l z' := by
  unfold tameF
  rw [leg_congr l (nW_sub_dvd h), chiL_congr hl (l_ne3 hl h5) h]

theorem tameF_dvdN {z : ZW} (h : (l : ℤ) ∣ nW z) : tameF l z = 0 := by
  unfold tameF; rw [leg_dvd hl h]; simp only [Int.cast_zero, zero_mul]

theorem tameF_int {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) : tameF l (n : ZW) = 1 := by
  unfold tameF
  rw [nW_intCast, show n * n = n ^ 2 by ring, leg_sq hl (by omega) n hn, chiL_int hl (l_ne3 hl h5) hn]
  simp only [Int.cast_one, one_mul]

theorem ndvdN_of_ne {z : ZW} (h : tameF l z ≠ 0) : ¬ (l : ℤ) ∣ nW z := fun hd => h (tameF_dvdN hl h5 hd)

end Gen

/-! ## 3. The witnesses -/

theorem chiL_inert {l : ℕ} (hl2 : l % 3 = 2) (z : ZW) : chiL l z = chiI l z := by
  unfold chiL; rw [if_neg (by omega), if_pos hl2]

theorem chiL_split {l : ℕ} (hl1 : l % 3 = 1) (z : ZW) : chiL l z = chiS l (wS l) z := by
  unfold chiL; rw [if_pos hl1]

theorem ndvd_norm_of {l : ℕ} {z : ZW} (h : ¬ WDvd l z) (hl : IsPrime l) (hl2 : l % 3 = 2) :
    ¬ (l : ℤ) ∣ nW z := fun hd => h (inert_dvd_norm hl hl2 hd)

/-- Inert: a unit `ν` with `λ_{ℓ,e}(ν) ≠ 1`. -/
theorem inert_wit {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (hl2 : l % 3 = 2) (he : e % 6 ≠ 0) :
    ∃ ν : ZW, ¬ WDvd l ν ∧ lamT l e ν ≠ 1 := by
  have hm3 : ∀ ν, ¬ WDvd l ν → M3 (chiL l ν) := fun ν hν => by
    rw [chiL_inert hl2]
    obtain ⟨hk, -⟩ := chiKI_spec hl hl2 hν
    exact ⟨_, hk, rfl⟩
  rcases Nat.lt_or_ge 0 (e % 3) with h3 | h3
  · obtain ⟨ν, h1, h2⟩ := inert_chiI_wit hl hl2
    refine ⟨ν, h1, lamT_ne_one hl (by omega) (ndvd_norm_of h1 hl hl2) (hm3 ν h1) (Or.inl ⟨by omega, ?_⟩)⟩
    rw [chiL_inert hl2]; exact h2
  · obtain ⟨ν, h1, h2⟩ := inert_leg_wit hl hl2 (by omega)
    have hN := ndvd_norm_of h1 hl hl2
    have hl' : leg l (nW ν) = -1 := by
      rcases leg_unit hl (by omega) _ hN with h | h
      · exact absurd h h2
      · exact h
    exact ⟨ν, h1, lamT_ne_one hl (by omega) hN (hm3 ν h1) (Or.inr ⟨by omega, hl'⟩)⟩

section Split

variable {l : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (hl1 : l % 3 = 1)
include hl h5 hl1

theorem hwS : (l : ℤ) ∣ wS l ^ 2 + wS l + 1 := wS_spec hl hl1

theorem c3_one' {w : ℤ} (hw : (l : ℤ) ∣ w ^ 2 + w + 1) : c3 l w 1 = 1 := by
  have a := c3_cj hl hl1 hw (t := 1) (fun h => by have := Int.le_of_dvd (by decide) h; omega)
  have b := c3_mul hl hl1 hw 1 1
  rw [Int.mul_one] at b
  calc c3 l w 1 = c3 l w 1 * (c3 l w 1 * cjW (c3 l w 1)) := by rw [a, _root_.mul_one]
    _ = (c3 l w 1 * c3 l w 1) * cjW (c3 l w 1) := by ring
    _ = 1 := by rw [← b, a]

theorem m3_c3 {w : ℤ} (hw : (l : ℤ) ∣ w ^ 2 + w + 1) {t : ℤ} (ht : ¬ (l : ℤ) ∣ t) : M3 (c3 l w t) := by
  unfold c3 chi6; exact m3_sq _ (chi6_unit hl hl1 hw ht)

/-- `ℓ ∣ ρ_w z` and `ℓ ∣ ρ_w̄ z` give `ℓ ∣ z` (`2w + 1` is prime to `ℓ`). -/
theorem wdvd_of_rho {w : ℤ} (hw : (l : ℤ) ∣ w ^ 2 + w + 1) {z : ZW} (h1 : (l : ℤ) ∣ rhoW w z)
    (h2 : (l : ℤ) ∣ rhoW (-1 - w) z) : WDvd l z := by
  have hs : ¬ (l : ℤ) ∣ 2 * w + 1 := fun h => by
    obtain ⟨c, hc⟩ := hw; obtain ⟨d, hd⟩ := h
    have h3 : (l : ℤ) ∣ 3 := ⟨4 * c - d * d * l, by linear_combination 4 * hc - (2 * w + 1 + d * l) * hd⟩
    have := Int.le_of_dvd (by decide) h3; omega
  have him : (l : ℤ) ∣ z.im * (2 * w + 1) := by
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
    exact ⟨a - b, by unfold rhoW at ha hb; linear_combination ha - hb⟩
  rcases zdvd_mul hl _ _ him with hi | hi
  · refine wdvd_iff.mpr ⟨?_, hi⟩
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := hi
    exact ⟨a - b * w, by unfold rhoW at ha; linear_combination ha - w * hb⟩
  · exact absurd hi hs

/-- The value data of `nuS w t` (`ρ_w ν = t`, `ρ_w̄ ν ≡ 1`). -/
theorem nuS_facts {w : ℤ} (hw : (l : ℤ) ∣ w ^ 2 + w + 1) {t : ℤ} (ht : ¬ (l : ℤ) ∣ t) :
    ¬ (l : ℤ) ∣ nW (nuS l w t) ∧ leg l (nW (nuS l w t)) = leg l t ∧
      chiS l w (nuS l w t) = c3 l w t := by
  have hb := nuS_rhob hl1 hw t
  have hN : (l : ℤ) ∣ nW (nuS l w t) - t := by
    obtain ⟨a, ha⟩ := rhoW_norm hw (nuS l w t)
    obtain ⟨b, hb'⟩ := hb
    rw [nuS_rho] at ha
    exact ⟨t * b - a, by linear_combination t * hb' - ha⟩
  refine ⟨fun h => ht (by obtain ⟨a, ha⟩ := h; obtain ⟨b, hb'⟩ := hN; exact ⟨a - b, by linear_combination ha - hb'⟩),
    leg_congr l hN, ?_⟩
  unfold chiS
  rw [nuS_rho, c3_congr hl hl1 hw hb, c3_one' hl h5 hl1 hw]
  show c3 l w t * cjW 1 = c3 l w t
  rw [show cjW 1 = 1 by decide, _root_.mul_one]

/-- Split: the witnesses at both primes above `ℓ`: for `ℓ ∣ ρ_v γ` (`v ∈ {w, w̄}`), a unit `ν ≡ 1` at the
other prime with `λ_{ℓ,e}(ν) ≠ 1`. -/
theorem split_wit_at {e : ℕ} (he : e % 6 ≠ 0) {v : ℤ} (hv : v = wS l ∨ v = -1 - wS l) :
    ∃ ν : ZW, ¬ (l : ℤ) ∣ nW ν ∧ (l : ℤ) ∣ rhoW (-1 - v) ν - 1 ∧ lamT l e ν ≠ 1 := by
  have hw := hwS hl h5 hl1
  have hvw : (l : ℤ) ∣ v ^ 2 + v + 1 := by rcases hv with rfl | rfl; exacts [hw, hw_bar hw]
  -- `chiL ν` in terms of `c₃` at `v`
  have hval : ∀ t : ℤ, ¬ (l : ℤ) ∣ t → chiL l (nuS l v t) = c3 l (wS l) t ∨
      chiL l (nuS l v t) = cjW (c3 l (wS l) t) := fun t ht => by
    rw [chiL_split hl1]
    rcases hv with rfl | rfl
    · exact Or.inl (nuS_facts hl h5 hl1 hw ht).2.2
    · right
      unfold chiS
      have hb := nuS_rhob hl1 hvw t
      rw [show -1 - (-1 - wS l) = wS l by ring] at hb
      rw [c3_congr hl hl1 hw hb, c3_one' hl h5 hl1 hw, nuS_rho, one_mul]
  have hfacts : ∀ t : ℤ, ¬ (l : ℤ) ∣ t → ¬ (l : ℤ) ∣ nW (nuS l v t) ∧ leg l (nW (nuS l v t)) = leg l t :=
    fun t ht => ⟨(nuS_facts hl h5 hl1 hvw ht).1, (nuS_facts hl h5 hl1 hvw ht).2.1⟩
  have hm : ∀ t : ℤ, ¬ (l : ℤ) ∣ t → M3 (chiL l (nuS l v t)) := fun t ht => by
    rcases hval t ht with h | h <;> rw [h]
    · exact m3_c3 hl h5 hl1 hw ht
    · exact m3_cj (m3_c3 hl h5 hl1 hw ht)
  rcases Nat.lt_or_ge 0 (e % 3) with h3 | h3
  · obtain ⟨t, -, ht, hc⟩ := split_c3_wit hl hl1 hw
    obtain ⟨hN, -⟩ := hfacts t ht
    refine ⟨nuS l v t, hN, nuS_rhob hl1 hvw t, lamT_ne_one hl (by omega) hN (hm t ht) (Or.inl ⟨by omega, ?_⟩)⟩
    rcases hval t ht with h | h <;> rw [h]
    · exact hc
    · intro e1; apply hc
      have := congrArg cjW e1
      rwa [show cjW (cjW (c3 l (wS l) t)) = c3 l (wS l) t by
        unfold cjW; refine ZW.ext ?_ ?_ <;> simp only <;> ring, show cjW 1 = 1 by decide] at this
  · obtain ⟨t, -, ht, hc⟩ := split_leg_wit hl (by omega)
    obtain ⟨hN, hleg⟩ := hfacts t ht
    have hl' : leg l (nW (nuS l v t)) = -1 := by
      rw [hleg]
      rcases leg_unit hl (by omega) _ ht with h | h
      · exact absurd h hc
      · exact h
    exact ⟨nuS l v t, hN, nuS_rhob hl1 hvw t, lamT_ne_one hl (by omega) hN (hm t ht) (Or.inr ⟨by omega, hl'⟩)⟩

end Split

/-! ## 4. `λ_{ℓ,e}` is a tame character -/

theorem rho_mul_dvd {l : ℕ} {v : ℤ} (hv : (l : ℤ) ∣ v ^ 2 + v + 1) {a b : ZW}
    (h : (l : ℤ) ∣ rhoW v a ∨ (l : ℤ) ∣ rhoW v b) : (l : ℤ) ∣ rhoW v (a * b) := by
  obtain ⟨c, hc⟩ := rhoW_mul hv a b
  rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨c + d * rhoW v b, by linear_combination hc + rhoW v b * hd⟩
  · exact ⟨c + d * rhoW v a, by linear_combination hc + rhoW v a * hd⟩

theorem rho_sub_one {l : ℕ} {v : ℤ} {ν : ZW} (h : (l : ℤ) ∣ rhoW v ν - 1) : (l : ℤ) ∣ rhoW v (ν - 1) := by
  rw [rhoW_sub, rhoW_one']; exact h

section Gen2

variable {l : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l)
include hl h5

theorem chiL_unit {z : ZW} (hN : ¬ (l : ℤ) ∣ nW z) : chiL l z * cjW (chiL l z) = 1 := by
  rcases l_mod3 hl (l_ne3 hl h5) with h | h
  · rw [chiL_split h]
    have hw := hwS hl h5 h
    have hr : ¬ (l : ℤ) ∣ rhoW (wS l) z * rhoW (-1 - wS l) z := fun hd => hN (by
      obtain ⟨a, ha⟩ := rhoW_norm hw z; obtain ⟨b, hb⟩ := hd
      exact ⟨b - a, by linear_combination hb - ha⟩)
    have h1 : ¬ (l : ℤ) ∣ rhoW (wS l) z := fun hd => hr (Int.dvd_trans hd (Int.dvd_mul_right _ _))
    have h2 : ¬ (l : ℤ) ∣ rhoW (-1 - wS l) z := fun hd => hr (Int.dvd_trans hd (Int.dvd_mul_left _ _))
    have a := c3_cj hl h hw h1
    have b := c3_cj hl h hw h2
    unfold chiS
    rw [cjW_mul, show cjW (cjW (c3 l (wS l) (rhoW (-1 - wS l) z))) = c3 l (wS l) (rhoW (-1 - wS l) z) by
      unfold cjW; refine ZW.ext ?_ ?_ <;> simp only <;> ring]
    calc _ = (c3 l (wS l) (rhoW (wS l) z) * cjW (c3 l (wS l) (rhoW (wS l) z))) *
        (c3 l (wS l) (rhoW (-1 - wS l) z) * cjW (c3 l (wS l) (rhoW (-1 - wS l) z))) := by ring
      _ = 1 := by rw [a, b, _root_.mul_one]
  · rw [chiL_inert h]
    have hz : ¬ WDvd l z := fun hd => hN (by
      obtain ⟨u, rfl⟩ := hd; rw [nW_mul, nW_intCast]; exact ⟨l * nW u, by ring⟩)
    obtain ⟨hk, -⟩ := chiKI_spec hl h hz
    unfold chiI
    exact uW_inv_fin _ (by omega)

theorem tameF_unit {z : ZW} (hN : ¬ (l : ℤ) ∣ nW z) : tameF l z * cjW (tameF l z) = 1 := by
  obtain ⟨s, hs, hsv, -⟩ := leg_uW hl (by omega) hN
  have a := uW_inv_fin s (by omega)
  have b := chiL_unit hl h5 hN
  unfold tameF
  rw [hsv, cjW_mul]
  calc _ = (uW s * cjW (uW s)) * (chiL l z * cjW (chiL l z)) := by ring
    _ = 1 := by rw [a, b, _root_.mul_one]

theorem lamT_zero_dvd {e : ℕ} {g : ZW} (hg : lamT l e g = 0) : (l : ℤ) ∣ nW g := by
  rcases Int.decEq (nW g % l) 0 with h | h
  · exfalso
    have hN : ¬ (l : ℤ) ∣ nW g := fun hd => h (Int.emod_eq_zero_of_dvd hd)
    have u := tameF_unit hl h5 hN
    have : lamT l e g * cjW (tameF l g) ^ e = 1 := by unfold lamT; rw [← mul_pow, u, one_pow]
    rw [hg, MulZeroClass.zero_mul] at this
    exact zw_zero_ne_one this
  · exact Int.dvd_of_emod_eq_zero h

end Gen2

/-- **`λ_{ℓ,e}` is a tame local character** for every prime `ℓ ≥ 5` and `6 ∤ e`. -/
theorem lamT_tame {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) : TameW l (lamT l e) where
  prime := hl
  five := h5
  cong z z' h := by unfold lamT; rw [tameF_congr hl h5 h]
  mul z w := by unfold lamT; rw [tameF_mul hl h5, mul_pow]
  unit z := uz_pow (uz_mul (uz_leg hl (by omega) _) (uz_chiL hl (l_ne3 hl h5) z)) e
  int n hn := by unfold lamT; rw [tameF_int hl h5 hn, one_pow]
  zero := by
    unfold lamT
    rw [tameF_dvdN hl h5 (by show (l : ℤ) ∣ nW 0; exact dvd_zero _)]
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [hk, pow_succ, MulZeroClass.mul_zero]
  inv z hz := by
    refine inv_of_norm hl (ndvdN_of_ne hl h5 fun h0 => hz ?_)
    unfold lamT; rw [h0]
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [hk, pow_succ, MulZeroClass.mul_zero]
  wit g hg := by
    have hN := lamT_zero_dvd hl h5 hg
    rcases l_mod3 hl (l_ne3 hl h5) with h | h
    · have hw := hwS hl h5 h
      have hd : (l : ℤ) ∣ rhoW (wS l) g * rhoW (-1 - wS l) g := by
        obtain ⟨a, ha⟩ := rhoW_norm hw g; obtain ⟨b, hb⟩ := hN
        exact ⟨a + b, by linear_combination ha + hb⟩
      rcases zdvd_mul hl _ _ hd with h1 | h1
      · obtain ⟨ν, hνN, hν1, hνe⟩ := split_wit_at hl h5 h he (v := wS l) (Or.inl rfl)
        obtain ⟨w', hw'⟩ := inv_of_norm hl hνN
        refine ⟨ν, w', hw', wdvd_of_rho hl h5 h hw (rho_mul_dvd hw (Or.inr h1))
          (rho_mul_dvd (hw_bar hw) (Or.inl (rho_sub_one hν1))), hνe⟩
      · obtain ⟨ν, hνN, hν1, hνe⟩ := split_wit_at hl h5 h he (v := -1 - wS l) (Or.inr rfl)
        rw [show -1 - (-1 - wS l) = wS l by ring] at hν1
        obtain ⟨w', hw'⟩ := inv_of_norm hl hνN
        refine ⟨ν, w', hw', wdvd_of_rho hl h5 h hw (rho_mul_dvd hw (Or.inl (rho_sub_one hν1)))
          (rho_mul_dvd (hw_bar hw) (Or.inr h1)), hνe⟩
    · obtain ⟨ν, hν, hνe⟩ := inert_wit hl h5 h he
      obtain ⟨w', hw'⟩ := inv_of_norm hl (ndvd_norm_of hν hl h)
      exact ⟨ν, w', hw', wdvd_mul_left _ (inert_dvd_norm hl h hN), hνe⟩

/-! ## 5. The tame local data -/

/-- **The tame local datum** `(ℓ, 1, ℓ, λ_{ℓ,e}, ℓ)` of the sextic character at `ℓ ∥^e D`. -/
def locT {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) : LocD := tameLoc (lamT_tame hl h5 he)

theorem locT_lam {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) :
    (locT hl h5 he).lam = lamT l e := rfl

theorem locT_qf {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) :
    (locT hl h5 he).q = l ∧ (locT hl h5 he).κ = 1 ∧ (locT hl h5 he).f = (l : ZW) ∧
      (locT hl h5 he).W = (l : ZW) ∧ (locT hl h5 he).ℓ = l := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`τ_ℓ = +f̄_ℓ`** at every tame place, for every exponent. -/
theorem locT_tau {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) :
    (locT hl h5 he).W = cjW (locT hl h5 he).f := tameLoc_tau _

/-- **The local box identity**: `L_ℓ(γ) = ℓ · conj λ_{ℓ,e}(γ)`. -/
theorem locT_box {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (he : e % 6 ≠ 0) (g : ZW) :
    Eqv (dftW (l - 1) (lamT l e) g) (ofW (cjW (lamT l e g)) * ofZ (l : ℤ)) :=
  dftW_tame (lamT_tame hl h5 he) g

/-- For an inert `p`, `λ_{p,2} = χ_p²` (`= conj χ_p` off `p`): the `p`-part of the cube-sum characters. -/
theorem lamT_two {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp3 : p % 3 = 2) (z : ZW) :
    lamT p 2 z = chiI p z ^ 2 := by
  unfold lamT tameF
  rw [chiL_inert hp3, mul_pow]
  rcases Int.decEq (nW z % p) 0 with h | h
  · have hN : ¬ (p : ℤ) ∣ nW z := fun hd => h (Int.emod_eq_zero_of_dvd hd)
    rcases leg_unit hp (by omega) _ hN with e | e <;> rw [e] <;> simp only [Int.cast_one, Int.cast_neg] <;> ring
  · rw [chiI_dvd hp hp3 (inert_dvd_norm hp hp3 (Int.dvd_of_emod_eq_zero h))]; ring

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamT_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamT_tame

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.locT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.locT

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.locT_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.locT_tau

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.locT_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.locT_box

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamT_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamT_two
