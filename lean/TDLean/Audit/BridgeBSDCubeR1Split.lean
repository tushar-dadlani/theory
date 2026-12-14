import TDLean.Audit.BridgeBSDCubeR1Img

/-!
# `x³ + y³ = p`, `p ≡ 1 (mod 3)` split in `ℤ[ω]`: the global factorisation of `x + yω` (classical)

`p = ππ̄`, `π = a + bω` (`a² − ab + b² = p`), `r ∈ ℤ` with `r² + r + 1 ≡ 0` and `a + br ≡ 0 (mod p)`
(the root of `ω` modulo `π`). For a coprime solution `x³ + y³ = p z³`:

* `pi_div`: `p ∣ u + rv` gives `u + vω = π γ` in `ℤ[ω]`;
* `split_core`: if moreover `N(u + vω) = p c³` (and the usual coprimality), `u + vω = π ωʲ δ³`;
* `beta_core`: the inert argument of `BridgeBSDCubeR1Img.beta_class` once `x + y = p m`,
  `N(x + yω) m = z³`;
* **`beta_split`**: `x + yω = (1 − ω)^g ωʲ ρ δ³` with `g < 2`, `j < 3`, and
  `ρ = 1` and `p ∣ x + y`, or `ρ = π`, `p ∣ x + ry`, or `ρ = π̄`, `p ∣ x + (−1 − r) y`; in the last
  two cases `p ∤ x + y` and `3^g (x + y)` is a cube.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Split

open TDLean.Millennium.BSD.CS
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.ZW
open TDLean.Millennium.BSD.CF (zdvd_mul)
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`π ∣ u + vω`** when `p ∣ u + rv`. -/
theorem pi_div {p : ℕ} (hp0 : (p : ℤ) ≠ 0) {a b r u v : ℤ} (hN : a ^ 2 - a * b + b ^ 2 = p)
    (hr : (p : ℤ) ∣ r ^ 2 + r + 1) (hab : (p : ℤ) ∣ a + b * r) (huv : (p : ℤ) ∣ u + r * v) :
    ∃ γ : ZW, (⟨u, v⟩ : ZW) = ⟨a, b⟩ * γ := by
  obtain ⟨e1, he1⟩ := hr
  obtain ⟨e2, he2⟩ := hab
  obtain ⟨e3, he3⟩ := huv
  refine ⟨⟨e3 * (a - b) - v * r * e2 + v * b * e1, v * e2 - b * e3⟩, ?_⟩
  have hpγ : ((p : ℤ) : ZW) * ⟨e3 * (a - b) - v * r * e2 + v * b * e1, v * e2 - b * e3⟩ =
      (⟨u, v⟩ : ZW) * cjW ⟨a, b⟩ := by
    apply ZW.ext
    · simp only [re_mul, im_mul, re_intCast, im_intCast, cjW]
      linear_combination -(a - b) * he3 + v * r * he2 - v * b * he1
    · simp only [re_mul, im_mul, re_intCast, im_intCast, cjW]
      linear_combination -v * he2 + b * he3
  have hπ : (⟨a, b⟩ : ZW) * cjW ⟨a, b⟩ = ((p : ℤ) : ZW) := by
    rw [mul_cjW]; congr 1
  apply zw_cancel_int hp0
  calc ((p : ℤ) : ZW) * ⟨u, v⟩ = ⟨u, v⟩ * (⟨a, b⟩ * cjW ⟨a, b⟩) := by rw [hπ]; ring
    _ = ⟨a, b⟩ * (((p : ℤ) : ZW) * ⟨e3 * (a - b) - v * r * e2 + v * b * e1, v * e2 - b * e3⟩) := by
      rw [hpγ]; ring
    _ = _ := by ring

/-- A common divisor of the coordinates of a factor divides those of the product. -/
theorem cop_of_mul {x y : ℤ} (w γ : ZW) (hc : Cop x y) (h : (⟨x, y⟩ : ZW) = w * γ) :
    Cop γ.re γ.im := by
  set u := γ.re
  set v := γ.im
  have hγ : γ = ⟨u, v⟩ := rfl
  have hd := Int.gcd_eq_gcd_ab u v
  have h1 : ((Int.gcd u v : ℕ) : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have h2 : ((Int.gcd u v : ℕ) : ℤ) ∣ v := Int.gcd_dvd_right _ _
  have hw : WDvd ((Int.gcd u v : ℕ) : ℤ) (⟨x, y⟩ : ZW) := by
    obtain ⟨z, hz⟩ := (wdvd_iff (l := ((Int.gcd u v : ℕ) : ℤ)) (z := ⟨u, v⟩)).mpr ⟨h1, h2⟩
    refine ⟨z * w, ?_⟩
    rw [h, hγ, hz]
    ring
  obtain ⟨hx, hy⟩ := wdvd_iff.mp hw
  have h1' := hc.dvd_one hx hy
  have hg : ((Int.gcd u v : ℕ) : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h1'
  exact ⟨Int.gcdA u v, Int.gcdB u v, by rw [← hg, hd]; ring⟩

/-- **`u + vω = π ωʲ δ³`** when `p ∣ u + rv` and `N(u + vω) = p c³`. -/
theorem split_core {p : ℕ} (hp0 : (p : ℤ) ≠ 0) {a b r u v c : ℤ} (hN : a ^ 2 - a * b + b ^ 2 = p)
    (hr : (p : ℤ) ∣ r ^ 2 + r + 1) (hab : (p : ℤ) ∣ a + b * r) (huv : (p : ℤ) ∣ u + r * v)
    (hc : Cop u v) (h3 : Cop (nW ⟨u, v⟩) 3) (hn : nW ⟨u, v⟩ = p * c ^ 3) (hne : (⟨u, v⟩ : ZW) ≠ 0) :
    ∃ j, j < 3 ∧ ∃ δ : ZW, (⟨u, v⟩ : ZW) = ⟨a, b⟩ * (omW ^ j * δ ^ 3) := by
  obtain ⟨γ, hγ⟩ := pi_div hp0 hN hr hab huv
  have hnγ : nW γ = c ^ 3 := by
    have e := congrArg nW hγ
    rw [nW_mul, hn, show nW ⟨a, b⟩ = a ^ 2 - a * b + b ^ 2 from rfl, hN] at e
    exact (Int.eq_of_mul_eq_mul_left hp0 e).symm
  have cγ : Cop γ.re γ.im := cop_of_mul _ γ hc hγ
  have c3γ : Cop (nW ⟨γ.re, γ.im⟩) 3 :=
    h3.dvd_left ⟨p, by rw [hγ, nW_mul, show nW ⟨a, b⟩ = a ^ 2 - a * b + b ^ 2 from rfl, hN]; ring⟩
  have cc := cop_conj cγ c3γ
  have hγ' : γ = ⟨γ.re, γ.im⟩ := rfl
  rw [← hγ'] at cc
  have hcube : γ * cjW γ = (c : ZW) ^ 3 := by rw [mul_cjW, ← zw_intPow, hnγ]
  have hγ0 : γ ≠ 0 := by rintro rfl; apply hne; rw [hγ, mul_zero]
  obtain ⟨k, hk, d, hd⟩ := zw_cube hcube cc hγ0
  obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
  exact ⟨j, hj, δ, by rw [hγ, hd, hδ]⟩

/-- The inert argument (`BridgeBSDCubeR1Img.beta_class`) given `x + y = p m`, `N m = z³`. -/
theorem beta_core {p : ℕ} {x y z m : ℤ} (hc : Cop x y) (hm : x + y = (p : ℤ) * m)
    (hmX : (x ^ 2 - x * y + y ^ 2) * m = z ^ 3) :
    ∃ j, j < 3 ∧ ∃ δ : ZW, ((⟨x, y⟩ : ZW) = omW ^ j * δ ^ 3 ∨
      (⟨x, y⟩ : ZW) = (1 - omW) * (omW ^ j * δ ^ 3)) := by
  have hne : (⟨x, y⟩ : ZW) ≠ 0 := by
    intro e
    have hx : x = 0 := congrArg ZW.re e
    have hy : y = 0 := congrArg ZW.im e
    obtain ⟨s, t, e'⟩ := hc
    rw [hx, hy, Int.mul_zero, Int.mul_zero, Int.add_zero] at e'
    exact absurd e' (by decide)
  by_cases h3 : (x + y) % 3 = 0
  · obtain ⟨S1, hS1⟩ : ∃ S1, x + y = 3 * S1 := ⟨(x + y) / 3, by omega⟩
    have hx3 : x % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) (Int.dvd_of_emod_eq_zero e)
        ⟨S1 - x / 3, by omega⟩
    have hy3 : y % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) ⟨S1 - y / 3, by omega⟩
        (Int.dvd_of_emod_eq_zero e)
    have hXX : x ^ 2 - x * y + y ^ 2 = 3 * (3 * S1 ^ 2 - x * y) := by
      linear_combination (x + y + 3 * S1) * hS1
    have cX13 : Cop (3 * S1 ^ 2 - x * y) 3 :=
      cop_congr (((cop3CS hx3).symm.mul_right (cop3CS hy3).symm).neg_right.add_mul (S1 ^ 2)).symm
        (by ring) rfl
    have cSX1 : Cop (x + y) (3 * S1 ^ 2 - x * y) :=
      cop_congr (((cop_sum_left hc).mul_right (cop_sum_right hc)).neg_right.add_mul S1) rfl
        (by rw [hS1]; ring)
    rw [hXX] at hmX
    generalize hX1 : 3 * S1 ^ 2 - x * y = X1 at hmX cX13 cSX1
    have cXm : Cop X1 m := cSX1.symm.dvd_right ⟨p, by rw [hm]; ring⟩
    obtain ⟨c, hc3⟩ := int_cube (show X1 * (3 * m) = z ^ 3 by rw [← hmX]; ring)
      (cX13.mul_right cXm)
    have hnβ : nW ⟨x - S1, S1⟩ = X1 := by
      rw [nW_mk, ← hX1]; linear_combination x * hS1
    have cβc : Cop (x - S1) S1 := by
      have h1 : Cop S1 x := ((cop_sum_left hc).dvd_left ⟨3, by rw [hS1]; ring⟩)
      exact cop_congr (h1.add_mul (-1)).symm (by ring) rfl
    have cβ := cop_conj cβc (cop_congr cX13 hnβ.symm rfl)
    have hβ : (⟨x - S1, S1⟩ : ZW) * cjW ⟨x - S1, S1⟩ = (c : ZW) ^ 3 := by
      rw [mul_cjW, ← zw_intPow, ← hc3, hnβ]
    have hfac : (⟨x, y⟩ : ZW) = (1 - omW) * ⟨x - S1, S1⟩ := by
      apply ZW.ext
      · simp only [re_mul, re_sub, im_sub, omW, re_one, im_one]; ring
      · simp only [im_mul, re_sub, im_sub, omW, re_one, im_one]; linear_combination hS1
    have hβ0 : (⟨x - S1, S1⟩ : ZW) ≠ 0 := by
      intro e; apply hne; rw [hfac, e]
      ext <;> simp only [ZW.re_mul, ZW.im_mul, ZW.re_zero, ZW.im_zero, Int.mul_zero,
        Int.sub_zero, Int.add_zero]
    obtain ⟨k, hk, d, hd⟩ := zw_cube hβ cβ hβ0
    obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
    exact ⟨j, hj, δ, Or.inr (by rw [hfac, hd, hδ])⟩
  · have cS3 : Cop (x + y) 3 := cop3CS h3
    have cSX : Cop (x + y) (x ^ 2 - x * y + y ^ 2) :=
      cop_congr ((cS3.mul_right ((cop_sum_left hc).mul_right (cop_sum_right hc))).neg_right.add_mul
        (x + y)) rfl (by ring)
    have cX3 : Cop (x ^ 2 - x * y + y ^ 2) 3 :=
      cop_congr ((cS3.symm.mul_right cS3.symm).add_mul (-(x * y))).symm (by ring) rfl
    generalize hX : x ^ 2 - x * y + y ^ 2 = X at hmX cSX cX3
    have cXm : Cop X m := cSX.symm.dvd_right ⟨p, by rw [hm]; ring⟩
    obtain ⟨c, hc3⟩ := int_cube hmX cXm
    have hα : (⟨x, y⟩ : ZW) * cjW ⟨x, y⟩ = (c : ZW) ^ 3 := by
      rw [mul_cjW, ← zw_intPow, ← hc3, nW_mk, hX]
    have cα := cop_conj hc (cop_congr cX3 (by rw [nW_mk, hX]) rfl)
    obtain ⟨k, hk, d, hd⟩ := zw_cube hα cα hne
    obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
    exact ⟨j, hj, δ, Or.inl (by rw [hd, hδ])⟩

/-- `p ≥ 7` does not divide `1 − r` when `p ∣ r² + r + 1`. -/
theorem not_dvd_one_sub {p : ℕ} (hp7 : 7 ≤ p) {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 + r + 1) :
    ¬ (p : ℤ) ∣ 1 - r := by
  intro h
  have h3 : (p : ℤ) ∣ 3 := by
    have : (3 : ℤ) = (r ^ 2 + r + 1) + (1 - r) * (r + 2) := by ring
    rw [this]; exact dvd_add hr (dvd_mul_of_dvd_left h _)
  have := Int.le_of_dvd (by decide) h3
  omega

/-- **One factor `π`**: `p ∣ x + ry`, `p ∤ x + y` give `x + yω = (1 − ω)^g ωʲ π δ³` and
`3^g (x + y)` a cube. -/
theorem case_rho {p : ℕ} (hp : IsPrime p) (hp7 : 7 ≤ p) {a b r x y z : ℤ}
    (hN : a ^ 2 - a * b + b ^ 2 = p) (hr : (p : ℤ) ∣ r ^ 2 + r + 1) (hab : (p : ℤ) ∣ a + b * r)
    (hc : Cop x y) (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) (hxy : (p : ℤ) ∣ x + r * y)
    (hpd : ¬ (p : ℤ) ∣ x + y) :
    ∃ g j : ℕ, g < 2 ∧ j < 3 ∧ ∃ δ : ZW,
      (⟨x, y⟩ : ZW) = (1 - omW) ^ g * (omW ^ j * ((⟨a, b⟩ : ZW) * δ ^ 3)) ∧
      ∃ c : ℤ, 3 ^ g * (x + y) = c ^ 3 := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hne : (⟨x, y⟩ : ZW) ≠ 0 := by
    intro e
    have hx : x = 0 := congrArg ZW.re e
    have hy : y = 0 := congrArg ZW.im e
    obtain ⟨s, t, e'⟩ := hc
    rw [hx, hy, Int.mul_zero, Int.mul_zero, Int.add_zero] at e'
    exact absurd e' (by decide)
  have hSX : (x + y) * (x ^ 2 - x * y + y ^ 2) = (p : ℤ) * z ^ 3 := by rw [← h]; ring
  have hpN : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
    have : x ^ 2 - x * y + y ^ 2 = (x + r * y) * (x + (-1 - r) * y) + (r ^ 2 + r + 1) * y ^ 2 := by
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_left hr _)
  by_cases h3 : (x + y) % 3 = 0
  · obtain ⟨S1, hS1⟩ : ∃ S1, x + y = 3 * S1 := ⟨(x + y) / 3, by omega⟩
    have hx3 : x % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) (Int.dvd_of_emod_eq_zero e)
        ⟨S1 - x / 3, by omega⟩
    have hy3 : y % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) ⟨S1 - y / 3, by omega⟩
        (Int.dvd_of_emod_eq_zero e)
    have hXX : x ^ 2 - x * y + y ^ 2 = 3 * (3 * S1 ^ 2 - x * y) := by
      linear_combination (x + y + 3 * S1) * hS1
    have cX13 : Cop (3 * S1 ^ 2 - x * y) 3 :=
      cop_congr (((cop3CS hx3).symm.mul_right (cop3CS hy3).symm).neg_right.add_mul (S1 ^ 2)).symm
        (by ring) rfl
    have cSX1 : Cop (x + y) (3 * S1 ^ 2 - x * y) :=
      cop_congr (((cop_sum_left hc).mul_right (cop_sum_right hc)).neg_right.add_mul S1) rfl
        (by rw [hS1]; ring)
    have hnβ : nW ⟨x - S1, S1⟩ = 3 * S1 ^ 2 - x * y := by
      rw [nW_mk]; linear_combination x * hS1
    rw [hXX] at hpN hSX
    have hpX1 : (p : ℤ) ∣ 3 * S1 ^ 2 - x * y := by
      rcases zdvd_mul hp _ _ hpN with h' | h'
      · have := Int.le_of_dvd (by decide) h'; omega
      · exact h'
    obtain ⟨W, hW⟩ := hpX1
    have hzW : W * (9 * S1) = z ^ 3 := by
      rw [hW, hS1] at hSX
      apply Int.eq_of_mul_eq_mul_left hp0
      linear_combination hSX
    have cW3 : Cop W 3 := cX13.dvd_left ⟨p, by rw [hW]; ring⟩
    have cWS : Cop W S1 :=
      (cSX1.symm.dvd_left ⟨p, by rw [hW]; ring⟩).dvd_right ⟨3, by rw [hS1]; ring⟩
    have cW9S : Cop W (9 * S1) :=
      cop_congr ((cW3.mul_right cW3).mul_right cWS) rfl (by ring)
    obtain ⟨c, hc3⟩ := int_cube hzW cW9S
    obtain ⟨c', hc3'⟩ := int_cube (show (9 * S1) * W = z ^ 3 by rw [← hzW]; ring) cW9S.symm
    have cβc : Cop (x - S1) S1 := by
      have h1 : Cop S1 x := ((cop_sum_left hc).dvd_left ⟨3, by rw [hS1]; ring⟩)
      exact cop_congr (h1.add_mul (-1)).symm (by ring) rfl
    have hβr : (p : ℤ) ∣ (x - S1) + r * S1 := by
      have e : (1 - r) * ((x - S1) + r * S1) = (x + r * y) - (r ^ 2 + r + 1) * S1 := by
        have hy : y = 3 * S1 - x := by linear_combination hS1
        rw [hy]; ring
      have hd : (p : ℤ) ∣ (1 - r) * ((x - S1) + r * S1) := by
        rw [e]; exact Int.dvd_sub hxy (dvd_mul_of_dvd_left hr _)
      exact (zdvd_mul hp _ _ hd).resolve_left (not_dvd_one_sub hp7 hr)
    have hfac : (⟨x, y⟩ : ZW) = (1 - omW) * ⟨x - S1, S1⟩ := by
      apply ZW.ext
      · simp only [re_mul, re_sub, im_sub, omW, re_one, im_one]; ring
      · simp only [im_mul, re_sub, im_sub, omW, re_one, im_one]; linear_combination hS1
    have hβ0 : (⟨x - S1, S1⟩ : ZW) ≠ 0 := by
      intro e; apply hne; rw [hfac, e]
      ext <;> simp only [ZW.re_mul, ZW.im_mul, ZW.re_zero, ZW.im_zero, Int.mul_zero,
        Int.sub_zero, Int.add_zero]
    obtain ⟨j, hj, δ, hδ⟩ := split_core hp0 hN hr hab hβr cβc (cop_congr cX13 hnβ.symm rfl)
      (by rw [hnβ, hW, hc3]) hβ0
    exact ⟨1, j, by decide, hj, δ, by rw [hfac, hδ]; ring, c', by rw [← hc3', hS1]; ring⟩
  · have cS3 : Cop (x + y) 3 := cop3CS h3
    have cSX : Cop (x + y) (x ^ 2 - x * y + y ^ 2) :=
      cop_congr ((cS3.mul_right ((cop_sum_left hc).mul_right (cop_sum_right hc))).neg_right.add_mul
        (x + y)) rfl (by ring)
    have cX3 : Cop (x ^ 2 - x * y + y ^ 2) 3 :=
      cop_congr ((cS3.symm.mul_right cS3.symm).add_mul (-(x * y))).symm (by ring) rfl
    obtain ⟨W, hW⟩ := hpN
    have hzW : W * (x + y) = z ^ 3 := by
      rw [hW] at hSX
      apply Int.eq_of_mul_eq_mul_left hp0
      linear_combination hSX
    have cSW : Cop (x + y) W := cSX.dvd_right ⟨p, by rw [hW]; ring⟩
    obtain ⟨c, hc3⟩ := int_cube hzW cSW.symm
    obtain ⟨c', hc3'⟩ := int_cube (show (x + y) * W = z ^ 3 by rw [← hzW]; ring) cSW
    obtain ⟨j, hj, δ, hδ⟩ := split_core hp0 hN hr hab hxy hc
      (cop_congr cX3 (by rw [nW_mk]) rfl) (by rw [nW_mk, hW, hc3]) hne
    exact ⟨0, j, by decide, hj, δ, by rw [hδ]; ring, c', by rw [← hc3']; ring⟩

/-- **The global factorisation of `x + yω`** for a coprime solution of `x³ + y³ = p z³`,
`p ≥ 7` prime, `p = ππ̄`. -/
theorem beta_split {p : ℕ} (hp : IsPrime p) (hp7 : 7 ≤ p) {a b r x y z : ℤ}
    (hN : a ^ 2 - a * b + b ^ 2 = p) (hr : (p : ℤ) ∣ r ^ 2 + r + 1) (hab : (p : ℤ) ∣ a + b * r)
    (hc : Cop x y) (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) :
    ∃ g j : ℕ, g < 2 ∧ j < 3 ∧ ∃ ρ δ : ZW,
      (⟨x, y⟩ : ZW) = (1 - omW) ^ g * (omW ^ j * (ρ * δ ^ 3)) ∧
      ((ρ = 1 ∧ (p : ℤ) ∣ x + y) ∨
        (ρ = ⟨a, b⟩ ∧ (p : ℤ) ∣ x + r * y ∧ ¬ (p : ℤ) ∣ x + y ∧ ∃ c : ℤ, 3 ^ g * (x + y) = c ^ 3) ∨
        (ρ = ⟨a - b, -b⟩ ∧ (p : ℤ) ∣ x + (-1 - r) * y ∧ ¬ (p : ℤ) ∣ x + y ∧
          ∃ c : ℤ, 3 ^ g * (x + y) = c ^ 3)) := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hSX : (x + y) * (x ^ 2 - x * y + y ^ 2) = (p : ℤ) * z ^ 3 := by rw [← h]; ring
  by_cases hpd : (p : ℤ) ∣ x + y
  · obtain ⟨m, hm⟩ := hpd
    have hmX : (x ^ 2 - x * y + y ^ 2) * m = z ^ 3 := by
      apply Int.eq_of_mul_eq_mul_left hp0
      rw [← hSX, hm]; ring
    obtain ⟨j, hj, δ, hδ | hδ⟩ := beta_core hc hm hmX
    · exact ⟨0, j, by decide, hj, 1, δ, by rw [hδ]; ring, Or.inl ⟨rfl, ⟨m, hm⟩⟩⟩
    · exact ⟨1, j, by decide, hj, 1, δ, by rw [hδ]; ring, Or.inl ⟨rfl, ⟨m, hm⟩⟩⟩
  · have hpN : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 :=
      (zdvd_mul hp _ _ ⟨z ^ 3, hSX⟩).resolve_left hpd
    have hprod : (p : ℤ) ∣ (x + r * y) * (x + (-1 - r) * y) := by
      have : (x + r * y) * (x + (-1 - r) * y) =
          (x ^ 2 - x * y + y ^ 2) - (r ^ 2 + r + 1) * y ^ 2 := by ring
      rw [this]; exact Int.dvd_sub hpN (dvd_mul_of_dvd_left hr _)
    rcases zdvd_mul hp _ _ hprod with h1 | h2
    · obtain ⟨g, j, hg, hj, δ, hδ, c, hc3⟩ := case_rho hp hp7 hN hr hab hc h h1 hpd
      exact ⟨g, j, hg, hj, _, δ, hδ, Or.inr (Or.inl ⟨rfl, h1, hpd, c, hc3⟩)⟩
    · have hN' : (a - b) ^ 2 - (a - b) * (-b) + (-b) ^ 2 = p := by rw [← hN]; ring
      have hr' : (p : ℤ) ∣ (-1 - r) ^ 2 + (-1 - r) + 1 := by
        have : (-1 - r) ^ 2 + (-1 - r) + 1 = r ^ 2 + r + 1 := by ring
        rw [this]; exact hr
      have hab' : (p : ℤ) ∣ (a - b) + (-b) * (-1 - r) := by
        have : (a - b) + (-b) * (-1 - r) = a + b * r := by ring
        rw [this]; exact hab
      obtain ⟨g, j, hg, hj, δ, hδ, c, hc3⟩ := case_rho hp hp7 hN' hr' hab' hc h h2 hpd
      exact ⟨g, j, hg, hj, _, δ, hδ, Or.inr (Or.inr ⟨rfl, h2, hpd, c, hc3⟩)⟩

end TDLean.Audit.BridgeBSDCubeR1Split

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Split.beta_split' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Split.beta_split
