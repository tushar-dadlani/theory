import TDLean.Millennium.BSDCubeSPL

/-!
# Sylvester–Pépin–Lucas for `x³ + y³ = p² z³`, primes `p ≡ 2, 5 (mod 9)`, choice-free

The descent of `BSDCubeSPL` with `p` replaced by `p²` (`docs/cube_family_probe.md` §5.1). For a primitive solution
put `S = x + y`, `X = x² − xy + y²`, so `S X = p² z³`. Fermat gives `p ∤ X`, so `p² ∣ S` (`pre_CSSq`).

* `3 ∤ S` (`case1Sq`): `S = p² a³`, `3 ∤ a`, and `p² a³ ≡ ±p² ≡ ±4, ±7 (mod 9)` is never `F(u, v) ≡ 0, ±1`
  (`killFSq`); the third unit class gives three pairwise coprime factors with product `p² a³`, exactly one of
  which carries `p²` (`sq_dvd_of`), so the descent stays inside `x³ + y³ = p² z³` (`tri_descSq`).
* `3 ∣ S` (`case2Sq`): `S₁ = 3p² a³`, and `3p² a³ ≡ 0, ±12, ∓6 (mod 27)` is never `G(u, v) ≡ ±3` (`killGSq`).

Results:

* **`spl_primSq`**: coprime `x, y` with `x³ + y³ = p² z³`, `z ≠ 0`, have `x = y`;
* **`spl_intSq`**: for `p ≠ 2`, `x³ + y³ = p² z³` forces `z = 0`;
* **`curve_pointsSq`**: `Y²Z = X³ − 432p⁴Z³` has no integer point with `Z ≠ 0`
  (`x = 36p²Z + Y`, `y = 36p²Z − Y`, `z = 6X`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX
open TDLean.Millennium.BSD.SX.ZW
open TDLean.Millennium.BSD.CF (zdvd_mul)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Local obstructions for `q ≡ 4, 7 (mod 9)` -/

theorem tabFSq : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → ∀ k : ℕ, k < 3 → k ≠ 0 →
    (FCS (i : ℤ) (j : ℤ) - 4 * (k : ℤ) ^ 3) % 9 ≠ 0 ∧
      (FCS (i : ℤ) (j : ℤ) - 7 * (k : ℤ) ^ 3) % 9 ≠ 0 := by decide +kernel

theorem tabGSq : ∀ i : ℕ, i < 9 → ∀ j : ℕ, j < 9 → ∀ k : ℕ, k < 3 → i % 3 + j % 3 ≠ 0 →
    (GCS (i : ℤ) (j : ℤ) - 3 * 4 * (k : ℤ) ^ 3) % 27 ≠ 0 ∧
      (GCS (i : ℤ) (j : ℤ) - 3 * 7 * (k : ℤ) ^ 3) % 27 ≠ 0 := by decide +kernel

/-- **`F(u, v) ≢ q a³ (mod 9)`** for `q ≡ 4, 7 (mod 9)`, `3 ∤ a`. -/
theorem killFSq {q : ℤ} (hq : q % 9 = 4 ∨ q % 9 = 7) (u v a : ℤ) (ha : a % 3 ≠ 0) :
    FCS u v ≠ q * a ^ 3 := by
  intro h
  obtain ⟨i, hi, U, rfl⟩ := red3 u
  obtain ⟨j, hj, V, rfl⟩ := red3 v
  obtain ⟨k, hk, A, rfl⟩ := red3 a
  have hk0 : k ≠ 0 := by
    intro e; subst e; apply ha; omega
  have hqd : q = 9 * (q / 9) + q % 9 := by omega
  generalize q % 9 = r at hq hqd
  generalize q / 9 = Q at hqd
  subst hqd
  have hE : FCS (i : ℤ) (j : ℤ) - r * (k : ℤ) ^ 3 = 9 * -((-1) * Q * (k : ℤ) ^ 3
      + (-1) * A * (k : ℤ) ^ 2 * r + (-9) * A * Q * (k : ℤ) ^ 2 + (-3) * A ^ 2 * (k : ℤ) * r
      + (-27) * A ^ 2 * Q * (k : ℤ) + (-3) * A ^ 3 * r + (-27) * A ^ 3 * Q + (1) * V * (j : ℤ) ^ 2
      + (-4) * V * (i : ℤ) * (j : ℤ) + (1) * V * (i : ℤ) ^ 2 + (3) * V ^ 2 * (j : ℤ)
      + (-6) * V ^ 2 * (i : ℤ) + (3) * V ^ 3 + (-2) * U * (j : ℤ) ^ 2 + (2) * U * (i : ℤ) * (j : ℤ)
      + (1) * U * (i : ℤ) ^ 2 + (-12) * U * V * (j : ℤ) + (6) * U * V * (i : ℤ) + (-18) * U * V ^ 2
      + (3) * U ^ 2 * (j : ℤ) + (3) * U ^ 2 * (i : ℤ) + (9) * U ^ 2 * V + (3) * U ^ 3) := by
    unfold FCS at h ⊢; linear_combination h
  have hm : (FCS (i : ℤ) (j : ℤ) - r * (k : ℤ) ^ 3) % 9 = 0 := by
    rw [hE]; exact Int.mul_emod_right _ _
  rcases hq with rfl | rfl
  · exact (tabFSq i hi j hj k hk hk0).1 hm
  · exact (tabFSq i hi j hj k hk hk0).2 hm

/-- **`G(u, v) ≢ 3q a³ (mod 27)`** for coprime `u, v` and `q ≡ 4, 7 (mod 9)`. -/
theorem killGSq {q : ℤ} (hq : q % 9 = 4 ∨ q % 9 = 7) {u v : ℤ} (hc : Cop u v) (a : ℤ) :
    GCS u v ≠ 3 * q * a ^ 3 := by
  intro h
  obtain ⟨i, hi, U, rfl⟩ := red9 u
  obtain ⟨j, hj, V, rfl⟩ := red9 v
  obtain ⟨k, hk, A, rfl⟩ := red3 a
  have hij : i % 3 + j % 3 ≠ 0 := by
    intro e
    have hi3 : i % 3 = 0 := by omega
    have hj3 : j % 3 = 0 := by omega
    exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) ⟨3 * U + (i / 3 : ℕ), by omega⟩
      ⟨3 * V + (j / 3 : ℕ), by omega⟩
  have hqd : q = 9 * (q / 9) + q % 9 := by omega
  generalize q % 9 = r at hq hqd
  generalize q / 9 = Q at hqd
  subst hqd
  have hE : GCS (i : ℤ) (j : ℤ) - 3 * r * (k : ℤ) ^ 3 = 27 * -((-1) * Q * (k : ℤ) ^ 3
      + (-1) * A * (k : ℤ) ^ 2 * r + (-9) * A * Q * (k : ℤ) ^ 2 + (-3) * A ^ 2 * (k : ℤ) * r
      + (-27) * A ^ 2 * Q * (k : ℤ) + (-3) * A ^ 3 * r + (-27) * A ^ 3 * Q + (1) * V * (j : ℤ) ^ 2
      + (-1) * V * (i : ℤ) ^ 2 + (9) * V ^ 2 * (j : ℤ) + (27) * V ^ 3 + (-2) * U * (i : ℤ) * (j : ℤ)
      + (1) * U * (i : ℤ) ^ 2 + (-18) * U * V * (i : ℤ) + (-9) * U ^ 2 * (j : ℤ)
      + (9) * U ^ 2 * (i : ℤ) + (-81) * U ^ 2 * V + (27) * U ^ 3) := by
    unfold GCS at h ⊢; linear_combination h
  have hm : (GCS (i : ℤ) (j : ℤ) - 3 * r * (k : ℤ) ^ 3) % 27 = 0 := by
    rw [hE]; exact Int.mul_emod_right _ _
  rcases hq with rfl | rfl
  · exact (tabGSq i hi j hj k hk hij).1 hm
  · exact (tabGSq i hi j hj k hk hij).2 hm

/-- `p² ≡ 4, 7 (mod 9)` for `p ≡ 2, 5 (mod 9)`. -/
theorem mod9Sq {p : ℕ} (h9 : p % 9 = 2 ∨ p % 9 = 5) : ((p : ℤ) ^ 2) % 9 = 4 ∨ ((p : ℤ) ^ 2) % 9 = 7 := by
  rcases h9 with h | h
  · left
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 2 := ⟨(p : ℤ) / 9, by omega⟩
    rw [hq, show (9 * q + 2) ^ 2 = 9 * (9 * q ^ 2 + 4 * q) + 4 by ring]
    generalize 9 * q ^ 2 + 4 * q = Q
    omega
  · right
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 5 := ⟨(p : ℤ) / 9, by omega⟩
    rw [hq, show (9 * q + 5) ^ 2 = 9 * (9 * q ^ 2 + 10 * q + 2) + 7 by ring]
    generalize 9 * q ^ 2 + 10 * q + 2 = Q
    omega

/-! ## 2. Three coprime summands with product `p² a³` -/

/-- If `p ∣ A`, `(A, X) = 1` and `A X = p² a³`, then `p² ∣ A`. -/
theorem sq_dvd_of {p : ℕ} (hp : IsPrime p) {A X a : ℤ} (hc : Cop A X) (hm : A * X = (p : ℤ) ^ 2 * a ^ 3)
    (hpA : (p : ℤ) ∣ A) : (p : ℤ) ^ 2 ∣ A := by
  obtain ⟨A', rfl⟩ := hpA
  have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  have h1 : A' * X = (p : ℤ) * a ^ 3 := Int.eq_of_mul_eq_mul_left hp0 (by rw [← mul_assoc, hm]; ring)
  have hX : ¬ (p : ℤ) ∣ X := fun hX => not_cop_dvd hc (by have := hp.1; omega) ⟨A', rfl⟩ hX
  have hA' : (p : ℤ) ∣ A' := (zdvd_mul hp _ _ ⟨a ^ 3, h1⟩).resolve_right hX
  obtain ⟨A'', rfl⟩ := hA'
  exact ⟨A'', by ring⟩

theorem tri_descASq {p : ℕ} (hp : IsPrime p) {A B C a : ℤ} (hs : A + B + C = 0)
    (hpA : (p : ℤ) ^ 2 ∣ A) (hm : A * B * C = (p : ℤ) ^ 2 * a ^ 3) (hAB : Cop A B) (hBC : Cop B C)
    (hAC : Cop A C) (ha : a ≠ 0) :
    ∃ r s t : ℤ, Cop s t ∧ s ^ 3 + t ^ 3 = (p : ℤ) ^ 2 * r ^ 3 ∧ r ≠ 0 ∧
      (r ^ 3).natAbs ≤ (a ^ 3).natAbs ∧ (s = t → B = C) := by
  obtain ⟨A', rfl⟩ := hpA
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by
    have : (p : ℤ) ≠ 0 := by have := hp.1; omega
    rw [sq]; exact Int.mul_ne_zero this this
  have hm' : A' * (B * C) = a ^ 3 := Int.eq_of_mul_eq_mul_left hp0 (by rw [← hm]; ring)
  have cA'B : Cop A' B := hAB.dvd_left ⟨(p : ℤ) ^ 2, by ring⟩
  have cA'C : Cop A' C := hAC.dvd_left ⟨(p : ℤ) ^ 2, by ring⟩
  obtain ⟨r, hr⟩ := int_cube hm' (cA'B.mul_right cA'C)
  obtain ⟨s', hs'⟩ := int_cube (show B * (A' * C) = a ^ 3 by rw [← hm']; ring)
    (cA'B.symm.mul_right hBC)
  obtain ⟨t', ht'⟩ := int_cube (show C * (A' * B) = a ^ 3 by rw [← hm']; ring)
    (cA'C.symm.mul_right hBC.symm)
  refine ⟨r, -s', -t', ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Cop s' C := hBC.dvd_left ⟨s' ^ 2, by rw [hs']; ring⟩
    exact (h1.dvd_right ⟨t' ^ 2, by rw [ht']; ring⟩).neg_left.neg_right
  · linear_combination (-1 : ℤ) * hs + (p : ℤ) ^ 2 * hr + hs' + ht'
  · intro hr0
    rw [hr0] at hr
    apply cube_ne_zeroCS ha
    rw [← hm', hr]; ring
  · have hd : (r ^ 3).natAbs ∣ (a ^ 3).natAbs :=
      Int.natAbs_dvd_natAbs.mpr ⟨B * C, by rw [← hm', hr]⟩
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (cube_ne_zeroCS ha)) hd
  · intro e
    have : s' = t' := by omega
    rw [hs', ht', this]

/-- **Three pairwise coprime integers with sum `0` and product `p² a³`** give a solution of
`s³ + t³ = p² r³` with `|r³| ≤ |a³|`. -/
theorem tri_descSq {p : ℕ} (hp : IsPrime p) {A B C a : ℤ} (hs : A + B + C = 0)
    (hm : A * B * C = (p : ℤ) ^ 2 * a ^ 3) (hAB : Cop A B) (hBC : Cop B C) (hAC : Cop A C)
    (ha : a ≠ 0) :
    ∃ r s t : ℤ, Cop s t ∧ s ^ 3 + t ^ 3 = (p : ℤ) ^ 2 * r ^ 3 ∧ r ≠ 0 ∧
      (r ^ 3).natAbs ≤ (a ^ 3).natAbs ∧ (s = t → A = B ∨ B = C ∨ A = C) := by
  have hpd : (p : ℤ) ∣ A * B * C := ⟨p * a ^ 3, by rw [hm]; ring⟩
  rcases zdvd_mul hp _ _ hpd with h1 | hC
  · rcases zdvd_mul hp _ _ h1 with hA | hB
    · have hA2 := sq_dvd_of hp (hAB.mul_right hAC) (by rw [← hm]; ring) hA
      obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descASq hp hs hA2 hm hAB hBC hAC ha
      exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inr (Or.inl (h5 e))⟩
    · have hB2 := sq_dvd_of hp (hBC.mul_right hAB.symm) (by rw [← hm]; ring) hB
      obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descASq hp (by linear_combination hs) hB2
        (by linear_combination hm) hBC hAC.symm hAB.symm ha
      exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inr (Or.inr (h5 e).symm)⟩
  · have hC2 := sq_dvd_of hp (hAC.symm.mul_right hBC.symm) (by rw [← hm]; ring) hC
    obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descASq hp (by linear_combination hs) hC2
      (by linear_combination hm) hAC.symm hAB hBC.symm ha
    exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inl (h5 e)⟩

/-! ## 3. The descent step -/

/-- The outcome of one descent step for `x³ + y³ = p² z³`. -/
def DescOutSq (p : ℕ) (x y z : ℤ) : Prop :=
  x = y ∨ ∃ x' y' z' : ℤ, Cop x' y' ∧ x' ^ 3 + y' ^ 3 = (p : ℤ) ^ 2 * z' ^ 3 ∧ z' ≠ 0 ∧
    (z' ^ 3).natAbs < (z ^ 3).natAbs ∧ (x' = y' → x = y)

/-- **`p² ∣ x + y`** for a primitive solution of `x³ + y³ = p² z³`, `p ≡ 2 (mod 3)`. -/
theorem pre_CSSq {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3) :
    ∃ m : ℤ, x + y = (p : ℤ) ^ 2 * m ∧ (x ^ 2 - x * y + y ^ 2) * m = z ^ 3 := by
  have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  have hSX : (x + y) * (x ^ 2 - x * y + y ^ 2) = (p : ℤ) * ((p : ℤ) * z ^ 3) := by rw [← mul_assoc, ← sq, ← h]; ring
  have hN := not_dvd_normCS hp hp3 hc
  obtain ⟨m1, hm1⟩ := (zdvd_mul hp _ _ ⟨(p : ℤ) * z ^ 3, hSX⟩).resolve_right hN
  have h1 : m1 * (x ^ 2 - x * y + y ^ 2) = (p : ℤ) * z ^ 3 :=
    Int.eq_of_mul_eq_mul_left hp0 (by rw [← hSX, hm1]; ring)
  obtain ⟨m, hm⟩ := (zdvd_mul hp _ _ ⟨z ^ 3, h1⟩).resolve_right hN
  refine ⟨m, by rw [hm1, hm]; ring, ?_⟩
  exact Int.eq_of_mul_eq_mul_left hp0 (by rw [← h1, hm]; ring)

theorem p_not_unitSq {p : ℕ} (hp : IsPrime p) {z : ℤ}
    (h : (p : ℤ) ^ 2 * z ^ 3 = 1 ∨ (p : ℤ) ^ 2 * z ^ 3 = -1) : False := by
  rcases h with h | h
  · exact prime_not_dvd_one hp ⟨(p : ℤ) * z ^ 3, by rw [← h]; ring⟩
  · exact prime_not_dvd_one hp ⟨-((p : ℤ) * z ^ 3), by linear_combination h⟩

/-- **Case `3 ∤ x + y`.** -/
theorem case1Sq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3) (hz : z ≠ 0) (h3 : (x + y) % 3 ≠ 0) :
    DescOutSq p x y z := by
  unfold DescOutSq
  have hp3 : p % 3 = 2 := by omega
  obtain ⟨m, hm, hmX⟩ := pre_CSSq hp hp3 hc h
  have cS3 : Cop (x + y) 3 := cop3CS h3
  have cSX : Cop (x + y) (x ^ 2 - x * y + y ^ 2) :=
    cop_congr ((cS3.mul_right ((cop_sum_left hc).mul_right (cop_sum_right hc))).neg_right.add_mul
      (x + y)) rfl (by ring)
  have cX3 : Cop (x ^ 2 - x * y + y ^ 2) 3 :=
    cop_congr ((cS3.symm.mul_right cS3.symm).add_mul (-(x * y))).symm (by ring) rfl
  generalize hX : x ^ 2 - x * y + y ^ 2 = X at hmX cSX cX3
  have cXm : Cop X m := cSX.symm.dvd_right ⟨(p : ℤ) ^ 2, by rw [hm]; ring⟩
  obtain ⟨c, hc3⟩ := int_cube hmX cXm
  obtain ⟨a, ha3⟩ := int_cube (show m * X = z ^ 3 by rw [← hmX]; ring) cXm.symm
  have hSa : x + y = (p : ℤ) ^ 2 * a ^ 3 := by rw [hm, ha3]
  have hza : z ^ 3 = X * a ^ 3 := by rw [← hmX, ha3]
  have ha0 : a ≠ 0 := by
    intro e; apply hz; apply cube_eq_zeroCS; rw [hza, e]; ring
  have hX0 : X ≠ 0 := by
    intro e; apply hz; apply cube_eq_zeroCS; rw [hza, e]; ring
  have h3a : a % 3 ≠ 0 := by
    intro e
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero e
    apply h3
    have : x + y = 3 * (9 * (p : ℤ) ^ 2 * a' ^ 3) := by rw [hSa]; ring
    rw [this]; exact Int.mul_emod_right _ _
  have hXnn : 0 ≤ X := by rw [← hX, ← nW_mk]; exact nW_nonneg _
  by_cases hX1 : X = 1
  · -- `x + yω` is a unit
    left
    have hn : nW ⟨x, y⟩ = 1 := by rw [nW_mk, hX, hX1]
    obtain ⟨k, hk, hu⟩ := unit_of_norm_one hn
    have hx := congrArg ZW.re hu
    have hy := congrArg ZW.im hu
    rcases k with _ | _ | _ | _ | _ | _ | k
    · exfalso; change x = 1 at hx; change y = 0 at hy
      rw [hx, hy] at h; exact p_not_unitSq hp (Or.inl (by rw [← h]; ring))
    · change x = 1 at hx; change y = 1 at hy; rw [hx, hy]
    · exfalso; change x = 0 at hx; change y = 1 at hy
      rw [hx, hy] at h; exact p_not_unitSq hp (Or.inl (by rw [← h]; ring))
    · exfalso; change x = -1 at hx; change y = 0 at hy
      rw [hx, hy] at h; exact p_not_unitSq hp (Or.inr (by rw [← h]; ring))
    · change x = -1 at hx; change y = -1 at hy; rw [hx, hy]
    · exfalso; change x = 0 at hx; change y = -1 at hy
      rw [hx, hy] at h; exact p_not_unitSq hp (Or.inr (by rw [← h]; ring))
    · exact absurd hk (by omega)
  have hX2 : 2 ≤ X.natAbs := by omega
  have hα : (⟨x, y⟩ : ZW) * cjW ⟨x, y⟩ = (c : ZW) ^ 3 := by
    rw [mul_cjW, ← zw_intPow, ← hc3, nW_mk, hX]
  have cα := cop_conj hc (cop_congr cX3 (by rw [nW_mk, hX]) rfl)
  have hα0 : (⟨x, y⟩ : ZW) ≠ 0 := zw_ne_zero_of_nW (by rw [nW_mk, hX]; exact hX0)
  obtain ⟨k, hk, d, hd⟩ := zw_cube hα cα hα0
  obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
  rw [hδ] at hd
  obtain ⟨u, v⟩ := δ
  have cuv : Cop u v := cop_of_cube _ hc hd
  rw [cube_fCS] at hd
  have hq := mod9Sq h9
  rcases lt3_cases j hj with rfl | rfl | rfl
  · exfalso
    rw [pow_zero, one_mul] at hd
    have hx : x = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 := congrArg ZW.re hd
    have hy : y = 3 * u ^ 2 * v - 3 * u * v ^ 2 := congrArg ZW.im hd
    exact killFSq hq u v a h3a (by rw [← hSa, hx, hy]; unfold FCS; ring)
  · exfalso
    rw [pow_one, om_mulCS] at hd
    have hx : x = -(3 * u ^ 2 * v - 3 * u * v ^ 2) := congrArg ZW.re hd
    have hy : y = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 - (3 * u ^ 2 * v - 3 * u * v ^ 2) :=
      congrArg ZW.im hd
    exact killFSq hq v u a h3a (by rw [← hSa, hx, hy]; unfold FCS; ring)
  · rw [om2_mulCS] at hd
    have hx : x = 3 * u ^ 2 * v - 3 * u * v ^ 2 - (u ^ 3 + v ^ 3 - 3 * u * v ^ 2) :=
      congrArg ZW.re hd
    have hy : y = -(u ^ 3 + v ^ 3 - 3 * u * v ^ 2) := congrArg ZW.im hd
    have hABC : (u + v) * (v - 2 * u) * (u - 2 * v) = (p : ℤ) ^ 2 * a ^ 3 := by
      rw [← hSa, hx, hy]; ring
    have c3 : Cop ((u + v) * (v - 2 * u) * (u - 2 * v)) 3 :=
      cop_congr cS3 (by rw [hx, hy]; ring) rfl
    have cA3 : Cop (u + v) 3 := c3.dvd_left ⟨(v - 2 * u) * (u - 2 * v), by ring⟩
    have cB3 : Cop (v - 2 * u) 3 := c3.dvd_left ⟨(u + v) * (u - 2 * v), by ring⟩
    have cAB : Cop (u + v) (v - 2 * u) :=
      cop_of_three cuv cA3 ⟨1, -1, by ring⟩ ⟨2, 1, by ring⟩
    have cBC : Cop (v - 2 * u) (u - 2 * v) :=
      cop_of_three cuv cB3 ⟨-2, -1, by ring⟩ ⟨-1, -2, by ring⟩
    have cAC : Cop (u + v) (u - 2 * v) :=
      cop_of_three cuv cA3 ⟨2, 1, by ring⟩ ⟨1, -1, by ring⟩
    obtain ⟨r, s, t, cst, hst, hr0, hrle, himp⟩ :=
      tri_descSq hp (by ring) hABC cAB cBC cAC ha0
    right
    refine ⟨s, t, r, cst, hst, hr0, ?_, ?_⟩
    · rw [hza]
      exact Nat.lt_of_le_of_lt hrle (lt_mul_natAbs hX2 (cube_ne_zeroCS ha0))
    · intro e
      have hxy : x - y = 3 * u * v * (u - v) := by rw [hx, hy]; ring
      rcases himp e with e1 | e1 | e1
      · have hu0 : u = 0 := by omega
        rw [hu0] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega
      · have huv : u = v := by omega
        rw [huv] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega
      · have hv0 : v = 0 := by omega
        rw [hv0] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega

/-- **Case `3 ∣ x + y`.** -/
theorem case2Sq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3) (hz : z ≠ 0) (h3 : (x + y) % 3 = 0) :
    DescOutSq p x y z := by
  unfold DescOutSq
  have hp3 : p % 3 = 2 := by omega
  obtain ⟨m, hm, hmX⟩ := pre_CSSq hp hp3 hc h
  obtain ⟨S1, hS1⟩ : ∃ S1, x + y = 3 * S1 := ⟨(x + y) / 3, by omega⟩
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
  have n3X1 : ¬ (3 : ℤ) ∣ X1 := fun hd => not_cop_dvd cX13 (by decide) hd (dvd_refl 3)
  obtain ⟨z1, rfl⟩ : (3 : ℤ) ∣ z := three_dvd_cube ⟨X1 * m, by rw [← hmX]; ring⟩
  have h1 : X1 * m = 3 * (3 * z1 ^ 3) := by
    have : 3 * (X1 * m) = 3 * (3 * (3 * z1 ^ 3)) := by rw [← mul_assoc, hmX]; ring
    exact Int.eq_of_mul_eq_mul_left (by decide) this
  obtain ⟨m', rfl⟩ : (3 : ℤ) ∣ m :=
    (three_dvd_mul ⟨3 * z1 ^ 3, h1⟩).resolve_left n3X1
  have h2 : X1 * m' = 3 * z1 ^ 3 :=
    Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by rw [← h1]; ring)
  obtain ⟨m1, rfl⟩ : (3 : ℤ) ∣ m' :=
    (three_dvd_mul ⟨z1 ^ 3, h2⟩).resolve_left n3X1
  have h4 : X1 * m1 = z1 ^ 3 :=
    Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by rw [← h2]; ring)
  have cXm : Cop X1 m1 := cSX1.symm.dvd_right ⟨(p : ℤ) ^ 2 * 9, by rw [hm]; ring⟩
  obtain ⟨c, hc3⟩ := int_cube h4 cXm
  obtain ⟨a, ha3⟩ := int_cube (show m1 * X1 = z1 ^ 3 by rw [← h4]; ring) cXm.symm
  have hS1a : S1 = 3 * (p : ℤ) ^ 2 * a ^ 3 :=
    Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by rw [← hS1, hm, ha3]; ring)
  have hza : (3 * z1) ^ 3 = (27 * X1) * a ^ 3 := by rw [← ha3]; linear_combination (-27 : ℤ) * h4
  have hX0 : X1 ≠ 0 := fun e => n3X1 (by rw [e]; exact dvd_zero 3)
  have ha0 : a ≠ 0 := by
    intro e; apply hz
    have : (3 * z1) ^ 3 = 0 := by rw [hza, e]; ring
    exact cube_eq_zeroCS this
  have h27 : 2 ≤ (27 * X1).natAbs := by omega
  have hnβ : nW ⟨x - S1, S1⟩ = X1 := by
    rw [nW_mk, ← hX1]; linear_combination x * hS1
  have cβc : Cop (x - S1) S1 := by
    have h1 : Cop S1 x := ((cop_sum_left hc).dvd_left ⟨3, by rw [hS1]; ring⟩)
    exact cop_congr (h1.add_mul (-1)).symm (by ring) rfl
  have cβ := cop_conj cβc (cop_congr cX13 hnβ.symm rfl)
  have hβ : (⟨x - S1, S1⟩ : ZW) * cjW ⟨x - S1, S1⟩ = (c : ZW) ^ 3 := by
    rw [mul_cjW, ← zw_intPow, ← hc3, hnβ]
  have hβ0 : (⟨x - S1, S1⟩ : ZW) ≠ 0 := zw_ne_zero_of_nW (by rw [hnβ]; exact hX0)
  obtain ⟨k, hk, d, hd⟩ := zw_cube hβ cβ hβ0
  obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
  rw [hδ] at hd
  obtain ⟨u, v⟩ := δ
  have cuv : Cop u v := cop_of_cube _ cβc hd
  rw [cube_fCS] at hd
  have hq := mod9Sq h9
  rcases lt3_cases j hj with rfl | rfl | rfl
  · rw [pow_zero, one_mul] at hd
    have hx : x - S1 = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 := congrArg ZW.re hd
    have hy : S1 = 3 * u ^ 2 * v - 3 * u * v ^ 2 := congrArg ZW.im hd
    have hABC : u * (-v) * (v - u) = (p : ℤ) ^ 2 * a ^ 3 :=
      Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by
        rw [show 3 * ((p : ℤ) ^ 2 * a ^ 3) = S1 by rw [hS1a]; ring, hy]; ring)
    have cAB : Cop u (-v) := cuv.neg_right
    have cBC : Cop (-v) (v - u) :=
      cop_congr (cuv.symm.neg_left.neg_right.add_mul (-1)) rfl (by ring)
    have cAC : Cop u (v - u) := cop_congr (cuv.add_mul (-1)) rfl (by ring)
    obtain ⟨r, s, t, cst, hst, hr0, hrle, himp⟩ :=
      tri_descSq hp (by ring) hABC cAB cBC cAC ha0
    right
    refine ⟨s, t, r, cst, hst, hr0, ?_, ?_⟩
    · rw [hza]
      exact Nat.lt_of_le_of_lt hrle (lt_mul_natAbs h27 (cube_ne_zeroCS ha0))
    · intro e
      have hxy : x - y = (u + v) * (2 * u - v) * (u - 2 * v) := by
        have hy' : y = 3 * S1 - x := by omega
        rw [hy']
        have hx' : x = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 + S1 := by omega
        rw [hx', hy]; ring
      rcases himp e with e1 | e1 | e1
      · have h0 : u + v = 0 := by omega
        rw [h0] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega
      · have h0 : u - 2 * v = 0 := by omega
        rw [h0] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega
      · have h0 : 2 * u - v = 0 := by omega
        rw [h0] at hxy
        have : x - y = 0 := by rw [hxy]; ring
        omega
  · exfalso
    rw [pow_one, om_mulCS] at hd
    have hy : S1 = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 - (3 * u ^ 2 * v - 3 * u * v ^ 2) :=
      congrArg ZW.im hd
    exact killGSq hq cuv a (by
      rw [show 3 * (p : ℤ) ^ 2 * a ^ 3 = S1 from hS1a.symm, hy]; unfold GCS; ring)
  · exfalso
    rw [om2_mulCS] at hd
    have hy : S1 = -(u ^ 3 + v ^ 3 - 3 * u * v ^ 2) := congrArg ZW.im hd
    exact killGSq hq cuv.symm (-a) (by
      rw [show 3 * (p : ℤ) ^ 2 * (-a) ^ 3 = -S1 by rw [hS1a]; ring, hy]; unfold GCS; ring)

theorem spl_stepSq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ}
    (hc : Cop x y) (h : x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3) (hz : z ≠ 0) : DescOutSq p x y z := by
  by_cases h3 : (x + y) % 3 = 0
  · exact case2Sq hp h9 hc h hz h3
  · exact case1Sq hp h9 hc h hz h3

/-! ## 4. The theorems -/

/-- **Sylvester–Pépin–Lucas for `p²`, primitive form**: for a prime `p ≡ 2, 5 (mod 9)`, coprime `x, y` with
`x³ + y³ = p² z³` and `z ≠ 0` have `x = y`. -/
theorem spl_primSq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    ∀ x y z : ℤ, Cop x y → x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3 → z ≠ 0 → x = y := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, (z ^ 3).natAbs = n → Cop x y →
      x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3 → z ≠ 0 → x = y from
    fun x y z => H _ x y z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn hc h hz
  have hs := spl_stepSq hp h9 hc h hz
  unfold DescOutSq at hs
  rcases hs with hxy | ⟨x', y', z', hc', h', hz', hlt, himp⟩
  · exact hxy
  · exact himp (ih _ (by rw [← hn]; exact hlt) x' y' z' rfl hc' h' hz')

/-- **Sylvester–Pépin–Lucas for `p²`**: for a prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`, `x³ + y³ = p² z³` in integers
forces `z = 0`. -/
theorem spl_intSq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) :
    ∀ x y z : ℤ, x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3 → z = 0 := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 3 + y ^ 3 = (p : ℤ) ^ 2 * z ^ 3 → z = 0 from
    fun x y z => H _ x y z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  by_cases hz : z = 0
  · exact hz
  exfalso
  have hp2 := hp.1
  have hd := Int.gcd_eq_gcd_ab x y
  have hgx : ((Int.gcd x y : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left _ _
  have hgy : ((Int.gcd x y : ℕ) : ℤ) ∣ y := Int.gcd_dvd_right _ _
  by_cases hg1 : Int.gcd x y = 1
  · -- primitive
    have hd1 : (1 : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := by rw [← hd, hg1]; rfl
    have hc : Cop x y := ⟨Int.gcdA x y, Int.gcdB x y, by linear_combination (-1 : ℤ) * hd1⟩
    have hxy := spl_primSq hp h9 x y z hc h hz
    subst hxy
    obtain ⟨s, t, e⟩ := hc
    rcases unit_intCS (show (s + t) * x = 1 by rw [← e]; ring) with hx | hx
    · subst hx
      exact h2 (p_two_of hp (w := (p : ℤ) * z ^ 3) (by linear_combination -h))
    · subst hx
      exact h2 (p_two_of hp (w := -((p : ℤ) * z ^ 3)) (by linear_combination h))
  · by_cases hg0 : Int.gcd x y = 0
    · rw [hg0] at hgx hgy
      obtain ⟨cx, hcx⟩ := hgx
      obtain ⟨cy, hcy⟩ := hgy
      have hx0 : x = 0 := by rw [hcx]; exact Int.zero_mul cx
      have hy0 : y = 0 := by rw [hcy]; exact Int.zero_mul cy
      rw [hx0, hy0] at h
      have hp0 : (p : ℤ) ^ 2 ≠ 0 := by
        have : (p : ℤ) ≠ 0 := by omega
        rw [sq]; exact Int.mul_ne_zero this this
      exact cube_ne_zeroCS hz (Int.eq_of_mul_eq_mul_left hp0 (by rw [← h]; ring))
    · -- a prime `q ∣ gcd(x, y)` also divides `z`
      have hg2 : 2 ≤ Int.gcd x y := by omega
      have hq := TDLean.Factor.EuclidLoop.lf_prime hg2
      have hqg := (TDLean.Factor.EuclidLoop.lf_spec hg2).2.1
      generalize TDLean.Factor.EuclidLoop.lf (Int.gcd x y) = q at hq hqg
      have hqg' : (q : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := Int.ofNat_dvd.mpr hqg
      obtain ⟨x', rfl⟩ := dvd_trans hqg' hgx
      obtain ⟨y', rfl⟩ := dvd_trans hqg' hgy
      have hq2 := hq.1
      have hq0 : (q : ℤ) ≠ 0 := by omega
      have hqz : (q : ℤ) ∣ z := by
        have hpz : (q : ℤ) ∣ (p : ℤ) * ((p : ℤ) * z ^ 3) :=
          ⟨q ^ 2 * (x' ^ 3 + y' ^ 3), by rw [← mul_assoc, ← sq, ← h]; ring⟩
        have hqp_or : (q : ℤ) ∣ (p : ℤ) ∨ (q : ℤ) ∣ z ^ 3 := by
          rcases zdvd_mul hq _ _ hpz with hqp | hqr
          · exact Or.inl hqp
          · exact zdvd_mul hq _ _ hqr
        rcases hqp_or with hqp | hqz
        · have hqp' : q ∣ p := Int.ofNat_dvd.mp hqp
          rcases hp.2 q hqp' with e | e
          · exact absurd e (by omega)
          · subst e
            have h' : (q : ℤ) ^ 2 * ((q : ℤ) * (x' ^ 3 + y' ^ 3)) = (q : ℤ) ^ 2 * z ^ 3 := by
              rw [← h]; ring
            have hq20 : (q : ℤ) ^ 2 ≠ 0 := by rw [sq]; exact Int.mul_ne_zero hq0 hq0
            exact prime_dvd_cube hq ⟨x' ^ 3 + y' ^ 3, (Int.eq_of_mul_eq_mul_left hq20 h').symm⟩
        · exact prime_dvd_cube hq hqz
      obtain ⟨z', rfl⟩ := hqz
      have hz' : z' ≠ 0 := fun e => hz (by rw [e]; ring)
      have h' : x' ^ 3 + y' ^ 3 = (p : ℤ) ^ 2 * z' ^ 3 := by
        have hq3 : (q : ℤ) ^ 3 ≠ 0 := cube_ne_zeroCS hq0
        exact Int.eq_of_mul_eq_mul_left hq3 (by linear_combination h)
      have hlt : z'.natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have h1 : 1 ≤ z'.natAbs := by omega
        have h2 : 2 ≤ (q : ℤ).natAbs := by omega
        have := Nat.mul_le_mul_right z'.natAbs h2
        omega
      exact hz' (ih _ hlt x' y' z' rfl h')

/-- **The rational points of `Y² = X³ − 432p⁴`** (`≅ x³ + y³ = p²`), projectively on integers: for a prime
`p ≡ 2, 5 (mod 9)`, `p ≠ 2`, there is no solution of `Y²Z = X³ − 432p⁴Z³` with `Z ≠ 0`. -/
theorem curve_pointsSq {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - 432 * ((p : ℤ) ^ 2) ^ 2 * Z ^ 3 → False := by
  intro X Y Z hZ h
  have hc : (36 * (p : ℤ) ^ 2 * Z + Y) ^ 3 + (36 * (p : ℤ) ^ 2 * Z - Y) ^ 3 = (p : ℤ) ^ 2 * (6 * X) ^ 3 := by
    linear_combination (216 * (p : ℤ) ^ 2) * h
  have h0 := spl_intSq hp h9 h2 _ _ _ hc
  have hX : X = 0 := by omega
  rw [hX] at h
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := by
    have : (p : ℤ) ≠ 0 := by have := hp.1; omega
    rw [sq]; exact Int.mul_ne_zero this this
  have e : Z * (Y * Y + 432 * (((p : ℤ) ^ 2 * Z) * ((p : ℤ) ^ 2 * Z))) = Z * 0 := by
    linear_combination h
  have e' := Int.eq_of_mul_eq_mul_left hZ e
  have a1 := sq_pos_of_ne (Int.mul_ne_zero hp0 hZ)
  have a2 : 0 ≤ Y * Y := by
    rcases Int.lt_or_le Y 0 with hy | hy
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hy hy)
    · exact Int.mul_nonneg hy hy
  generalize Y * Y = A at *
  generalize ((p : ℤ) ^ 2 * Z) * ((p : ℤ) ^ 2 * Z) = B at *
  omega

/-! ## Guards -/

/-- info: 'TDLean.Millennium.BSD.CS.killFSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms killFSq

/-- info: 'TDLean.Millennium.BSD.CS.killGSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms killGSq

/-- info: 'TDLean.Millennium.BSD.CS.tri_descSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tri_descSq

/-- info: 'TDLean.Millennium.BSD.CS.spl_primSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_primSq

/-- info: 'TDLean.Millennium.BSD.CS.spl_intSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_intSq

/-- info: 'TDLean.Millennium.BSD.CS.curve_pointsSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curve_pointsSq

end TDLean.Millennium.BSD.CS
