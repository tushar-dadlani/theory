import TDLean.Millennium.BSDCubeEuclid

/-!
# Sylvester–Pépin–Lucas: `x³ + y³ = p z³` for primes `p ≡ 2, 5 (mod 9)`, choice-free

For a prime `p ≡ 2, 5 (mod 9)` the curve `E_p : x³ + y³ = p` (`≅ Y² = X³ − 432p²`) has no
rational point except, for `p = 2`, the `2`-torsion point `(1, 1)`. On integers:

* **`spl_prim`**: coprime `x, y` with `x³ + y³ = p z³`, `z ≠ 0`, have `x = y`;
* **`spl_int`**: `x³ + y³ = p z³` forces `z = 0`, or `p = 2` and `x = y = z`;
* **`spl_odd`**: for `p ≠ 2`, `x³ + y³ = p z³` forces `z = 0`;
* **`curve_pointsCS`**: `Y²Z = X³ − 432p²Z³` with `Z ≠ 0` forces `p = 2`, `Y = 0`, `X = 12Z`
  (the Weierstrass form, via `x = 36pZ + Y`, `y = 36pZ − Y`, `z = 6X`).

Route (a descent in `ℤ[ω]`, uniform in `p`; `BSDCubeEuclid` for the ring facts). For a primitive
solution put `S = x + y`, `X = x² − xy + y² = N(x + yω)`, so `S X = p z³`. Fermat gives `p ∤ X`
(`not_dvd_normCS`), so `p ∣ S`.

* `3 ∤ S` (`case1`): `(S, X) = 1`, `X = c³`, `S = p a³`, `3 ∤ a`, and `x + yω = ωᵏ δ³`,
  `δ = u + vω` (`zw_cube`, `unit_cube_red`). For `k = 0, 1`, `S = F(u, v)` or `F(v, u)` with
  `F = u³ + 3u²v − 6uv² + v³ ≡ 0, ±1 (mod 9)`, but `p a³ ≡ ±2, ±4 (mod 9)` (`killF`). For `k = 2`,
  `S = (u + v)(v − 2u)(u − 2v)`: three pairwise coprime factors summing to `0` with product `p a³`,
  so (`tri_desc`) `s³ + t³ = p r³` with `|r| ≤ |a| < |z|` unless `X = 1` (then `x + yω` is a unit
  and `x = y = ±1`, `p = 2`).
* `3 ∣ S` (`case2`): `S = 3S₁`, `X = 3X₁`, `3 ∤ X₁`, `S = 9p a³`, `X₁ = c³`, and
  `x − S₁ + S₁ω = ωʲ δ³` (the quotient of `x + yω` by `1 − ω`). For `j = 1, 2`,
  `S₁ = ±G(u, v)` with `G = u³ − 3u²v + v³ ≡ ±3 (mod 27)` on primitive pairs, but
  `3p a³ ≡ 0, ±6, ±12 (mod 27)` (`killG`). For `j = 0`, `S₁ = 3uv(u − v)` and `u, −v, v − u` give
  the smaller solution.

For `p = 2` a descended solution with `x' = y'` forces `x = y` (tracked in `DescOut`).

Tier `[propext, Quot.sound]`. The classical bridge (`Module.rank ℤ E(ℚ) = 0`, minimal model) is
`Audit/BridgeBSDCubeRank.lean`.
-/

namespace TDLean.Millennium.BSD.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX
open TDLean.Millennium.BSD.SX.ZW
open TDLean.Millennium.BSD.CF (zdvd_mul)

set_option linter.unusedSectionVars false

/-! ## 1. Small lemmas -/

theorem cop_congr {a b a' b' : ℤ} (h : Cop a b) (ha : a = a') (hb : b = b') : Cop a' b' :=
  ha ▸ hb ▸ h

theorem lt3_cases (j : ℕ) (h : j < 3) : j = 0 ∨ j = 1 ∨ j = 2 :=
  match j, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | _ + 3, h => absurd h (by omega)

theorem three_dvd_mul {a b : ℤ} (h : (3 : ℤ) ∣ a * b) : (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b :=
  zdvd_mul isPrime3 a b h

theorem three_dvd_cube {z : ℤ} (h : (3 : ℤ) ∣ z ^ 3) : (3 : ℤ) ∣ z := prime_dvd_cube isPrime3 h

theorem cube_ne_zeroCS {a : ℤ} (h : a ≠ 0) : a ^ 3 ≠ 0 := by
  rw [show a ^ 3 = a * (a * a) by ring]
  exact Int.mul_ne_zero h (Int.mul_ne_zero h h)

theorem red3 (u : ℤ) : ∃ i : ℕ, i < 3 ∧ ∃ U : ℤ, u = 3 * U + i := by
  refine ⟨(u % 3).toNat, ?_, u / 3, ?_⟩ <;> omega

theorem red9 (u : ℤ) : ∃ i : ℕ, i < 9 ∧ ∃ U : ℤ, u = 9 * U + i := by
  refine ⟨(u % 9).toNat, ?_, u / 9, ?_⟩ <;> omega

theorem mod9Z {p : ℕ} (h9 : p % 9 = 2 ∨ p % 9 = 5) : (p : ℤ) % 9 = 2 ∨ (p : ℤ) % 9 = 5 := by
  rcases h9 with h | h
  · left; omega
  · right; omega

theorem lt_mul_natAbs {X b : ℤ} (hX : 2 ≤ X.natAbs) (hb : b ≠ 0) : b.natAbs < (X * b).natAbs := by
  rw [Int.natAbs_mul]
  have h1 : 1 ≤ b.natAbs := by omega
  have := Nat.mul_le_mul_right b.natAbs hX
  omega

/-- `3u, 3v ∈ (A, B)`, `(A, 3) = 1`, `(u, v) = 1` give `(A, B) = 1`. -/
theorem cop_of_three {A B u v : ℤ} (hc : Cop u v) (h3 : Cop A 3)
    (hu : ∃ a b, 3 * u = a * A + b * B) (hv : ∃ a b, 3 * v = a * A + b * B) : Cop A B := by
  obtain ⟨s, t, e⟩ := hc
  obtain ⟨s', t', e'⟩ := h3
  obtain ⟨a1, b1, e1⟩ := hu
  obtain ⟨a2, b2, e2⟩ := hv
  exact ⟨s' + t' * (s * a1 + t * a2), t' * (s * b1 + t * b2), by
    linear_combination e' + 3 * t' * e - t' * s * e1 - t' * t * e2⟩

/-! ## 2. Local obstructions mod 9 and mod 27 -/

/-- `u³ + 3u²v − 6uv² + v³`. -/
def FCS (u v : ℤ) : ℤ := u ^ 3 + 3 * u ^ 2 * v - 6 * u * v ^ 2 + v ^ 3

/-- `u³ − 3u²v + v³`. -/
def GCS (u v : ℤ) : ℤ := u ^ 3 - 3 * u ^ 2 * v + v ^ 3

theorem tabF : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → ∀ k : ℕ, k < 3 → k ≠ 0 →
    (FCS (i : ℤ) (j : ℤ) - 2 * (k : ℤ) ^ 3) % 9 ≠ 0 ∧
      (FCS (i : ℤ) (j : ℤ) - 5 * (k : ℤ) ^ 3) % 9 ≠ 0 := by decide +kernel

theorem tabG : ∀ i : ℕ, i < 9 → ∀ j : ℕ, j < 9 → ∀ k : ℕ, k < 3 → i % 3 + j % 3 ≠ 0 →
    (GCS (i : ℤ) (j : ℤ) - 3 * 2 * (k : ℤ) ^ 3) % 27 ≠ 0 ∧
      (GCS (i : ℤ) (j : ℤ) - 3 * 5 * (k : ℤ) ^ 3) % 27 ≠ 0 := by decide +kernel

/-- **`F(u, v) ≢ p a³ (mod 9)`** for `p ≡ 2, 5 (mod 9)`, `3 ∤ a`. -/
theorem killF {q : ℤ} (hq : q % 9 = 2 ∨ q % 9 = 5) (u v a : ℤ) (ha : a % 3 ≠ 0) :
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
  · exact (tabF i hi j hj k hk hk0).1 hm
  · exact (tabF i hi j hj k hk hk0).2 hm

/-- **`G(u, v) ≢ 3p a³ (mod 27)`** for coprime `u, v` and `p ≡ 2, 5 (mod 9)`. -/
theorem killG {q : ℤ} (hq : q % 9 = 2 ∨ q % 9 = 5) {u v : ℤ} (hc : Cop u v) (a : ℤ) :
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
  · exact (tabG i hi j hj k hk hij).1 hm
  · exact (tabG i hi j hj k hk hij).2 hm

/-! ## 3. Three coprime summands -/

theorem tri_descA {p : ℕ} (hp : IsPrime p) {A B C a : ℤ} (hs : A + B + C = 0)
    (hpA : (p : ℤ) ∣ A) (hm : A * B * C = (p : ℤ) * a ^ 3) (hAB : Cop A B) (hBC : Cop B C)
    (hAC : Cop A C) (ha : a ≠ 0) :
    ∃ r s t : ℤ, Cop s t ∧ s ^ 3 + t ^ 3 = (p : ℤ) * r ^ 3 ∧ r ≠ 0 ∧
      (r ^ 3).natAbs ≤ (a ^ 3).natAbs ∧ (s = t → B = C) := by
  obtain ⟨A', rfl⟩ := hpA
  have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  have hm' : A' * (B * C) = a ^ 3 := Int.eq_of_mul_eq_mul_left hp0 (by rw [← hm]; ring)
  have cA'B : Cop A' B := hAB.dvd_left ⟨p, by ring⟩
  have cA'C : Cop A' C := hAC.dvd_left ⟨p, by ring⟩
  obtain ⟨r, hr⟩ := int_cube hm' (cA'B.mul_right cA'C)
  obtain ⟨s', hs'⟩ := int_cube (show B * (A' * C) = a ^ 3 by rw [← hm']; ring)
    (cA'B.symm.mul_right hBC)
  obtain ⟨t', ht'⟩ := int_cube (show C * (A' * B) = a ^ 3 by rw [← hm']; ring)
    (cA'C.symm.mul_right hBC.symm)
  refine ⟨r, -s', -t', ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Cop s' C := hBC.dvd_left ⟨s' ^ 2, by rw [hs']; ring⟩
    exact (h1.dvd_right ⟨t' ^ 2, by rw [ht']; ring⟩).neg_left.neg_right
  · linear_combination (-1 : ℤ) * hs + (p : ℤ) * hr + hs' + ht'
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

/-- **Three pairwise coprime integers with sum `0` and product `p a³`** give a solution of
`s³ + t³ = p r³` with `|r³| ≤ |a³|`. -/
theorem tri_desc {p : ℕ} (hp : IsPrime p) {A B C a : ℤ} (hs : A + B + C = 0)
    (hm : A * B * C = (p : ℤ) * a ^ 3) (hAB : Cop A B) (hBC : Cop B C) (hAC : Cop A C)
    (ha : a ≠ 0) :
    ∃ r s t : ℤ, Cop s t ∧ s ^ 3 + t ^ 3 = (p : ℤ) * r ^ 3 ∧ r ≠ 0 ∧
      (r ^ 3).natAbs ≤ (a ^ 3).natAbs ∧ (s = t → A = B ∨ B = C ∨ A = C) := by
  have hpd : (p : ℤ) ∣ A * B * C := ⟨a ^ 3, hm⟩
  rcases zdvd_mul hp _ _ hpd with h1 | hC
  · rcases zdvd_mul hp _ _ h1 with hA | hB
    · obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descA hp hs hA hm hAB hBC hAC ha
      exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inr (Or.inl (h5 e))⟩
    · obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descA hp (by linear_combination hs) hB
        (by linear_combination hm) hBC hAC.symm hAB.symm ha
      exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inr (Or.inr (h5 e).symm)⟩
  · obtain ⟨r, s, t, h1, h2, h3, h4, h5⟩ := tri_descA hp (by linear_combination hs) hC
      (by linear_combination hm) hAC.symm hAB hBC.symm ha
    exact ⟨r, s, t, h1, h2, h3, h4, fun e => Or.inl (h5 e)⟩

/-! ## 4. The descent step -/

/-- The outcome of one descent step: `x = y`, or a solution with smaller `|z³|` that is
exceptional only if `(x, y, z)` is. -/
def DescOut (p : ℕ) (x y z : ℤ) : Prop :=
  x = y ∨ ∃ x' y' z' : ℤ, Cop x' y' ∧ x' ^ 3 + y' ^ 3 = (p : ℤ) * z' ^ 3 ∧ z' ≠ 0 ∧
    (z' ^ 3).natAbs < (z ^ 3).natAbs ∧ (x' = y' → x = y)

theorem pre_CS {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) :
    ∃ m : ℤ, x + y = (p : ℤ) * m ∧ (x ^ 2 - x * y + y ^ 2) * m = z ^ 3 := by
  have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  have hSX : (x + y) * (x ^ 2 - x * y + y ^ 2) = (p : ℤ) * z ^ 3 := by rw [← h]; ring
  obtain ⟨m, hm⟩ := (zdvd_mul hp _ _ ⟨z ^ 3, hSX⟩).resolve_right (not_dvd_normCS hp hp3 hc)
  exact ⟨m, hm, Int.eq_of_mul_eq_mul_left hp0 (by rw [← hSX, hm]; ring)⟩

theorem cube_eq_zeroCS {z : ℤ} (h : z ^ 3 = 0) : z = 0 := by
  by_cases hz : z = 0
  · exact hz
  · exact absurd h (cube_ne_zeroCS hz)

theorem cop_sum_left {x y : ℤ} (hc : Cop x y) : Cop (x + y) x :=
  cop_congr (hc.add_mul 1).symm (by ring) rfl

theorem cop_sum_right {x y : ℤ} (hc : Cop x y) : Cop (x + y) y :=
  cop_congr (hc.symm.add_mul 1).symm (by ring) rfl

theorem nW_mk (x y : ℤ) : nW ⟨x, y⟩ = x ^ 2 - x * y + y ^ 2 := rfl

theorem zw_ne_zero_of_nW {z : ZW} (h : nW z ≠ 0) : z ≠ 0 := fun e => h (by rw [e]; rfl)

theorem p_not_unitCS {p : ℕ} (hp : IsPrime p) {z : ℤ}
    (h : (p : ℤ) * z ^ 3 = 1 ∨ (p : ℤ) * z ^ 3 = -1) : False := by
  rcases h with h | h
  · exact prime_not_dvd_one hp ⟨z ^ 3, h.symm⟩
  · exact prime_not_dvd_one hp ⟨-(z ^ 3), by linear_combination h⟩

/-- **Case `3 ∤ x + y`.** -/
theorem case1 {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) (hz : z ≠ 0) (h3 : (x + y) % 3 ≠ 0) :
    DescOut p x y z := by
  unfold DescOut
  have hp3 : p % 3 = 2 := by omega
  obtain ⟨m, hm, hmX⟩ := pre_CS hp hp3 hc h
  have cS3 : Cop (x + y) 3 := cop3CS h3
  have cSX : Cop (x + y) (x ^ 2 - x * y + y ^ 2) :=
    cop_congr ((cS3.mul_right ((cop_sum_left hc).mul_right (cop_sum_right hc))).neg_right.add_mul
      (x + y)) rfl (by ring)
  have cX3 : Cop (x ^ 2 - x * y + y ^ 2) 3 :=
    cop_congr ((cS3.symm.mul_right cS3.symm).add_mul (-(x * y))).symm (by ring) rfl
  generalize hX : x ^ 2 - x * y + y ^ 2 = X at hmX cSX cX3
  have cXm : Cop X m := cSX.symm.dvd_right ⟨p, by rw [hm]; ring⟩
  obtain ⟨c, hc3⟩ := int_cube hmX cXm
  obtain ⟨a, ha3⟩ := int_cube (show m * X = z ^ 3 by rw [← hmX]; ring) cXm.symm
  have hSa : x + y = (p : ℤ) * a ^ 3 := by rw [hm, ha3]
  have hza : z ^ 3 = X * a ^ 3 := by rw [← hmX, ha3]
  have ha0 : a ≠ 0 := by
    intro e; apply hz; apply cube_eq_zeroCS; rw [hza, e]; ring
  have hX0 : X ≠ 0 := by
    intro e; apply hz; apply cube_eq_zeroCS; rw [hza, e]; ring
  have h3a : a % 3 ≠ 0 := by
    intro e
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero e
    apply h3
    have : x + y = 3 * (9 * (p : ℤ) * a' ^ 3) := by rw [hSa]; ring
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
      rw [hx, hy] at h; exact p_not_unitCS hp (Or.inl (by rw [← h]; ring))
    · change x = 1 at hx; change y = 1 at hy; rw [hx, hy]
    · exfalso; change x = 0 at hx; change y = 1 at hy
      rw [hx, hy] at h; exact p_not_unitCS hp (Or.inl (by rw [← h]; ring))
    · exfalso; change x = -1 at hx; change y = 0 at hy
      rw [hx, hy] at h; exact p_not_unitCS hp (Or.inr (by rw [← h]; ring))
    · change x = -1 at hx; change y = -1 at hy; rw [hx, hy]
    · exfalso; change x = 0 at hx; change y = -1 at hy
      rw [hx, hy] at h; exact p_not_unitCS hp (Or.inr (by rw [← h]; ring))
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
  have hq := mod9Z h9
  rcases lt3_cases j hj with rfl | rfl | rfl
  · exfalso
    rw [pow_zero, one_mul] at hd
    have hx : x = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 := congrArg ZW.re hd
    have hy : y = 3 * u ^ 2 * v - 3 * u * v ^ 2 := congrArg ZW.im hd
    exact killF hq u v a h3a (by rw [← hSa, hx, hy]; unfold FCS; ring)
  · exfalso
    rw [pow_one, om_mulCS] at hd
    have hx : x = -(3 * u ^ 2 * v - 3 * u * v ^ 2) := congrArg ZW.re hd
    have hy : y = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 - (3 * u ^ 2 * v - 3 * u * v ^ 2) :=
      congrArg ZW.im hd
    exact killF hq v u a h3a (by rw [← hSa, hx, hy]; unfold FCS; ring)
  · rw [om2_mulCS] at hd
    have hx : x = 3 * u ^ 2 * v - 3 * u * v ^ 2 - (u ^ 3 + v ^ 3 - 3 * u * v ^ 2) :=
      congrArg ZW.re hd
    have hy : y = -(u ^ 3 + v ^ 3 - 3 * u * v ^ 2) := congrArg ZW.im hd
    have hABC : (u + v) * (v - 2 * u) * (u - 2 * v) = (p : ℤ) * a ^ 3 := by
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
      tri_desc hp (by ring) hABC cAB cBC cAC ha0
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
theorem case2 {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) (hz : z ≠ 0) (h3 : (x + y) % 3 = 0) :
    DescOut p x y z := by
  unfold DescOut
  have hp3 : p % 3 = 2 := by omega
  obtain ⟨m, hm, hmX⟩ := pre_CS hp hp3 hc h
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
  have cXm : Cop X1 m1 := cSX1.symm.dvd_right ⟨(p : ℤ) * 9, by rw [hm]; ring⟩
  obtain ⟨c, hc3⟩ := int_cube h4 cXm
  obtain ⟨a, ha3⟩ := int_cube (show m1 * X1 = z1 ^ 3 by rw [← h4]; ring) cXm.symm
  have hS1a : S1 = 3 * (p : ℤ) * a ^ 3 :=
    Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by rw [← hS1, hm, ha3]; ring)
  have hza : (3 * z1) ^ 3 = (27 * X1) * a ^ 3 := by rw [← ha3]; linear_combination (-27 : ℤ) * h4
  have hX0 : X1 ≠ 0 := fun e => n3X1 (by rw [e]; exact dvd_zero 3)
  have ha0 : a ≠ 0 := by
    intro e; apply hz
    have : (3 * z1) ^ 3 = 0 := by rw [hza, e]; ring
    exact cube_eq_zeroCS this
  have h27 : 2 ≤ (27 * X1).natAbs := by omega
  -- the quotient `β = (x + yω)/(1 − ω) = (x − S₁) + S₁ω`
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
  have hq := mod9Z h9
  rcases lt3_cases j hj with rfl | rfl | rfl
  · rw [pow_zero, one_mul] at hd
    have hx : x - S1 = u ^ 3 + v ^ 3 - 3 * u * v ^ 2 := congrArg ZW.re hd
    have hy : S1 = 3 * u ^ 2 * v - 3 * u * v ^ 2 := congrArg ZW.im hd
    have hABC : u * (-v) * (v - u) = (p : ℤ) * a ^ 3 :=
      Int.eq_of_mul_eq_mul_left (show (3 : ℤ) ≠ 0 by decide) (by
        rw [show 3 * ((p : ℤ) * a ^ 3) = S1 by rw [hS1a]; ring, hy]; ring)
    have cAB : Cop u (-v) := cuv.neg_right
    have cBC : Cop (-v) (v - u) :=
      cop_congr (cuv.symm.neg_left.neg_right.add_mul (-1)) rfl (by ring)
    have cAC : Cop u (v - u) := cop_congr (cuv.add_mul (-1)) rfl (by ring)
    obtain ⟨r, s, t, cst, hst, hr0, hrle, himp⟩ :=
      tri_desc hp (by ring) hABC cAB cBC cAC ha0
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
    exact killG hq cuv a (by
      rw [show 3 * (p : ℤ) * a ^ 3 = S1 from hS1a.symm, hy]; unfold GCS; ring)
  · exfalso
    rw [om2_mulCS] at hd
    have hy : S1 = -(u ^ 3 + v ^ 3 - 3 * u * v ^ 2) := congrArg ZW.im hd
    exact killG hq cuv.symm (-a) (by
      rw [show 3 * (p : ℤ) * (-a) ^ 3 = -S1 by rw [hS1a]; ring, hy]; unfold GCS; ring)

theorem spl_step {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y z : ℤ}
    (hc : Cop x y) (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) (hz : z ≠ 0) : DescOut p x y z := by
  by_cases h3 : (x + y) % 3 = 0
  · exact case2 hp h9 hc h hz h3
  · exact case1 hp h9 hc h hz h3

/-! ## 5. The theorems -/

/-- **Sylvester–Pépin–Lucas, primitive form**: for a prime `p ≡ 2, 5 (mod 9)`, coprime `x, y` with
`x³ + y³ = p z³` and `z ≠ 0` have `x = y`. -/
theorem spl_prim {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    ∀ x y z : ℤ, Cop x y → x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3 → z ≠ 0 → x = y := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, (z ^ 3).natAbs = n → Cop x y →
      x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3 → z ≠ 0 → x = y from
    fun x y z => H _ x y z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn hc h hz
  have hs := spl_step hp h9 hc h hz
  unfold DescOut at hs
  rcases hs with hxy | ⟨x', y', z', hc', h', hz', hlt, himp⟩
  · exact hxy
  · exact himp (ih _ (by rw [← hn]; exact hlt) x' y' z' rfl hc' h' hz')

theorem cube_eq_oneCS {z : ℤ} (h : z ^ 3 = 1) : z = 1 := by
  rcases unit_intCS (show (z * z) * z = 1 by rw [← h]; ring) with e | e
  · exact e
  · rw [e] at h; exact absurd h (by decide)

theorem p_two_of {p : ℕ} (hp : IsPrime p) {w : ℤ} (h : (p : ℤ) * w = 2) : p = 2 := by
  have hd : p ∣ 2 := by have := Int.natAbs_dvd_natAbs.mpr (⟨w, h.symm⟩ : (p : ℤ) ∣ 2); exact this
  have := Nat.le_of_dvd (by decide) hd
  have := hp.1
  omega

/-- **Sylvester–Pépin–Lucas**: for a prime `p ≡ 2, 5 (mod 9)`, `x³ + y³ = p z³` in integers forces
`z = 0`, or `p = 2` and `x = y = z` (the `2`-torsion point `(1, 1)` of `x³ + y³ = 2`). -/
theorem spl_int {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    ∀ x y z : ℤ, x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3 → z = 0 ∨ (p = 2 ∧ x = z ∧ y = z) := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3 →
      z = 0 ∨ (p = 2 ∧ x = z ∧ y = z) from fun x y z => H _ x y z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have hp2 := hp.1
  have hd := Int.gcd_eq_gcd_ab x y
  have hgx : ((Int.gcd x y : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left _ _
  have hgy : ((Int.gcd x y : ℕ) : ℤ) ∣ y := Int.gcd_dvd_right _ _
  by_cases hg1 : Int.gcd x y = 1
  · -- primitive
    have hd1 : (1 : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := by rw [← hd, hg1]; rfl
    have hc : Cop x y := ⟨Int.gcdA x y, Int.gcdB x y, by linear_combination (-1 : ℤ) * hd1⟩
    have hxy := spl_prim hp h9 x y z hc h hz
    subst hxy
    obtain ⟨s, t, e⟩ := hc
    rcases unit_intCS (show (s + t) * x = 1 by rw [← e]; ring) with hx | hx
    · subst hx
      have hp2' := p_two_of hp (show (p : ℤ) * z ^ 3 = 2 by rw [← h]; ring)
      subst hp2'
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at h
      have : z ^ 3 = 1 := Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by decide)
        (by linear_combination (-1 : ℤ) * h)
      exact ⟨rfl, (cube_eq_oneCS this).symm, (cube_eq_oneCS this).symm⟩
    · subst hx
      have hp2' := p_two_of hp (w := -(z ^ 3)) (by linear_combination h)
      subst hp2'
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at h
      have : (-z) ^ 3 = 1 := Int.eq_of_mul_eq_mul_left (show (2 : ℤ) ≠ 0 by decide)
        (by linear_combination h)
      have hz1 := cube_eq_oneCS this
      exact ⟨rfl, by omega, by omega⟩
  · by_cases hg0 : Int.gcd x y = 0
    · exfalso
      rw [hg0] at hgx hgy
      obtain ⟨cx, hcx⟩ := hgx
      obtain ⟨cy, hcy⟩ := hgy
      have hx0 : x = 0 := by rw [hcx]; exact Int.zero_mul cx
      have hy0 : y = 0 := by rw [hcy]; exact Int.zero_mul cy
      rw [hx0, hy0] at h
      have hp0 : (p : ℤ) ≠ 0 := by omega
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
        have hpz : (q : ℤ) ∣ (p : ℤ) * z ^ 3 := ⟨q ^ 2 * (x' ^ 3 + y' ^ 3), by rw [← h]; ring⟩
        rcases zdvd_mul hq _ _ hpz with hqp | hqz
        · have hqp' : q ∣ p := Int.ofNat_dvd.mp hqp
          rcases hp.2 q hqp' with e | e
          · exact absurd e (by omega)
          · subst e
            have h' : (q : ℤ) * ((q : ℤ) ^ 2 * (x' ^ 3 + y' ^ 3)) = (q : ℤ) * z ^ 3 := by
              rw [← h]; ring
            exact prime_dvd_cube hq ⟨(q : ℤ) * (x' ^ 3 + y' ^ 3), by
              rw [← Int.eq_of_mul_eq_mul_left hq0 h']; ring⟩
        · exact prime_dvd_cube hq hqz
      obtain ⟨z', rfl⟩ := hqz
      have hz' : z' ≠ 0 := fun e => hz (by rw [e]; ring)
      have h' : x' ^ 3 + y' ^ 3 = (p : ℤ) * z' ^ 3 := by
        have hq3 : (q : ℤ) ^ 3 ≠ 0 := cube_ne_zeroCS hq0
        exact Int.eq_of_mul_eq_mul_left hq3 (by linear_combination h)
      have hlt : z'.natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have h1 : 1 ≤ z'.natAbs := by omega
        have h2 : 2 ≤ (q : ℤ).natAbs := by omega
        have := Nat.mul_le_mul_right z'.natAbs h2
        omega
      rcases ih _ hlt x' y' z' rfl h' with e | ⟨hp2', e1, e2⟩
      · exact absurd e hz'
      · exact ⟨hp2', by rw [e1], by rw [e2]⟩

/-- **`x³ + y³ = p z³` has only `z = 0` for primes `p ≡ 2, 5 (mod 9)`, `p ≠ 2`.** -/
theorem spl_odd {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) :
    ∀ x y z : ℤ, x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3 → z = 0 := fun x y z h =>
  (spl_int hp h9 x y z h).resolve_right fun h' => h2 h'.1

theorem sq_pos_of_ne {w : ℤ} (h : w ≠ 0) : 0 < w * w := by
  rcases Int.lt_or_lt_of_ne h with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-- **The rational points of `Y² = X³ − 432p²`** (`≅ x³ + y³ = p`), projectively on integers: for a
prime `p ≡ 2, 5 (mod 9)`, `Y²Z = X³ − 432p²Z³` with `Z ≠ 0` forces `p = 2`, `Y = 0`, `X = 12Z`.
So `E(ℚ) = 0` for `p ≠ 2`, and `E(ℚ) = {O, (12, 0)}` for `p = 2`. -/
theorem curve_pointsCS {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - 432 * (p : ℤ) ^ 2 * Z ^ 3 →
      p = 2 ∧ Y = 0 ∧ X = 12 * Z := by
  intro X Y Z hZ h
  have hc : (36 * (p : ℤ) * Z + Y) ^ 3 + (36 * (p : ℤ) * Z - Y) ^ 3 = (p : ℤ) * (6 * X) ^ 3 := by
    linear_combination (216 * (p : ℤ)) * h
  rcases spl_int hp h9 _ _ _ hc with h0 | ⟨hp2, h1, h2⟩
  · exfalso
    have hX : X = 0 := by omega
    rw [hX] at h
    have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
    have e : Z * (Y * Y + 432 * (((p : ℤ) * Z) * ((p : ℤ) * Z))) = Z * 0 := by
      linear_combination h
    have e' := Int.eq_of_mul_eq_mul_left hZ e
    have a1 := sq_pos_of_ne (Int.mul_ne_zero hp0 hZ)
    have a2 : 0 ≤ Y * Y := by
      rcases Int.lt_or_le Y 0 with hy | hy
      · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hy hy)
      · exact Int.mul_nonneg hy hy
    generalize Y * Y = A at *
    generalize ((p : ℤ) * Z) * ((p : ℤ) * Z) = B at *
    omega
  · refine ⟨hp2, by omega, ?_⟩
    subst hp2
    have hY : Y = 0 := by omega
    rw [hY] at h1
    omega

/-! ## Guards -/

/-- info: 'TDLean.Millennium.BSD.CS.killF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms killF

/-- info: 'TDLean.Millennium.BSD.CS.killG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms killG

/-- info: 'TDLean.Millennium.BSD.CS.tri_desc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tri_desc

/-- info: 'TDLean.Millennium.BSD.CS.spl_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_step

/-- info: 'TDLean.Millennium.BSD.CS.spl_prim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_prim

/-- info: 'TDLean.Millennium.BSD.CS.spl_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_int

/-- info: 'TDLean.Millennium.BSD.CS.spl_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spl_odd

/-- info: 'TDLean.Millennium.BSD.CS.curve_pointsCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curve_pointsCS

end TDLean.Millennium.BSD.CS
