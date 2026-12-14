/-
  TDLean.Symbols.CoqCover36 -- the unnamed results of `03-symbol-triangle/unit_triangle.v`.

  Reuses `TDLean.Symbols.Polygon` (`perimeter = polygon_perimeter`, `fermatNumber`,
  `fermatGap`, `perimeter_lt_two_pi`, `ngon_limit`). Ported here:
  * `fermat_number_0 … _4` (TABLE, `fermat_number_table`);
  * the Gauss–Wantzel *form* `constructible_polygon` of `3`, `5`, `17` and **not** of `7`
    (`heptagon_not_constructible` was Admitted in Rocq; proved here by elementary counting:
    7 is odd, `F_i ≠ 7`, and two Fermat factors already exceed 7);
  * the quadratic tower `in_sqrt_tower` with `√2`, `√3`, `φ` at depth 1;
  * **the perimeter `2n sin(π/n)` is strictly increasing in `n`** (from strict concavity of
    `sin` on `[0, π]`), hence `fermat_perimeter_increasing` and `fermat_gap_decreasing`, both
    Admitted or resting on an Admitted lemma in Rocq;
  * `fermat_gap_pos` (from `perimeter_lt_two_pi`), and the two Admitted limit statements
    `fermat_perimeter_cauchy`, `fermat_sequence_limit_is_2pi` (from `ngon_limit`, since
    `F_k ≥ k`).

  Not ported (recorded in the disposition table): `cos_2pi_17_in_tower` (true, Gauss 1796; needs
  the nested-radical identity), `cos_2pi_7_not_in_tower` and `no_finite_tower_for_pi` (true,
  need degree theory / Lindemann, not in mathlib), `fermat_polygon_cos_in_tower` and
  `fermat_perimeter_in_tower` (no primality hypothesis: false at `k = 5`, `F₅ = 641 · 6700417`
  (`Polygon.fermat_five_not_prime`); the non-constructibility half needs Gauss–Wantzel).
  The Rocq banner's "the limit is not constructible, that is the proof" is never proved there.

  Tier: L1.
-/
import TDLean.Symbols.Polygon
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

namespace TDLean.Symbols.CoqCover36

open Real TDLean.Symbols.Polygon

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_number_0 fermat_number_1 fermat_number_2 fermat_number_3 fermat_number_4 -/
theorem fermat_number_table :
    fermatNumber 0 = 3 ∧ fermatNumber 1 = 5 ∧ fermatNumber 2 = 17 ∧ fermatNumber 3 = 257 ∧
      fermatNumber 4 = 65537 := by
  decide

/-- `unit_triangle.v : constructible_polygon`, verbatim: `n = 2^k · ∏ F_i` over distinct
  Fermat-prime indices. -/
def constructible_polygon (n : ℕ) : Prop :=
  ∃ (k : ℕ) (l : List ℕ), l.Nodup ∧ (∀ i ∈ l, (fermatNumber i).Prime) ∧
    n = 2 ^ k * (l.map fermatNumber).prod

theorem three_le_fermat (i : ℕ) : 3 ≤ fermatNumber i := by
  unfold fermatNumber
  have : 2 ^ 1 ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.one_le_two_pow)
  omega

theorem fermat_ne_seven (i : ℕ) : fermatNumber i ≠ 7 := by
  unfold fermatNumber
  match i with
  | 0 => decide
  | 1 => decide
  | j + 2 =>
    have h1 : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 4 ≤ 2 ^ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by exact h1)
    omega

private theorem one_le_prod_fermat : ∀ t : List ℕ, 1 ≤ (t.map fermatNumber).prod
  | [] => Nat.le_refl 1
  | x :: t => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.le_trans (by decide : 1 ≤ 3) (three_le_fermat x))
      (one_le_prod_fermat t)

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : triangle_constructible pentagon_constructible heptadecagon_constructible heptagon_not_constructible -/
theorem constructible_facts :
    constructible_polygon 3 ∧ constructible_polygon 5 ∧ constructible_polygon 17 ∧
      ¬ constructible_polygon 7 := by
  refine ⟨⟨0, [0], by decide,
      fun i hi => by rw [List.mem_singleton.1 hi]; exact fermat_prime_of_le_four.1, by decide⟩,
    ⟨0, [1], by decide,
      fun i hi => by rw [List.mem_singleton.1 hi]; exact fermat_prime_of_le_four.2.1, by decide⟩,
    ⟨0, [2], by decide,
      fun i hi => by rw [List.mem_singleton.1 hi]; exact fermat_prime_of_le_four.2.2.1,
      by decide⟩, ?_⟩
  rintro ⟨k, l, -, -, h⟩
  have hp : (l.map fermatNumber).prod = 7 := by
    cases k with
    | zero => rw [Nat.pow_zero, Nat.one_mul] at h; exact h.symm
    | succ k =>
      exfalso
      have : (2 : ℕ) ∣ 7 := ⟨2 ^ k * (l.map fermatNumber).prod, by rw [h]; ring⟩
      exact absurd this (by decide)
  match l, hp with
  | [], hp => exact absurd hp (by decide)
  | [a], hp =>
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at hp
    exact fermat_ne_seven a hp
  | a :: b :: t, hp =>
    simp only [List.map_cons, List.prod_cons] at hp
    have ht : 1 ≤ (t.map fermatNumber).prod := one_le_prod_fermat t
    have h1 : 3 * 1 ≤ fermatNumber b * (t.map fermatNumber).prod :=
      Nat.mul_le_mul (three_le_fermat b) ht
    have h2 : 3 * (3 * 1) ≤ fermatNumber a * (fermatNumber b * (t.map fermatNumber).prod) :=
      Nat.mul_le_mul (three_le_fermat a) h1
    omega

/-- `unit_triangle.v : in_sqrt_tower`, verbatim (with `Q2R q` as the cast `ℚ → ℝ`). -/
inductive in_sqrt_tower : ℕ → ℝ → Prop
  | tower_rat (q : ℚ) (k : ℕ) : in_sqrt_tower k q
  | tower_add (k : ℕ) (x y : ℝ) : in_sqrt_tower k x → in_sqrt_tower k y → in_sqrt_tower k (x + y)
  | tower_mul (k : ℕ) (x y : ℝ) : in_sqrt_tower k x → in_sqrt_tower k y → in_sqrt_tower k (x * y)
  | tower_sqrt (k : ℕ) (x : ℝ) : in_sqrt_tower k x → 0 ≤ x → in_sqrt_tower (k + 1) (√x)

theorem tower_nat (n k : ℕ) : in_sqrt_tower k n := by
  have h := in_sqrt_tower.tower_rat (n : ℚ) k
  rwa [Rat.cast_natCast] at h

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : sqrt2_in_tower sqrt3_in_tower phi_in_tower -/
theorem tower_depth_one :
    in_sqrt_tower 1 (√2) ∧ in_sqrt_tower 1 (√3) ∧ in_sqrt_tower 1 ((1 + √5) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have := in_sqrt_tower.tower_sqrt 0 _ (tower_nat 2 0) (by norm_num); simpa using this
  · have := in_sqrt_tower.tower_sqrt 0 _ (tower_nat 3 0) (by norm_num); simpa using this
  · have h5 := in_sqrt_tower.tower_sqrt 0 _ (tower_nat 5 0) (by norm_num)
    have h := in_sqrt_tower.tower_mul 1 _ _
      (in_sqrt_tower.tower_add 1 _ _ (tower_nat 1 1) h5) (in_sqrt_tower.tower_rat (1 / 2) 1)
    have e : (((1 : ℕ) : ℝ) + √((5 : ℕ) : ℝ)) * (((1 / 2 : ℚ)) : ℝ) = (1 + √5) / 2 := by
      push_cast; ring
    rwa [e] at h

/-- New: the inscribed perimeter `2n sin(π/n)` is strictly increasing in `n ≥ 1`
  (strict concavity of `sin` on `[0, π]`). -/
theorem perimeter_lt_perimeter {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    perimeter m < perimeter n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := lt_trans hm' hmn'
  have ht0 : 0 < (m : ℝ) / n := div_pos hm' hn'
  have ht1 : (m : ℝ) / n < 1 := (div_lt_one hn').2 hmn'
  have hx : π / m ∈ Set.Icc 0 π :=
    ⟨(div_pos pi_pos hm').le, div_le_self pi_pos.le (by exact_mod_cast hm)⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hc := strictConcaveOn_sin_Icc.2 h0 hx (div_pos pi_pos hm').ne
    (by linarith : 0 < 1 - (m : ℝ) / n) ht0 (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hc
  have e : (m : ℝ) / n * (π / m) = π / n := by
    rw [div_mul_div_comm, mul_comm (m : ℝ) π, mul_div_mul_right _ _ hm'.ne']
  rw [e] at hc
  have h2 := mul_lt_mul_of_pos_left hc hn'
  rw [← mul_assoc, mul_div_cancel₀ _ hn'.ne'] at h2
  unfold perimeter
  linarith

theorem fermat_lt_succ (k : ℕ) : fermatNumber k < fermatNumber (k + 1) := by
  unfold fermatNumber
  have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self k)
  have : 2 ^ 2 ^ k < 2 ^ 2 ^ (k + 1) := Nat.pow_lt_pow_of_lt (by decide) this
  omega

theorem le_fermat (k : ℕ) : k ≤ fermatNumber k := by
  unfold fermatNumber
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k < 2 ^ 2 ^ k := Nat.lt_two_pow_self
  omega

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_perimeter_increasing fermat_gap_pos fermat_gap_decreasing -/
theorem fermat_monotone :
    (∀ k, perimeter (fermatNumber k) < perimeter (fermatNumber (k + 1))) ∧
    (∀ k, 0 < fermatGap k) ∧ (∀ k, fermatGap (k + 1) < fermatGap k) := by
  have hinc : ∀ k, perimeter (fermatNumber k) < perimeter (fermatNumber (k + 1)) := fun k =>
    perimeter_lt_perimeter (le_trans (by norm_num) (three_le_fermat k)) (fermat_lt_succ k)
  refine ⟨hinc, fun k => ?_, fun k => ?_⟩
  · have := perimeter_lt_two_pi (le_trans (by norm_num) (three_le_fermat k))
    unfold fermatGap; linarith
  · have := hinc k; unfold fermatGap; linarith

/-- The Fermat perimeters converge to `2π` (Admitted in Rocq), from `ngon_limit` since
  `F_k ≥ k`.
  ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_sequence_limit_is_2pi -/
theorem fermat_limit (ε : ℝ) (hε : ε > 0) :
    ∃ N : ℕ, ∀ k, N ≤ k → |perimeter (fermatNumber k) - 2 * π| < ε := by
  obtain ⟨N, hN⟩ := ngon_limit (ε / 2) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  have h := hN _ (le_trans hk (le_fermat k))
  have e : perimeter (fermatNumber k) - 2 * π =
      2 * ((fermatNumber k : ℝ) * sin (π / fermatNumber k) - π) := by
    unfold perimeter; ring
  rw [e, abs_mul, abs_two]
  linarith

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_perimeter_cauchy -/
theorem fermat_cauchy (ε : ℝ) (hε : ε > 0) :
    ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      |perimeter (fermatNumber m) - perimeter (fermatNumber n)| < ε := by
  obtain ⟨N, hN⟩ := fermat_limit (ε / 2) (by linarith)
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := abs_lt.1 (hN m hm)
  have h2 := abs_lt.1 (hN n hn)
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end TDLean.Symbols.CoqCover36
