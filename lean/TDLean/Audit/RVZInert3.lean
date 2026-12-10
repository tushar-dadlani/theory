/-
  TDLean.Audit.RVZInert3 -- **a `3`-adic valuation on `ℂ` and the dynamics of `X ↦ −(X³ − 64)/(3X²)`**
  (Classical, Audit only).

  * **`exists_val3`**: there is a valuation `v` on `ℂ` (a valuation subring dominating `ℤ_(3)`) with
    `v 3 < 1`, `v 2 = 1`, `v n ≤ 1` for `n ∈ ℤ`, and `v n = 1` for `3 ∤ n`.
  * **`dyn_t4`**: if `T ⊆ ℂ` is finite, `0 ∉ T`, `X³ ≠ 16` on `T`, and `T` is stable under
    `φ(X) = −(X³ − 64)/(3X²)`, then for every `X ∈ T`: `X³ ≠ 64` and
    `v(48X/(X³ − 64) + 4) < 1`.

  Proof of `dyn_t4`: maximal/minimal `v X` give `v X = 1` on `T`; the maximal `v(X³ − 16)` is `< v 3`
  (else `φ` strictly increases it); then `(X − 4)³ ≡ 0` and `48X + 4(X³ − 64) = 4(X³ − 16) + 48(X − 4)`.
-/
import TDLean.Audit.RVZInert2
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section

namespace RVZInert

set_option linter.style.longLine false

/-- `φ(X)³ − 16 = −(20736E + 288E² + E³)/(27X⁶)`, `E = X³ − 16`. -/
theorem phi_cube_sub {X : ℂ} (hX : X ≠ 0) :
    (-(X ^ 3 - 64) / (3 * X ^ 2)) ^ 3 - 16 =
      -(20736 * (X ^ 3 - 16) + 288 * (X ^ 3 - 16) ^ 2 + (X ^ 3 - 16) ^ 3) / (27 * X ^ 6) := by
  field_simp
  ring

section Val

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
  (h3 : v 3 < 1) (h2 : v 2 = 1)

omit h3 in
include h2 in
theorem v23 (a b : ℕ) : v ((2 : ℂ) ^ a * 3 ^ b) = v 3 ^ b := by
  rw [map_mul, map_pow, map_pow, h2, one_pow, one_mul]

theorem v3_pos : 0 < v 3 := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (by norm_num))

include h3 h2

theorem v4 : v 4 = 1 := by simpa [show (4 : ℂ) = 2 ^ 2 * 3 ^ 0 by norm_num] using v23 v h2 2 0
theorem v12 : v 12 = v 3 := by simpa [show (12 : ℂ) = 2 ^ 2 * 3 ^ 1 by norm_num] using v23 v h2 2 1
theorem v16 : v 16 = 1 := by simpa [show (16 : ℂ) = 2 ^ 4 * 3 ^ 0 by norm_num] using v23 v h2 4 0
theorem v48 : v 48 = v 3 := by simpa [show (48 : ℂ) = 2 ^ 4 * 3 ^ 1 by norm_num] using v23 v h2 4 1
theorem v64 : v 64 = 1 := by simpa [show (64 : ℂ) = 2 ^ 6 * 3 ^ 0 by norm_num] using v23 v h2 6 0

/-- `v X = 1` on a finite `φ`-stable `T ∌ 0`. -/
theorem dyn_unit (T : Set ℂ) (hT : T.Finite) (h0 : ∀ X ∈ T, X ≠ 0)
    (hφ : ∀ X ∈ T, -(X ^ 3 - 64) / (3 * X ^ 2) ∈ T) : ∀ X ∈ T, v X = 1 := by
  have hγ := v3_pos v
  -- the relation `v(φX) · v3 · (vX)² = v(X³ − 64)`
  have rel : ∀ X ∈ T, v (-(X ^ 3 - 64) / (3 * X ^ 2)) * v 3 * v X ^ 2 = v (X ^ 3 - 64) := by
    intro X hX
    have hX0 := h0 X hX
    rw [← Valuation.map_neg v (X ^ 3 - 64), ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  -- upper bound
  have up : ∀ X ∈ T, v X ≤ 1 := by
    intro X hX
    obtain ⟨X0, hX0, hmax⟩ := Set.exists_max_image T v hT ⟨X, hX⟩
    refine le_trans (hmax X hX) ?_
    by_contra hlt
    push_neg at hlt
    set M := v X0
    have hM0 : 0 < M := lt_trans zero_lt_one hlt
    have hM3 : v (X0 ^ 3) = M ^ 3 := map_pow _ _ _
    have e : v (X0 ^ 3 - 64) = M ^ 3 := by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by
        rw [Valuation.map_neg, v64 v h3 h2, hM3]; exact one_lt_pow₀ hlt (by norm_num)), hM3]
    have r := rel X0 hX0
    rw [e] at r
    have hb := hmax _ (hφ X0 hX0)
    have : M ^ 3 < M ^ 3 := calc
      M ^ 3 = v (-(X0 ^ 3 - 64) / (3 * X0 ^ 2)) * v 3 * M ^ 2 := r.symm
      _ ≤ M * v 3 * M ^ 2 := by gcongr
      _ < M * 1 * M ^ 2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3 hM0) (pow_pos hM0 2)
      _ = M ^ 3 := by rw [mul_one, ← pow_succ']
    exact lt_irrefl _ this
  intro X hX
  refine le_antisymm (up X hX) ?_
  obtain ⟨X0, hX0, hmin⟩ := Set.exists_min_image T v hT ⟨X, hX⟩
  refine le_trans ?_ (hmin X hX)
  by_contra hlt
  push_neg at hlt
  set m := v X0
  have hm0 : 0 < m := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (h0 X0 hX0))
  have hm3 : v (X0 ^ 3) = m ^ 3 := map_pow _ _ _
  have e : v (X0 ^ 3 - 64) = 1 := by
    rw [show X0 ^ 3 - 64 = -64 + X0 ^ 3 by ring, Valuation.map_add_eq_of_lt_left _ (by
      rw [Valuation.map_neg, v64 v h3 h2, hm3]; exact pow_lt_one₀ (le_of_lt hm0) hlt (by norm_num)),
      Valuation.map_neg, v64 v h3 h2]
  have r := rel X0 hX0
  rw [e] at r
  have hb := up _ (hφ X0 hX0)
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hm0) (le_of_lt hlt)
  have : (1 : Γ) < 1 := calc
    1 = v (-(X0 ^ 3 - 64) / (3 * X0 ^ 2)) * v 3 * m ^ 2 := r.symm
    _ ≤ 1 * v 3 * 1 := by gcongr
    _ = v 3 := by rw [one_mul, mul_one]
    _ < 1 := h3
  exact lt_irrefl _ this

/-- `v(X³ − 16) < v 3` on a finite `φ`-stable `T ∌ 0` with `X³ ≠ 16`. -/
theorem dyn_eps (T : Set ℂ) (hT : T.Finite) (h0 : ∀ X ∈ T, X ≠ 0) (h16 : ∀ X ∈ T, X ^ 3 ≠ 16)
    (hφ : ∀ X ∈ T, -(X ^ 3 - 64) / (3 * X ^ 2) ∈ T) : ∀ X ∈ T, v (X ^ 3 - 16) < v 3 := by
  have hγ := v3_pos v
  have hu := dyn_unit v h3 h2 T hT h0 hφ
  intro X hX
  obtain ⟨X0, hX0, hmax⟩ := Set.exists_max_image T (fun X => v (X ^ 3 - 16)) hT ⟨X, hX⟩
  refine lt_of_le_of_lt (hmax X hX) ?_
  by_contra hle
  push_neg at hle
  set M := v (X0 ^ 3 - 16) with hMdef
  set γ := v 3 with hγdef
  have hM0 : 0 < M := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (sub_ne_zero.2 (h16 X0 hX0)))
  have hγ1 : γ ^ 2 < γ := by
    calc γ ^ 2 = γ * γ := pow_two γ
      _ < γ * 1 := mul_lt_mul_of_pos_left h3 hγ
      _ = γ := mul_one _
  have hγM : γ ^ 2 < M := lt_of_lt_of_le hγ1 hle
  have hMM : γ ^ 2 ≤ M ^ 2 := by
    calc γ ^ 2 = γ * γ := pow_two γ
      _ ≤ M * M := mul_le_mul' hle hle
      _ = M ^ 2 := (pow_two M).symm
  have hγ3 : γ ^ 3 < M ^ 2 := by
    calc γ ^ 3 = γ ^ 2 * γ := pow_succ γ 2
      _ < γ ^ 2 * 1 := mul_lt_mul_of_pos_left h3 (pow_pos hγ 2)
      _ = γ ^ 2 := mul_one _
      _ ≤ M ^ 2 := hMM
  have hγ4 : γ ^ 4 < M ^ 2 := by
    calc γ ^ 4 = γ ^ 3 * γ := pow_succ γ 3
      _ < γ ^ 3 * 1 := mul_lt_mul_of_pos_left h3 (pow_pos hγ 3)
      _ = γ ^ 3 := mul_one _
      _ < M ^ 2 := hγ3
  set E := X0 ^ 3 - 16 with hE
  have v1 : v (20736 * E) = γ ^ 4 * M := by
    rw [map_mul, show (20736 : ℂ) = 2 ^ 8 * 3 ^ 4 by norm_num, v23 v h2]
  have v2 : v (288 * E ^ 2) = γ ^ 2 * M ^ 2 := by
    rw [map_mul, map_pow, show (288 : ℂ) = 2 ^ 5 * 3 ^ 2 by norm_num, v23 v h2]
  have v3' : v (E ^ 3) = M ^ 3 := map_pow _ _ _
  have l1 : γ ^ 4 * M < M ^ 3 := by
    calc γ ^ 4 * M = M * γ ^ 4 := mul_comm _ _
      _ < M * M ^ 2 := mul_lt_mul_of_pos_left hγ4 hM0
      _ = M ^ 3 := (pow_succ' M 2).symm
  have l2 : γ ^ 2 * M ^ 2 < M ^ 3 := by
    calc γ ^ 2 * M ^ 2 = M ^ 2 * γ ^ 2 := mul_comm _ _
      _ < M ^ 2 * M := mul_lt_mul_of_pos_left hγM (pow_pos hM0 2)
      _ = M ^ 3 := (pow_succ M 2).symm
  have hsum : v (20736 * E + 288 * E ^ 2 + E ^ 3) = M ^ 3 := by
    rw [Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ (by rw [v1, v3']; exact l1)
      (by rw [v2, v3']; exact l2)), v3']
  have hX01 := hu X0 hX0
  have rel : v ((-(X0 ^ 3 - 64) / (3 * X0 ^ 2)) ^ 3 - 16) * γ ^ 3 = M ^ 3 := by
    rw [phi_cube_sub (h0 X0 hX0), map_div₀, Valuation.map_neg, hsum, map_mul, map_pow,
      show (27 : ℂ) = 2 ^ 0 * 3 ^ 3 by norm_num, v23 v h2, hX01]
    have : γ ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt hγ)
    rw [one_pow, mul_one, div_mul_cancel₀ _ this]
  have hb := hmax _ (hφ X0 hX0)
  simp only at hb
  have : M ^ 3 < M ^ 3 := calc
    M ^ 3 = v ((-(X0 ^ 3 - 64) / (3 * X0 ^ 2)) ^ 3 - 16) * γ ^ 3 := rel.symm
    _ ≤ M * γ ^ 3 := by gcongr
    _ < M * M ^ 2 := mul_lt_mul_of_pos_left hγ3 hM0
    _ = M ^ 3 := (pow_succ' M 2).symm
  exact lt_irrefl _ this

/-- **The `3`-adic congruence**: on a finite `φ`-stable `T ∌ 0` with `X³ ≠ 16`, `X³ ≠ 64` and
`v(48X/(X³ − 64) + 4) < 1`. -/
theorem dyn_t4 (T : Set ℂ) (hT : T.Finite) (h0 : ∀ X ∈ T, X ≠ 0) (h16 : ∀ X ∈ T, X ^ 3 ≠ 16)
    (hφ : ∀ X ∈ T, -(X ^ 3 - 64) / (3 * X ^ 2) ∈ T) :
    ∀ X ∈ T, X ^ 3 ≠ 64 ∧ v (48 * X / (X ^ 3 - 64) + 4) < 1 := by
  have hγ := v3_pos v
  intro X hX
  have hu := dyn_unit v h3 h2 T hT h0 hφ X hX
  have he := dyn_eps v h3 h2 T hT h0 h16 hφ X hX
  have hden : v (X ^ 3 - 64) = v 3 := by
    rw [show X ^ 3 - 64 = -48 + (X ^ 3 - 16) by ring, Valuation.map_add_eq_of_lt_left _ (by
      rwa [Valuation.map_neg, v48 v h3 h2]), Valuation.map_neg, v48 v h3 h2]
  have hne : X ^ 3 - 64 ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hden]; exact ne_of_gt hγ)
  refine ⟨fun h => hne (by rw [h]; ring), ?_⟩
  -- `v(X − 4) < 1`
  have hX4 : v (X - 4) < 1 := by
    have hc : v ((X - 4) ^ 3) < 1 := by
      rw [show (X - 4) ^ 3 = (X ^ 3 - 16) + (-48) + (-(12 * X ^ 2)) + 48 * X by ring]
      refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
        (lt_trans he h3) ?_) ?_) ?_
      · rw [Valuation.map_neg, v48 v h3 h2]; exact h3
      · rw [Valuation.map_neg, map_mul, map_pow, v12 v h3 h2, hu, one_pow, mul_one]; exact h3
      · rw [map_mul, v48 v h3 h2, hu, mul_one]; exact h3
    by_contra hge
    push_neg at hge
    rw [map_pow] at hc
    exact absurd hc (not_lt.2 (one_le_pow₀ hge))
  have hnum : v (4 * (X ^ 3 - 16) + 48 * (X - 4)) < v 3 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, v4 v h3 h2, one_mul]; exact he
    · rw [map_mul, v48 v h3 h2]
      calc v 3 * v (X - 4) < v 3 * 1 := mul_lt_mul_of_pos_left hX4 hγ
        _ = v 3 := mul_one _
  have e : 48 * X / (X ^ 3 - 64) + 4 = (4 * (X ^ 3 - 16) + 48 * (X - 4)) / (X ^ 3 - 64) := by
    field_simp
    ring
  rw [e, map_div₀, hden]
  rw [div_lt_one₀ hγ]
  exact hnum

end Val

/-! ## A valuation with `v 3 < 1` -/

/-- **A `3`-adic valuation on `ℂ`**. -/
theorem exists_val3 : ∃ B : ValuationSubring ℂ, B.valuation 3 < 1 ∧ B.valuation 2 = 1 ∧
    (∀ n : ℤ, B.valuation (n : ℂ) ≤ 1) := by
  let A : Subring ℂ := ⊥
  have h3A : (3 : ℂ) ∈ A := by
    show (3 : ℂ) ∈ (⊥ : Subring ℂ)
    exact Subring.mem_bot.2 ⟨3, by norm_num⟩
  let I : Ideal A := Ideal.span {⟨3, h3A⟩}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := by rw [h]; trivial
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨n, hn⟩ := Subring.mem_bot.1 a.2
    have e := congrArg Subtype.val ha
    simp only [Subring.coe_mul] at e
    rw [← hn] at e
    have : ((n * 3 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact e
    have := Int.cast_injective this
    omega
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have h3 : B.valuation 3 < 1 := by
    have : (3 : ℂ) ∈ B.nonunits := hB ⟨⟨3, h3A⟩, Ideal.subset_span rfl, rfl⟩
    exact (B.mem_nonunits_iff).1 this
  have hint : ∀ n : ℤ, B.valuation (n : ℂ) ≤ 1 := fun n =>
    (B.valuation_le_one_iff _).2 (intCast_mem B n)
  refine ⟨B, h3, ?_, hint⟩
  refine le_antisymm (by simpa using hint 2) ?_
  by_contra hlt
  push_neg at hlt
  have : B.valuation (3 + -2) < 1 :=
    Valuation.map_add_lt _ h3 (by rw [Valuation.map_neg]; exact hlt)
  norm_num at this

/-- `v n = 1` for `3 ∤ n`. -/
theorem val3_unit {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ) (h3 : v 3 < 1)
    (h2 : v 2 = 1) (hint : ∀ n : ℤ, v (n : ℂ) ≤ 1) {n : ℤ} (hn : ¬ (3 : ℤ) ∣ n) : v (n : ℂ) = 1 := by
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have e : (n : ℂ) = ((n % 3 : ℤ) : ℂ) + 3 * ((n / 3 : ℤ) : ℂ) := by
    have := congrArg (fun m : ℤ => (m : ℂ)) (Int.emod_add_mul_ediv n 3)
    push_cast at this ⊢
    exact this.symm
  have h3q : v (3 * ((n / 3 : ℤ) : ℂ)) < 1 := by
    rw [map_mul]
    calc v 3 * v ((n / 3 : ℤ) : ℂ) ≤ v 3 * 1 := by gcongr; exact hint _
      _ = v 3 := mul_one _
      _ < 1 := h3
  have hr1 : v ((n % 3 : ℤ) : ℂ) = 1 := by
    rcases hr with h | h <;> rw [h] <;> simp [h2]
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hr1]; exact h3q), hr1]

end RVZInert

/-- info: 'RVZInert.dyn_t4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.dyn_t4

/-- info: 'RVZInert.exists_val3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.exists_val3
