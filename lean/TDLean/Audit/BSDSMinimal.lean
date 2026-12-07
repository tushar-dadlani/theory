import TDLean.Audit.BSDHyp
import TDLean.Millennium.BSDSApZ

/-!
# Sextic twists: the global minimal model of `y² = x³ + D`, `D` sixth-power-free (classical)

`EQ D : WeierstrassCurve ℚ` is `y² = x³ + D` (`Δ = −432 D² = −2⁴3³D²`, `c₄ = 0`,
`c₆ = −864 D = −2⁵3³D`). For an integral model `W'`, `C • EQ D = W'` over `ℚ`, `u = C.u⁻¹`:
`Δ' = u¹²Δ`, `c₆' = u⁶c₆`. With `d = v_p(D) ≤ 5`, `v = v_p(u)`:

* `p ≥ 5`: `0 ≤ 12v + 2d` forces `v ≥ 0`;
* `p = 3`: `kraus3` (an integral model has `3 ∣ c₆ ⇒ 27 ∣ c₆`); `v = −1` would force `d = 5` and
  `v₃(c₆') = 2`;
* `p = 2`: `kraus2` (an integral model has `c₆` odd, `c₆ ≡ 8 (mod 32)` or `32 ∣ c₆`); `v ≥ −1`, and
  `v = −1` forces `d = 4`, `v₂(c₆') = 3` and then `D/16 ≡ 1 (mod 4)`, i.e. `D ≡ 16 (mod 64)`.

So:

* **`ED_minimal`**: `y² = x³ + D` (`SX.ED D`) is a global minimal model of `EQ D` for every
  sixth-power-free `D ≠ 0` with `D ≢ 16 (mod 64)`;
* **`WX_minimal`**: for `D = 64k + 16` (sixth-power-free), `y² + y = x³ + k` (`WX k`, via
  `x = 4X`, `y = 8Y + 4`) is a global minimal model (e.g. `y² = x³ + 16` ↦ `y² + y = x³`);
* **`WS_minimal`**: `IsMinimalModel (WS D) (EQ D)` for every sixth-power-free `D ≠ 0`.
-/

namespace TDLean.Audit.BSDSMinimal

open TDLean.Millennium.BSD WeierstrassCurve

/-- The sextic twist `y² = x³ + D` over `ℚ`. -/
def EQ (D : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, D⟩

/-- `D` is sixth-power-free. -/
def SixthPowerFree (D : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 6 ∣ D)

/-- `y² + y = x³ + k`. -/
def WX (k : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, k⟩

/-- **The minimal model of `y² = x³ + D`.** -/
def WS (D : ℤ) : WeierstrassCurve ℤ :=
  if D % 64 = 16 then WX ((D - 16) / 64) else SX.ED D

theorem EQ_disc (D : ℤ) : (EQ D).Δ = -432 * (D : ℚ) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, EQ]
  ring

theorem EQ_c6 (D : ℤ) : (EQ D).c₆ = -864 * (D : ℚ) := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    EQ]
  ring

theorem ED_disc' (D : ℤ) : (SX.ED D).Δ = -432 * D ^ 2 := SX.ED_disc D

theorem WX_disc (k : ℤ) : (WX k).Δ = -27 * (4 * k + 1) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WX]
  ring

theorem ED_model (D : ℤ) : IsModelOf (SX.ED D) (EQ D) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [EQ, SX.ED, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem WX_model (k : ℤ) : IsModelOf (WX k) (EQ (64 * k + 16)) := by
  refine ⟨⟨Units.mk0 2 (by norm_num), 0, 0, 4⟩, ?_⟩
  ext
  · rw [variableChange_a₁]; simp [EQ, WX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · rw [variableChange_a₂]; simp [EQ, WX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · rw [variableChange_a₃]; simp [EQ, WX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num
  · rw [variableChange_a₄]; simp [EQ, WX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · rw [variableChange_a₆]; simp [EQ, WX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    ring

/-! ## Kraus's conditions at 2 and 3 (necessary direction) -/

/-- **Kraus at 3**: an integral model with `3 ∣ c₆` has `27 ∣ c₆`. -/
theorem kraus3 (W : WeierstrassCurve ℤ) (h : (3 : ℤ) ∣ W.c₆) : (27 : ℤ) ∣ W.c₆ := by
  have hc : W.c₆ = -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆ := rfl
  have h3 : (3 : ℤ) ∣ W.b₂ ^ 3 := by
    rw [show W.b₂ ^ 3 = 3 * (12 * W.b₂ * W.b₄ - 72 * W.b₆) - W.c₆ by rw [hc]; ring]
    exact dvd_sub (dvd_mul_right _ _) h
  obtain ⟨q, hq⟩ := Int.prime_three.dvd_of_dvd_pow h3
  rw [hc, hq]
  exact ⟨-q ^ 3 + 4 * q * W.b₄ - 8 * W.b₆, by ring⟩

/-- **Kraus at 2**: an integral model has `c₆` odd, `c₆ ≡ 8 (mod 32)` or `32 ∣ c₆`. -/
theorem kraus2 (W : WeierstrassCurve ℤ) :
    ¬ (2 : ℤ) ∣ W.c₆ ∨ W.c₆ % 32 = 8 ∨ (32 : ℤ) ∣ W.c₆ := by
  have hc : W.c₆ = -(W.a₁ ^ 2 + 4 * W.a₂) ^ 3 + 36 * (W.a₁ ^ 2 + 4 * W.a₂) *
      (W.a₁ * W.a₃ + 2 * W.a₄) - 216 * (W.a₃ ^ 2 + 4 * W.a₆) := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  rcases Int.even_or_odd W.a₁ with ⟨s, hs⟩ | ⟨s, hs⟩
  · rcases Int.even_or_odd W.a₃ with ⟨t, ht⟩ | ⟨t, ht⟩
    · right; right
      rw [hc, hs, ht]
      exact ⟨-2 * (s * s + W.a₂) ^ 3 + 9 * (s * s + W.a₂) * (2 * s * t + W.a₄)
        - 27 * (t * t + W.a₆), by ring⟩
    · right; left
      have e : W.c₆ = 32 * (-2 * (s * s + W.a₂) ^ 3 + 9 * (s * s + W.a₂) * (s * (2 * t + 1) + W.a₄)
        - 27 * (t * t + t + W.a₆) - 7) + 8 := by rw [hc, hs, ht]; ring
      omega
  · left
    have e : W.c₆ = 2 * (-4 * (2 * s ^ 2 + 2 * s + 2 * W.a₂) ^ 3
        - 6 * (2 * s ^ 2 + 2 * s + 2 * W.a₂) ^ 2 - 3 * (2 * s ^ 2 + 2 * s + 2 * W.a₂)
        + 18 * (4 * s ^ 2 + 4 * s + 1 + 4 * W.a₂) * ((2 * s + 1) * W.a₃ + 2 * W.a₄)
        - 108 * (W.a₃ ^ 2 + 4 * W.a₆) - 1) + 1 := by rw [hc, hs]; ring
    omega

/-! ## Valuations -/

theorem pv23 (p : ℕ) [hp : Fact p.Prime] (i j : ℕ) :
    padicValRat p ((2 ^ i * 3 ^ j : ℕ) : ℚ) = (if p = 2 then (i : ℤ) else 0) + (if p = 3 then (j : ℤ) else 0) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValRat.of_nat, padicValNat.mul (by positivity) (by positivity),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ (by norm_num)]
  by_cases h2 : p = 2
  · subst h2
    rw [padicValNat_self, padicValNat_primes (by norm_num : 2 ≠ 3)]; simp
  · by_cases h3 : p = 3
    · subst h3
      rw [padicValNat_self, padicValNat_primes (by norm_num : 3 ≠ 2)]; simp
    · rw [padicValNat_primes h2, padicValNat_primes h3]; simp [h2, h3]

theorem val_le_five {D : ℤ} (hD6 : SixthPowerFree D) (p : ℕ) (hp : p.Prime) :
    padicValInt p D ≤ 5 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra h
  exact hD6 p hp ((padicValInt_dvd_iff 6 D).mpr (Or.inr (by omega)))

/-- **The scaling valuation**: `v_p(u) ≥ 0` at odd `p`; `v₂(u) ≥ −1`, with `v₂(u) = −1` only if
`D ≡ 16 (mod 64)`. Also `v_p(Δ') = 12 v_p(u) + v_p(432) + 2 v_p(D)`. -/
theorem key (D : ℤ) (hD0 : D ≠ 0) (hD6 : SixthPowerFree D) (W' : WeierstrassCurve ℤ)
    (C : VariableChange ℚ) (hC : C • EQ D = W'.baseChange ℚ) (p : ℕ) (hp : p.Prime) :
    ((padicValInt p W'.Δ : ℤ) = 12 * padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ) +
        padicValRat p ((2 ^ 4 * 3 ^ 3 : ℕ) : ℚ) + 2 * (padicValInt p D : ℤ)) ∧
    (p ≠ 2 → 0 ≤ padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ)) ∧
    (p = 2 → -1 ≤ padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ) ∧
      (padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ) = -1 → D % 64 = 16)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hudef
  have hu : u ≠ 0 := Units.ne_zero _
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  -- discriminant
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, EQ_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  have hDel : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * (-((2 ^ 4 * 3 ^ 3 : ℕ) : ℚ) * (D : ℚ) ^ 2) := by
    rw [show ((W'.Δ : ℤ) : ℚ) = algebraMap ℤ ℚ W'.Δ from rfl, ← hΔ, hudef]; push_cast; ring
  have hv := congrArg (padicValRat p) hDel
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by positivity),
    padicValRat.pow hu, padicValRat.mul (by positivity) (pow_ne_zero _ hDq),
    padicValRat.neg, padicValRat.pow hDq, padicValRat.of_int] at hv
  -- `c₆`
  have hc := congrArg WeierstrassCurve.c₆ hC
  rw [variableChange_c₆, EQ_c6, WeierstrassCurve.baseChange, map_c₆] at hc
  have hcq : ((W'.c₆ : ℤ) : ℚ) = u ^ 6 * (-((2 ^ 5 * 3 ^ 3 : ℕ) : ℚ) * (D : ℚ)) := by
    rw [show ((W'.c₆ : ℤ) : ℚ) = algebraMap ℤ ℚ W'.c₆ from rfl, ← hc, hudef]; push_cast; ring
  have hc0 : W'.c₆ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hcq
    exact (mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by positivity) hDq)) hcq.symm
  have hw := congrArg (padicValRat p) hcq
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by positivity),
    padicValRat.pow hu, padicValRat.mul (by positivity) hDq,
    padicValRat.neg, padicValRat.of_int] at hw
  have hd5 := val_le_five hD6 p hp
  have hΔ0 : (0 : ℤ) ≤ padicValInt p W'.Δ := Int.natCast_nonneg _
  refine ⟨by rw [hv]; push_cast; ring, fun h2 => ?_, fun h2 => ?_⟩
  · rw [pv23, if_neg h2] at hv hw
    by_cases h3 : p = 3
    · rw [if_pos h3] at hv hw
      by_contra hneg
      -- `v = −1`, `d = 5`, `v₃(c₆') = 2`
      have hval : padicValInt p W'.c₆ = 2 := by push_cast at hv hw; omega
      subst h3
      have h9 : ((3 : ℕ) : ℤ) ^ 1 ∣ W'.c₆ := (padicValInt_dvd_iff 1 _).mpr (Or.inr (by omega))
      have h27 : ¬ ((3 : ℕ) : ℤ) ^ 3 ∣ W'.c₆ := fun h => by
        rcases (padicValInt_dvd_iff 3 _).mp h with h | h
        · exact hc0 h
        · omega
      exact h27 (by have := kraus3 W' (by simpa using h9); simpa using this)
    · rw [if_neg h3] at hv
      push_cast at hv; omega
  · subst h2
    rw [pv23] at hv hw
    simp only [show (2 : ℕ) ≠ 3 by decide, if_false] at hv hw
    push_cast at hv hw
    refine ⟨by omega, fun hm1 => ?_⟩
    have hd : padicValInt 2 D = 4 := by
      by_contra hne
      have hval4 : padicValInt 2 W'.c₆ = 4 := by omega
      have h16 : (16 : ℤ) ∣ W'.c₆ := by
        have := (padicValInt_dvd_iff (p := 2) 4 W'.c₆).mpr (Or.inr (by omega)); simpa using this
      have h32 : ¬ (32 : ℤ) ∣ W'.c₆ := fun h => by
        rcases (padicValInt_dvd_iff (p := 2) 5 W'.c₆).mp (by simpa using h) with h | h
        · exact hc0 h
        · omega
      rcases kraus2 W' with h | h | h
      · exact h (dvd_trans (by norm_num) h16)
      · omega
      · exact h32 h
    have hval : padicValInt 2 W'.c₆ = 3 := by omega
    -- `c₆' ≡ 8 (mod 32)`
    have h8 : (8 : ℤ) ∣ W'.c₆ := by
      have := (padicValInt_dvd_iff (p := 2) 3 W'.c₆).mpr (Or.inr (by omega)); simpa using this
    have h16 : ¬ (16 : ℤ) ∣ W'.c₆ := fun h => by
      rcases (padicValInt_dvd_iff (p := 2) 4 W'.c₆).mp (by simpa using h) with h | h
      · exact hc0 h
      · omega
    have hk : W'.c₆ % 32 = 8 := by
      rcases kraus2 W' with h | h | h
      · exact absurd (dvd_trans (by norm_num) h8) h
      · exact h
      · exact absurd (dvd_trans (by norm_num) h) h16
    -- `D = 16 D'`, `D'` odd
    have hD16 : (16 : ℤ) ∣ D := by
      have := (padicValInt_dvd_iff (p := 2) 4 D).mpr (Or.inr (by omega)); simpa using this
    obtain ⟨D', hD'⟩ := hD16
    -- `u = n/m`, `n` odd, `m = 2 m₂`, `m₂` odd
    set n := u.num with hn
    set m := u.den with hm
    have hvu : padicValRat 2 u = padicValInt 2 n - padicValNat 2 m := rfl
    have hn0 : n ≠ 0 := Rat.num_ne_zero.mpr hu
    have hm0 : m ≠ 0 := u.den_nz
    have hcop : n.natAbs.Coprime m := u.reduced
    have hvm : padicValNat 2 m = 1 := by
      by_contra hne
      have h1 : 1 ≤ padicValInt 2 n := by omega
      have hm2 : 2 ∣ m := by
        have := (padicValNat_dvd_iff_le (p := 2) hm0 (n := 1)).mpr (by omega); simpa using this
      have hn2 : (2 : ℤ) ∣ n := by
        have := (padicValInt_dvd_iff (p := 2) 1 n).mpr (Or.inr h1); simpa using this
      have hn2' : 2 ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr hn2
      have := Nat.eq_one_of_dvd_coprimes hcop hn2' hm2
      omega
    have hvn : padicValInt 2 n = 0 := by omega
    have hnodd : ¬ (2 : ℤ) ∣ n := fun h => by
      rcases (padicValInt_dvd_iff (p := 2) 1 n).mp (by simpa using h) with h | h
      · exact hn0 h
      · omega
    have hm2 : 2 ∣ m := by
      have := (padicValNat_dvd_iff_le (p := 2) hm0 (n := 1)).mpr (by omega); simpa using this
    have hm4 : ¬ 4 ∣ m := fun h => by
      have := (padicValNat_dvd_iff_le (p := 2) hm0 (n := 2)).mp (by simpa using h); omega
    obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, (m : ℤ) = 2 * (2 * b + 1) := ⟨((m : ℤ) / 2 - 1) / 2, by omega⟩
    -- the integral identity
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have hz : ((W'.c₆ * (m : ℤ) ^ 6 : ℤ) : ℚ) = ((n ^ 6 * (-(2 ^ 5 * 3 ^ 3) * D) : ℤ) : ℚ) := by
      have hun : u = (n : ℚ) / (m : ℚ) := (Rat.num_div_den u).symm
      push_cast
      rw [hcq, hun, div_pow]
      field_simp
      norm_num
    have hz' : W'.c₆ * (m : ℤ) ^ 6 = n ^ 6 * (-(2 ^ 5 * 3 ^ 3) * D) := by exact_mod_cast hz
    obtain ⟨j, hj⟩ : ∃ j, W'.c₆ = 32 * j + 8 := ⟨W'.c₆ / 32, by omega⟩
    rw [hj, hb, ha, hD'] at hz'
    have hred : (4 * j + 1) * (2 * b + 1) ^ 6 = -27 * (2 * a + 1) ^ 6 * D' := by
      refine mul_left_cancel₀ (show (512 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination hz'
    have e1 : (2 * b + 1) ^ 6 = 4 * (16 * (b ^ 2 + b) ^ 3 + 12 * (b ^ 2 + b) ^ 2 + 3 * (b ^ 2 + b)) + 1 := by
      ring
    have e2 : (2 * a + 1) ^ 6 = 4 * (16 * (a ^ 2 + a) ^ 3 + 12 * (a ^ 2 + a) ^ 2 + 3 * (a ^ 2 + a)) + 1 := by
      ring
    rw [e1, e2] at hred
    generalize 16 * (b ^ 2 + b) ^ 3 + 12 * (b ^ 2 + b) ^ 2 + 3 * (b ^ 2 + b) = Y at hred
    generalize 16 * (a ^ 2 + a) ^ 3 + 12 * (a ^ 2 + a) ^ 2 + 3 * (a ^ 2 + a) = X at hred
    have h' : 4 * (4 * (j * Y) + j + Y) + 1 = -108 * (X * D') - 27 * D' := by linear_combination hred
    generalize j * Y = A at h'
    generalize X * D' = B at h'
    omega

/-- **`y² = x³ + D` is a global minimal model** for every sixth-power-free `D ≠ 0`,
`D ≢ 16 (mod 64)`. -/
theorem ED_minimal (D : ℤ) (hD0 : D ≠ 0) (hD6 : SixthPowerFree D) (hex : ¬ D % 64 = 16) :
    IsMinimalModel (SX.ED D) (EQ D) := by
  refine ⟨ED_model D, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hv, hodd, h2⟩ := key D hD0 hD6 W' C hC p hp
  have hu0 : 0 ≤ padicValRat p ((C.u⁻¹ : ℚˣ) : ℚ) := by
    by_cases hp2 : p = 2
    · obtain ⟨h1, h1'⟩ := h2 hp2
      by_contra h
      exact hex (h1' (by omega))
    · exact hodd hp2
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  have hE : (padicValInt p (SX.ED D).Δ : ℤ) =
      padicValRat p ((2 ^ 4 * 3 ^ 3 : ℕ) : ℚ) + 2 * (padicValInt p D : ℤ) := by
    rw [← padicValRat.of_int, ED_disc']
    rw [show ((-432 * D ^ 2 : ℤ) : ℚ) = -((2 ^ 4 * 3 ^ 3 : ℕ) : ℚ) * (D : ℚ) ^ 2 by push_cast; ring,
      padicValRat.mul (by positivity) (pow_ne_zero _ hDq), padicValRat.neg, padicValRat.pow hDq,
      padicValRat.of_int]
    push_cast; ring
  have : (padicValInt p (SX.ED D).Δ : ℤ) ≤ padicValInt p W'.Δ := by rw [hE, hv]; omega
  exact_mod_cast this

/-- **`y² + y = x³ + k` is a global minimal model of `y² = x³ + (64k + 16)`** whenever
`64k + 16` is sixth-power-free. -/
theorem WX_minimal (k : ℤ) (hD6 : SixthPowerFree (64 * k + 16)) :
    IsMinimalModel (WX k) (EQ (64 * k + 16)) := by
  have hD0 : (64 * k + 16 : ℤ) ≠ 0 := by omega
  refine ⟨WX_model k, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hv, hodd, h2⟩ := key _ hD0 hD6 W' C hC p hp
  have h4k : (4 * k + 1 : ℚ) ≠ 0 := by
    have : (4 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hX : (padicValInt p (WX k).Δ : ℤ) = padicValRat p (27 : ℚ) + 2 * padicValRat p (4 * k + 1 : ℚ) := by
    rw [← padicValRat.of_int, WX_disc]
    push_cast
    rw [show (-27 * (4 * (k : ℚ) + 1) ^ 2) = -(27 * (4 * (k : ℚ) + 1) ^ 2) by ring, padicValRat.neg,
      padicValRat.mul (by norm_num) (pow_ne_zero _ h4k), padicValRat.pow h4k]
    push_cast; ring
  have hD : (padicValInt p (64 * k + 16) : ℤ) = padicValRat p (16 : ℚ) + padicValRat p (4 * k + 1 : ℚ) := by
    rw [← padicValRat.of_int]
    push_cast
    rw [show (64 * (k : ℚ) + 16) = 16 * (4 * k + 1) by ring, padicValRat.mul (by norm_num) h4k]
  have e432 : padicValRat p ((2 ^ 4 * 3 ^ 3 : ℕ) : ℚ) = padicValRat p ((2 ^ 0 * 3 ^ 3 : ℕ) : ℚ)
      + 4 * (if p = 2 then (1 : ℤ) else 0) := by
    rw [pv23, pv23]; split_ifs <;> simp
  have e27 : padicValRat p (27 : ℚ) = padicValRat p ((2 ^ 0 * 3 ^ 3 : ℕ) : ℚ) := by norm_num
  have e16 : padicValRat p (16 : ℚ) = 4 * (if p = 2 then (1 : ℤ) else 0) := by
    rw [show (16 : ℚ) = ((2 ^ 4 * 3 ^ 0 : ℕ) : ℚ) by norm_num, pv23]; split_ifs <;> simp_all
  have : (padicValInt p (WX k).Δ : ℤ) ≤ padicValInt p W'.Δ := by
    rw [hX, hv, hD, e432, e27, e16]
    by_cases hp2 : p = 2
    · rw [if_pos hp2]
      have := (h2 hp2).1
      omega
    · rw [if_neg hp2]
      have := hodd hp2
      omega
  exact_mod_cast this

/-- **The global minimal model of every sixth-power-free sextic twist.** -/
theorem WS_minimal (D : ℤ) (hD0 : D ≠ 0) (hD6 : SixthPowerFree D) : IsMinimalModel (WS D) (EQ D) := by
  unfold WS
  by_cases hex : D % 64 = 16
  · rw [if_pos hex]
    have e : D = 64 * ((D - 16) / 64) + 16 := by omega
    have hD6' : SixthPowerFree (64 * ((D - 16) / 64) + 16) := by rw [← e]; exact hD6
    have := WX_minimal ((D - 16) / 64) hD6'
    rwa [← e] at this
  · rw [if_neg hex]
    exact ED_minimal D hD0 hD6 hex

/-- `y² = x³ + 16` has minimal model `y² + y = x³`. -/
example : WS 16 = WX 0 := by unfold WS; rw [if_pos (by decide)]; rfl

end TDLean.Audit.BSDSMinimal

/-- info: 'TDLean.Audit.BSDSMinimal.WS_minimal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDSMinimal.WS_minimal
