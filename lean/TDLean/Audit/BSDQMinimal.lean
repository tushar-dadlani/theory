import TDLean.Audit.BSDHyp
import TDLean.Millennium.BSDQAp

/-!
# Quartic twists: `y² = x³ − Dx` is a global minimal model for every fourth-power-free `D` (classical)

`ED D : WeierstrassCurve ℚ` is `y² = x³ − Dx` and `QT.WD D` its integral model (`Δ = 2⁶D³`,
`c₄ = 48D`, `c₆ = 0`). Let `W'` be any integral model, `C • ED D = W'` over `ℚ`, and
`u = C.u⁻¹`, so `Δ' = u¹²Δ` and `c₄' = u⁴c₄`, `c₆' = u⁶c₆ = 0`.

* odd `p`: `v_p(Δ) = 3 v_p(D) ≤ 9 < 12`, so `0 ≤ v_p(Δ') = 12 v_p(u) + v_p(Δ)` forces `v_p(u) ≥ 0`;
* `p = 2` (the necessary direction of Kraus's criterion, a parity check): an integral model with
  `c₆ = 0` has `a₁`, `a₃` even and so `16 ∣ c₄` (`c4_dvd16_of_c6`); then
  `4 ≤ v₂(c₄') = 4 v₂(u) + 4 + v₂(D)` with `v₂(D) ≤ 3` forces `v₂(u) ≥ 0`.

In both cases `v_p(Δ') = 12 v_p(u) + v_p(Δ) ≥ v_p(Δ)`:

**`WD_minimal`**: `IsMinimalModel (QT.WD D) (ED D)` for every `D ≠ 0` with `p⁴ ∤ D` for all
primes `p`.
-/

namespace TDLean.Audit.BSDQMinimal

open TDLean.Millennium.BSD WeierstrassCurve

/-- The quartic twist `y² = x³ − Dx` over `ℚ`. -/
def ED (D : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -D, 0⟩

/-- `D` is fourth-power-free. -/
def FourthPowerFree (D : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ D)

theorem ED_disc (D : ℤ) : (ED D).Δ = 64 * (D : ℚ) ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ED]
  ring

theorem ED_c4 (D : ℤ) : (ED D).c₄ = 48 * (D : ℚ) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ED]
  ring

theorem ED_c6 (D : ℤ) : (ED D).c₆ = 0 := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    ED]
  ring

theorem WD_model (D : ℤ) : IsModelOf (QT.WD D) (ED D) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [ED, QT.WD, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- **Kraus at 2, necessary direction (the case `c₆ = 0`)**: an integral model with `c₆ = 0` has
`16 ∣ c₄`. -/
theorem c4_dvd16_of_c6 (W : WeierstrassCurve ℤ) (h : W.c₆ = 0) : (16 : ℤ) ∣ W.c₄ := by
  have h6 : -(W.a₁ ^ 2 + 4 * W.a₂) ^ 3 + 36 * (W.a₁ ^ 2 + 4 * W.a₂) * (W.a₁ * W.a₃ + 2 * W.a₄)
      - 216 * (W.a₃ ^ 2 + 4 * W.a₆) = 0 := by
    rw [← h]; simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring
  have hc4 : W.c₄ = (W.a₁ ^ 2 + 4 * W.a₂) ^ 2 - 24 * (W.a₁ * W.a₃ + 2 * W.a₄) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  -- `a₁` is even
  obtain ⟨s, hs⟩ : Even W.a₁ := by
    by_contra ho
    rw [Int.not_even_iff_odd] at ho
    have hodd : Odd ((W.a₁ ^ 2 + 4 * W.a₂) ^ 3) :=
      (Odd.add_even (ho.pow) ⟨2 * W.a₂, by ring⟩).pow
    have hev : Even ((W.a₁ ^ 2 + 4 * W.a₂) ^ 3) := ⟨18 * (W.a₁ ^ 2 + 4 * W.a₂) *
      (W.a₁ * W.a₃ + 2 * W.a₄) - 108 * (W.a₃ ^ 2 + 4 * W.a₆), by linear_combination -h6⟩
    exact (Int.not_even_iff_odd.mpr hodd) hev
  -- `a₃` is even
  obtain ⟨t, ht⟩ : Even W.a₃ := by
    by_contra ho
    rw [Int.not_even_iff_odd] at ho
    have hodd : Odd (27 * (W.a₃ ^ 2 + 4 * W.a₆)) :=
      Odd.mul ⟨13, by norm_num⟩ (Odd.add_even ho.pow ⟨2 * W.a₆, by ring⟩)
    have hev : Even (27 * (W.a₃ ^ 2 + 4 * W.a₆)) := by
      refine ⟨18 * (s * s + W.a₂) * (s * W.a₃ + W.a₄) - 4 * (s * s + W.a₂) ^ 3, ?_⟩
      rw [hs] at h6
      refine mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination -h6
    exact (Int.not_even_iff_odd.mpr hodd) hev
  rw [hc4, hs, ht]
  exact ⟨(s * s + W.a₂) ^ 2 - 6 * s * t - 3 * W.a₄, by ring⟩

theorem val_le_three {D : ℤ} (hD4 : FourthPowerFree D) (p : ℕ) (hp : p.Prime) :
    padicValInt p D ≤ 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra h
  exact hD4 p hp ((padicValInt_dvd_iff 4 D).mpr (Or.inr (by omega)))

/-- **`y² = x³ − Dx` is a global minimal model of `E_D` for every fourth-power-free `D ≠ 0`.** -/
theorem WD_minimal (D : ℤ) (hD0 : D ≠ 0) (hD4 : FourthPowerFree D) :
    IsMinimalModel (QT.WD D) (ED D) := by
  refine ⟨WD_model D, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, ED_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  have hDel : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * (64 * (D : ℚ) ^ 3) := by rw [hΔ]; simp
  have hv := congrArg (padicValRat p) hDel
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by positivity),
    padicValRat.pow hu, padicValRat.mul (by norm_num) (pow_ne_zero _ hDq),
    padicValRat.pow hDq, padicValRat.of_int] at hv
  have hWD : (QT.WD D).Δ = 64 * D ^ 3 := by
    rw [QT.WD_disc]
  have hWv : (padicValInt p (QT.WD D).Δ : ℤ) =
      padicValRat p (64 : ℚ) + 3 * (padicValInt p D : ℤ) := by
    rw [← padicValRat.of_int, hWD]; push_cast
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hDq), padicValRat.pow hDq,
      padicValRat.of_int]
    push_cast; ring
  have hD3 := val_le_three hD4 p hp
  have h0' : (0 : ℤ) ≤ padicValInt p W'.Δ := Int.natCast_nonneg _
  -- `v_p(u) ≥ 0`
  have hu0 : 0 ≤ padicValRat p u := by
    by_cases h2 : p = 2
    · subst h2
      have hc := congrArg WeierstrassCurve.c₄ hC
      rw [variableChange_c₄, ED_c4, WeierstrassCurve.baseChange, map_c₄] at hc
      have hc6 := congrArg WeierstrassCurve.c₆ hC
      rw [variableChange_c₆, ED_c6, WeierstrassCurve.baseChange, map_c₆, mul_zero] at hc6
      have hc6' : W'.c₆ = 0 := by simpa using hc6.symm
      obtain ⟨k, hk⟩ := c4_dvd16_of_c6 W' hc6'
      have hcq : ((16 * k : ℤ) : ℚ) = u ^ 4 * (48 * (D : ℚ)) := by rw [← hk, hc]; simp
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp only [mul_zero, Int.cast_zero] at hcq
        exact (mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) hDq)) hcq.symm
      have hv2 := congrArg (padicValRat 2) hcq
      rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by positivity),
        padicValRat.pow hu, padicValRat.mul (by norm_num) hDq, padicValRat.of_int] at hv2
      have e16 : padicValInt 2 (16 * k) = 4 + padicValInt 2 k := by
        rw [padicValInt.mul (by norm_num) hk0, show (16 : ℤ) = ((2 ^ 4 : ℕ) : ℤ) by norm_num,
          padicValInt.of_nat, padicValNat.prime_pow]
      have e48 : padicValRat 2 (48 : ℚ) = 4 := by
        rw [show (48 : ℚ) = ((2 ^ 4 * 3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
        norm_num
      rw [e16, e48] at hv2
      push_cast at hv2
      have : (0 : ℤ) ≤ padicValInt 2 k := Int.natCast_nonneg _
      omega
    · have e64 : padicValRat p (64 : ℚ) = 0 := by
        rw [show (64 : ℚ) = ((2 ^ 6 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
        norm_cast
        rw [padicValNat.pow _ (by norm_num), padicValNat_primes h2, mul_zero]
      rw [e64] at hv
      omega
  have : (padicValInt p (QT.WD D).Δ : ℤ) ≤ padicValInt p W'.Δ := by
    rw [hWv, hv]; push_cast; omega
  exact_mod_cast this

end TDLean.Audit.BSDQMinimal

/-- info: 'TDLean.Audit.BSDQMinimal.c4_dvd16_of_c6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDQMinimal.c4_dvd16_of_c6

/-- info: 'TDLean.Audit.BSDQMinimal.WD_minimal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDQMinimal.WD_minimal
