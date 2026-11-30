import TDLean.Millennium.BSDLOneGlue
import TDLean.Millennium.BSDRankBridge

/-!
# BSD for `y² = x³ − x` (Cremona 32a2): the Clay rank statement holds (classical)

* `W32_minimal : IsMinimalModel W32 E32`: the model `y² = x³ − x` (`Δ = 2⁶`) is a global minimal
  model of `E32`. For any integral model `W'`, `Δ' = u^{−12} · 2⁶` (mathlib's `variableChange_Δ`),
  so `v_p(Δ') = v_p(2⁶) − 12 v_p(u) ≥ 0`. Since `v_p(2⁶) ≤ 6 < 12`, this forces `v_p(u) ≤ 0`, hence
  `v_p(Δ') ≥ v_p(Δ)`.
* **`BSD_W32 : BSDAt W32 E32`**: `L(E, s)` has the entire continuation `Lcont` (`BSDTheta`), which
  does not vanish at `s = 1` (`BSDLOneGlue`: `L(E, 1) = 2S > 0`), and `rank E(ℚ) = 0`
  (`BSDRankBridge`, Fermat's descent).
* **`BSD_E32`**: the conclusion of `BirchSwinnertonDyer` for this curve:
  `∃ W, IsMinimalModel W E32 ∧ BSDAt W E32`.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve

theorem W32_disc : CF.W32.Δ = 64 := by decide

theorem E32_disc : E32.Δ = 64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E32]
  norm_num

theorem W32_model : IsModelOf CF.W32 E32 := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [E32, CF.W32, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma val_64_le (p : ℕ) [hp : Fact p.Prime] : padicValNat p 64 ≤ 6 := by
  have h1 : p ^ padicValNat p 64 ≤ 64 := Nat.le_of_dvd (by norm_num) pow_padicValNat_dvd
  have h2 : 2 ^ padicValNat p 64 ≤ p ^ padicValNat p 64 :=
    Nat.pow_le_pow_left hp.out.two_le _
  by_contra h
  have h3 : 2 ^ 7 ≤ 2 ^ padicValNat p 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **`y² = x³ − x` is a global minimal model of `E32`.** -/
theorem W32_minimal : IsMinimalModel CF.W32 E32 := by
  refine ⟨W32_model, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, E32_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * 64 := by
    rw [hΔ]; simp
  have hv := congrArg (padicValRat p) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by norm_num),
    padicValRat.pow hu] at hv
  have h64 : padicValRat p (64 : ℚ) = (padicValNat p 64 : ℤ) := by
    exact_mod_cast padicValRat.of_nat (p := p) (n := 64)
  rw [h64] at hv
  have hle := val_64_le p
  have hW : padicValInt p CF.W32.Δ = padicValNat p 64 := by
    rw [W32_disc]; rfl
  rw [hW]
  have hu0 : 0 ≤ padicValRat p u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt p W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

/-- **BSD at `y² = x³ − x`**: entire continuation, order of vanishing `0` at `s = 1`, rank `0`. -/
theorem BSD_W32 : BSDAt CF.W32 E32 :=
  ⟨Theta.Lcont, Theta.differentiable_Lcont, fun _ hs => Theta.Lcont_eq hs,
    0, by rw [E32_rank]; rfl, by rw [LOne.analyticOrderAt_Lcont_one]; rfl⟩

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − x`** (rank part, the Clay
statement, instantiated at Cremona 32a2). -/
theorem BSD_E32 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E32 ∧ BSDAt W E32 :=
  ⟨CF.W32, W32_minimal, BSD_W32⟩

end TDLean.Millennium.BSD
