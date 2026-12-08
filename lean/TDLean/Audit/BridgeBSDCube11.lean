/-
  TDLean.Audit.BridgeBSDCube11 -- **BSD (rank part) for `x³ + y³ = 11`** (classical).

  `E_11 = Ecs 11 : Y² = X³ − 432 · 121`, minimal model `y² + y = x³ − 817` (`WX (−817)`, conductor
  `1089 = 9 · 11²`), `rank E_11(ℚ) = 0` (`BridgeBSDCubeRank.Ecs_rank`, `11 ≡ 2 (mod 9)`).

  * `cont_A11`: `Λ₁₁` of `BSDCube11Cert` (the `p ≡ 2 (mod 9)` functional equation of `BSDCube2FE4` at
    `p = 11`, in `aₙ` of `WX (−817)`) is a continuation package `ContE` of `BridgeBSDeL`;
  * `FE11_one_ne`: its entire `L`-function does not vanish at `1`, from the choice-free certificate
    `Re Λ₁₁(1) ≥ 4` (`LamA11_one_apart`);
  * **`BSD_E11`**, **`ledger_E11`**: BSD (rank part) for `x³ + y³ = 11` at a minimal model, and the
    ledger entries `ContinuationHyp (Ecs 11) ∧ BSDRankHyp (Ecs 11)`; every entire continuation of the
    `L`-series of every global minimal model is `FE` (`L_eq_of_minimal`, `entire_eq_of_agree`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDCube5
import TDLean.Audit.BridgeBSDCube2FE
import TDLean.Millennium.BSDCube11Cert

namespace TDLean.Audit.BridgeBSDCube11

open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open WeierstrassCurve

theorem k11 : (-(27 * ((11 : ℕ) : ℤ) ^ 2 + 1) / 4) = -817 := by norm_num

/-- `y² + y = x³ − 817` is a global minimal model of `x³ + y³ = 11`. -/
theorem E11_minimal : IsMinimalModel (BSDSMinimal.WX (-817)) (Ecs 11) := by
  have h := Ecs_minimal SX.CS.isPrime11C (by norm_num) (by norm_num)
  rwa [k11] at h

theorem E11_rank : Module.rank ℤ (Ecs 11).toAffine.Point = 0 :=
  Ecs_rank SX.CS.isPrime11C (Or.inl (by norm_num))

instance E11_isElliptic : (Ecs 11).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    simp only [Δ, b₂, b₄, b₆, b₈, Ecs, BSDSMinimal.EQ]
    norm_num)⟩

theorem cont_A11 : BridgeBSDeL.ContE SX.CS.sc11 SX.CS.a11 SX.CS.a11_bd (SX.WXc (-817)) := by
  have h := SX.CS.LamA11_feq
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- The entire `L`-function of `y² + y = x³ − 817`. -/
noncomputable abbrev F11 : ℂ → ℂ := BridgeBSDeL.FE SX.CS.sc11 SX.CS.a11_bd

theorem F11_diff : Differentiable ℂ F11 := BridgeBSDeL.differentiable_FE _ _ cont_A11

theorem F11_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : F11 s = L (BSDSMinimal.WX (-817)) s :=
  BridgeBSDeL.FE_eq_L _ _ cont_A11 hs

/-- **`L(x³ + y³ = 11, 1) ≠ 0`**: from `Re Λ₁₁(1) ≥ 4` (choice-free). -/
theorem F11_one_ne : F11 1 ≠ 0 := BridgeBSDeL.FE_one_ne_zero _ _ SX.CS.LamA11_one_apart

/-- Every entire continuation of `L` at a minimal model of `E_11` is `F11`. -/
theorem cont_eq_F11 {W : WeierstrassCurve ℤ} (hW : IsMinimalModel W (Ecs 11)) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hFL : ∀ s : ℂ, 3 / 2 < s.re → F s = L W s) : F = F11 := by
  have hL : L W = L (BSDSMinimal.WX (-817)) := L_eq_of_minimal E11_minimal hW
  exact entire_eq_of_agree hF F11_diff fun s hs => by rw [hFL s hs, hL, F11_eq_L hs]

theorem cont_E11 : ContinuationHyp (Ecs 11) :=
  ⟨_, E11_minimal, F11, F11_diff, fun _ hs => F11_eq_L hs⟩

theorem rank_E11 : BSDRankHyp (Ecs 11) := fun W hW F hF hFL => by
  refine ⟨0, by rw [E11_rank]; simp, ?_⟩
  rw [cont_eq_F11 hW hF hFL]
  have := analyticOrderAt_eq_zero.mpr (Or.inr F11_one_ne)
  simpa using this

/-- **The ledger entries for `x³ + y³ = 11`**: continuation and rank hypotheses hold. -/
theorem ledger_E11 : ContinuationHyp (Ecs 11) ∧ BSDRankHyp (Ecs 11) := ⟨cont_E11, rank_E11⟩

/-- **BSD (rank part) for `x³ + y³ = 11`**, at a minimal model. -/
theorem BSD_E11 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 11) ∧ BSDAt W (Ecs 11) :=
  hyps_imp_bsd cont_E11 rank_E11

end TDLean.Audit.BridgeBSDCube11

/-- info: 'TDLean.Audit.BridgeBSDCube11.BSD_E11' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube11.BSD_E11

/-- info: 'TDLean.Audit.BridgeBSDCube11.ledger_E11' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube11.ledger_E11
