import TDLean.Audit.BridgeBSDCubeMWDesc
import TDLean.Audit.BridgeBSDCubeMWTrip
import TDLean.Audit.BridgeBSDCubeR1Img

/-!
# Mordell–Weil for `x³ + y³ = p`, `p ≡ 2 (mod 3)`, and unconditional `rank = 1` (classical)

* `cover_inert`: for a prime `p ≡ 2 (mod 3)`, `p ≠ 2`, a finite `T ⊆ E(ℚ)` with `E(ℚ) = T + 3E(ℚ)`
  (`img_inert`, `cls_add`, `cls_zero_trip`: either some point has class `ω`, and then
  `T = {0, S, 2S}` by `cover3`, or every point has trivial class, and `T = {0}`; a point of class
  `ω²` gives one of class `ω` by negation);
* **`fg_Ecs`**: `AddGroup.FG E(ℚ)` (`fg_of_descent` with `ht_finite`, `ht_add_le`, `ht_trip`);
* **`rank_one_E17_uncond`, `rank_one_E53_uncond`, `rank_one_E71_uncond`, `rank_one_E89_uncond`**:
  `Module.rank ℤ E(ℚ) = 1`, no hypotheses.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeMW

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg

variable {p : ℕ}

theorem cls_mod {Y : ℚ} {k : ℕ} (h : Cls p Y k) : Cls p Y (k % 3) := by
  obtain ⟨g, hg⟩ := h
  have : omK ^ k = omK ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, om_cube, one_pow, one_mul]
  exact ⟨g, by rw [hg, this]⟩

theorem cover_inert (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ∃ T : Set (PtC p), T.Finite ∧ ∀ P : PtC p, ∃ R ∈ T, ∃ Q : PtC p, P + R = Q + Q + Q := by
  by_cases hex : ∃ X Y : ℚ, ∃ h : (Ecs p).toAffine.Nonsingular X Y, Cls p Y 1
  · obtain ⟨X, Y, h, hc⟩ := hex
    refine ⟨Set.range (fun k : Fin 3 => (k : ℕ) • Point.some X Y h), Set.finite_range _,
      fun P => ?_⟩
    obtain ⟨k, Q, hQ⟩ := cover3 hp hp2 (xi := omK) (fun _ _ h' => img_inert hp hp3 h') h hc P
    exact ⟨_, ⟨k, rfl⟩, Q, hQ⟩
  · refine ⟨{0}, Set.finite_singleton _, fun P => ⟨0, rfl, ?_⟩⟩
    rw [add_zero]
    cases P with
    | zero => exact ⟨0, by simp; rfl⟩
    | some X Y h =>
      obtain ⟨k, hk⟩ := img_inert hp hp3 h
      have hk3 := cls_mod hk
      have h0 : k % 3 = 0 := by
        by_contra hne
        apply hex
        have e := eqn_of_nsC h
        have h' := nsC hp.ne_zero (show (-Y) ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2 by rw [← e]; ring)
        rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with h1 | h1
        · exact ⟨X, Y, h, h1 ▸ hk3⟩
        · have := cls_mod (cls_neg hp.ne_zero e hk3)
          rw [h1] at this
          exact ⟨X, -Y, h', this⟩
      obtain ⟨Q, hQ⟩ := cls_zero_trip hp hp2 h (clsX_zero_of_mod hk h0)
      exact ⟨Q, hQ.symm⟩

/-- **Mordell–Weil** for `Y² = X³ − 432p²`, `p ≡ 2 (mod 3)` prime, `p ≠ 2`. -/
theorem fg_Ecs (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) : AddGroup.FG (PtC p) := by
  obtain ⟨T, hT, hcov⟩ := cover_inert hp hp2 hp3
  exact fg_of_descent ht T hT hcov ht_finite (fun R _ => ht_add_le hp.ne_zero R)
    (ht_trip hp hp2 (by omega))

theorem rank_one_E17_uncond : Module.rank ℤ (PtC 17) = 1 :=
  rank_one_E17' (fg_Ecs (by norm_num) (by norm_num) (by norm_num))

theorem rank_one_E53_uncond : Module.rank ℤ (PtC 53) = 1 :=
  rank_one_E53' (fg_Ecs (by norm_num) (by norm_num) (by norm_num))

theorem rank_one_E71_uncond : Module.rank ℤ (PtC 71) = 1 :=
  rank_one_E71' (fg_Ecs (by norm_num) (by norm_num) (by norm_num))

theorem rank_one_E89_uncond : Module.rank ℤ (PtC 89) = 1 :=
  rank_one_E89' (fg_Ecs (by norm_num) (by norm_num) (by norm_num))

end TDLean.Audit.BridgeBSDCubeMW

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.fg_Ecs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.fg_Ecs

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.rank_one_E17_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.rank_one_E17_uncond

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.rank_one_E89_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.rank_one_E89_uncond
