import TDLean.Audit.BridgeBSDCubeMW
import TDLean.Audit.BridgeBSDCubeR1An

/-!
# BSD (rank part) for `x³ + y³ = p`, `p = 17, 53, 71, 89`: rank one, unconditional (classical)

The algebraic half (`BridgeBSDCubeMW.rank_one_E<p>_uncond`: `rank E(ℚ) = 1` from the 3-isogeny
descent, the image of the Kummer map in `⟨ω⟩` and Mordell–Weil by naive heights) meets the
analytic half (`BridgeBSDCubeR1An.BSD_E<p>_of_rank_one`: `ord_{s=1} L = 1` from `Λ′(1) ≠ 0`).

**`BSD_E17_rank1`, `BSD_E53_rank1`, `BSD_E71_rank1`, `BSD_E89_rank1`**, and the summary
**`BSD_cube_rank1_proved`**.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1

open TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1An

theorem BSD_E17_rank1 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 17) ∧ BSDAt W (Ecs 17) :=
  BSD_E17_of_rank_one BridgeBSDCubeMW.rank_one_E17_uncond

theorem BSD_E53_rank1 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 53) ∧ BSDAt W (Ecs 53) :=
  BSD_E53_of_rank_one BridgeBSDCubeMW.rank_one_E53_uncond

theorem BSD_E71_rank1 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 71) ∧ BSDAt W (Ecs 71) :=
  BSD_E71_of_rank_one BridgeBSDCubeMW.rank_one_E71_uncond

theorem BSD_E89_rank1 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 89) ∧ BSDAt W (Ecs 89) :=
  BSD_E89_of_rank_one BridgeBSDCubeMW.rank_one_E89_uncond

/-- **BSD (rank part) for `x³ + y³ = p`, `p ∈ {17, 53, 71, 89}`** (rank one). -/
theorem BSD_cube_rank1_proved :
    ∀ p ∈ ({17, 53, 71, 89} : Finset ℕ),
      ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact BSD_E17_rank1
  · exact BSD_E53_rank1
  · exact BSD_E71_rank1
  · exact BSD_E89_rank1

end TDLean.Audit.BridgeBSDCubeR1

/-- info: 'TDLean.Audit.BridgeBSDCubeR1.BSD_cube_rank1_proved' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1.BSD_cube_rank1_proved
