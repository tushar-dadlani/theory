/-
  TDLean.Audit.BridgeBSDCubeE -- **BSD for `x³ + y³ = p`, `p ≡ 5 (mod 9)` prime, from a certificate
  `Λ_p(1)` apart from `0`; unconditional for `p = 23`** (classical).

  * **`BSD_Ecs_of_apart`**: for every prime `p ≡ 5 (mod 9)` and `k = −(27p² + 1)/4`, a (choice-free)
    `Apart0 (Λ_p(1))` for `Λ_p = LamPE (scC p) 1 aₙ(y² + y = x³ + k)` gives BSD (rank part) for
    `x³ + y³ = p` at the minimal model `y² + y = x³ + k`; **`ledger_Ecs_of_apart`**: the same gives
    `ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p)`;
  * **`BSD_E23`**, **`ledger_E23`**: from `BSDCubeCert23.LamA23_one_apart` (the generic certificate
    `BSDCubeCert.cube_cert_apart`, head `a₁, …, a₁₀₇`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDCubeFE
import TDLean.Millennium.BSDCubeCert
import TDLean.Millennium.BSDCubeCert23

namespace TDLean.Audit.BridgeBSDCubeE

open TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)
open WeierstrassCurve

/-- `Ecs p : Y² = X³ − 432p²` is elliptic for `p ≠ 0`. -/
theorem Ecs_isElliptic {p : ℕ} (hp : p ≠ 0) : (Ecs p).IsElliptic := by
  have hq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  simp only [Δ, b₂, b₄, b₆, b₈, Ecs, BSDSMinimal.EQ]
  push_cast
  ring_nf
  simp [hq]

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec p)

include hp hp9 hk in
/-- The continuation package of `Λ_p` (`thetaFE_C`, `thetaFE_two`, `LamP_continuationE`). -/
theorem cont_kC {B : ℕ} (hb : MCx.CBd (CF.aN (SX.WXc k)) B) :
    BridgeBSDeL.ContE (SX.CS.scC p (SX.CS.p_ge5C hp hp9)) (CF.aN (SX.WXc k)) hb (SX.WXc k) := by
  have h := MCx.LamP_continuationE (SX.CS.scC p (SX.CS.p_ge5C hp hp9)) 1 _ hb rfl
    (SX.CS.thetaFE_two (SX.CS.th_kC hp hp9 hk) (SX.CS.tI_bd hp hp9) hb (SX.CS.thetaFE_C hp hp9))
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

include hp hp9 hk in
/-- **BSD (rank part) for `x³ + y³ = p`**, `p ≡ 5 (mod 9)` prime, at the minimal model
`y² + y = x³ − (27p² + 1)/4`, given `Λ_p(1)` apart from `0`. -/
theorem BSD_Ecs_of_apart (hkp : k = -(27 * (p : ℤ) ^ 2 + 1) / 4) {B : ℕ}
    {hb : MCx.CBd (CF.aN (SX.WXc k)) B}
    (a : Cx.Apart0 (MCx.LamPE (SX.CS.scC p (SX.CS.p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) hb MCx.oneB)) :
    IsMinimalModel (BSDSMinimal.WX k) (Ecs p) ∧ BSDAt (BSDSMinimal.WX k) (Ecs p) := by
  refine ⟨?_, BridgeBSDeL.BSDAt_of_apartE _ _ (cont_kC hp hp9 hk hb) (Ecs_rank hp (Or.inr hp9)) a⟩
  subst hkp
  exact Ecs_minimal hp (by omega) (by omega)

include hp hp9 hk in
/-- **The ledger entries for `x³ + y³ = p`**, given `Λ_p(1)` apart from `0`. -/
theorem ledger_Ecs_of_apart (hkp : k = -(27 * (p : ℤ) ^ 2 + 1) / 4) {B : ℕ}
    {hb : MCx.CBd (CF.aN (SX.WXc k)) B}
    (a : Cx.Apart0 (MCx.LamPE (SX.CS.scC p (SX.CS.p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) hb MCx.oneB)) :
    ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p) := by
  haveI := Ecs_isElliptic (p := p) (by omega)
  exact (bsdAt_iff_hyps _).1 ⟨_, BSD_Ecs_of_apart hp hp9 hk hkp a⟩

end

/-! ## `x³ + y³ = 23` -/

/-- **BSD (rank part) for `x³ + y³ = 23`**, at a minimal model. -/
theorem BSD_E23 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 23) ∧ BSDAt W (Ecs 23) :=
  ⟨_, BSD_Ecs_of_apart SX.CS.isPrime23C SX.CS.p9_23 SX.CS.hk23 (by norm_num) SX.CS.LamA23_one_apart⟩

/-- **The ledger entries for `x³ + y³ = 23`**. -/
theorem ledger_E23 : ContinuationHyp (Ecs 23) ∧ BSDRankHyp (Ecs 23) :=
  ledger_Ecs_of_apart SX.CS.isPrime23C SX.CS.p9_23 SX.CS.hk23 (by norm_num) SX.CS.LamA23_one_apart

end TDLean.Audit.BridgeBSDCubeE

/-- info: 'TDLean.Audit.BridgeBSDCubeE.BSD_Ecs_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeE.BSD_Ecs_of_apart

/-- info: 'TDLean.Audit.BridgeBSDCubeE.ledger_Ecs_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeE.ledger_Ecs_of_apart

/-- info: 'TDLean.Audit.BridgeBSDCubeE.BSD_E23' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeE.BSD_E23

/-- info: 'TDLean.Audit.BridgeBSDCubeE.ledger_E23' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeE.ledger_E23
