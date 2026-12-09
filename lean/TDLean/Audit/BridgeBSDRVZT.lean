/-
  TDLean.Audit.BridgeBSDRVZT -- **route T, the last bridge: a constructive `Λ(1) = 0` gives `LZero W`**
  (Classical, Audit only).

  For a table `c` with `c(m + 1) = aₘ₊₁(W)` and the theta transformation with root number `+1` at a scale `sc`, the
  completed `Λ = LamPE sc 1 c hc` continues `L(W, ·)` (`BridgeBSDSexticFE`: `FEe = Lcl · e^{sκ}/Γ(s)` is entire and
  equals `L(W, s)` on `Re s > 3/2`). So:

  * **`LZero_of_LamPE`**: `LamPE sc 1 c hc 1 ≈ 0` (a `Cx.Eqv`) gives `LZero W`: every entire `G` agreeing with
    `L(W, ·)` on `Re s > 3/2` is `FEe` (identity theorem), and `FEe(1) = toC(Λ(1)) · e^κ / Γ(1) = 0`;
  * **`LZero_cube1`**: for `x³ + y³ = p`, `p ≡ 1 (mod 9)` (`W = WX k`, `4k + 1 = −27p²`) at `scC p`;
  * **`BSD_E19_of_Lam`**: `Λ_19(1) ≈ 0` (the `Λ` of `t1a_E19` / `LamD219_der2_apart`) gives BSD (rank part) for
    `x³ + y³ = 19` at a minimal model (through `BSD_E19_of_zero`).

  With `BSDRVZT1.t1a_E19` (`T1aTarget → π · 6 Λ_19(1) = √3 Σ_{a,b<57} Re λ(a + bω) Re 𝓔(z_{ab})`), what is left for
  `x³ + y³ = 19` is: `T1aTarget` (M1) and the exact vanishing of the finite sum `Σ Re λ · Re 𝓔` (M2/M3).
-/
import TDLean.Audit.BridgeBSDCubeR2An
import TDLean.Millennium.BSDRVZT1

namespace TDLean.Audit.BridgeBSDRVZT

open TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDSexticFE TDLean.Audit.BridgeBSDCubeR2An TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-- **`Λ(1) = 0` ⇒ `L(W, 1) = 0`** for every entire continuation, from the theta transformation with root number
`+1`. -/
theorem LZero_of_LamPE (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) {W : WeierstrassCurve ℤ}
    (hcf : ∀ m, c (m + 1) = CF.aN W (m + 1)) (F : MCx.ThetaFEPE sc 1 c hc)
    (h0 : Cx.Eqv (MCx.LamPE sc 1 c hc MCx.oneB) (Cx.ofR (R.ofQ 0))) : LZero W := by
  have hcont := MCx.LamP_continuationE sc 1 c hc rfl F
  have hC : ContEe sc 1 c hc W := ⟨hcf, hcont.1, fun hσ hS => hcont.2.2 hσ hS⟩
  intro G hG hGL
  have hGF : G = FEe sc 1 hc := entire_eq_of_agree hG (differentiable_FEe sc 1 hc hC)
    fun s hs => (hGL s hs).trans (FEe_eq_L sc 1 hc hC hs).symm
  have hL1 : Lcl sc 1 hc 1 = 0 := by
    show toC (MCx.LamPE sc 1 c hc (ofC 1)) = 0
    rw [toC_respects (LamEe_respects sc 1 hc _ _ ofC_one_eqv), toC_respects h0]
    exact toC_zero
  rw [hGF]
  simp only [FEe, hL1, zero_mul]

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec p)

include hp hk in
/-- **`x³ + y³ = p`, `p ≡ 1 (mod 9)`**: `Λ_p(1) ≈ 0` at `scC p` gives `LZero (WX k)`. -/
theorem LZero_cube1 (h9 : p % 9 = 1) {B : ℕ} (hb : MCx.CBd (CF.aN (SX.WXc k)) B)
    (h0 : Cx.Eqv (MCx.LamPE (SX.CS.scC p h5) 1 (CF.aN (SX.WXc k)) hb MCx.oneB) (Cx.ofR (R.ofQ 0))) :
    LZero (BSDSMinimal.WX k) :=
  LZero_of_LamPE _ hb (W := BSDSMinimal.WX k) (fun _ => rfl) (theta_cube1 hp h5 hk h9 hb) h0

/-- **BSD (rank part) for `x³ + y³ = 19`** at a minimal model, from `Λ_19(1) ≈ 0` (constructive). -/
theorem BSD_E19_of_Lam {B : ℕ} (hb : MCx.CBd (CF.aN (SX.WXc (-2437))) B)
    (h0 : Cx.Eqv (MCx.LamPE (SX.CS.scC 19 SX.CS.AD.h5D219) 1 (CF.aN (SX.WXc (-2437))) hb MCx.oneB) (Cx.ofR (R.ofQ 0))) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 19) ∧ BSDAt W (Ecs 19) :=
  BSD_E19_of_zero (LZero_cube1 isPrime_19R2 SX.CS.AD.h5D219 SX.CS.AD.hkD219 (by norm_num) hb h0)

end TDLean.Audit.BridgeBSDRVZT

/-- info: 'TDLean.Audit.BridgeBSDRVZT.LZero_of_LamPE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Audit.BridgeBSDRVZT.LZero_of_LamPE
/-- info: 'TDLean.Audit.BridgeBSDRVZT.BSD_E19_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Audit.BridgeBSDRVZT.BSD_E19_of_Lam
