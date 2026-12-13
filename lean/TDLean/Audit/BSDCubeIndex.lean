/-
  TDLean.Audit.BSDCubeIndex -- **headline index for BSD (rank part) on the cube sums `x³ + y³ = N`**
  (Classical, Audit only). Nothing is proved here: each theorem restates, by `:=`, the best result
  currently on main for one family, so that there is one file to read and one place to update.

  Notation (all from existing modules):
  * `Ecs N` (`TDLean.Audit.BridgeBSDCubeRank.Ecs`, defined in `Audit/BridgeBSDCubeRank.lean`) is
    `x³ + y³ = N` in Weierstrass form `Y² = X³ − 432N²` over `ℚ`. (Moving `Ecs` out of the Audit
    tree is a separate, deferred change.)
  * `IsMinimalModel`, `BSDAt` (`TDLean.Millennium.BSD`): `W` is a global minimal model of `E`, and
    `L(W, s)` has an entire continuation whose analytic order at `s = 1` equals `rank E(ℚ)`.
    "BSD" below means only this rank part, never the leading-coefficient formula.
  * `IsPrime` is `TDLean.Factor.EuclidLoop.IsPrime`.

  | family | headline here | source theorem | status |
  |---|---|---|---|
  | `x³ + y³ = p²`, `p ≡ 2, 5 (mod 9)`, `p ≠ 2` | `cube_sq_p25` | `RVZInert.BSD_cube_sq25_all` (`RVZInertSq3`) | **all such primes**, rank 0 |
  | `x³ + y³ = p`, `p ≡ 2, 5 (mod 9)`, `p ≠ 2` | `cube_p25` | `RVZInert.BSD_cube25_all` (`RVZInert8`) | **all such primes**, rank 0 |
  | `x³ + y³ = p`, `p ≡ 4, 7, 8 (mod 9)` | `cube_p478_below2000` | `TDLean.Audit.BridgeBSDCubeR1Z3.BSD_cube_rank1_below2000` | **only `p < 2000`**, rank 1, finitely many curves |
  | `x³ + y³ = p`, `p ≡ 1 (mod 9)`, rank 2 | `cube_p1_rank2` | `RVZFinal.BSD_cube_rank2_proved` (`RVZFinal3`) | **only `p ∈ {19, 37, 127, 163, 271, 379, 397, 433}`** |
  | `x³ + y³ = p`, `p ≡ 1 (mod 9)`, all `p` | `cube_p1_dichotomy` | `RVZGap.cube1_dichotomy` (`RVZGap`) | **not BSD**: a uniform gap, see below |

  What is **not** proved:
  * `p ≡ 4, 7, 8 (mod 9)` with `p ≥ 2000`: no uniform result; each prime is a separate certificate
    (rank-one point by search, `L′(1) ≠ 0` by a numerical certificate).
  * `p ≡ 1 (mod 9)`: BSD is proved for the eight primes above only. For a general such `p` the repo
    proves (`cube_p1_dichotomy`) that either `L(E_p, 1) = 0` and `Λ_p(1) = 0`, or `L(E_p, 1) ≠ 0` and
    `|Λ_p(1)| ≥ 3/8`; it does not decide which case holds, does not prove `rank E_p(ℚ) = 0` in the
    second case, and does not prove analytic order `2` nor `rank = 2` in the first. No prime
    `p ≡ 1 (mod 9)` with `L(E_p, 1) ≠ 0` (rank 0) is certified (`docs/bsd_cube_frontier_model.md` §0).
  * `p = 2` (rank 1) and `p = 3` are outside every family above; `N` composite is not covered,
    except `N = p²` for `p ≡ 2, 5 (mod 9)`.
  * The Birch–Swinnerton-Dyer conjecture itself (`TDLean.Millennium.BSD.BirchSwinnertonDyer`, all
    elliptic curves over `ℚ`) is **not** proved; these are results for particular curve families.

  Axiom tier: every headline is L1, `[propext, Classical.choice, Quot.sound]` (guards below).
-/
import TDLean.Audit.RVZInertSq3
import TDLean.Audit.RVZInert8
import TDLean.Audit.BridgeBSDCubeR1Z3
import TDLean.Audit.RVZFinal3
import TDLean.Audit.RVZGap

noncomputable section

set_option linter.style.longLine false

namespace TDLean.Audit.BSDCubeIndex

open TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`x³ + y³ = p²`, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`**: BSD (rank part) at a minimal
model (rank 0). Source: `RVZInert.BSD_cube_sq25_all`. -/
theorem cube_sq_p25 : ∀ p : ℕ, IsPrime p → (p % 9 = 2 ∨ p % 9 = 5) → p ≠ 2 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) ∧ BSDAt W (Ecs (p ^ 2)) :=
  RVZInert.BSD_cube_sq25_all

/-- **`x³ + y³ = p`, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`**: BSD (rank part) at a minimal
model (rank 0). Source: `RVZInert.BSD_cube25_all`. -/
theorem cube_p25 : ∀ p : ℕ, IsPrime p → (p % 9 = 2 ∨ p % 9 = 5) → p ≠ 2 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) :=
  RVZInert.BSD_cube25_all

/-- **`x³ + y³ = p`, primes `p ≡ 4, 7, 8 (mod 9)` with `p < 2000`**: BSD (rank part) at a minimal
model (rank 1). A finite list of certificates, not a uniform proof. Source:
`TDLean.Audit.BridgeBSDCubeR1Z3.BSD_cube_rank1_below2000`. -/
theorem cube_p478_below2000 : ∀ p : ℕ, IsPrime p → (p % 9 = 4 ∨ p % 9 = 7 ∨ p % 9 = 8) → p < 2000 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) :=
  TDLean.Audit.BridgeBSDCubeR1Z3.BSD_cube_rank1_below2000

/-- **`x³ + y³ = p`, `p ∈ {19, 37, 127, 163, 271, 379, 397, 433}`** (all `≡ 1 mod 9`): BSD (rank
part) at a minimal model (rank 2). Only these eight primes. Source: `RVZFinal.BSD_cube_rank2_proved`. -/
theorem cube_p1_rank2 :
    ∀ p ∈ ({19, 37, 127, 163, 271, 379, 397, 433} : Finset ℕ),
      ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) :=
  RVZFinal.BSD_cube_rank2_proved

section Dichotomy

open TDLean.Audit TDLean.Audit.BridgeCx TDLean.Millennium.BSD.SX.CS TDLean.Audit.BridgeBSDCubeR2An

/-- **`x³ + y³ = p`, every prime `p ≡ 1 (mod 9)` (`4k + 1 = −27p²`): the uniform gap, not BSD.**
Either `L(E_p, 1) = 0` (every entire continuation vanishes at `1`) and `Λ_p(1) = 0`, or
`L(E_p, 1) ≠ 0` and `|Λ_p(1)| ≥ 3/8` with `Λ_p(1)` real. Which case holds, and the rank, are not
decided here. Source: `RVZGap.cube1_dichotomy`. -/
theorem cube_p1_dichotomy : ∀ p : ℕ, IsPrime p → ∀ h5 : 5 ≤ p, p % 9 = 1 → ∀ k : ℤ, 4 * k + 1 = Ec p →
    (LZero (BSDSMinimal.WX k) ∧ toC (RVZGap.LamC p h5 k) = 0) ∨
    (¬ LZero (BSDSMinimal.WX k) ∧ 3 / 8 ≤ ‖toC (RVZGap.LamC p h5 k)‖ ∧
      toC (RVZGap.LamC p h5 k) = ((toReal (RVZGap.LamC p h5 k).re : ℝ) : ℂ)) :=
  RVZGap.cube1_dichotomy

end Dichotomy

end TDLean.Audit.BSDCubeIndex

/-- info: 'TDLean.Audit.BSDCubeIndex.cube_sq_p25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCubeIndex.cube_sq_p25

/-- info: 'TDLean.Audit.BSDCubeIndex.cube_p25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCubeIndex.cube_p25

/-- info: 'TDLean.Audit.BSDCubeIndex.cube_p478_below2000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCubeIndex.cube_p478_below2000

/-- info: 'TDLean.Audit.BSDCubeIndex.cube_p1_rank2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCubeIndex.cube_p1_rank2

/-- info: 'TDLean.Audit.BSDCubeIndex.cube_p1_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCubeIndex.cube_p1_dichotomy
