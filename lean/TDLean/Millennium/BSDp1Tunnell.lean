import TDLean.Millennium.BSDp1TunnellOrbit
import TDLean.Millennium.BSDpV2Chain

/-!
# `Λ_p(1) ≠ 0` for every prime `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`, from Tunnell's identity (choice-free)

**The hypothesis `Tunnell n`** (taken as a hypothesis, neither proved nor axiomatised):

    K41.S n = TunO.predST n,

i.e. Birch's sum `S_n = Σ_{a<n} (a/n) κ(4a/n)` (`K41.S`, the sum whose vanishing is equivalent to
`Λ_n(1) = 0` by `LamP_one_zero_iff`) equals `u_n c(n)²`, where `c(n) = (2B(n) − A(n))/2`,
`A(n) = #{(x, y, z) ∈ ℤ³ : x² + 2y² + 8z² = n}`, `B(n) = #{x² + 2y² + 32z² = n}` (exact counts,
`TunO.cTT`), and `u_n = 1, i, 0, 0` for `n ≡ 1, 3, 5, 7 (mod 8)`. Only the case `n = p ≡ 1 (mod 8)`
prime is used, where it reads `K41.S p = (c(p)², 0)`. This is Tunnell's theorem (J. Tunnell,
Invent. Math. 72 (1983), via Waldspurger) `L(E_n, 1) = (Ω/(4√n))·c(n)²` for odd squarefree `n`,
written in the Birch-sum normalisation of `L(E_n, 1)` used in this repository
(`docs/theta_correspondence_plan.md`; kernel-checked for small `n` in `BSDTheta3h1`, where `Th3h.cT`
is the same `c(n)` computed by an integer square root, cf. `TunO.cTT_samples`).

Results:
* **`S_mod32_of_Tunnell`**: Tunnell + `p ≠ x² + 32y²` ⟹ `Re S_p ≡ 16 (mod 32)`, i.e. `v₂(S_p) = 4`
  (`c(p) ≡ 4 mod 8` by the orbit count `TunO.cTT_mod8_prime`).
* **`LamP_one_ne_of_Tunnell`**: Tunnell + `p ≠ x² + 32y²` ⟹ `Λ_p(1) ≠ 0`, uniformly.

Neither conjecture C1 nor Barrucand–Cohn is used. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.TunO

open TDLean.Millennium.BSD.K41 TDLean.Millennium.BSD.KM8
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx

/-- **Tunnell's identity at `n`**, in the Birch-sum normalisation: `S_n = u_n c(n)²`. -/
def Tunnell (n : Nat) : Prop := K41.S n = predST n

theorem sq_mod32_of_mod8 {c : Int} (h : c % 8 = 4) : (c * c) % 32 = 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k + 4 := ⟨c / 8, by omega⟩
  have e : (8 * k + 4) * (8 * k + 4) = 64 * (k * k) + 64 * k + 16 := by ring
  rw [e]; omega

/-- **Tunnell + `p ≠ x² + 32y²` ⟹ `Re S_p ≡ 16 (mod 32)`**, i.e. `v₂(S_p) = 4`. -/
theorem S_mod32_of_Tunnell {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hT : Tunnell p)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : (K41.S p).1 % 32 = 16 := by
  unfold Tunnell predST at hT
  rw [if_pos h8] at hT
  rw [hT]
  exact sq_mod32_of_mod8 (cTT_mod8_prime hp h8 hne)

theorem S_ne_of_Tunnell {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hT : Tunnell p)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : K41.S p ≠ (0, 0) := by
  intro h
  have h16 := S_mod32_of_Tunnell hp h8 hT hne
  rw [h] at h16
  exact absurd h16 (by decide)

/-- **`Λ_p(1) ≠ 0` from Tunnell's identity**, uniformly in the prime `p ≡ 1 (mod 8)` with
`p ≠ x² + 32y²`. -/
theorem LamP_one_ne_of_Tunnell {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hT : Tunnell p)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) :
    ¬ Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) := fun h =>
  S_ne_of_Tunnell hp h8 hT hne
    ((LamP_one_zero_iff hp (V2.three_le1 hp h8) (V2.rootNP_p1 hp h8)).1 h)

end TDLean.Millennium.BSD.TunO
