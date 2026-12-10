import TDLean.Millennium.BSDRVZH2

/-!
# Route T at the inert primes: **Hecke's trick for `x³ + y³ = p`, every prime `p ≡ 5 (mod 9)`**, choice-free

For `p ≡ 5 (mod 9)` the curve `E_p : y² + y = x³ + k` (`4k + 1 = Ec p = −27p²`) has conductor `27p²` and root
number `+1`, exactly as for `p ≡ 1 (mod 9)`: the local factor at `3` has `κ = 1` (`k3X_kD`: `k3X = true` only for
`p ≡ 2, 7 (mod 9)`), and `rootCS_prime` gives `ε = +1` for `p ≡ 1, 2, 5 (mod 9)`. So the hypotheses of
`T1aTarget` (`BSDRVZ1`) hold at `Q = 3p`, `λ = lamX (4k + 1)`, `c = c_θ`, `K = 3`, scale `scC p`:

* `thetaFE_C5X`: the theta transformation with root number `+1` for the table `thetaG (chiX (4k + 1))`;
* `cube_lam_per5`: `λ` is periodic mod `3p`;
* **`hecke_trick_cube5`**: `T1aAgg (scC p) c_θ (3p) (lamX E) 3` (given `lamX E 0 = 0`);
* **`hecke_trick_cube5_aN`**: `π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})` with
  `Λ_a = LamPE (scC p) 1 aₙ(y² + y = x³ + k)`, the `Λ` of `BridgeBSDCubeE.BSD_Ecs_of_apart`.

The proofs are those of `BSDCubeDer2nd3.thetaFE_der2C` and `BSDRVZT1.cube_lam_per` with `p ≡ 5` in place of
`p ≡ 1 (mod 9)`; Hecke's trick itself is the generic `BSDRVZH2.t1aTarget_proved`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

section Cube5

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp h5 hk

/-- **The theta transformation with root number `+1`** at `scC p`, `p ≡ 5 (mod 9)`, for the table
`thetaG (chiX (4k + 1))`. -/
theorem thetaFE_C5X (h9 : p % 9 = 5) :
    ThetaFEPE (scC p h5) 1 (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := AD.thetaFE_X k (AD.sf6_kD hp h5 hk)
  have hε : ε = 1 := by
    rw [AD.eps_kD hp h5 hk hεu, (AD.rootCS_prime hp h5).1, if_pos (Or.inr (Or.inr h9))]
  subst hε
  have hk3 : AD.k3X (4 * k + 1) = false := by
    cases h : AD.k3X (4 * k + 1)
    · rfl
    · exact absurd ((AD.k3X_kD hp h5 hk).1 h) (by omega)
  refine F (scC p h5) (fun _ => ?_) (fun h => absurd (hk3.symm.trans h) (by decide))
  rw [AD.QX_kD hp h5 hk]
  exact AD.ellC_eq (by omega)

/-- **`λ = lamX E` is periodic mod `3p`** (`p ≡ 5 (mod 9)`): from `SelfDual.per` with `κ = 1`, `f = 3p`. -/
theorem cube_lam_per5 (h9 : p % 9 = 5) (z : ZW) :
    AD.lamX (4 * k + 1) z = AD.lamX (4 * k + 1) ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ := by
  have hE : (4 * k + 1) ≠ 0 := by omega
  obtain ⟨ε, -, -, S⟩ := AD.selfDual_sexticX (E := 4 * k + 1) (by omega) (AD.sf6_kD hp h5 hk) (AD.loc3Xi hE)
  have hk3 : AD.k3X (4 * k + 1) = false := by
    cases h : AD.k3X (4 * k + 1)
    · rfl
    · exact absurd ((AD.k3X_kD hp h5 hk).1 h) (by omega)
  have hκ : (AD.loc3Xi hE).B3.κ = 1 := by
    show (AD.loc3X _ hE).κ = 1
    rw [AD.loc3X_κk, hk3]
    rfl
  have hQ : 3 ^ (AD.loc3Xi hE).e3 * AD.tcond (4 * k + 1).natAbs = p * 3 := AD.QX_kD hp h5 hk
  have hf := S.hκf
  rw [hκ, one_mul, hQ] at hf
  have e := S.per ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ ⟨z.re / ((p * 3 : ℕ) : ℤ), z.im / ((p * 3 : ℕ) : ℤ)⟩
  rw [hf, natW_mul] at e
  rw [← e]
  congr 1
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_add, ZW.im_add] <;> exact (Int.emod_add_mul_ediv _ _).symm

/-- **Hecke's trick for `x³ + y³ = p`, `p ≡ 5 (mod 9)` prime**: `Q = 3p`, `λ = lamX E`, `c = c_θ`, `K = 3`,
scale `scC p`. -/
theorem hecke_trick_cube5 (h9 : p % 9 = 5) (h0 : AD.lamX (4 * k + 1) 0 = 0) :
    T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 :=
  t1aTarget_proved (p * 3) (by omega) (scC p h5) (cube_scale h5) (AD.lamX (4 * k + 1))
    (cube_lam_per5 hp h5 hk h9) h0 3 _ (SXT.tX_bd k) (AD.circ_lamX _ (by omega)) (thetaFE_C5X hp h5 hk h9)

/-- **Hecke's trick for `x³ + y³ = p`, `p ≡ 5 (mod 9)`, `aₙ` form**:
`π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})`. -/
theorem hecke_trick_cube5_aN (h9 : p % 9 = 5) (h0 : AD.lamX (4 * k + 1) 0 = 0) {B : ℕ}
    (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_aN_of_agg h5 hb (hecke_trick_cube5 hp h5 hk h9 h0)

end Cube5

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.thetaFE_C5X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaFE_C5X

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube_lam_per5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_lam_per5

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube5

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube5_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube5_aN
