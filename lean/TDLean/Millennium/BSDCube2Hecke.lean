import TDLean.Millennium.BSDRVZG1
import TDLean.Millennium.BSDCube2Cert

/-!
# Route T at the inert primes: **Hecke's trick for `x³ + y³ = p`, every prime `p ≡ 2 (mod 9)`, `p ≠ 2`**, choice-free

For `p ≡ 2 (mod 9)`, `p ≠ 2`, the curve `E_p : y² + y = x³ + k` (`4k + 1 = Ec p`) has conductor `9p² = (3p)²`; its
theta transformation with root number `+1` lives at the scale `scK p` (`ℓ = ½ log(9p²/32)`, `BSDCube2FE4.thetaFE_CK`),
for the table `c_θ = thetaG (chiI p)`, and the weight is `λ = CS.lamC p` (`BSDCubeTable`, periodic mod `κp`, `κ = 1 + 2ω`,
hence mod `3p`). So the generic Hecke trick at the conductor `Q²` (`BSDRVZG1.t1bTarget_proved`) applies at
`Q = 3p`, `K = 3`:

* `cube2_scale`: `ℓ(scK p) = log 3p − ½ log 32`;
* `cube2_lam_per`: `λ` is periodic mod `3p` (`lamC_congr`); `lamC_zero`: `λ(0) = 0`;
* `circ_lamC`: `Σ_{Nz=m} Re λ(z) Tr z = 3 c_θ(m)` (`cUK_TC_circK`, `cUK_TC24K`);
* **`hecke_trick_cube2`**: `T1aAggR (scK p) c_θ (3p) λ 3 1`, i.e. `3π Λ_θ(1) = Σ_{a,b<3p} Re λ(a + bω) Re 𝓔(z_{ab})`;
* **`hecke_trick_cube2_aN`**: `π · 6 Λ_a(1) = 1 · Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})` with
  `Λ_a = LamPE (scK p) 1 aₙ(y² + y = x³ + k)`, the `Λ` of `BridgeBSDCube2E.BSD_Ecs2_of_apart`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-- **The scale of `Λ_p`, `p ≡ 2 (mod 9)`**: `ℓ(scK p) = log 3p − ½ log 32`. -/
theorem cube2_scale {p : ℕ} (h5 : 5 ≤ p) :
    R.Eqv (scK p h5).ℓ (R.lnat (p * 3 - 1) + R.ofQ (invSucc 1) * -R.lnat 31) := by
  show R.Eqv (ellK p) _
  have h3p : R.Eqv (R.lnat (p * 3 - 1)) (R.lnat 2 + R.lnat (p - 1)) := by
    rw [Nat.mul_comm]; exact SXT.lnat_3M (M := p) (by omega)
  refine R.eqv_trans ?_ (R.eqv_symm (R.add_respects h3p (R.mul_respects (R.eqv_refl _) (R.neg_respects jl_l31))))
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects jl_l3))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_
  exact RE.eqv [R.lnat (p - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 1)))) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))
      (.mul (.const (invSucc 1)) (.var 2)))
    (e2 := .add (.add (.var 2) (.var 0)) (.mul (.const (invSucc 1))
      (.neg (.add (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))))
    fun v => by qrv

section Cube2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

/-- **`λ = CS.lamC p` is periodic mod `3p`**. -/
theorem cube2_lam_per (z : ZW) :
    CS.lamC p z = CS.lamC p ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ := by
  refine lamC_congr hp (p3K hp hp9 hp2) (wdvd_iff.2 ⟨⟨z.re / ((p * 3 : ℕ) : ℤ), ?_⟩, ⟨z.im / ((p * 3 : ℕ) : ℤ), ?_⟩⟩)
  · show z.re - z.re % ((p * 3 : ℕ) : ℤ) = _
    rw [Int.emod_def]; push_cast; ring
  · show z.im - z.im % ((p * 3 : ℕ) : ℤ) = _
    rw [Int.emod_def]; push_cast; ring

omit hp hp9 hp2 in
/-- `λ(0) = 0`. -/
theorem lamC_zero (p : ℕ) : CS.lamC p 0 = 0 := by
  unfold CS.lamC
  rw [show kP 0 = 6 by decide]
  exact mul_zero _

/-- **The circle sums of `λ`**: `Σ_{Nz=m} Re λ(z) Tr z = 3 c_θ(m)`. -/
theorem circ_lamC (m : ℕ) : CS.circ m (fun z => (CS.lamC p z).re * trW z) = 3 * thetaG (chiI p) m := by
  rw [← cUK_TC_circK hp hp9 hp2 (c := 4) (by decide) m, cUK_TC24K hp hp9 hp2 m]

/-- **Hecke's trick for `x³ + y³ = p`, `p ≡ 2 (mod 9)` prime, `p ≠ 2`**: `Q = 3p`, `λ = CS.lamC p`, `c = c_θ`, `K = 3`,
scale `scK p` (conductor `(3p)²`), factor `1`. -/
theorem hecke_trick_cube2 :
    T1aAggR (scK p (p_ge5K hp hp9 hp2)) (thetaG (chiI p)) (tI_bdK hp hp9 hp2) (p * 3) (CS.lamC p) 3 (R.ofQ 1) :=
  t1bTarget_proved (p * 3) (by omega) _ (cube2_scale _) (CS.lamC p) (cube2_lam_per hp hp9 hp2) (lamC_zero p) 3 _
    (tI_bdK hp hp9 hp2) (circ_lamC hp hp9 hp2) (thetaFE_CK hp hp9 hp2)

/-- **Hecke's trick for `x³ + y³ = p`, `p ≡ 2 (mod 9)`, `aₙ` form**:
`π · 6 Λ_a(1) = 1 · Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})`, `Λ_a = LamPE (scK p) 1 aₙ(y² + y = x³ + k)`. -/
theorem hecke_trick_cube2_aN {k : ℤ} (hk : 4 * k + 1 = Ec p) {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → CS.lamC p ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scK p (p_ge5K hp hp9 hp2)) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR (R.ofQ 1) * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (CS.lamC p ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) := by
  obtain ⟨E, hE, hA⟩ := hecke_trick_cube2 hp hp9 hp2
  refine ⟨E, hE, eqv_trans ?_ hA⟩
  refine eqv_trans (eqv_symm (t1_alg32 _ _)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_symm (lam_two _ 1 (th_kK2 hp hp9 hp2 hk) (tI_bdK hp hp9 hp2) hb oneB)

end Cube2

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube2_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube2_scale

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube2_lam_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube2_lam_per

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.circ_lamC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circ_lamC

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube2_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube2_aN
