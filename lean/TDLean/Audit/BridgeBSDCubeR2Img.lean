import TDLean.Audit.BridgeBSDCubeR1SplitImg

/-!
# `x³ + y³ = p`, `p ≡ 1 (mod 3)`: the image of `κ` lies in `⟨ξ, ω⟩`, `ξ = ππ̄²` (classical)

For a split prime `p = ππ̄`, `π = a + bω`, `r ≡ ω (mod π)`, the global factorisation
`x + yω = (1 − ω)^g ωʲ ρ δ³` (`BridgeBSDCubeR1Split.beta_split`, valid for every `p ≡ 1 mod 3`)
places the class of `κ(Y) = Y + 12p√−3` in the group `⟨ξ, ω⟩ K^×³` (order `9`), `ξ = ππ̄²`, with no
local condition on the unit part. For `p ≡ 1 (mod 9)` the cubic character of `r` is trivial
(`ζ = 1`), so the local step of `BridgeBSDCubeR1SplitImg.img_split` cannot remove `ω`: the image
really has two generators (rank two).

* **`ClsG c p Y`**: `Y + 12p√−3 = c γ³` for some `γ ∈ K`;
* `finish2`: `κ = ξᵇ θ ω^E γ³` with `θ = q (1 − ω)^g (1 − ω²)` gives `ClsG (ξᵇ ωᵐ) p Y` for some `m`
  (`θ` is a unit times a cube, as in `finish`);
* **`img_split2`**: every affine point `(X, Y)` of `Ecs p` has `Y + 12p√−3 ∈ ξ^{k₁} ω^{k₂} K^×³`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR2

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg TDLean.Audit.BridgeBSDCubeR1Split
open TDLean.Millennium.BSD.CS
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.ZW
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **The class with respect to an element `c`**: `Y + 12p√−3 = c γ³`. -/
def ClsG (c : KQ) (p : ℕ) (Y : ℚ) : Prop := ∃ g : KQ, kap p Y = c * g ^ 3

/-- `ξ = ππ̄²` for `π = a + bω`. -/
def xi2 (a b : ℤ) : KQ := iota ⟨a, b⟩ * iota ⟨a - b, -b⟩ ^ 2

/-- **The class from a decomposition of `κ`**, without a condition on the unit part. -/
theorem finish2 {p : ℕ} (hp0 : p ≠ 0) {X Y : ℚ} (e : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) {ξ γ : KQ}
    (hξ : nK ξ = (p : ℚ) ^ 3) {q : ℚ} {b E g : ℕ} (hg : g < 2)
    (hκ : kap p Y = ξ ^ b * (cK q * ((1 - omK) ^ g * (1 - omK ^ 2))) * omK ^ E * γ ^ 3) :
    ∃ m, ClsG (ξ ^ b * omK ^ m) p Y := by
  have hX := x_ne_zeroC hp0 e
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hγ0 : γ ≠ 0 := by rintro rfl; apply kap_ne p hp0 Y; rw [hκ]; ring
  have hnγ := nK_ne hγ0
  set θ := cK q * ((1 - omK) ^ g * (1 - omK ^ 2)) with hθ
  have hN := nK_kap (p := p) e
  have hnθ : nK θ = (X / ((p : ℚ) ^ b * nK γ)) ^ 3 := by
    have h1 := congrArg nK hκ
    rw [nK_mul, nK_mul, nK_mul, nK_pow, nK_pow, nK_pow, nK_om, one_pow, mul_one, hξ, hN] at h1
    rw [div_pow, mul_pow, h1]
    field_simp
    ring
  have hden : (p : ℚ) ^ b * nK γ ≠ 0 := mul_ne_zero (pow_ne_zero _ hp') hnγ
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · have hθ' : θ = cK q * (1 - omK ^ 2) := by simp only [θ, pow_zero, one_mul]
    have hc : -(X / ((p : ℚ) ^ b * nK γ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hX hden)
    have hsq : θ ^ 2 = omK ^ 2 * cK ((-(X / ((p : ℚ) ^ b * nK γ))) ^ 3) := by
      rw [show (-(X / ((p : ℚ) ^ b * nK γ))) ^ 3 = -((X / ((p : ℚ) ^ b * nK γ)) ^ 3) by ring,
        ← hnθ, hθ', mul_pow, sq_one_sub_om2, nK_mul, nK_cK, nK_one_sub_om2, ← cK_pow]
      simp only [cK_neg, cK_mul]; ring
    have hθc := unit_cube_of_sq hc hsq
    refine ⟨2 * 2 + E, cK (-(X / ((p : ℚ) ^ b * nK γ)))⁻¹ * θ * γ, ?_⟩
    calc kap p Y = ξ ^ b * θ * omK ^ E * γ ^ 3 := hκ
      _ = ξ ^ b * (omK ^ (2 * 2) * (cK (-(X / ((p : ℚ) ^ b * nK γ)))⁻¹ * θ) ^ 3) * omK ^ E *
          γ ^ 3 := by rw [← hθc]
      _ = _ := by rw [pow_add]; ring
  · have hθ' : θ = cK (q * 3) := by simp only [θ, pow_one]; rw [one_sub_om_mul, ← cK_mul]
    have hc : X / ((p : ℚ) ^ b * nK γ) ≠ 0 := div_ne_zero hX hden
    have hsq : θ ^ 2 = omK ^ 0 * cK ((X / ((p : ℚ) ^ b * nK γ)) ^ 3) := by
      rw [← hnθ, hθ', nK_cK, ← cK_pow]; ring
    have hθc := unit_cube_of_sq hc hsq
    refine ⟨2 * 0 + E, cK (X / ((p : ℚ) ^ b * nK γ))⁻¹ * θ * γ, ?_⟩
    calc kap p Y = ξ ^ b * θ * omK ^ E * γ ^ 3 := hκ
      _ = ξ ^ b * (omK ^ (2 * 0) * (cK (X / ((p : ℚ) ^ b * nK γ))⁻¹ * θ) ^ 3) * omK ^ E *
          γ ^ 3 := by rw [← hθc]
      _ = _ := by rw [pow_add]; ring

/-- **The image of `κ` for split `p`, two generators**: `Y + 12p√−3 ∈ ξ^{k₁} ω^{k₂} K^×³`,
`ξ = ππ̄²`. No condition on the cubic character of `r` (so `p ≡ 1 mod 9` is allowed). -/
theorem img_split2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {a b r : ℤ} (hN : a ^ 2 - a * b + b ^ 2 = p)
    (hr : (p : ℤ) ∣ r ^ 2 + r + 1) (hab : (p : ℤ) ∣ a + b * r) {X Y : ℚ}
    (h : (Ecs p).toAffine.Nonsingular X Y) : ∃ k1 k2 : ℕ, ClsG (xi2 a b ^ k1 * omK ^ k2) p Y := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpI : IsPrime p := Nat.prime_def.mp hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e := eqn_of_nsC h
  have hX := x_ne_zeroC hp0 e
  set u := (36 * p + Y) / (6 * X)
  set v := (36 * p - Y) / (6 * X)
  have huv : u ^ 3 + v ^ 3 = p := by
    simp only [u, v]; field_simp; linear_combination (216 * (p : ℚ)) * e
  have hv : v ≠ 0 := by
    intro h0
    rw [h0] at huv
    exact not_cube_kp 1 (by
      intro hd; exact hp.one_lt.ne' (Nat.dvd_one.mp hd)) u
      (by rw [← huv]; push_cast; ring)
  obtain ⟨x, y, s, hcop, hsol, hs0, hxu, hyv⟩ := coprime_model hp huv hv
  have hkey : kap p Y = cK (2 * X / s) * iota ⟨x, y⟩ * (1 - omK ^ 2) := by
    rw [iota_mk, hxu, hyv]
    have : cK (s * u) + cK (s * v) * omK = cK s * (cK u + cK v * omK) := by
      rw [cK_mul, cK_mul]; ring
    rw [this]
    rw [one_eqK]
    ext
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
  obtain ⟨g, j, hg, hj, ρ, δ, hδ, hcase⟩ := beta_split hpI hp7 hN hr hab hcop hsol
  have hι : iota ⟨x, y⟩ = (1 - omK) ^ g * (omK ^ j * (iota ρ * iota δ ^ 3)) := by
    rw [hδ]; simp only [iota_mul, iota_pow, iota_sub, iota_one, iota_om]
  rw [hι] at hkey
  set P := iota ⟨a, b⟩ with hPd
  set Pb := iota ⟨a - b, -b⟩ with hPbd
  have hPP : P * Pb = cK p := by
    rw [hPd, hPbd, ← iota_mul, show (⟨a - b, -b⟩ : ZW) = cjW ⟨a, b⟩ from rfl, mul_cjW,
      show nW ⟨a, b⟩ = (p : ℤ) from hN, iota_intCast]
    push_cast; rfl
  have hinv : cK p * cK (p : ℚ)⁻¹ = 1 := cK_inv (by exact_mod_cast hp0)
  have hξ : nK (xi2 a b) = (p : ℚ) ^ 3 := by
    simp only [xi2]
    rw [nK_mul, nK_pow, nK_iota, nK_iota, show nW ⟨a, b⟩ = (p : ℤ) from hN,
      show nW ⟨a - b, -b⟩ = (p : ℤ) by rw [← hN]; simp only [nW]; ring]
    push_cast; ring
  have hP : P = xi2 a b ^ 2 * cK (p : ℚ)⁻¹ * (cK (p : ℚ)⁻¹ * P) ^ 3 := by
    symm
    calc xi2 a b ^ 2 * cK (p : ℚ)⁻¹ * (cK (p : ℚ)⁻¹ * P) ^ 3
        = ((P * Pb) * cK (p : ℚ)⁻¹) ^ 4 * P := by simp only [xi2]; ring
      _ = P := by rw [hPP, hinv]; ring
  have hPb : Pb = xi2 a b * cK (p : ℚ)⁻¹ := by
    symm
    calc xi2 a b * cK (p : ℚ)⁻¹ = ((P * Pb) * cK (p : ℚ)⁻¹) * Pb := by simp only [xi2]; ring
      _ = Pb := by rw [hPP, hinv]; ring
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨m, hm⟩ := finish2 hp0 e hξ hg (b := 0) (q := 2 * X / s) (E := j) (γ := iota δ)
      (by rw [hkey, iota_one]; ring)
    exact ⟨0, m, hm⟩
  · obtain ⟨m, hm⟩ := finish2 hp0 e hξ hg (b := 2) (q := 2 * X / s * (p : ℚ)⁻¹) (E := j)
      (γ := cK (p : ℚ)⁻¹ * P * iota δ) (by
        rw [hkey, cK_mul]
        linear_combination (cK (2 * X / s) * (1 - omK) ^ g * omK ^ j * iota δ ^ 3 *
          (1 - omK ^ 2)) * hP)
    exact ⟨2, m, hm⟩
  · obtain ⟨m, hm⟩ := finish2 hp0 e hξ hg (b := 1) (q := 2 * X / s * (p : ℚ)⁻¹) (E := j)
      (γ := iota δ) (by
        rw [hkey, cK_mul]
        linear_combination (cK (2 * X / s) * (1 - omK) ^ g * omK ^ j * iota δ ^ 3 *
          (1 - omK ^ 2)) * hPb)
    exact ⟨1, m, hm⟩

end TDLean.Audit.BridgeBSDCubeR2

/-- info: 'TDLean.Audit.BridgeBSDCubeR2.img_split2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR2.img_split2
