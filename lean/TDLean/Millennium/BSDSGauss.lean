import TDLean.Millennium.BSDSAp

/-!
# Sextic twists: the cubic Gauss sum raised to a symbolic prime `ℓ`, choice-free

For a prime `p ≡ 1 (mod 3)`, `w` with `p ∣ w² + w + 1`, the cubic character `χ = chi3 p w` of
`ℤ/p`, the Gauss sums `g = Σ χ(t) e_t`, `ḡ = Σ χ̄(t) e_t` in `ℤ[ω][ℤ/p]` and `J = J(χ, χ)`
(`BSDSJac`), and a prime `ℓ ≠ p` with `kℓ = 1` in `ℤ/p`:

* **`gauss_frob1`** (`ℓ = 3j + 1`): `J^j p^j ≡ χ(k) (mod ℓ)`, from `g^ℓ = J^j p^j g`
  (`g³ = J (p − N)`, `N g = 0`) and Frobenius `g^ℓ ≡ Σ χ(kr)^ℓ e_r = χ(k) g`;
* **`gauss_frob2`** (`ℓ = 3j + 2`, `ℓ = 2` included): `J^{j+1} p^j ≡ χ(k)² (mod ℓ)`, from
  `g^{ℓ+1} = J^{j+1} p^j (p − N)` and `g^ℓ ≡ χ(k)² ḡ` (now `χ^ℓ = χ² = χ̄`), `g ḡ = p − N`.

This is `BSDQGauss` (quartic) for the cubic character.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

section Gauss

variable {p : ℕ} [NeZero p] {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

/-- `χ^{3q + r} = χ^r` for `r ≥ 1`. -/
theorem chi3_pow_red (t : ZMod p) (q r : ℕ) (hr : 0 < r) : chi3 p w t ^ (3 * q + r) = chi3 p w t ^ r := by
  by_cases ht : t = 0
  · rw [ht, chi3_zero hp h1 hw, zero_pow (by omega), zero_pow (by omega)]
  · rw [pow_add, pow_mul, chi3_cube hp h1 hw ht, one_pow, one_mul]

/-- `N g = 0`. -/
theorem Ng3 : (NN : GRR ZW p) * ⟨chi3 p w⟩ = 0 := by
  rw [NN_mul]
  show mono (zs17 (chi3 p w)) 0 * NN = 0
  rw [sum_chi3 hp h1 hw, mono_zero, zero_mul]

/-- `g^ℓ ≡ Σ_r χ(kr)^ℓ e_r (mod ℓ)`. -/
theorem g_frob3 {l : ℕ} (hl : IsPrime l) {k : ZMod p} (hk : k * l = 1) :
    ∃ z : GRR ZW p, (⟨chi3 p w⟩ : GRR ZW p) ^ l =
      (⟨fun r => chi3 p w (k * r) ^ l⟩ : GRR ZW p) + (l : GRR ZW p) * z := by
  obtain ⟨z, hz⟩ := QT.frobQ_sum hl (fun i : ℕ => mono ((⟨chi3 p w⟩ : GRR ZW p).c (i : ZMod p))
    (i : ZMod p)) p
  rw [frob_sumW l (chi3 p w) hk] at hz
  have e3 : (⟨chi3 p w⟩ : GRR ZW p) = gs17 (fun i : ℕ => mono ((⟨chi3 p w⟩ : GRR ZW p).c
      (i : ZMod p)) (i : ZMod p)) p := eq_sum _
  rw [← e3] at hz
  exact ⟨z, hz⟩

omit hp h1 hw in
theorem pNN_pow_mulW (x : GRR ZW p) (hx : NN * x = 0) :
    ∀ j : ℕ, ((p : GRR ZW p) - NN) ^ j * x = (p : GRR ZW p) ^ j * x
  | 0 => by rw [pow_zero, pow_zero]
  | j + 1 => by
    calc ((p : GRR ZW p) - NN) ^ (j + 1) * x = ((p : GRR ZW p) - NN) ^ j * (((p : GRR ZW p) - NN) * x) := by
          ring
      _ = ((p : GRR ZW p) - NN) ^ j * ((p : GRR ZW p) * x) := by rw [sub_mul, hx, sub_zero]
      _ = (p : GRR ZW p) * (((p : GRR ZW p) - NN) ^ j * x) := by ring
      _ = (p : GRR ZW p) * ((p : GRR ZW p) ^ j * x) := by rw [pNN_pow_mulW x hx j]
      _ = _ := by ring

omit hp h1 hw in
theorem pNN_powW : ∀ j : ℕ, ((p : GRR ZW p) - NN) ^ (j + 1) = (p : GRR ZW p) ^ j * ((p : GRR ZW p) - NN)
  | 0 => by rw [pow_one, pow_zero, one_mul]
  | j + 1 => by
    rw [pow_succ, pNN_powW j]
    have hNN := NN_NN (R := ZW) (p := p)
    linear_combination (p : GRR ZW p) ^ j * hNN

theorem mono_Jp (j e : ℕ) : mono (jJ p w ^ e * (p : ZW) ^ j) 0 =
    (mono (jJ p w) 0 : GRR ZW p) ^ e * (p : GRR ZW p) ^ j := by
  rw [natCast_eq_mono, mono_pow, mono_pow, mul_zero, mul_zero, mono_zero_mul]

/-- **`g^{3j+1} = J^j p^j g`.** -/
theorem g_pow31 (j : ℕ) :
    (⟨chi3 p w⟩ : GRR ZW p) ^ (3 * j + 1) = mono (jJ p w ^ j * (p : ZW) ^ j) 0 * ⟨chi3 p w⟩ := by
  rw [mono_Jp hp h1 hw, pow_add, pow_mul, g_cube hp h1 hw, pow_one, mul_pow, mul_assoc,
    pNN_pow_mulW _ (Ng3 hp h1 hw) j, ← mul_assoc]

/-- **`g^{3j+3} = J^{j+1} p^j (p − N)`.** -/
theorem g_pow32 (j : ℕ) :
    (⟨chi3 p w⟩ : GRR ZW p) ^ (3 * j + 3) = mono (jJ p w ^ (j + 1) * (p : ZW) ^ j) 0 *
      ((p : GRR ZW p) - NN) := by
  rw [mono_Jp hp h1 hw, show 3 * j + 3 = 3 * (j + 1) by ring, pow_mul, g_cube hp h1 hw, mul_pow,
    pNN_powW j, mul_assoc]

theorem g3_one : (⟨chi3 p w⟩ : GRR ZW p).c 1 = 1 := by
  show chi3 p w 1 = 1
  unfold chi3; rw [zc6_one hp h1 hw]; ring

/-- **`ℓ = 3j + 1`: `J^j p^j ≡ χ(k) (mod ℓ)`**, `kℓ = 1` in `ℤ/p`. -/
theorem gauss_frob1 {l : ℕ} (hl : IsPrime l) (hl1 : l % 3 = 1) {k : ZMod p} (hk : k * l = 1) :
    WDvd l (jJ p w ^ (l / 3) * (p : ZW) ^ (l / 3) - chi3 p w k) := by
  obtain ⟨z, hz⟩ := g_frob3 hp h1 hw hl hk
  have hpow := g_pow31 hp h1 hw (l / 3)
  rw [show 3 * (l / 3) + 1 = l by omega] at hpow
  rw [hpow] at hz
  have e := congrArg (fun x : GRR ZW p => x.c 1) hz
  simp only at e
  rw [mono_zero_mul_c, g3_one hp h1 hw, mul_one, add_c, natCast_mul_c] at e
  change _ = chi3 p w (k * 1) ^ l + _ at e
  rw [mul_one, show l = 3 * (l / 3) + 1 by omega, chi3_pow_red hp h1 hw _ _ _ (by decide), pow_one] at e
  rw [← show l = 3 * (l / 3) + 1 by omega] at e
  exact ⟨z.c 1, by rw [e]; push_cast; ring⟩

/-- **`ℓ = 3j + 2`: `J^{j+1} p^j ≡ χ(k)² (mod ℓ)`**, `kℓ = 1` in `ℤ/p`. -/
theorem gauss_frob2 {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2) {k : ZMod p} (hk : k * l = 1) :
    WDvd l (jJ p w ^ (l / 3 + 1) * (p : ZW) ^ (l / 3) - chi3 p w k ^ 2) := by
  obtain ⟨z, hz⟩ := g_frob3 hp h1 hw hl hk
  have hF : (⟨fun r => chi3 p w (k * r) ^ l⟩ : GRR ZW p) =
      mono (chi3 p w k ^ 2) 0 * ⟨chib p w⟩ := by
    refine ext' fun r => ?_
    rw [mono_zero_mul_c]
    show chi3 p w (k * r) ^ l = chi3 p w k ^ 2 * chib p w r
    rw [show l = 3 * (l / 3) + 2 by omega, chi3_pow_red hp h1 hw _ _ _ (by decide), chi3_mul hp h1 hw,
      mul_pow, chi3_sq hp h1 hw r]
  rw [hF] at hz
  have hpow := g_pow32 hp h1 hw (l / 3)
  rw [show 3 * (l / 3) + 3 = l + 1 by omega, pow_succ, hz] at hpow
  have hgg := ggb hp h1 hw
  have e2 : (mono (chi3 p w k ^ 2) 0 * ⟨chib p w⟩ + (l : GRR ZW p) * z) * ⟨chi3 p w⟩ =
      mono (chi3 p w k ^ 2) 0 * ((p : GRR ZW p) - NN) + (l : GRR ZW p) * (z * ⟨chi3 p w⟩) := by
    rw [← hgg]; ring
  rw [e2] at hpow
  have e := congrArg (fun x : GRR ZW p => x.c 1) hpow
  simp only at e
  have h10 := one_ne_zero' hp h1 hw
  rw [add_c, mono_zero_mul_c, sub_c, natCast_c, if_neg h10, mono_zero_mul_c, natCast_mul_c,
    sub_c, natCast_c, if_neg h10] at e
  have hN1 : (NN : GRR ZW p).c 1 = 1 := rfl
  rw [hN1] at e
  exact ⟨-(z * ⟨chi3 p w⟩).c 1, by push_cast; linear_combination e⟩

end Gauss

/-- info: 'TDLean.Millennium.BSD.SX.gauss_frob1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gauss_frob1

/-- info: 'TDLean.Millennium.BSD.SX.gauss_frob2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gauss_frob2

end TDLean.Millennium.BSD.SX
