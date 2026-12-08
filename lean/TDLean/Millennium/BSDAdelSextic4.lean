import TDLean.Millennium.BSDAdelSextic3
import TDLean.Millennium.BSDAdelThree4

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 part IV: instantiating the place-3 half, choice-free

The local datum at `3` (`loc3`, `loc3X`, `BSDAdelThree4`) fills the place-3 half of the interface:

* `lam3c_perK`: in the class `(2, 0)` (`κ₃ = √−3`, `f₃ = −√−3`) the character `lam3c 2 0` is periodic
  mod `√−3` (finite kernel table on `O/3 × O/3`); for `κ₃ = 1`, `f₃ = 3^{e₃}` and periodicity is `cong`;
  so `loc3_per`, `loc3X_per`: `λ₃(z + f₃ t) = λ₃(z)`;
* **`Loc2 D`**: the place-2 half (abstract until `loc2` lands), and **`loc23 hD H2 : Loc23 D`**;
* **`loc3Xi hE : Loc3X E`** (`E ≠ 0`): the X-class interface is *fully* instantiated, so
  **`thetaFE_X`**: for every `k` with `4k + 1` sixth-power free at the tame primes, the theta
  transformation of `2aₙ(y² + y = x³ + k)` holds with an explicit root number
  `ε = s₃(E) · λ̃₃,E(tcond|E|) · λ_T(f₃(E)) = ±1`, `E = 4k + 1`, at the self-dual scale of
  `Q = 3^{e₃(E)} tcond|E|`; **`thetaFE_D`** for `y² = x³ + D` given only `Loc2 D`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (md_eq md_dvd md_lt)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Periodicity mod `f₃` -/

theorem perK_tab : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 →
    lam3c 2 0 (⟨(x : ℤ), (y : ℤ)⟩ + -kapW * ⟨(a : ℤ), (b : ℤ)⟩) = lam3c 2 0 ⟨(x : ℤ), (y : ℤ)⟩ := by
  decide +kernel

theorem wdvd_mdS (g : ZW) : WDvd 3 (g - mdW 3 g) := by
  have h := wdvd_neg (mdW_dvd (q := 3) (by decide) g)
  rwa [neg_sub] at h

/-- **`lam3c 2 0` is periodic mod `√−3`.** -/
theorem lam3c_perK (z t : ZW) : lam3c 2 0 (z + -kapW * t) = lam3c 2 0 z := by
  have h1 : lam3c 2 0 (z + -kapW * t) = lam3c 2 0 (mdW 3 z + -kapW * mdW 3 t) := by
    refine lam3c_congr3 2 ?_
    rw [show z + -kapW * t - (mdW 3 z + -kapW * mdW 3 t) = (z - mdW 3 z) + -kapW * (t - mdW 3 t) by ring]
    exact wdvd_add (wdvd_mdS z) (wdvd_mul_left _ (wdvd_mdS t))
  rw [h1, perK_tab _ (md_lt (by decide) _) _ (md_lt (by decide) _) _ (md_lt (by decide) _) _
    (md_lt (by decide) _)]
  exact (lam3c_congr3 2 (wdvd_mdS z)).symm

theorem k3cb_true {c b : ℕ} (h : k3cb c b = true) : c = 2 ∧ b = 0 := by
  unfold k3cb at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2, h.1⟩

/-- A box at `3` of class `(c, b)` is periodic mod its `f`. -/
theorem boxC_per {c b : ℕ} (hc : c < 3) (hb : b < 3) (z t : ZW) :
    lam3c c b (z + f3C c b * t) = lam3c c b z := by
  unfold f3C
  by_cases hk : k3cb c b = true
  · obtain ⟨rfl, rfl⟩ := k3cb_true hk
    rw [if_pos hk]; exact lam3c_perK z t
  · rw [if_neg hk]
    rcases Nat.eq_zero_or_pos b with rfl | hb0'
    · refine (lam3c_congr3 c ?_).symm
      rw [show z - (z + (((3 ^ e3c 0 : ℕ) : ZW)) * t) = ((-t) * ((3 : ℤ) : ZW)) by
        rw [show e3c 0 = 1 from rfl]; push_cast; ring]
      exact wdvd_mul_left _ (wdvd_iff.mpr ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)
    · have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb0'
      refine (lam3c_congr9 c b ?_).symm
      rw [show z - (z + (((3 ^ e3c b : ℕ) : ZW)) * t) = ((-t) * ((9 : ℤ) : ZW)) by
        rw [show e3c b = 2 by unfold e3c; rw [if_neg hb0]]; push_cast; ring]
      exact wdvd_mul_left _ (wdvd_iff.mpr ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)

theorem loc3_per {D : ℤ} (hD : D ≠ 0) (z t : ZW) :
    (loc3 D hD).lam (z + (loc3 D hD).f * t) = (loc3 D hD).lam z := by
  rw [loc3_lam, loc3_f, lam3_eq hD, lam3_eq hD]
  exact boxC_per (k3c_lt D) (k3v_lt D) z t

theorem loc3X_per {E : ℤ} (hE : E ≠ 0) (z t : ZW) :
    (loc3X E hE).lam (z + (loc3X E hE).f * t) = (loc3X E hE).lam z := by
  rw [loc3X_lam, loc3X_f, lam3X_eq hE, lam3X_eq hE]
  exact boxC_per (k3cX_lt E) (k3v_lt E) z t

/-! ## 2. The interface instances -/

/-- **The place-2 half of the interface** (to be filled by `loc2`). -/
structure Loc2 (D : ℤ) where
  B2 : BoxD
  e2 : ℕ
  s2 : ZW
  lam2e : B2.lam = lam2 D
  q2 : B2.q = 2 ^ e2
  κ2 : B2.κ = 1
  W2 : B2.W = s2 * cjW B2.f
  s2u : UZ s2
  s2n : s2 ≠ 0

/-- **`Loc23 D` from the place-2 half and `loc3`.** -/
def loc23 {D : ℤ} (hD : D ≠ 0) (H2 : Loc2 D) : Loc23 D where
  B2 := H2.B2
  B3 := loc3 D hD
  e2 := H2.e2
  e3 := e3 D
  s2 := H2.s2
  s3 := s3 D
  lam2e := H2.lam2e
  lam3e := loc3_lam D hD
  q2 := H2.q2
  q3 := loc3_q D hD
  κ2 := H2.κ2
  κ3 := loc3_κ D hD
  W2 := H2.W2
  W3 := loc3_W D hD
  s2u := H2.s2u
  s2n := H2.s2n
  s3u := (s3_UZ D).1
  s3n := (s3_UZ D).2
  per3 := loc3_per hD

/-- **`Loc3X E` for every `E ≠ 0`.** -/
def loc3Xi {E : ℤ} (hE : E ≠ 0) : Loc3X E where
  B3 := loc3X E hE
  e3 := e3X E
  s3 := s3X E
  lam3e := loc3X_lam E hE
  q3 := loc3X_q E hE
  κ3 := loc3X_κ E hE
  W3 := loc3X_W E hE
  s3u := (s3X_UZ E).1
  s3n := (s3X_UZ E).2
  per3 := loc3X_per hE

/-! ## 3. The theta functional equations, place 3 instantiated -/

/-- The explicit root-number unit of `λ̃_E`: `s₃(E) · λ̃₃,E(tcond|E|) · λ_T,E(f₃(E))`. -/
theorem epsUX_eq {E : ℤ} (hE : E ≠ 0) :
    epsUX (loc3Xi hE) = s3X E * lam3X E (tW E) * lamTm E (f3X E) := by
  show s3X E * lam3X E (tW E) * lamTm E (loc3X E hE).f = _
  rw [loc3X_f]

/-- **The theta functional equation of `y² + y = x³ + k`**, `E = 4k + 1` sixth-power free at the tame
primes, unconditionally (place 3 instantiated): `Q = 3^{e₃(E)} tcond|E|`, `κ₃ = κ₃(E)`,
`ε = ±1`, `(ε : ℤ[ω]) = s₃(E) λ̃₃,E(tcond|E|) λ_T,E(f₃(E))`. -/
theorem thetaFE_X (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∀ sc : ScaleE,
      (k3X (4 * k + 1) = false →
        R.Eqv sc.ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delC)) →
      (k3X (4 * k + 1) = true →
        R.Eqv sc.ℓ (R.lnat (2 * (3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs) - 1) + delK)) →
      ThetaFEPE sc ε (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  have hE : (4 * k + 1) ≠ 0 := by omega
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_sexticX k hsf (loc3Xi hE)
  refine ⟨ε, hε, by rw [hεu, epsUX_eq hE], fun sc h1 hK => F sc (fun hk => h1 ?_) (fun hk => hK ?_)⟩
  · have := loc3X_κk (4 * k + 1) hE
    change (loc3X _ hE).κ = 1 at hk
    rw [hk] at this
    revert this; cases k3X (4 * k + 1) <;> decide
  · have := loc3X_κk (4 * k + 1) hE
    change (loc3X _ hE).κ = kapW at hk
    rw [hk] at this
    revert this; cases k3X (4 * k + 1) <;> decide

/-- **The theta functional equation of `y² = x³ + D`** given only the place-2 half `Loc2 D`. -/
theorem thetaFE_D {D : ℤ} (hD : D ≠ 0) (hsf : SF6 D.natAbs) (H2 : Loc2 D) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ZW) = H2.s2 * s3 D * lam2 D (f3 D * tW D) * lam3 D (H2.B2.f * tW D) * lamTm D (f3 D) ∧
      ∀ sc : ScaleE,
      (k3 D = false → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs)) - 1) + delC)) →
      (k3 D = true → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs)) - 1) + delK)) →
      ThetaFEPE sc ε (SX.thetaS D) (SXT.tS_bd hD) := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_sextic hD hsf (loc23 hD H2)
  refine ⟨ε, hε, ?_, fun sc h1 hK => F sc (fun hk => h1 ?_) (fun hk => hK ?_)⟩
  · rw [hεu]; show _ * _ * lam2 D ((loc3 D hD).f * tW D) * _ * lamTm D (loc3 D hD).f = _; rw [loc3_f]; rfl
  · have := loc3_κk D hD
    change (loc3 D hD).κ = 1 at hk
    rw [hk] at this
    revert this; cases k3 D <;> decide
  · have := loc3_κk D hD
    change (loc3 D hD).κ = kapW at hk
    rw [hk] at this
    revert this; cases k3 D <;> decide

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3_per

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_X

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_D
