import TDLean.Millennium.BSDAdelSextic2
import TDLean.Millennium.BSDSCont
import TDLean.Millennium.BSDSXCont

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 part III: the theta functional equation of every sextic twist,
choice-free

* **`circ_lamG`**: for a character `χ` with `ChiOK χ D₀` and `χ(ᾱ) = conj χ(α)` on `3 ∣ Im α`, the
  finite Hecke character `λ = lamG χ` satisfies the circle-sum identity of the adapter,

      Σ_{Nγ = m} Re λ(γ) Tr γ = 3 · Σ_{α primary, Nα = m} Tr ψ_χ(α) = 3 thetaG χ m

  (the λ-parametric table `TL λ` is `TG(χ) + TG(ωχ) − TG(−χ) − TG(−ωχ)`, four copies of `cUK_TG`;
  `Σ Im ψ = 0` by conjugation, `sImG_zero`);
* with `χ = χ_D`: `thetaG χ_D = thetaS D = 2 aₙ(y² = x³ + D)` (`BSDSHecke`), and with `χ = χ̃_E`,
  `E = 4k + 1`: `thetaG χ̃_E = 2 aₙ(y² + y = x³ + k)` (`BSDSXCont`);
* **`thetaFE_sextic`** (from `Loc23 D`): the theta transformation `ThetaFEPE sc ε (thetaS D)` at the
  self-dual scale `ℓ = log 2Q + (1/2) log(3/128)` (`κ₃ = 1`) or `ℓ = log 2Q − (1/2) log 128`
  (`κ₃ = 1 + 2ω`), `Q = 2^{e₂} 3^{e₃} tcond|D|`, with root number `ε = ±1`, `(ε : ℤ[ω]) = ε_u`;
  **`thetaFE_sexticX`** (from `Loc3X (4k + 1)`) for `thetaG χ̃_{4k+1}`, the coefficients of the minimal
  model `y² + y = x³ + k` (good at `2`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The circle-sum identity for `λ = conj χ(u·) u` -/

/-- `χ_c = uW c · χ`. -/
def chiU (c : ℕ) (χ : ZW → ZW) (w : ZW) : ZW := uW c * χ w

/-- `Σ Re ψ_χ`. -/
abbrev sReG (χ : ZW → ZW) (m : ℕ) : ℤ := tcBox m (tsW m fun x y => (psiG χ ⟨x, y⟩).re)
/-- `Σ Im ψ_χ`. -/
abbrev sImG (χ : ZW → ZW) (m : ℕ) : ℤ := tcBox m (tsW m fun x y => (psiG χ ⟨x, y⟩).im)

theorem lamG_isU {χ : ZW → ZW} (hU : ∀ w, IsUW (χ w)) (z : ZW) : IsUW (lamG χ z) :=
  isU_mul (isU_cj (hU _)) ⟨kP z, rfl⟩

theorem tabG_chiU (χ : ZW → ZW) (c : ℕ) (z : ZW) :
    tabG (chiU c χ) z = if cjW (uW c) * lamG χ z = 1 then 1 else 0 := by
  have e : cjW (chiU c χ (uW (kP z) * z)) * uW (kP z) = cjW (uW c) * lamG χ z := by
    unfold chiU lamG; rw [cjW_mul]; ring
  unfold tabG
  rw [e]
  by_cases hk : kP z < 6
  · by_cases hc : cjW (uW c) * lamG χ z = 1
    · rw [if_pos ⟨hk, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    have h0 : lamG χ z = 0 := by unfold lamG; rw [h6]; exact MulZeroClass.mul_zero _
    rw [if_neg (fun h => hk h.1), h0, MulZeroClass.mul_zero, if_neg (by decide)]

theorem psiG_chiU (χ : ZW → ZW) (c : ℕ) (z : ZW) : psiG (chiU c χ) z = cjW (uW c) * psiG χ z := by
  unfold psiG chiU; rw [cjW_mul]; ring

theorem thetaG_chiU (χ : ZW → ZW) (c m : ℕ) :
    thetaG (chiU c χ) m = (2 * (cjW (uW c)).re - (cjW (uW c)).im) * sReG χ m +
      (-(cjW (uW c)).re - (cjW (uW c)).im) * sImG χ m := by
  unfold thetaG
  rw [← tsW_mul, ← tsW_mul, ← tsW_add]
  exact tsW_congr fun x y _ _ _ => by rw [psiG_chiU, trW_mul]

section Circ

variable {χ : ZW → ZW} {D0 : ℤ} (hχ : ChiOK χ D0) (hD0 : D0 ≠ 0)
  (hcj : ∀ z : ZW, z.im % 3 = 0 → χ (cjW z) = cjW (χ z))

include hχ in
theorem chiU_ok (c : ℕ) : ChiOK (chiU c χ) D0 :=
  ⟨fun w => isU_mul ⟨c, rfl⟩ (hχ.isU w), fun {z z'} h => by unfold chiU; rw [hχ.congr h]⟩

include hχ in
theorem TL_eqG (r s : ℕ) :
    TL (lamG χ) r s = TG (chiU 0 χ) r s + TG (chiU 1 χ) r s - TG (chiU 3 χ) r s - TG (chiU 4 χ) r s := by
  unfold TL TG
  split
  · rw [tabG_chiU, tabG_chiU, tabG_chiU, tabG_chiU]
    obtain ⟨k, hk⟩ := lamG_isU hχ.isU ⟨((r : ℤ) + s) / 2, s⟩
    rw [hk]
    rcases Nat.lt_or_ge k 7 with h | h
    · exact re_tab k h
    · rw [uW_big k (by omega)]; decide
  · rfl

include hχ in
/-- `λ = lamG χ` is periodic mod `72|D₀|`. -/
theorem lamG_per {z z' : ZW} (h : WDvd ((72 * D0.natAbs : ℕ) : ℤ) (z - z')) : lamG χ z = lamG χ z' := by
  have h' : WDvd (72 * D0) (z - z') :=
    wdvd_of_dvd (by rw [Nat.cast_mul]; exact Int.mul_dvd_mul_left 72 (Int.dvd_natAbs.mpr (dvd_refl D0))) h
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := wdvd_iff.mp h'
  rw [ZW.re_sub] at hc1
  rw [ZW.im_sub] at hc2
  have hk : kP z = kP z' := kP_congr (by
      have : z.re = z'.re + 3 * (24 * D0 * c1) := by rw [← Int.sub_add_cancel z.re z'.re, hc1]; ring
      rw [this]; omega) (by
      have : z.im = z'.im + 3 * (24 * D0 * c2) := by rw [← Int.sub_add_cancel z.im z'.im, hc2]; ring
      rw [this]; omega)
  have hc : χ (uW (kP z) * z) = χ (uW (kP z) * z') := by
    refine hχ.congr ?_
    rw [show uW (kP z) * z - uW (kP z) * z' = uW (kP z) * (z - z') by ring]
    exact wdvd_mul_left _ h'
  unfold lamG
  rw [hc, hk]

include hcj in
theorem psiG_cjG {z : ZW} (hz : z.im % 3 = 0) : psiG χ (cjW z) = cjW (psiG χ z) := by
  unfold psiG; rw [hcj z hz, cjW_mul, cjW_cjW]

include hcj in
/-- **`Σ_{α primary, Nα = m} Im ψ(α) = 0`**. -/
theorem sImG_zero (m : ℕ) : sImG χ m = 0 := by
  have h : tcBox m (tsW m fun x y => (psiG χ ⟨x, y⟩).im) =
      tcBox m (tsW m fun x y => -(psiG χ ⟨x, y⟩).im) := by
    refine tcBox_reindex (fun a c => a - c) (fun _ c => -c) (fun a c => a - c) (fun _ c => -c) ?_ ?_
    · intro a c hF
      obtain ⟨h1, h2, h3⟩ := tsW_ne hF
      have h3' : (a - c) ^ 2 - (a - c) * -c + (-c) ^ 2 = (m : ℤ) := by rw [← h3]; ring
      obtain ⟨b1, b2⟩ := nbox h3'
      refine ⟨b1, b2, by ring, by ring, ?_⟩
      rw [tsW_pos ⟨by omega, by omega, h3'⟩, tsW_pos ⟨h1, h2, h3⟩]
      have e : (⟨a - c, -c⟩ : ZW) = cjW ⟨a, c⟩ := rfl
      rw [e, psiG_cjG hcj (z := ⟨a, c⟩) h2]; exact neg_neg _
    · intro x y hG
      obtain ⟨h1, h2, h3⟩ := tsW_ne hG
      have h3' : (x - y) ^ 2 - (x - y) * -y + (-y) ^ 2 = (m : ℤ) := by rw [← h3]; ring
      obtain ⟨b1, b2⟩ := nbox h3'
      refine ⟨b1, b2, by ring, by ring, ?_⟩
      rw [tsW_pos ⟨by omega, by omega, h3'⟩, tsW_pos ⟨h1, h2, h3⟩]
      have e : (⟨x - y, -y⟩ : ZW) = cjW ⟨x, y⟩ := rfl
      rw [e, psiG_cjG hcj (z := ⟨x, y⟩) h2]; rfl
  have h2 : tcBox m (tsW m fun x y => -(psiG χ ⟨x, y⟩).im) =
      -tcBox m (tsW m fun x y => (psiG χ ⟨x, y⟩).im) := by
    rw [← Int.neg_one_mul, ← tcBox_mul]
    exact tcBox_congr fun x y _ _ => by unfold tsW; split <;> ring
  show tcBox m (tsW m fun x y => (psiG χ ⟨x, y⟩).im) = 0
  omega

include hχ hD0 hcj in
/-- **The circle-sum identity**: `Σ_{Nγ = m} Re λ(γ) Tr γ = 3 thetaG χ m` for `λ = lamG χ`. -/
theorem circ_lamG (m : ℕ) : circ m (fun z => (lamG χ z).re * trW z) = 3 * thetaG χ m := by
  have hQ : 1 ≤ 72 * D0.natAbs := by have := Int.natAbs_pos.mpr hD0; omega
  refine (cUK_TL_circ hQ (lamG_per hχ) (c := 1) Nat.one_pos m).symm.trans ?_
  rw [show 72 * D0.natAbs * 2 * 1 = NS D0 by show _ = 8 * (18 * D0.natAbs); ring,
    show TL (lamG χ) = fun r s => TG (chiU 0 χ) r s + TG (chiU 1 χ) r s - TG (chiU 3 χ) r s -
      TG (chiU 4 χ) r s from funext fun r => funext fun s => TL_eqG hχ r s, cUK_lin4,
    cUK_TG (chiU_ok hχ 0) hD0, cUK_TG (chiU_ok hχ 1) hD0, cUK_TG (chiU_ok hχ 3) hD0, cUK_TG (chiU_ok hχ 4) hD0,
    thetaG_chiU, thetaG_chiU, thetaG_chiU, thetaG_chiU]
  have hI : sImG χ m = 0 := sImG_zero hcj m
  have hT : thetaG χ m = 2 * sReG χ m - sImG χ m := by
    unfold thetaG
    rw [show (2 * sReG χ m - sImG χ m) = 2 * sReG χ m + (-1) * sImG χ m by ring, ← tsW_mul, ← tsW_mul,
      ← tsW_add]
    exact tsW_congr fun x y _ _ _ => by unfold trW; ring
  rw [hT, hI]
  simp only [show cjW (uW 0) = ⟨1, 0⟩ from rfl, show cjW (uW 1) = ⟨0, -1⟩ from rfl,
    show cjW (uW 3) = ⟨-1, 0⟩ from rfl, show cjW (uW 4) = ⟨0, 1⟩ from rfl]
  ring

end Circ

theorem chiD_ok (D : ℤ) : ChiOK (chiD D) D := ⟨chiD_isU D, fun h => chiD_congr D h⟩

/-- **`Σ_{Nγ = m} Re λ_D(γ) Tr γ = 3 thetaS D m`** (`thetaS D m = 2 aₘ(y² = x³ + D)`). -/
theorem circ_lamD {D : ℤ} (hD : D ≠ 0) (m : ℕ) :
    circ m (fun z => (lamD D z).re * trW z) = 3 * SX.thetaS D m :=
  circ_lamG (chiD_ok D) hD (fun _ h => chiD_cj D h) m

/-- **`Σ_{Nγ = m} Re λ̃_E(γ) Tr γ = 3 thetaG χ̃_E m`**. -/
theorem circ_lamX (E : ℤ) (hE : E ≠ 0) (m : ℕ) :
    circ m (fun z => (lamX E z).re * trW z) = 3 * thetaG (chiX E) m :=
  circ_lamG (chiX_ok E) (by omega) (fun _ h => chiX_cj E h) m

/-! ## 2. The theta functional equations -/

/-- `κ f = q` with `κ = 1 + 2ω` gives `q = −3 Re f`. -/
theorem kap_q {f : ZW} {q : ℕ} (h : kapW * f = (q : ZW)) : (q : ℤ) = -3 * f.re := by
  obtain ⟨a, b⟩ := f
  have h1 := congrArg ZW.re h
  have h2 := congrArg ZW.im h
  simp only [ZW.re_mul, ZW.im_mul, re_natCast, im_natCast, kapW] at h1 h2
  simp only
  omega

theorem e3_pos {B : BoxD} {e : ℕ} (hq : B.q = 3 ^ e) (hk : B.κ = kapW) : ∃ e', e = e' + 1 := by
  rcases Nat.lt_or_ge e 1 with h | h
  · exfalso
    obtain rfl : e = 0 := by omega
    have := kap_q (q := B.q) (by rw [← hk]; exact B.hκf)
    rw [hq, pow_zero] at this
    omega
  · exact ⟨e - 1, by omega⟩

/-- The box modulus `Q = 2^{e₂} 3^{e₃} tcond|D|` of `λ_D`. -/
abbrev QD {D : ℤ} (H : Loc23 D) : ℕ := 2 ^ H.e2 * (3 ^ H.e3 * tcond D.natAbs)

/-- The box modulus `Q = 3^{e₃} tcond|E|` of `λ̃_E`. -/
abbrev QX {E : ℤ} (H : Loc3X E) : ℕ := 3 ^ H.e3 * tcond E.natAbs

/-- **The theta functional equation of `y² = x³ + D`** from the local data at `2`, `3`: with
`c = thetaS D = 2aₙ(E_D)`, `Φ_c(−v − ℓ) = ε e^{2v} Φ_c(v − ℓ)`, root number `ε = ±1`, `(ε : ℤ[ω]) = ε_u`. -/
theorem thetaFE_sextic {D : ℤ} (hD : D ≠ 0) (hsf : SF6 D.natAbs) (H : Loc23 D) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ZW) = epsU H ∧ ∀ sc : ScaleE,
      (H.B3.κ = 1 → R.Eqv sc.ℓ (R.lnat (2 * QD H - 1) + delC)) →
      (H.B3.κ = kapW → R.Eqv sc.ℓ (R.lnat (2 * QD H - 1) + delK)) →
      ThetaFEPE sc ε (SX.thetaS D) (SXT.tS_bd hD) := by
  obtain ⟨ε, hε, hεu, S⟩ := selfDual_sextic hD hsf H
  have hc3 : ∀ m, circ m (fun z => (lamD D z).re * trW z) = 3 * SX.thetaS D m := circ_lamD hD
  refine ⟨ε, hε, hεu, fun sc h1 hK => ?_⟩
  rcases H.κ3 with hk | hk
  · rw [hk] at S
    exact thetaFE_of_selfDual1 S hc3 sc (h1 hk) (SXT.tS_bd hD)
  · obtain ⟨e', he'⟩ := e3_pos H.q3 hk
    have hq : 2 ^ H.e2 * (3 ^ H.e3 * tcond D.natAbs) = (2 ^ H.e2 * (3 ^ e' * tcond D.natAbs)) * 3 := by
      rw [he', pow_succ]; ring
    rw [hk, hq] at S
    exact thetaFE_of_selfDualK S hc3 sc (by have := hK hk; rw [show QD H = _ from hq] at this; exact this)
      (SXT.tS_bd hD)

/-- **The theta functional equation of `y² + y = x³ + k`** (minimal model of `y² = x³ + 16(4k + 1)`,
good at `2`) from the local datum at `3`: `c = thetaG χ̃_{4k+1} = 2aₙ(y² + y = x³ + k)`. -/
theorem thetaFE_sexticX (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) (H : Loc3X (4 * k + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ZW) = epsUX H ∧ ∀ sc : ScaleE,
      (H.B3.κ = 1 → R.Eqv sc.ℓ (R.lnat (2 * QX H - 1) + delC)) →
      (H.B3.κ = kapW → R.Eqv sc.ℓ (R.lnat (2 * QX H - 1) + delK)) →
      ThetaFEPE sc ε (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  have hE : (4 * k + 1) % 2 = 1 := by omega
  obtain ⟨ε, hε, hεu, S⟩ := selfDual_sexticX hE hsf H
  have hc3 := circ_lamX (4 * k + 1) (by omega)
  refine ⟨ε, hε, hεu, fun sc h1 hK => ?_⟩
  rcases H.κ3 with hk | hk
  · rw [hk] at S
    exact thetaFE_of_selfDual1 S hc3 sc (h1 hk) (SXT.tX_bd k)
  · obtain ⟨e', he'⟩ := e3_pos H.q3 hk
    have hq : 3 ^ H.e3 * tcond (4 * k + 1).natAbs = (3 ^ e' * tcond (4 * k + 1).natAbs) * 3 := by
      rw [he', pow_succ]; ring
    rw [hk, hq] at S
    exact thetaFE_of_selfDualK S hc3 sc (by have := hK hk; rw [show QX H = _ from hq] at this; exact this)
      (SXT.tX_bd k)

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.circ_lamG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.circ_lamG

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sextic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sextic

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sexticX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sexticX
