import TDLean.Millennium.BSDSXChar

/-!
# Sextic twists: the weight table of any unit-valued periodic character, choice-free

`BSDSTable` for `χ_D` used only two facts about the character: its values are `0` or units
(`chiD_isU`) and it is periodic mod `72 D` (`chiD_congr`). Here the table is built for an arbitrary
`χ : ℤ[ω] → ℤ[ω]` with these two properties (`ChiOK χ D`):

* `psiG χ α = conj χ(α) · α`, `thetaG χ n = Σ_{α primary, N α = n} Tr psiG χ α`;
* `tabG χ β = 1` iff `β = psiG χ α` for the primary associate `α` of `β`;
* `TG χ D r s = [r ≡ s (2)] tabG χ ⟨(r + s)/2, s⟩` on `(ℤ/NS D)²`, `|TG| ≤ 1`;
* **`cUK_TG`**: `cUK 0 2 (NS D) (TG χ D) (4m) = thetaG χ m`, and `cUK_TG_off` (zero off `4ℕ`).

Used for `χ̃_E` (`chiX`, `BSDSXChar`) with `D = 16E`. Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (tcBox tcIn tcBox_congr tcBox_add tcBox_mul tcBox_zero tcBox_one
  tcBox_reindex)
open TDLean.Constructive.Cx (mdP mdP_cast zbx41)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-- The two properties of a character used by the table. -/
structure ChiOK (χ : ZW → ZW) (D : ℤ) : Prop where
  isU : ∀ z, IsUW (χ z)
  congr : ∀ {z z' : ZW}, WDvd (72 * D) (z - z') → χ z = χ z'

/-- `ψ_χ(α) = conj χ(α) · α`. -/
def psiG (χ : ZW → ZW) (z : ZW) : ZW := cjW (χ z) * z

/-- **The trace Hecke coefficients of `ψ_χ`**: `Σ_{α primary, N α = n} Tr ψ_χ(α)`. -/
def thetaG (χ : ZW → ZW) (n : ℕ) : ℤ := tcBox n (tsW n fun x y => trW (psiG χ ⟨x, y⟩))

/-- `tabG χ β = 1` iff `β = ψ_χ(α)` for the primary associate `α` of `β`. -/
def tabG (χ : ZW → ZW) (z : ZW) : ℤ :=
  if kP z < 6 ∧ cjW (χ (uW (kP z) * z)) * uW (kP z) = 1 then 1 else 0

/-- **The weight table** `TG χ D r s = [r ≡ s (2)] tabG χ ⟨(r + s)/2, s⟩`. -/
def TG (χ : ZW → ZW) (r s : ℕ) : ℤ :=
  if (r + s) % 2 = 0 then tabG χ ⟨((r : ℤ) + s) / 2, s⟩ else 0

section Tab

variable {χ : ZW → ZW} {D : ℤ}

theorem tabG_congr (hχ : ChiOK χ D) {z z' : ZW} (h : WDvd (72 * D) (z - z')) :
    tabG χ z = tabG χ z' := by
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := wdvd_iff.mp h
  rw [re_sub] at hc1
  rw [im_sub] at hc2
  have hk : kP z = kP z' := kP_congr (by
      have : z.re = z'.re + 3 * (24 * D * c1) := by rw [← Int.sub_add_cancel z.re z'.re, hc1]; ring
      rw [this]; omega) (by
      have : z.im = z'.im + 3 * (24 * D * c2) := by rw [← Int.sub_add_cancel z.im z'.im, hc2]; ring
      rw [this]; omega)
  have hc : χ (uW (kP z) * z) = χ (uW (kP z) * z') := by
    refine hχ.congr ?_
    rw [show uW (kP z) * z - uW (kP z) * z' = uW (kP z) * (z - z') by ring]
    exact wdvd_mul_left _ h
  unfold tabG
  rw [hc, hk]

theorem tabG_01 (χ : ZW → ZW) (z : ZW) : tabG χ z = 0 ∨ tabG χ z = 1 := by
  unfold tabG
  by_cases h : kP z < 6 ∧ cjW (χ (uW (kP z) * z)) * uW (kP z) = 1
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]; exact Or.inl rfl

theorem TG_bd (χ : ZW → ZW) (r s : ℕ) : (TG χ r s).natAbs ≤ 1 := by
  unfold TG
  by_cases h : (r + s) % 2 = 0
  · rw [if_pos h]
    rcases tabG_01 χ ⟨((r : ℤ) + s) / 2, s⟩ with e | e <;> rw [e] <;> decide
  · rw [if_neg h]; decide

theorem TG_md (hχ : ChiOK χ D) (hD0 : D ≠ 0) (a b : ℤ) :
    TG χ (mdP (NS D) a) (mdP (NS D) b) =
      if (a + b) % 2 = 0 then tabG χ ⟨(a + b) / 2, b⟩ else 0 := by
  have hN := NS_pos hD0
  have ha := mdP_cast hN a
  have hb := mdP_cast hN b
  rw [NS_eq] at ha hb
  have hA := dvd_72A D
  generalize (D.natAbs : ℤ) = A at ha hb hA
  have qa := Int.emod_add_mul_ediv a (2 * (72 * A))
  have qb := Int.emod_add_mul_ediv b (2 * (72 * A))
  generalize a / (2 * (72 * A)) = qa' at qa
  generalize b / (2 * (72 * A)) = qb' at qb
  unfold TG
  generalize mdP (NS D) a = ma at ha ⊢
  generalize mdP (NS D) b = mb at hb ⊢
  generalize a % (2 * (72 * A)) = ra at qa ha
  generalize b % (2 * (72 * A)) = rb at qb hb
  have par : ((ma : ℤ) + (mb : ℤ)) % 2 = 0 ↔ (a + b) % 2 = 0 := by
    rw [ha, hb]
    have e : a + b = ra + rb + 2 * (72 * A * qa' + 72 * A * qb') := by rw [← qa, ← qb]; ring
    rw [e]; constructor <;> intro h0 <;> omega
  have par' : (ma + mb) % 2 = 0 ↔ ((ma : ℤ) + (mb : ℤ)) % 2 = 0 := by
    constructor <;> intro h0 <;> omega
  by_cases h : (a + b) % 2 = 0
  · rw [if_pos (par'.mpr (par.mpr h)), if_pos h]
    refine tabG_congr hχ (wdvd_iff.mpr ⟨?_, ?_⟩)
    · show 72 * D ∣ ((ma : ℤ) + (mb : ℤ)) / 2 - (a + b) / 2
      have hab := par.mpr h
      rw [ha, hb] at hab ⊢
      obtain ⟨t, ht⟩ : (2 : ℤ) ∣ ra + rb := Int.dvd_of_emod_eq_zero hab
      have e1 : (ra + rb) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
      have e2 : (a + b) / 2 = t + (72 * A) * (qa' + qb') := by
        rw [← qa, ← qb, show ra + 2 * (72 * A) * qa' + (rb + 2 * (72 * A) * qb') =
          2 * (t + (72 * A) * (qa' + qb')) by linear_combination ht]
        exact Int.mul_ediv_cancel_left _ (by decide)
      rw [e1, e2, show t - (t + 72 * A * (qa' + qb')) = 72 * A * (-(qa' + qb')) by ring]
      exact Int.dvd_trans hA (Int.dvd_mul_right _ _)
    · show 72 * D ∣ (mb : ℤ) - b
      rw [hb, show rb - b = 72 * A * (-(2 * qb')) by rw [← qb]; ring]
      exact Int.dvd_trans hA (Int.dvd_mul_right _ _)
  · rw [if_neg (fun h' => h (par.mp (par'.mp h'))), if_neg h]

/-- **The table's lattice coefficient vanishes off `4ℕ`.** -/
theorem cUK_TG_off (hχ : ChiOK χ D) (hD0 : D ≠ 0) (n : ℕ) (hn : n % 4 ≠ 0) :
    SXT.cUK 0 2 (NS D) (TG χ) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  rw [TG_md hχ hD0]
  by_cases h : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos h]
    by_cases hp : (a + b) % 2 = 0
    · exfalso
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hp
      have e : (n : ℤ) = 4 * (t * t - t * b + b * b) := by
        rw [← h]
        show (1 : ℤ) * (a * a) + 3 * (b * b) = _
        have ea : a = 2 * t - b := by linear_combination ht
        rw [ea]; ring
      have : (n : ℤ) % 4 = 0 := by rw [e]; exact Int.mul_emod_right _ _
      omega
    · rw [if_neg hp, Int.zero_mul]
  · rw [if_neg h]

theorem tabG_eq_one {z : ZW} {k : ℕ} (hk6 : k < 6) (hkP : kP z = k)
    (hc : cjW (χ (uW k * z)) * uW k = 1) : tabG χ z = 1 := by
  unfold tabG
  rw [if_pos ⟨by rw [hkP]; exact hk6, by rw [hkP]; exact hc⟩]

theorem tabG_ne {z : ZW} (h : tabG χ z ≠ 0) :
    kP z < 6 ∧ cjW (χ (uW (kP z) * z)) * uW (kP z) = 1 := by
  unfold tabG at h
  by_cases hc : kP z < 6 ∧ cjW (χ (uW (kP z) * z)) * uW (kP z) = 1
  · exact hc
  · rw [if_neg hc] at h; exact absurd rfl h

/-- **The lattice coefficient of the table is the trace Hecke coefficient**:
`Σ_{a² + 3b² = 4m} TG χ (a, b)·a = Σ_{α primary, N α = m} Tr ψ_χ(α)`. -/
theorem cUK_TG (hχ : ChiOK χ D) (hD0 : D ≠ 0) (m : ℕ) :
    SXT.cUK 0 2 (NS D) (TG χ) (4 * m) = thetaG χ m := by
  rw [cUK_box]
  unfold thetaG
  symm
  refine tcBox_reindex
    (fun x y => trW (psiG χ ⟨x, y⟩)) (fun x y => (psiG χ ⟨x, y⟩).im)
    (fun a b => (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re)
    (fun a b => (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (m : ℤ) := by
      unfold tsW at hF
      by_cases h : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (m : ℤ)
      · exact h
      · rw [if_neg h] at hF; exact absurd rfl hF
    have hFe : tsW m (fun x y => trW (psiG χ ⟨x, y⟩)) x y = trW (psiG χ ⟨x, y⟩) := by
      unfold tsW; rw [if_pos hc]
    rw [hFe] at hF
    obtain ⟨k, hk⟩ := hχ.isU ⟨x, y⟩
    have hk6 : k < 6 := by
      rcases Nat.lt_or_ge k 6 with h | h
      · exact h
      · exfalso; apply hF
        unfold psiG
        rw [hk, uW_big k h, show cjW 0 = 0 from rfl, zero_mul]; rfl
    have hβ : psiG χ ⟨x, y⟩ = cjW (uW k) * ⟨x, y⟩ := by unfold psiG; rw [hk]
    have hα : uW k * psiG χ ⟨x, y⟩ = ⟨x, y⟩ := by
      rw [hβ, ← mul_assoc, uW_inv_fin k hk6, one_mul]
    have hkP : kP (psiG χ ⟨x, y⟩) = k := kP_unique hk6 (by rw [hα]; exact ⟨hc.1, hc.2.1⟩)
    have hn : nW (psiG χ ⟨x, y⟩) = m := by rw [hβ, nW_unit_mul hk6]; exact hc.2.2
    generalize psiG χ ⟨x, y⟩ = β at hα hkP hn hβ hF ⊢
    have hb := nbox (n := m) (x := β.re) (y := β.im) hn
    have eh : (trW β + β.im) / 2 = β.re := by
      unfold trW
      rw [show 2 * β.re - β.im + β.im = 2 * β.re by ring]
      exact Int.mul_ediv_cancel_left _ (by decide)
    have eβ : (⟨(trW β + β.im) / 2, β.im⟩ : ZW) = β := ZW.ext eh rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold tcIn at hb ⊢; unfold trW; rw [cast4]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hb
      exact ⟨by omega, by omega⟩
    · unfold tcIn at hb ⊢; rw [cast4]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hb
      exact ⟨by omega, by omega⟩
    · show (uW (kP ⟨(trW β + β.im) / 2, β.im⟩) * ⟨(trW β + β.im) / 2, β.im⟩).re = x
      rw [eβ, hkP, hα]
    · show (uW (kP ⟨(trW β + β.im) / 2, β.im⟩) * ⟨(trW β + β.im) / 2, β.im⟩).im = y
      rw [eβ, hkP, hα]
    · show (if ((0 + 1 : ℕ) : ℤ) * (trW β * trW β) + ((2 + 1 : ℕ) : ℤ) * (β.im * β.im) =
          ((4 * m : ℕ) : ℤ) then TG χ (mdP (NS D) (trW β)) (mdP (NS D) β.im) * trW β else 0) =
          tsW m (fun x y => trW (psiG χ ⟨x, y⟩)) x y
      rw [hFe, if_pos (by rw [form_tr, hn, cast4]), TG_md hχ hD0,
        if_pos (by unfold trW; rw [show 2 * β.re - β.im + β.im = 2 * β.re by ring]; omega), eβ,
        tabG_eq_one hk6 hkP (by rw [hα, hk, mul_comm]; exact uW_inv_fin k hk6), Int.one_mul, hβ]
      unfold psiG; rw [hk]
  · intro a b hG
    have hform : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ) := by
      by_cases h : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ)
      · exact h
      · exfalso; apply hG; show (if _ then _ else _) = _; rw [if_neg h]
    have hG' : TG χ (mdP (NS D) a) (mdP (NS D) b) * a ≠ 0 := by
      intro h0; apply hG; show (if _ then _ else _) = _; rw [if_pos hform]; exact h0
    rw [TG_md hχ hD0] at hG'
    have hp : (a + b) % 2 = 0 := by
      by_cases h : (a + b) % 2 = 0
      · exact h
      · exfalso; apply hG'; rw [if_neg h, Int.zero_mul]
    rw [if_pos hp] at hG'
    have hT0 : tabG χ ⟨(a + b) / 2, b⟩ ≠ 0 := fun h0 => hG' (by rw [h0, Int.zero_mul])
    have hT1 : tabG χ ⟨(a + b) / 2, b⟩ = 1 := by
      rcases tabG_01 χ ⟨(a + b) / 2, b⟩ with e | e
      · exact absurd e hT0
      · exact e
    have hc := tabG_ne hT0
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hp
    have et : (a + b) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
    have hGe : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ) then
        TG χ (mdP (NS D) a) (mdP (NS D) b) * a else 0) = a := by
      rw [if_pos hform, TG_md hχ hD0, if_pos hp, hT1, Int.one_mul]
    generalize hβ' : (⟨(a + b) / 2, b⟩ : ZW) = β' at hc hT1
    generalize hk : kP β' = k at hc
    have hnβ : nW β' = m := by
      rw [← hβ']
      show ((a + b) / 2) ^ 2 - (a + b) / 2 * b + b ^ 2 = (m : ℤ)
      rw [et]
      have h4 := hform
      rw [cast4] at h4
      have ea : a = 2 * t - b := by linear_combination ht
      rw [ea] at h4
      have h4' : (4 : ℤ) * (t ^ 2 - t * b + b ^ 2) = 4 * (m : ℤ) := by
        rw [← h4]; show _ = (1 : ℤ) * _ + 3 * _; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h4'
    have hPr := kP_spec (z := β') (by rw [hk]; exact hc.1)
    rw [hk] at hPr
    have hnα : nW (uW k * β') = m := by rw [nW_mul, uW_norm k hc.1, one_mul, hnβ]
    have hψ : psiG χ (uW k * β') = β' := by
      unfold psiG
      rw [← mul_assoc, hc.2, one_mul]
    have hbox := nbox (n := m) (x := (uW k * β').re) (y := (uW k * β').im) hnα
    have hre : (β'.re + β'.re - β'.im) = a := by
      rw [← hβ']; show (a + b) / 2 + (a + b) / 2 - b = a; rw [et]; linear_combination -ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show tcIn m (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re
      rw [hβ', hk]; exact hbox.1
    · show tcIn m (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im
      rw [hβ', hk]; exact hbox.2
    · show trW (psiG χ ⟨(uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re,
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im⟩) = a
      rw [hβ', hk]
      show trW (psiG χ (uW k * β')) = a
      rw [hψ]; unfold trW; rw [← hre]; ring
    · show (psiG χ ⟨(uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re,
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im⟩).im = b
      rw [hβ', hk]
      show (psiG χ (uW k * β')).im = b
      rw [hψ, ← hβ']
    · show tsW m (fun x y => trW (psiG χ ⟨x, y⟩)) (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im = _
      rw [hGe, hβ', hk]
      unfold tsW
      rw [if_pos ⟨hPr.1, hPr.2, hnα⟩]
      show trW (psiG χ (uW k * β')) = a
      rw [hψ]; unfold trW; rw [← hre]; ring

end Tab

/-! ## The character `χ̃_E` -/

theorem chiX_ok (E : ℤ) : ChiOK (chiX E) (16 * E) :=
  ⟨chiX_isU E, fun h => chiX_congr16 E h⟩

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.TG_md' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.TG_md

/-- info: 'TDLean.Millennium.BSD.SX.cUK_TG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.cUK_TG

/-- info: 'TDLean.Millennium.BSD.SX.cUK_TG_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.cUK_TG_off

/-- info: 'TDLean.Millennium.BSD.SX.chiX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiX_ok
