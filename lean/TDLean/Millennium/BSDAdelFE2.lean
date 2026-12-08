import TDLean.Millennium.BSDAdelFE1
import TDLean.Millennium.BSDCube2FE2

/-!
# Adelic-lite layer over `ℤ[ω]`, G2 (adapter) II: the λ-parametric lattice coefficients, choice-free

The λ-parametric version of `BSDCubeFE2` / `BSDCube2FE2`. For `λ` periodic mod `Q` with `λ(uγ) = ū λ(γ)`,
`λ(γ̄) = conj λ(γ)`, and an integer sequence `c` with the circle-sum identity
`Σ_{Nγ = m} Re λ(γ) Tr γ = 3 c(m)` (`hc3`, the definition of the theta coefficients), at `N = 8Q`:

* primal: `cUK 0 2 N T_λ (4m) = 3 c(m)` (`cUK_TL4`), `= 0` off `4ℕ` (`cUK_TL_off`), `|T_λ| ≤ 1` (`TL_bd`);
* `κ = 1` dual: `cUK 2 0 N V (64m) = −384 εQ c(m)` (`cUK_VL`), `= 0` off `64ℕ` (`cUK_VL_off`);
* `κ = 1 + 2ω`, `Q = 3Q'`, `λ` periodic mod `κQ'`: `cUK 2 0 N V (192m) = 384 εQ c(m)` (`cUK_VLK`),
  `= 0` off `192ℕ` (`cUK_VLK_off`).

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

/-- `|T_λ| ≤ 1` for unit-or-zero valued `λ`. -/
theorem TL_bd {lam : ZW → ZW} (hu : ∀ z, UZ (lam z)) (r s : ℕ) : (TL lam r s).natAbs ≤ 1 := by
  unfold TL
  split
  · rcases hu ⟨((r : ℤ) + s) / 2, s⟩ with h | ⟨k, hk, h⟩
    · rw [h]; decide
    · rw [h]; exact re_bd k (by omega)
  · decide

theorem cond_abL {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    a * a + 3 * (b * b) = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h

theorem cond_abL' {a b : ℤ} {n : ℕ} {X : ℤ}
    (h : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then X else 0) ≠ 0) :
    3 * (a * a) + b * b = (n : ℤ) ∧ X ≠ 0 := by
  by_cases hc : ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos hc] at h; push_cast at hc; exact ⟨by linear_combination hc, h⟩
  · exact absurd (if_neg hc) h


/-! ## 1. `κ = 1` -/

section One

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (huE : ∀ {j : ℕ}, j < 6 → ∀ z, lam (uW j * z) = cjW (uW j) * lam z)
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)

include hQ hper huE hcE hc3

omit hQ hper hc3 in
theorem circ_PDL (m : ℕ) : circ m (fun z => (lam z).re * trW z) +
    circ m (fun z => ((lam z).re + (lam z).im) * z.im) = 0 := by
  rw [← circ_add]
  have h1 : circ m (fun z => (lam z).re * trW z + ((lam z).re + (lam z).im) * z.im) =
      circ m (fun z => (lam z * z).im) := by
    refine circ_avg m _ _ fun z => ?_
    have h := avg_zero (lam z) z
    rw [← huE (by decide), ← huE (by decide), ← huE (by decide),
      ← huE (by decide), ← huE (by decide)] at h
    simp only [wPD] at h
    linear_combination h
  have h2 := circ_cj m (fun z => (lam z * z).im)
  have h3 : circ m (fun z => (lam (cjW z) * cjW z).im) = -circ m (fun z => (lam z * z).im) := by
    rw [show -circ m (fun z => (lam z * z).im) = (-1) * circ m (fun z => (lam z * z).im) by ring, ← circ_smul]
    congr 1
    funext z
    rw [hcE, ← cjW_mul]
    simp only [cjW]; ring
  rw [h1]
  omega

omit huE hcE hc3 in
theorem TL_md {c : ℕ} (hc : 0 < c) (a b : ℤ) :
    TL lam (mdP (Q * 2 * c) a) (mdP (Q * 2 * c) b) =
      if (a + b) % 2 = 0 then (lam ⟨(a + b) / 2, b⟩).re else 0 := by
  have h5 := hQ
  have hN : 0 < Q * 2 * c := Nat.mul_pos (by omega) hc
  obtain ⟨u1, hu1⟩ := md_dvd hN a
  obtain ⟨u2, hu2⟩ := md_dvd hN b
  generalize mdP (Q * 2 * c) a = A at hu1
  generalize mdP (Q * 2 * c) b = B at hu2
  push_cast at hu1 hu2
  obtain ⟨W1, hW1⟩ : ∃ W : ℤ, W = (Q : ℤ) * c * u1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : ℤ, W = (Q : ℤ) * c * u2 := ⟨_, rfl⟩
  have hA : (A : ℤ) = a + 2 * W1 := by rw [hW1]; linear_combination hu1
  have hB : (B : ℤ) = b + 2 * W2 := by rw [hW2]; linear_combination hu2
  unfold TL
  by_cases h : (a + b) % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine hper (wdvd_pairL ⟨(c : ℤ) * (u1 + u2), ?_⟩ ⟨2 * (c : ℤ) * u2, ?_⟩)
    · have e1 : (A : ℤ) + B = 2 * (W1 + W2 + (a + b) / 2) := by omega
      have e2 : (a + b) = 2 * ((a + b) / 2) := by omega
      show ((A : ℤ) + B) / 2 - (a + b) / 2 = _
      rw [e1, Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]; push_cast; ring
    · show (B : ℤ) - b = _
      rw [hB, hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]


omit huE hcE hc3 in
theorem cUK_TL_circ {c : ℕ} (hc : 0 < c) (m : ℕ) :
    SXT.cUK 0 2 (Q * 2 * c) (TL lam) (4 * m) = circ m (fun z => (lam z).re * trW z) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 2 * x - y) (fun x y => y) (fun a b => (a + b) / 2) (fun a b => b) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (lam z).re * trW z) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, rfl, ?_⟩
    · unfold tcIn; rw [cast4]; exact ⟨by omega, by omega⟩
    · unfold tcIn; rw [cast4]; exact ⟨by omega, by omega⟩
    · have e4 : ((0 + 1 : ℕ) : ℤ) * ((2 * x - y) * (2 * x - y)) + ((2 + 1 : ℕ) : ℤ) * (y * y) = ((4 * m : ℕ) : ℤ) := by
        rw [cast4]; push_cast; linear_combination 4 * hc'
      rw [if_pos e4, if_pos hc', TL_md hQ hper hc, if_pos (by omega),
        show (2 * x - y + y) / 2 = x by omega]
      unfold trW; rfl
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_abL hG
    rw [TL_md hQ hper hc] at hX
    have hpar : (a + b) % 2 = 0 := by
      by_cases h : (a + b) % 2 = 0
      · exact h
      · rw [if_neg h, zero_mul] at hX; exact absurd rfl hX
    have ha : a = 2 * ((a + b) / 2) - b := by omega
    have hn : ((a + b) / 2) ^ 2 - ((a + b) / 2) * b + b ^ 2 = (m : ℤ) := by
      rw [cast4] at hcond
      have h4 : 4 * (((a + b) / 2) ^ 2 - ((a + b) / 2) * b + b ^ 2) = 4 * (m : ℤ) := by
        rw [← hcond]; nth_rewrite 3 [ha]; nth_rewrite 4 [ha]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h4
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, rfl, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by rw [cast4] at hcond ⊢; push_cast; linear_combination hcond), TL_md hQ hper hc, if_pos hpar]
    unfold trW
    rw [show 2 * ((a + b) / 2) - b = a by omega]

omit huE hcE hc3 in
/-- `V` on residues mod `8Q`. -/
theorem VL_md (a b : ℤ) :
    VL ε Q lam (mdP (Q * 2 * 4) a) (mdP (Q * 2 * 4) b) =
      if a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 then
        32 * (ε * Q) * ((lam ⟨(a / 4 + b / 4) / 2, a / 4⟩).re + (lam ⟨(a / 4 + b / 4) / 2, a / 4⟩).im)
      else 0 := by
  have hN : 0 < Q * 2 * 4 := by omega
  obtain ⟨u1, hu1⟩ := md_dvd hN a
  obtain ⟨u2, hu2⟩ := md_dvd hN b
  generalize mdP (Q * 2 * 4) a = A at hu1
  generalize mdP (Q * 2 * 4) b = B at hu2
  push_cast at hu1 hu2
  obtain ⟨W1, hW1⟩ : ∃ W : ℤ, W = (Q : ℤ) * u1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : ℤ, W = (Q : ℤ) * u2 := ⟨_, rfl⟩
  have hA : (A : ℤ) = a + 8 * W1 := by rw [hW1]; linear_combination hu1
  have hB : (B : ℤ) = b + 8 * W2 := by rw [hW2]; linear_combination hu2
  unfold VL
  by_cases h : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · have hA4 : (((A / 4 : ℕ)) : ℤ) = a / 4 + 2 * W1 := by omega
    have hAB : ((((A / 4 + B / 4) / 2 : ℕ)) : ℤ) = (a / 4 + b / 4) / 2 + (W1 + W2) := by omega
    rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos h, hA4, hAB]
    have e : lam ⟨(a / 4 + b / 4) / 2 + (W1 + W2), a / 4 + 2 * W1⟩ = lam ⟨(a / 4 + b / 4) / 2, a / 4⟩ :=
      hper (wdvd_pairL ⟨u1 + u2, by rw [hW1, hW2]; push_cast; ring⟩ ⟨2 * u1, by rw [hW1]; push_cast; ring⟩)
    rw [e]
  · rw [if_neg h, if_neg (fun h' => h ⟨by omega, by omega, by omega⟩)]

omit huE hcE hc3 in
theorem VL_ne {a b : ℤ} (h : VL ε Q lam (mdP (Q * 2 * 4) a) (mdP (Q * 2 * 4) b) * a ≠ 0) :
    a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 := by
  rw [VL_md hQ hper] at h
  by_cases h' : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · exact h'
  · rw [if_neg h', zero_mul] at h; exact absurd rfl h

omit huE hcE hc3 in
theorem cUK_VL_circ (m : ℕ) :
    SXT.cUK 2 0 (Q * 2 * 4) (VL ε Q lam) (64 * m) =
      circ m (fun z => (128 * (ε * (Q : ℤ))) * (((lam z).re + (lam z).im) * z.im)) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 4 * y) (fun x y => 4 * (2 * x - y)) (fun a b => (a / 4 + b / 4) / 2)
    (fun a b => a / 4) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (128 * (ε * (Q : ℤ))) * (((lam z).re + (lam z).im) * z.im)) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · have e4 : ((2 + 1 : ℕ) : ℤ) * ((4 * y) * (4 * y)) + ((0 + 1 : ℕ) : ℤ) * ((4 * (2 * x - y)) * (4 * (2 * x - y))) =
          ((64 * m : ℕ) : ℤ) := by
        push_cast; linear_combination 64 * hc'
      rw [if_pos e4, if_pos hc', VL_md hQ hper, if_pos ⟨by omega, by omega, by omega⟩,
        show (4 * y / 4 + 4 * (2 * x - y) / 4) / 2 = x by omega, show 4 * y / 4 = y by omega]
      ring
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_abL' hG
    obtain ⟨h4a, h4b, hpar⟩ := VL_ne hQ hper hX
    have ha : a = 4 * (a / 4) := by omega
    have hbb : b = 4 * (2 * ((a / 4 + b / 4) / 2) - a / 4) := by omega
    have hn : ((a / 4 + b / 4) / 2) ^ 2 - ((a / 4 + b / 4) / 2) * (a / 4) + (a / 4) ^ 2 = (m : ℤ) := by
      push_cast at hcond
      generalize (a / 4 + b / 4) / 2 = x at hbb ⊢
      generalize a / 4 = y at ha hbb ⊢
      have h64 : 64 * (x ^ 2 - x * y + y ^ 2) = 64 * (m : ℤ) := by
        rw [← hcond, ha, hbb]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h64
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, by omega, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by push_cast at hcond ⊢; linear_combination hcond), VL_md hQ hper, if_pos ⟨h4a, h4b, hpar⟩]
    generalize (lam ⟨(a / 4 + b / 4) / 2, a / 4⟩).re = R1
    generalize (lam ⟨(a / 4 + b / 4) / 2, a / 4⟩).im = R2
    generalize a / 4 = y at ha ⊢
    rw [ha]; ring

omit huE hcE hc3 in
theorem cUK_VL_off (n : ℕ) (hn : n % 64 ≠ 0) : SXT.cUK 2 0 (Q * 2 * 4) (VL ε Q lam) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  by_cases hG : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then
      VL ε Q lam (mdP (Q * 2 * 4) a) (mdP (Q * 2 * 4) b) * a else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := cond_abL' hG
    obtain ⟨h4a, h4b, hpar⟩ := VL_ne hQ hper hX
    have ha : a = 4 * (a / 4) := by omega
    have hbb : b = 4 * (2 * ((a / 4 + b / 4) / 2) - a / 4) := by omega
    generalize (a / 4 + b / 4) / 2 = x at hbb
    generalize a / 4 = y at ha hbb
    have h64 : (n : ℤ) = 64 * (x ^ 2 - x * y + y ^ 2) := by rw [← hcond, ha, hbb]; ring
    generalize x ^ 2 - x * y + y ^ 2 = K at h64
    omega

omit huE hcE in
/-- **The primal coefficients mod `8Q`**: `Σ_{a² + 3b² = 4m} T_λ(a, b) a = 3 c(m)`. -/
theorem cUK_TL4 (m : ℕ) : SXT.cUK 0 2 (Q * 2 * 4) (TL lam) (4 * m) = 3 * c m := by
  rw [cUK_TL_circ hQ hper (by decide) m, hc3]

omit huE hcE hc3 in
/-- The primal coefficients vanish off `4ℕ`. -/
theorem cUK_TL_off (n : ℕ) (hn : n % 4 ≠ 0) : SXT.cUK 0 2 (Q * 2 * 4) (TL lam) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  by_cases hG : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then
      TL lam (mdP (Q * 2 * 4) a) (mdP (Q * 2 * 4) b) * a else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := cond_abL hG
    rw [TL_md hQ hper (by decide)] at hX
    have hpar : (a + b) % 2 = 0 := by
      by_cases h : (a + b) % 2 = 0
      · exact h
      · rw [if_neg h, MulZeroClass.zero_mul] at hX; exact absurd rfl hX
    have ha : a = 2 * ((a + b) / 2) - b := by omega
    generalize (a + b) / 2 = x at ha
    have h4 : (n : ℤ) = 4 * (x ^ 2 - x * b + b ^ 2) := by rw [← hcond, ha]; ring
    generalize x ^ 2 - x * b + b ^ 2 = K at h4
    omega

/-- **The dual coefficients** (`κ = 1`): `Σ_{3a² + b² = 64m} V(a, b) a = −384 εQ c(m)`. -/
theorem cUK_VL (m : ℕ) :
    SXT.cUK 2 0 (Q * 2 * 4) (VL ε Q lam) (64 * m) = -(384 * (ε * (Q : ℤ))) * c m := by
  rw [cUK_VL_circ hQ hper, circ_smul]
  have h1 := circ_PDL huE hcE m
  have h3 := hc3 m
  linear_combination 128 * (ε * (Q : ℤ)) * h1 - 128 * (ε * (Q : ℤ)) * h3

end One

/-! ## 2. `κ = 1 + 2ω` -/

/-- `κ² = −3`. -/
theorem kap_sq : kapW * kapW = -3 := by decide

/-- Periodicity mod `κQ'` gives periodicity mod `3Q'`. -/
theorem per_of_perK {Q' : ℕ} {lam : ZW → ZW} (hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z)
    {z z' : ZW} (h : WDvd ((Q' * 3 : ℕ) : ℤ) (z - z')) : lam z = lam z' := by
  obtain ⟨w, hw⟩ := h
  have e : z = z' + ((Q' : ℤ) : ZW) * (kapW * (-(kapW * w))) := by
    have e3 : ((Q' : ℤ) : ZW) * (kapW * (-(kapW * w))) = (((Q' * 3 : ℕ) : ℤ) : ZW) * w := by
      rw [show kapW * (-(kapW * w)) = -(kapW * kapW) * w by ring, kap_sq]; push_cast; ring
    rw [e3, ← hw]; ring
  rw [e, hperK]

section Kap

variable {Q' : ℕ} {lam : ZW → ZW} {ε : ℤ} {c : ℕ → ℤ} (hQ' : 1 ≤ Q')
  (hperK : ∀ z t, lam (z + ((Q' : ℤ) : ZW) * (kapW * t)) = lam z)
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hc3 : ∀ m, circ m (fun z => (lam z).re * trW z) = 3 * c m)

include hQ' hperK hcE hc3

omit hQ' hperK hc3 in
theorem circ_Im0L (m : ℕ) : circ m (fun z => (lam z).im * trW z) = 0 := by
  have h := circ_cj m (fun z => (lam z).im * trW z)
  beta_reduce at h
  have e : circ m (fun z => (lam (cjW z)).im * trW (cjW z)) =
      (-1) * circ m (fun z => (lam z).im * trW z) := by
    rw [← circ_smul]
    congr 1
    funext z
    rw [hcE]
    simp only [cjW, trW]; ring
  rw [e] at h
  omega

omit hcE hc3 in
theorem VLK_md (a b : ℤ) :
    VLK ε (Q' * 3) lam (mdP (Q' * 3 * 2 * 4) a) (mdP (Q' * 3 * 2 * 4) b) =
      if a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 then
        32 * (ε * ((Q' * 3 : ℕ) : ℤ)) * ((lam (divK ⟨(a / 4 + b / 4) / 2, a / 4⟩)).re - (lam (divK ⟨(a / 4 + b / 4) / 2, a / 4⟩)).im)
      else 0 := by
  have h5 := hQ'
  have hN : 0 < Q' * 3 * 2 * 4 := by omega
  obtain ⟨u1, hu1⟩ := md_dvd hN a
  obtain ⟨u2, hu2⟩ := md_dvd hN b
  generalize mdP (Q' * 3 * 2 * 4) a = A at hu1
  generalize mdP (Q' * 3 * 2 * 4) b = B at hu2
  push_cast at hu1 hu2
  obtain ⟨W1, hW1⟩ : ∃ W : ℤ, W = (Q' : ℤ) * u1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : ℤ, W = (Q' : ℤ) * u2 := ⟨_, rfl⟩
  have hA : (A : ℤ) = a + 24 * W1 := by rw [hW1]; linear_combination hu1
  have hB : (B : ℤ) = b + 24 * W2 := by rw [hW2]; linear_combination hu2
  unfold VLK
  by_cases h : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0
  · have hA4 : (((A / 4 : ℕ)) : ℤ) = a / 4 + 6 * W1 := by omega
    have hAB : ((((A / 4 + B / 4) / 2 : ℕ)) : ℤ) = (a / 4 + b / 4) / 2 + 3 * (W1 + W2) := by omega
    rw [hA4, hAB]
    have hk : kP ⟨(a / 4 + b / 4) / 2 + 3 * (W1 + W2), a / 4 + 6 * W1⟩ = kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ :=
      kP_congr (by show ((a / 4 + b / 4) / 2 + 3 * (W1 + W2)) % 3 = ((a / 4 + b / 4) / 2) % 3; omega)
        (by show (a / 4 + 6 * W1) % 3 = (a / 4) % 3; omega)
    rw [hk]
    by_cases h6 : kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6
    · rw [if_pos (show A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 from
          ⟨by omega, by omega, by omega, h6⟩), if_pos ⟨h.1, h.2.1, h.2.2, h6⟩]
      obtain ⟨c, hc⟩ := kP6_sum h6
      have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
      have e1 : divK ⟨(a / 4 + b / 4) / 2 + 3 * (W1 + W2), a / 4 + 6 * W1⟩ =
          divK ⟨(a / 4 + b / 4) / 2, a / 4⟩ + ⟨3 * W1 - W2, -2 * W2⟩ := by
        refine ZW.ext ?_ ?_ <;> simp only [divK, ZW.re_add, ZW.im_add] <;> omega
      have e2 : (⟨3 * W1 - W2, -2 * W2⟩ : ZW) = ((Q' : ℤ) : ZW) * (kapW * ⟨-u1 - u2, -2 * u1⟩) := by
        rw [hW1, hW2]
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast] <;> ring
      rw [e1, e2, hperK]
    · rw [if_neg (show ¬ (A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
          fun h' => h6 h'.2.2.2),
        if_neg (show ¬ (a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
          fun h' => h6 h'.2.2.2)]
  · rw [if_neg (show ¬ (A % 4 = 0 ∧ B % 4 = 0 ∧ (A / 4 + B / 4) % 2 = 0 ∧
          kP ⟨((((A / 4 + B / 4) / 2 : ℕ)) : ℤ), (((A / 4 : ℕ)) : ℤ)⟩ = 6) from
        fun h' => h ⟨by omega, by omega, by omega⟩),
      if_neg (show ¬ (a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6) from
        fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]

omit hcE hc3 in
theorem VLK_ne {a b : ℤ} (h : VLK ε (Q' * 3) lam (mdP (Q' * 3 * 2 * 4) a) (mdP (Q' * 3 * 2 * 4) b) * a ≠ 0) :
    a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6 := by
  rw [VLK_md hQ' hperK] at h
  by_cases h' : a % 4 = 0 ∧ b % 4 = 0 ∧ (a / 4 + b / 4) % 2 = 0 ∧ kP ⟨(a / 4 + b / 4) / 2, a / 4⟩ = 6
  · exact h'
  · rw [if_neg h', zero_mul] at h; exact absurd rfl h

omit hcE hc3 in
theorem cUK_VLK_circ (m : ℕ) :
    SXT.cUK 2 0 (Q' * 3 * 2 * 4) (VLK ε (Q' * 3) lam) (192 * m) =
      circ m (fun z => (128 * (ε * ((Q' * 3 : ℕ) : ℤ))) * (((lam z).re - (lam z).im) * trW z)) := by
  rw [cUK_box]
  unfold circ
  symm
  refine tcBox_reindex (fun x y => 4 * (2 * x - y)) (fun x y => -(12 * y))
    (fun a b => (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) (fun a b => (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc' := circ_cond (f := fun z => (128 * (ε * ((Q' * 3 : ℕ) : ℤ))) * (((lam z).re - (lam z).im) * trW z)) hF
    have hb := nbox hc'
    unfold tcIn at hb
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · unfold tcIn; push_cast; exact ⟨by omega, by omega⟩
    · have e4 : ((2 + 1 : ℕ) : ℤ) * ((4 * (2 * x - y)) * (4 * (2 * x - y))) +
          ((0 + 1 : ℕ) : ℤ) * ((-(12 * y)) * (-(12 * y))) = ((192 * m : ℕ) : ℤ) := by
        push_cast; linear_combination 192 * hc'
      have hg : (⟨(4 * (2 * x - y) / 4 + -(12 * y) / 4) / 2, 4 * (2 * x - y) / 4⟩ : ZW) = kapW * ⟨x, y⟩ := by
        refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul] <;> omega
      rw [if_pos e4, if_pos hc', VLK_md hQ' hperK, hg,
        if_pos (show 4 * (2 * x - y) % 4 = 0 ∧ -(12 * y) % 4 = 0 ∧ (4 * (2 * x - y) / 4 + -(12 * y) / 4) % 2 = 0 ∧
          kP (kapW * ⟨x, y⟩) = 6 from ⟨by omega, by omega, by omega, kP_kap _⟩), divK_kap]
      unfold trW
      ring
  · intro a b hG
    beta_reduce
    obtain ⟨hcond, hX⟩ := cond_abL' hG
    obtain ⟨h4a, h4b, hpar, h6⟩ := VLK_ne hQ' hperK hX
    obtain ⟨c, hc⟩ := kP6_sum h6
    have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
    have ha : a = 4 * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) := by
      omega
    have hbb : b = -(12 * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) := by omega
    have hn : ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) ^ 2 -
        ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) +
        ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) ^ 2 = (m : ℤ) := by
      push_cast at hcond
      generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at ha hbb ⊢
      generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at ha hbb ⊢
      have h192 : 192 * (x ^ 2 - x * y + y ^ 2) = 192 * (m : ℤ) := by
        rw [← hcond, ha, hbb]; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h192
    have hb := nbox hn
    refine ⟨hb.1, hb.2, by omega, by omega, ?_⟩
    rw [if_pos hn]
    rw [if_pos (by push_cast at hcond ⊢; linear_combination hcond), VLK_md hQ' hperK, if_pos ⟨h4a, h4b, hpar, h6⟩]
    have key : (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) * 4 = a := by
      omega
    rw [show divK ⟨(a / 4 + b / 4) / 2, a / 4⟩ =
      ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩ from rfl]
    generalize (lam ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩).re = R1
    generalize (lam ⟨(2 * (a / 4) - (a / 4 + b / 4) / 2) / 3, (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3⟩).im = R2
    unfold trW
    show 128 * (ε * ((Q' * 3 : ℕ) : ℤ)) * ((R1 - R2) * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) -
      (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) = 32 * (ε * ((Q' * 3 : ℕ) : ℤ)) * (R1 - R2) * a
    generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at key ⊢
    generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at key ⊢
    rw [← key]; ring

omit hcE hc3 in
theorem cUK_VLK_off (n : ℕ) (hn : n % 192 ≠ 0) : SXT.cUK 2 0 (Q' * 3 * 2 * 4) (VLK ε (Q' * 3) lam) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  by_cases hG : (if ((2 + 1 : ℕ) : ℤ) * (a * a) + ((0 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ) then
      VLK ε (Q' * 3) lam (mdP (Q' * 3 * 2 * 4) a) (mdP (Q' * 3 * 2 * 4) b) * a else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := cond_abL' hG
    obtain ⟨h4a, h4b, hpar, h6⟩ := VLK_ne hQ' hperK hX
    obtain ⟨c, hc⟩ := kP6_sum h6
    have hc' : (a / 4 + b / 4) / 2 + a / 4 = 3 * c := hc
    have ha : a = 4 * (2 * ((2 * (a / 4) - (a / 4 + b / 4) / 2) / 3) - (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3) := by
      omega
    have hbb : b = -(12 * ((a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3)) := by omega
    generalize (2 * (a / 4) - (a / 4 + b / 4) / 2) / 3 = x at ha hbb
    generalize (a / 4 - 2 * ((a / 4 + b / 4) / 2)) / 3 = y at ha hbb
    have h192 : (n : ℤ) = 192 * (x ^ 2 - x * y + y ^ 2) := by rw [← hcond, ha, hbb]; ring
    generalize x ^ 2 - x * y + y ^ 2 = K at h192
    omega

/-- **The dual coefficients** (`κ = 1 + 2ω`): `Σ_{3a² + b² = 192m} V(a, b) a = 384 εQ c(m)`, `Q = 3Q'`. -/
theorem cUK_VLK (m : ℕ) :
    SXT.cUK 2 0 (Q' * 3 * 2 * 4) (VLK ε (Q' * 3) lam) (192 * m) = 384 * (ε * ((Q' * 3 : ℕ) : ℤ)) * c m := by
  rw [cUK_VLK_circ hQ' hperK, circ_smul]
  have e : circ m (fun z => ((lam z).re - (lam z).im) * trW z) =
      circ m (fun z => (lam z).re * trW z) + (-1) * circ m (fun z => (lam z).im * trW z) := by
    rw [← circ_smul, ← circ_add]; congr 1; funext z; ring
  rw [e, circ_Im0L hcE, hc3]; ring

end Kap

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_TL4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_TL4

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_TL_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_TL_off

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_VL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_VL

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_VL_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_VL_off

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_VLK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_VLK

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cUK_VLK_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cUK_VLK_off
