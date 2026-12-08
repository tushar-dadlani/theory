import TDLean.Millennium.BSDAdelGlue
import TDLean.Millennium.BSDCube2FE1

/-!
# Adelic-lite layer over `ℤ[ω]`, G2 (adapter) I: the finite Fourier transform of a λ-parametric theta
table, choice-free

The λ-parametric version of `BSDCubeFE1` / `BSDCube2FE1`. For a box modulus `Q ≥ 1` and any
`λ : ℤ[ω] → ℤ[ω]` periodic mod `Q`, the linear table

    T_λ(r, s) = [r ≡ s (2)] Re λ((r + s)/2 + sω)        on (ℤ/2Q)²          (`TL`, `= TC p` for `λ = lamC p`)

has, mod `N = 8Q`, the transform

* `Uh6_TL`: mod `2Q`, `Û(k, l) = 2 [k ≡ l (2)] D(γ)`, `D(γ) = Σ_{β mod Q} Re λ(β) e((βγ)₂/Q)`, `γ = (k+l)/2 + kω`
  (the shears and the parity split of `Uh6_TC`, for any `Q`);
* `dftC_eqL`: with `λ(γ̄) = conj λ(γ)`, the transform of `conj λ` is `L(−γ̄)`;
* `κ = 1` (`Uh_TL`): if `L(γ) = conj λ(γ) · εQ` and `λ(−γ) = −λ(γ)`, then
  `(1 + 2ω) Û(k, l) = V(k, l) = [4 ∣ k, 4 ∣ l, k' ≡ l' (2)] 32εQ (Re + Im) λ(γ)` (`DRe_eq1`);
* `κ = 1 + 2ω` (`Uh_TLK`): if `L(κγ') = conj λ(γ') · εQκ` and `L(γ) = 0` for `κ ∤ γ`, then
  `Û(k, l) = (1 + 2ω) V(k, l)`, `V = [4 ∣ k, 4 ∣ l, k' ≡ l' (2), κ ∣ γ] 32εQ (Re − Im) λ(γ/κ)`
  (`DRe_onL`, `DRe_offL`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QTh (Uh)
open TDLean.Millennium.BSD.QG (bsum bsum_respects bsum_perm md_eq md_dvd md_lt nat_cancel bsum_smul
  esum_mulM)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The λ-parametric objects -/

/-- **The linear theta table** `T_λ(r, s) = [r ≡ s (2)] Re λ((r + s)/2 + sω)`. -/
def TL (lam : ZW → ZW) (r s : ℕ) : ℤ :=
  if (r + s) % 2 = 0 then (lam ⟨((r : ℤ) + s) / 2, s⟩).re else 0

/-- `D(γ) = Σ_{β mod Q} Re λ(β) e((βγ)₂/Q)`. -/
def DReL (Q : ℕ) (lam : ZW → ZW) (g : ZW) : Cx := bsumW Q (fun β => ofZ ((lam β).re) * phW (Q - 1) (β * g))

/-- `Σ_{β mod Q} Im λ(β) e((βγ)₂/Q)`. -/
def DImL (Q : ℕ) (lam : ZW → ZW) (g : ZW) : Cx := bsumW Q (fun β => ofZ ((lam β).im) * phW (Q - 1) (β * g))

/-- The transform of `conj λ`. -/
def dftCL (Q : ℕ) (lam : ZW → ZW) (g : ZW) : Cx := bsumW Q (fun β => ofW (cjW (lam β)) * phW (Q - 1) (β * g))

theorem wdvd_pairL {Q : ℕ} {a b : ℤ} (ha : (Q : ℤ) ∣ a) (hb : (Q : ℤ) ∣ b) : WDvd (Q : ℤ) (⟨a, b⟩ : ZW) :=
  wdvd_iff.mpr ⟨ha, hb⟩

/-! ## 2. The transform mod `2Q` -/

section Gen

variable {Q : ℕ} {lam : ZW → ZW} (hQ : 1 ≤ Q) (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
include hQ hper

theorem TL_shear {x v s : ℕ} (hv : v < 2) :
    TL lam ((2 * x + v + s) % (Q * 2)) s = if v = 0 then (lam ⟨(x : ℤ) + s, s⟩).re else 0 := by
  have hd := Nat.div_add_mod (2 * x + v + s) (Q * 2)
  generalize (2 * x + v + s) / (Q * 2) = c at hd
  generalize (2 * x + v + s) % (Q * 2) = r at hd ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = Q * c := ⟨_, rfl⟩
  have hd' : r + 2 * W = 2 * x + v + s := by rw [hW, ← hd]; ring
  unfold TL
  rcases (by omega : v = 0 ∨ v = 1) with h | h
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine hper (wdvd_pairL ⟨-(c : ℤ), ?_⟩ ⟨0, by ring⟩)
    have e : (r : ℤ) + s = 2 * ((x : ℤ) + s - W) := by omega
    rw [e, Int.mul_ediv_cancel_left _ (by decide), hW]; push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]

/-- The `r`-sum at fixed `s`. -/
theorem rsumL (k l s : ℕ) :
    Eqv (esum (fun r => ofZ (TL lam r s) * (eQ (Q * 2 - 1) (k * r) * eQ (Q * 2 - 1) (l * s))) (Q * 2))
      (esum (fun x => ofZ ((lam ⟨(x : ℤ) + s, s⟩).re) * eQ (Q * 2 - 1) (2 * k * x + (k + l) * s)) (Q)) := by
  have h5 := hQ
  have hQ2 : 0 < Q * 2 := by omega
  have hQ1 : Q * 2 - 1 + 1 = Q * 2 := Nat.sub_add_cancel hQ2
  refine eqv_trans (eqv_symm (esum_shiftN hQ2 _ s)) ?_
  have hf := esum_flat (fun x v => ofZ (TL lam ((2 * x + v + s) % (Q * 2)) s) *
    (eQ (Q * 2 - 1) (k * ((2 * x + v + s) % (Q * 2))) * eQ (Q * 2 - 1) (l * s))) 2 (Q)
  rw [show 2 * (Q) = Q * 2 by ring] at hf
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun j _ => ?_))) ?_
  · show Eqv (ofZ (TL lam ((2 * (j / 2) + j % 2 + s) % (Q * 2)) s) * _) (ofZ (TL lam ((j + s) % (Q * 2)) s) * _)
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine esum_respects' fun x _ => ?_
  show Eqv ((ofR (R.ofQ 0) + _) + _) _
  beta_reduce
  rw [TL_shear hQ hper (v := 0) (by decide), TL_shear hQ hper (v := 1) (by decide), if_pos rfl, if_neg (by decide)]
  refine eqv_trans (add_respects (zero_add' _) (ofZ0_mul _)) (eqv_trans (eqv_symm (add_zero' _)) ?_)
  refine mul_respects (eqv_refl _) ?_
  refine eqv_trans (mul_respects (eQ_congrN (n' := k * (2 * x + 0 + s)) ?_) (eqv_refl _))
    (eqv_trans (eQ_mul41 _ _ _) (by rw [show k * (2 * x + 0 + s) + l * s = 2 * k * x + (k + l) * s by ring]; exact eqv_refl _))
  rw [hQ1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- The `s = 3p·j + y` split. -/
theorem ssplitL (k l j y x : ℕ) :
    Eqv (ofZ ((lam ⟨(x : ℤ) + ((Q * j + y : ℕ) : ℤ), ((Q * j + y : ℕ) : ℤ)⟩).re) *
        eQ (Q * 2 - 1) (2 * k * x + (k + l) * (Q * j + y)))
      (eQ 1 ((k + l) * j) * (ofZ ((lam ⟨(x : ℤ) + y, y⟩).re) * eQ (Q * 2 - 1) (2 * k * x + (k + l) * y))) := by
  have h5 := hQ
  have e1 : lam ⟨(x : ℤ) + ((Q * j + y : ℕ) : ℤ), ((Q * j + y : ℕ) : ℤ)⟩ = lam ⟨(x : ℤ) + y, y⟩ :=
    hper (wdvd_pairL ⟨(j : ℤ), by push_cast; ring⟩ ⟨(j : ℤ), by push_cast; ring⟩)
  rw [e1]
  have e2 : Eqv (eQ (Q * 2 - 1) (2 * k * x + (k + l) * (Q * j + y)))
      (eQ 1 ((k + l) * j) * eQ (Q * 2 - 1) (2 * k * x + (k + l) * y)) := by
    rw [show 2 * k * x + (k + l) * (Q * j + y) = (Q - 1 + 1) * ((k + l) * j) + (2 * k * x + (k + l) * y) by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)]; ring]
    refine eqv_trans (eqv_symm (eQ_mul41 _ _ _)) (mul_respects ?_ (eqv_refl _))
    exact eQ_scale (P := 1) (S := Q - 1) (q0 := Q * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q * 2), Nat.sub_add_cancel (by omega : 1 ≤ Q)]; ring) _
  refine eqv_trans (mul_respects (eqv_refl _) e2) ?_
  exact CE.eqv [ofZ ((lam ⟨(x : ℤ) + y, y⟩).re), eQ 1 ((k + l) * j), eQ (Q * 2 - 1) (2 * k * x + (k + l) * y)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering2) (fun v => by cering2)

/-- The shear `x = x' − y` and the phase `e((βγ)₂/3p)`. -/
theorem xshearL (k m y : ℕ) (hy : y < Q) :
    Eqv (esum (fun x => ofZ ((lam ⟨(x : ℤ) + y, y⟩).re) * eQ (Q * 2 - 1) (2 * k * x + 2 * m * y)) (Q))
      (esum (fun x => ofZ ((lam ⟨(x : ℤ), (y : ℤ)⟩).re) *
        phW (Q - 1) (⟨(x : ℤ), (y : ℤ)⟩ * ⟨(m : ℤ), (k : ℤ)⟩)) (Q)) := by
  have h5 := hQ
  have hH : 0 < Q := by omega
  have hH1 : Q - 1 + 1 = Q := Nat.sub_add_cancel hH
  refine eqv_trans (eqv_symm (esum_shiftN hH _ (Q - y))) (esum_respects' fun x _ => ?_)
  beta_reduce
  have hd := Nat.div_add_mod (x + (Q - y)) (Q)
  generalize (x + (Q - y)) / (Q) = c at hd
  generalize (x + (Q - y)) % (Q) = r at hd ⊢
  have hd' : (r : ℤ) + y - x = Q * (1 - (c : ℤ)) := by
    have : ((Q * c + r : ℕ) : ℤ) = ((x + (Q - y) : ℕ) : ℤ) := by rw [hd]
    push_cast [Nat.cast_sub (Nat.le_of_lt hy)] at this
    push_cast; linear_combination this
  refine mul_respects ?_ ?_
  · rw [hper (z' := ⟨(x : ℤ), (y : ℤ)⟩) (wdvd_pairL ⟨1 - (c : ℤ), by
      show (r : ℤ) + y - x = _; exact hd'⟩ ⟨0, by ring⟩)]
    exact eqv_refl _
  · rw [show 2 * k * r + 2 * m * y = (1 + 1) * (k * r + m * y) by ring]
    refine eqv_trans (eQ_scale (P := Q - 1) (S := 1) (q0 := Q * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q * 2), hH1]) _) (eQ_phW ?_)
    rw [hH1]
    refine ⟨(k : ℤ) * (1 - c), ?_⟩
    simp only [ZW.im_mul]
    push_cast at hd' ⊢
    linear_combination (k : ℤ) * hd'

/-- **The transform mod `6p`**: `Û(k, l) = 2 [k ≡ l (2)] D((k + l)/2 + kω)`. -/
theorem Uh6_TL (k l : ℕ) :
    Eqv (Uh (Q * 2 - 1) (TL lam) k l)
      (ofZ (if (k + l) % 2 = 0 then 2 else 0) * DReL Q lam ⟨(((k + l) / 2 : ℕ) : ℤ), (k : ℤ)⟩) := by
  have h5 := hQ
  have hQ1 : Q * 2 - 1 + 1 = Q * 2 := Nat.sub_add_cancel (by omega)
  unfold Uh
  rw [hQ1]
  refine eqv_trans (esum_swap _ _ _) ?_
  refine eqv_trans (esum_respects' fun s _ => rsumL hQ hper k l s) ?_
  have hf := esum_flat (fun j y => esum (fun x => ofZ ((lam ⟨(x : ℤ) + ((Q * j + y : ℕ) : ℤ),
    ((Q * j + y : ℕ) : ℤ)⟩).re) * eQ (Q * 2 - 1) (2 * k * x + (k + l) * (Q * j + y))) (Q)) (Q) 2
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun s _ => ?_))) ?_
  · beta_reduce
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_respects' fun x _ =>
    ssplitL hQ hper k l j y x) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_mulR' _ _ _) (eqv_trans (mul_respects (sum2 (k + l)) (eqv_refl _)) ?_)
  by_cases hkl : (k + l) % 2 = 0
  · rw [if_pos hkl]
    refine mul_respects (eqv_refl _) ?_
    obtain ⟨m, hm⟩ : ∃ m, k + l = 2 * m := ⟨(k + l) / 2, by omega⟩
    rw [hm, Nat.mul_div_cancel_left m (by decide)]
    refine eqv_trans (esum_respects' fun y hy => ?_) (esum_swap _ _ _)
    exact xshearL hQ hper k m y hy
  · rw [if_neg hkl]
    exact eqv_trans (ofZ0_mul _) (eqv_symm (ofZ0_mul _))

theorem dft_splitL (g : ZW) : Eqv (dftW (Q - 1) (lam) g) (DReL Q lam g + Wc * DImL Q lam g) := by
  have h5 := hQ
  have e : dftW (Q - 1) (lam) g = bsumW (Q) (fun β => ofW (lam β) * phW (Q - 1) (β * g)) := by
    unfold dftW; rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)]
  rw [e]
  have hb : Eqv (bsumW (Q) (fun β => ofW (lam β) * phW (Q - 1) (β * g)))
      (bsum (Q) (fun x y => ofZ (lam ⟨x, y⟩).re * phW (Q - 1) (⟨x, y⟩ * g) +
        Wc * (ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_split _ _
  have ha := bsum_add2 (Q) (fun x y => ofZ (lam ⟨x, y⟩).re * phW (Q - 1) (⟨x, y⟩ * g))
    (fun x y => Wc * (ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (Q) Wc (fun x y => ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

theorem dftC_splitL (g : ZW) : Eqv (dftCL Q lam g) (DReL Q lam g + (-ofR (R.ofQ 1) + -Wc) * DImL Q lam g) := by
  have hb : Eqv (dftCL Q lam g)
      (bsum (Q) (fun x y => ofZ (lam ⟨x, y⟩).re * phW (Q - 1) (⟨x, y⟩ * g) +
        (-ofR (R.ofQ 1) + -Wc) * (ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_cj_split _ _
  have ha := bsum_add2 (Q) (fun x y => ofZ (lam ⟨x, y⟩).re * phW (Q - 1) (⟨x, y⟩ * g))
    (fun x y => (-ofR (R.ofQ 1) + -Wc) * (ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (Q) (-ofR (R.ofQ 1) + -Wc)
    (fun x y => ofZ (lam ⟨x, y⟩).im * phW (Q - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

theorem TL_per (r s : ℕ) : TL lam r s = TL lam (r % (Q * 2)) (s % (Q * 2)) := by
  have hr := Nat.div_add_mod r (Q * 2)
  have hs := Nat.div_add_mod s (Q * 2)
  generalize r / (Q * 2) = c1 at hr
  generalize r % (Q * 2) = r' at hr ⊢
  generalize s / (Q * 2) = c2 at hs
  generalize s % (Q * 2) = s' at hs ⊢
  obtain ⟨W1, hW1⟩ : ∃ W, W = Q * c1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W, W = Q * c2 := ⟨_, rfl⟩
  have hr' : r = r' + 2 * W1 := by rw [hW1, ← hr]; ring
  have hs' : s = s' + 2 * W2 := by rw [hW2, ← hs]; ring
  unfold TL
  by_cases h : (r' + s') % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine hper (wdvd_pairL ⟨(c1 : ℤ) + c2, ?_⟩ ⟨2 * (c2 : ℤ), ?_⟩)
    · have e1 : (r : ℤ) + s = 2 * (W1 + W2) + (r' + s') := by rw [hr', hs']; push_cast; ring
      have e2 : ((r' : ℤ) + s') = 2 * (((r' : ℤ) + s') / 2) := by omega
      show ((r : ℤ) + s) / 2 - ((r' : ℤ) + s') / 2 = _
      rw [e1, e2, show (2 : ℤ) * (W1 + W2) + 2 * (((r' : ℤ) + s') / 2) = 2 * (W1 + W2 + ((r' : ℤ) + s') / 2) by ring,
        Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]
      push_cast; ring
    · show (s : ℤ) - s' = _
      rw [hs', hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]

end Gen

/-! ## 3. Conjugation -/

section GenC

variable {Q : ℕ} {lam : ZW → ZW} (hQ : 1 ≤ Q) (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
include hQ hper hcE

theorem dftC_ptL (g : ZW) (x y : ℕ) :
    Eqv (ofW (cjW (lam ⟨x, y⟩)) * phW (Q - 1) (⟨x, y⟩ * g))
      (ofW (lam (mdW (Q) (cjW ⟨x, y⟩))) * phW (Q - 1) (mdW (Q) (cjW ⟨x, y⟩) * (-cjW g))) := by
  have h5 := hQ
  have hq : 0 < Q := by omega
  have hP : Q - 1 + 1 = Q := Nat.sub_add_cancel (by omega)
  have hd0 := mdW_dvd hq (cjW ⟨(x : ℤ), (y : ℤ)⟩)
  rw [← hcE, hper (z := cjW ⟨x, y⟩) (z' := mdW (Q) (cjW ⟨x, y⟩)) (by
    have e : cjW ⟨(x : ℤ), (y : ℤ)⟩ - mdW (Q) (cjW ⟨(x : ℤ), (y : ℤ)⟩) =
      -(mdW (Q) (cjW ⟨(x : ℤ), (y : ℤ)⟩) - cjW ⟨(x : ℤ), (y : ℤ)⟩) := by ring
    rw [e]; exact wdvd_neg hd0)]
  refine mul_respects (eqv_refl _) (phW_congr ?_)
  rw [hP]
  have hd := wdvd_mul_right' (-cjW g) hd0
  obtain ⟨-, h2⟩ := wdvd_iff.mp hd
  generalize mdW (Q) (cjW ⟨(x : ℤ), (y : ℤ)⟩) = m at h2 ⊢
  have e : (⟨(x : ℤ), (y : ℤ)⟩ * g).im - (m * -cjW g).im =
      -((m - cjW ⟨(x : ℤ), (y : ℤ)⟩) * -cjW g).im := by
    simp only [ZW.im_mul, ZW.re_mul, ZW.im_sub, ZW.re_sub, ZW.im_neg, ZW.re_neg, cjW]; ring
  rw [e]; exact dvd_neg.mpr h2

/-- **The reflected transform is `L(−γ̄)`.** -/
theorem dftC_eqL (g : ZW) : Eqv (dftCL Q lam g) (dftW (Q - 1) lam (-cjW g)) := by
  have hq : 0 < Q := by omega
  have hP : Q - 1 + 1 = Q := Nat.sub_add_cancel hQ
  have e1 : Eqv (dftCL Q lam g) (bsumW Q (fun β => ofW (lam (mdW Q (cjW β))) *
      phW (Q - 1) (mdW Q (cjW β) * (-cjW g)))) :=
    bsum_respects fun x _ y _ => dftC_ptL hQ hper hcE g x y
  have e2 := bsumW_cj hq (fun β => ofW (lam β) * phW (Q - 1) (β * (-cjW g)))
  have e3 : dftW (Q - 1) lam (-cjW g) = bsumW Q (fun β => ofW (lam β) * phW (Q - 1) (β * (-cjW g))) := by
    unfold dftW; rw [hP]
  rw [e3]
  exact eqv_trans e1 e2

end GenC

/-! ## 4. `κ = 1`: `(1 + 2ω) Û = V` -/

section One

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hcE : ∀ z, lam (cjW z) = cjW (lam z)) (hneg : ∀ z, lam (-z) = -lam z)
  (hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q)))
include hQ hper hcE hneg hon

/-- **The reflected transform**: `Σ conj λ(β) e((βγ)₂/Q) = −εQ λ(γ)`. -/
theorem dftC_eq1 (g : ZW) : Eqv (dftCL Q lam g) (ofW (-lam g) * ofZ (ε * Q)) := by
  refine eqv_trans (dftC_eqL hQ hper hcE g) (eqv_trans (hon (-cjW g)) (mul_respects (ofW_eq ?_) (eqv_refl _)))
  rw [hneg, hcE, cjW_neg, cjW_cjW]

/-- **`(1 + 2ω) D(γ) = εQ (Re + Im) λ(γ)`.** -/
theorem DRe_eq1 (g : ZW) :
    Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * DReL Q lam g)
      (ofZ (ε * Q) * (ofZ (lam g).re + ofZ (lam g).im)) := by
  have h1 := eqv_trans (eqv_symm (dft_splitL hQ hper g)) (hon g)
  have h2 := eqv_trans (eqv_symm (dftC_splitL hQ hper g)) (dftC_eq1 hQ hper hcE hneg hon g)
  generalize DReL Q lam g = D at h1 h2 ⊢
  generalize DImL Q lam g = E at h1 h2
  have hc : Eqv (ofW (cjW (lam g))) (ofZ (lam g).re + -ofZ (lam g).im + -ofZ (lam g).im * Wc) := by
    show Eqv (ofZ ((lam g).re - (lam g).im) + ofZ (-(lam g).im) * Wc) _
    exact add_respects (ofZ_sub' _ _) (mul_respects (ofZ_negE _) (eqv_refl _))
  have hn : Eqv (ofW (-lam g)) (-ofZ (lam g).re + -ofZ (lam g).im * Wc) := by
    show Eqv (ofZ (-(lam g).re) + ofZ (-(lam g).im) * Wc) _
    exact add_respects (ofZ_negE _) (mul_respects (ofZ_negE _) (eqv_refl _))
  generalize ofZ (ε * Q) = K at h1 h2 ⊢
  have h1' := eqv_trans h1 (mul_respects hc (eqv_refl _))
  have h2' := eqv_trans h2 (mul_respects hn (eqv_refl _))
  generalize ofZ (lam g).re = A at h1' h2' ⊢
  generalize ofZ (lam g).im = B at h1' h2' ⊢
  have hcomb : Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * D)
      ((ofR (R.ofQ 1) + Wc) * (D + Wc * E) + Wc * (D + (-ofR (R.ofQ 1) + -Wc) * E)) :=
    CE.eqv [D, E, Wc] (e1 := .mul (.add (.const 1) (.mul (.const (ofInt 2)) (.var 2))) (.var 0))
      (e2 := .add (.mul (.add (.const 1) (.var 2)) (.add (.var 0) (.mul (.var 2) (.var 1))))
        (.mul (.var 2) (.add (.var 0) (.mul (.add (.neg (.const 1)) (.neg (.var 2))) (.var 1)))))
      (fun v => by cering2) (fun v => by cering2)
  refine eqv_trans hcomb (eqv_trans (add_respects (mul_respects (eqv_refl _) h1') (mul_respects (eqv_refl _) h2')) ?_)
  have hW := Wc_sq
  refine eqv_trans (CE.eqv [A, B, Wc, K]
    (e1 := .add (.mul (.add (.const 1) (.var 2)) (.mul (.add (.add (.var 0) (.neg (.var 1))) (.mul (.neg (.var 1)) (.var 2))) (.var 3)))
      (.mul (.var 2) (.mul (.add (.neg (.var 0)) (.mul (.neg (.var 1)) (.var 2))) (.var 3))))
    (e2 := .mul (.var 3) (.add (.add (.var 0) (.neg (.var 1))) (.add (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.var 2))
      (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.mul (.var 2) (.var 2))))))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) hW)))) ?_
  exact CE.eqv [A, B, Wc, K]
    (e1 := .mul (.var 3) (.add (.add (.var 0) (.neg (.var 1))) (.add (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.var 2))
      (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.add (.neg (.const 1)) (.neg (.var 2)))))))
    (e2 := .mul (.var 3) (.add (.var 0) (.var 1))) (fun v => by cering2) (fun v => by cering2)

end One

/-- **The integer dual table** (`κ = 1`): `V(k, l) = [4 ∣ k, 4 ∣ l, k' ≡ l' (2)] 32εQ (Re + Im) λ((k' + l')/2 + k'ω)`. -/
def VL (ε : ℤ) (Q : ℕ) (lam : ZW → ZW) (k l : ℕ) : ℤ :=
  if k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 then
    32 * (ε * Q) * ((lam ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩).re +
      (lam ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩).im)
  else 0

section One'

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hcE : ∀ z, lam (cjW z) = cjW (lam z)) (hneg : ∀ z, lam (-z) = -lam z)
  (hon : ∀ g, Eqv (dftW (Q - 1) lam g) (ofW (cjW (lam g)) * ofZ (ε * Q)))
include hQ hper hcE hneg hon

/-- **The finite Fourier transform of the theta table mod `8Q`** (`κ = 1`): `(1 + 2ω) Û(k, l) = V(k, l)`. -/
theorem Uh_TL (k l : ℕ) :
    Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * Uh (Q * 2 * 4 - 1) (TL lam) k l) (ofZ (VL ε Q lam k l)) := by
  have hN : Q * 2 * 4 - 1 + 1 = Q * 2 * 4 := Nat.sub_add_cancel (by omega)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (Uh_red4 hN (TL lam) (TL_per hQ hper) k l)
    (mul_respects (eqv_refl _) (Uh6_TL hQ hper (k / 4) (l / 4))))) ?_
  generalize hg : (⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ : ZW) = g
  have hD := DRe_eq1 hQ hper hcE hneg hon g
  unfold VL
  rw [hg]
  by_cases h : k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0
  · rw [if_pos ⟨h.1, h.2.1⟩, if_pos h.2.2, if_pos h]
    refine eqv_trans (CE.eqv [ofR (R.ofQ 1) + ofZ 2 * Wc, ofZ 16, ofZ 2, DReL Q lam g]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hD)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (ofZ_add _ _)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _))) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    rw [show (16 : ℤ) * (2 * ((ε * Q) * ((lam g).re + (lam g).im))) =
      32 * (ε * Q) * ((lam g).re + (lam g).im) by ring]
    exact eqv_refl _
  · rw [if_neg h]
    by_cases h1 : k % 4 = 0 ∧ l % 4 = 0
    · rw [if_pos h1, if_neg (fun h' => h ⟨h1.1, h1.2, h'⟩)]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofZ0_mul _))) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (eqv_trans (mul_zero_eqv _) ofZ_zero)
    · rw [if_neg h1]
      exact eqv_trans (mul_respects (eqv_refl _) (ofZ0_mul _)) (eqv_trans (mul_zero_eqv _) ofZ_zero)

end One'

/-! ## 5. `κ = 1 + 2ω`: `Û = (1 + 2ω) V` -/

section Kap

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hon : ∀ g, Eqv (dftW (Q - 1) lam (kapW * g)) (ofW (cjW (lam g) * (((ε * Q : ℤ) : ZW) * kapW))))
  (hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q - 1) lam g) (ofR (R.ofQ 0)))
include hQ hper hcE hon hoff

/-- **`D(κγ') = εQ (Re − Im) λ(γ') · κ`.** -/
theorem DRe_onL {g : ZW} (h6 : kP g = 6) :
    Eqv (DReL Q lam g) (ofW ⟨(ε * Q) * ((lam (divK g)).re - (lam (divK g)).im),
      2 * ((ε * Q) * ((lam (divK g)).re - (lam (divK g)).im))⟩) := by
  have hg := kap_divK h6
  generalize divK g = g' at hg ⊢
  subst hg
  have h1 := eqv_trans (eqv_symm (dft_splitL hQ hper (kapW * g'))) (hon g')
  have h2 : Eqv (DReL Q lam (kapW * g') + (-ofR (R.ofQ 1) + -Wc) * DImL Q lam (kapW * g'))
      (ofW (lam g' * (((ε * Q : ℤ) : ZW) * kapW))) := by
    refine eqv_trans (eqv_symm (dftC_splitL hQ hper (kapW * g'))) (eqv_trans (dftC_eqL hQ hper hcE _) ?_)
    rw [negcj_kap]
    refine eqv_trans (hon (cjW g')) ?_
    rw [hcE, cjW_cjW]
    exact eqv_refl _
  have h3 := lin2K _ _ _ _ h1 h2
  refine cancel3 (eqv_trans h3 ?_)
  refine eqv_trans (ofW_eq ?_) (eqv_trans (ofW_mul _ _) (mul_respects (ofW_intCast _) (eqv_refl _)))
  generalize lam g' = L
  generalize ε * (Q : ℤ) = M
  obtain ⟨a, b⟩ := L
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_add, ZW.im_add, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast, cjW] <;>
    push_cast <;> ring

/-- **`D(γ) = 0` unless `κ ∣ γ`.** -/
theorem DRe_offL {g : ZW} (h6 : kP g ≠ 6) : Eqv (DReL Q lam g) (ofR (R.ofQ 0)) := by
  have h1 := eqv_trans (eqv_symm (dft_splitL hQ hper g)) (eqv_trans (hoff g h6) (eqv_symm ofW_zero))
  have h2 := eqv_trans (eqv_symm (dftC_splitL hQ hper g))
    (eqv_trans (dftC_eqL hQ hper hcE g) (eqv_trans (hoff _ (kP_negcj h6)) (eqv_symm ofW_zero)))
  have h3 := lin2K _ _ _ _ h1 h2
  refine cancel3 (eqv_trans h3 ?_)
  refine eqv_trans (ofW_eq (show (⟨1, -1⟩ : ZW) * 0 + ⟨2, 1⟩ * 0 = 0 by ring)) (eqv_trans ofW_zero ?_)
  exact eqv_symm (mul_zero_eqv _)

end Kap

/-- **The integer dual table** (`κ = 1 + 2ω`). -/
def VLK (ε : ℤ) (Q : ℕ) (lam : ZW → ZW) (k l : ℕ) : ℤ :=
  if k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧
      kP ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ = 6 then
    32 * (ε * Q) * ((lam (divK ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩)).re -
      (lam (divK ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩)).im)
  else 0

section Kap'

variable {Q : ℕ} {lam : ZW → ZW} {ε : ℤ} (hQ : 1 ≤ Q)
  (hper : ∀ {z z' : ZW}, WDvd (Q : ℤ) (z - z') → lam z = lam z')
  (hcE : ∀ z, lam (cjW z) = cjW (lam z))
  (hon : ∀ g, Eqv (dftW (Q - 1) lam (kapW * g)) (ofW (cjW (lam g) * (((ε * Q : ℤ) : ZW) * kapW))))
  (hoff : ∀ g, kP g ≠ 6 → Eqv (dftW (Q - 1) lam g) (ofR (R.ofQ 0)))
include hQ hper hcE hon hoff

/-- **The finite Fourier transform of the theta table mod `8Q`** (`κ = 1 + 2ω`): `Û(k, l) = (1 + 2ω) V(k, l)`. -/
theorem Uh_TLK (k l : ℕ) :
    Eqv (Uh (Q * 2 * 4 - 1) (TL lam) k l) ((ofR (R.ofQ 1) + ofZ 2 * Wc) * ofZ (VLK ε Q lam k l)) := by
  have hN : Q * 2 * 4 - 1 + 1 = Q * 2 * 4 := Nat.sub_add_cancel (by omega)
  refine eqv_trans (Uh_red4 hN (TL lam) (TL_per hQ hper) k l)
    (eqv_trans (mul_respects (eqv_refl _) (Uh6_TL hQ hper (k / 4) (l / 4))) ?_)
  generalize hg : (⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ : ZW) = g
  unfold VLK
  rw [hg]
  by_cases h : k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0
  · rw [if_pos ⟨h.1, h.2.1⟩, if_pos h.2.2]
    by_cases h6 : kP g = 6
    · rw [if_pos ⟨h.1, h.2.1, h.2.2, h6⟩]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_trans (DRe_onL hQ hper hcE hon hoff h6) (ofW_kap _)))) ?_
      refine eqv_trans (CE.eqv [ofZ 16, ofZ 2, ofR (R.ofQ 1) + ofZ 2 * Wc,
          ofZ ((ε * Q) * ((lam (divK g)).re - (lam (divK g)).im))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering2) (fun v => by cering2)) ?_
      refine mul_respects (eqv_refl _) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _))) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
      rw [show (16 : ℤ) * (2 * ((ε * Q) * ((lam (divK g)).re - (lam (divK g)).im))) =
        32 * (ε * Q) * ((lam (divK g)).re - (lam (divK g)).im) by ring]
      exact eqv_refl _
    · rw [if_neg (show ¬ (k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧ kP g = 6) from fun h' => h6 h'.2.2.2)]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (DRe_offL hQ hper hcE hon hoff h6))) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (eqv_trans (mul_zero_eqv _) ?_)
      exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _))
  · rw [if_neg (show ¬ (k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧ kP g = 6) from fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
    refine eqv_trans ?_ (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _)))
    by_cases h1 : k % 4 = 0 ∧ l % 4 = 0
    · rw [if_pos h1, if_neg (fun h' => h ⟨h1.1, h1.2, h'⟩)]
      exact eqv_trans (mul_respects (eqv_refl _) (ofZ0_mul _)) (mul_zero_eqv _)
    · rw [if_neg h1]; exact ofZ0_mul _

end Kap'

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.Uh6_TL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.Uh6_TL

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.Uh_TL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.Uh_TL

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.Uh_TLK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.Uh_TLK
