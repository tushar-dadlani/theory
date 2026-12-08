import TDLean.Millennium.BSDCube2Gauss2
import TDLean.Millennium.BSDCubeFE1

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, functional equation I: the finite Fourier transform of
the theta table, choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2`, and the linear theta table `TC p` (`BSDCubeTable`), taken mod
`N = 24p`, with `κ = 1 + 2ω`:

    Û(k, l) = κ · V(k, l),
    V(k, l) = [4 ∣ k, 4 ∣ l, k' ≡ l' (2), κ ∣ γ] · 96p · (Re − Im) λ(γ/κ),
    k = 4k', l = 4l', γ = (k' + l')/2 + k'ω                                       (`Uh_TCK`).

The reductions mod `4Q` and mod `6p` are those of `BSDCubeFE1` (copied for `p ≡ 2`: `Uh6_TCK`); the
new step is `DRe_onK`/`DRe_offK`: `D(γ) = Σ_{β mod 3p} Re λ(β) e((βγ)₂/3p)` is `0` unless `κ ∣ γ`, and
`D(κγ') = 3p (Re − Im) λ(γ') · κ`, from `L(κγ') = conj λ(γ') 3pκ` (`dftW_lamK`), its reflection
`Σ conj λ(β) e((βγ)₂/3p) = L(−γ̄) = λ(γ') 3pκ` (`−γ̄ = κ γ̄'`), and `3D = (1 − ω)L + (2 + ω)L̄`
(`lin2K`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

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

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

theorem wdvd_pairK {a b : ℤ} (ha : ((p * 3 : ℕ) : ℤ) ∣ a) (hb : ((p * 3 : ℕ) : ℤ) ∣ b) :
    WDvd ((p * 3 : ℕ) : ℤ) (⟨a, b⟩ : ZW) := wdvd_iff.mpr ⟨ha, hb⟩

/-- The table after the shear `r = r'' + s` and the parity split `r'' = 2x + v`. -/
theorem TC_shearK {x v s : ℕ} (hv : v < 2) :
    TC p ((2 * x + v + s) % (p * 3 * 2)) s = if v = 0 then (lamC p ⟨(x : ℤ) + s, s⟩).re else 0 := by
  have hd := Nat.div_add_mod (2 * x + v + s) (p * 3 * 2)
  generalize (2 * x + v + s) / (p * 3 * 2) = c at hd
  generalize (2 * x + v + s) % (p * 3 * 2) = r at hd ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = p * 3 * c := ⟨_, rfl⟩
  have hd' : r + 2 * W = 2 * x + v + s := by rw [hW, ← hd]; ring
  unfold TC
  rcases (by omega : v = 0 ∨ v = 1) with h | h
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine lamC_eqvK hp hp9 hp2 (wdvd_pairK hp hp9 hp2 ⟨-(c : ℤ), ?_⟩ ⟨0, by ring⟩)
    have e : (r : ℤ) + s = 2 * ((x : ℤ) + s - W) := by omega
    rw [e, Int.mul_ediv_cancel_left _ (by decide), hW]; push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]

/-- The `r`-sum at fixed `s`. -/
theorem rsumK (k l s : ℕ) :
    Eqv (esum (fun r => ofZ (TC p r s) * (eQ (p * 3 * 2 - 1) (k * r) * eQ (p * 3 * 2 - 1) (l * s))) (p * 3 * 2))
      (esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + s, s⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * s)) (p * 3)) := by
  have h5 := p_ge11 hp hp9 hp2
  have hQ : 0 < p * 3 * 2 := by omega
  have hQ1 : p * 3 * 2 - 1 + 1 = p * 3 * 2 := Nat.sub_add_cancel hQ
  refine eqv_trans (eqv_symm (esum_shiftN hQ _ s)) ?_
  have hf := esum_flat (fun x v => ofZ (TC p ((2 * x + v + s) % (p * 3 * 2)) s) *
    (eQ (p * 3 * 2 - 1) (k * ((2 * x + v + s) % (p * 3 * 2))) * eQ (p * 3 * 2 - 1) (l * s))) 2 (p * 3)
  rw [show 2 * (p * 3) = p * 3 * 2 by ring] at hf
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun j _ => ?_))) ?_
  · show Eqv (ofZ (TC p ((2 * (j / 2) + j % 2 + s) % (p * 3 * 2)) s) * _) (ofZ (TC p ((j + s) % (p * 3 * 2)) s) * _)
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine esum_respects' fun x _ => ?_
  show Eqv ((ofR (R.ofQ 0) + _) + _) _
  beta_reduce
  rw [TC_shearK hp hp9 hp2 (v := 0) (by decide), TC_shearK hp hp9 hp2 (v := 1) (by decide), if_pos rfl, if_neg (by decide)]
  refine eqv_trans (add_respects (zero_add' _) (ofZ0_mul _)) (eqv_trans (eqv_symm (add_zero' _)) ?_)
  refine mul_respects (eqv_refl _) ?_
  refine eqv_trans (mul_respects (eQ_congrN (n' := k * (2 * x + 0 + s)) ?_) (eqv_refl _))
    (eqv_trans (eQ_mul41 _ _ _) (by rw [show k * (2 * x + 0 + s) + l * s = 2 * k * x + (k + l) * s by ring]; exact eqv_refl _))
  rw [hQ1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- The `s = 3p·j + y` split. -/
theorem ssplitK (k l j y x : ℕ) :
    Eqv (ofZ ((lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ), ((p * 3 * j + y : ℕ) : ℤ)⟩).re) *
        eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y)))
      (eQ 1 ((k + l) * j) * (ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y))) := by
  have h5 := p_ge11 hp hp9 hp2
  have e1 : lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ), ((p * 3 * j + y : ℕ) : ℤ)⟩ = lamC p ⟨(x : ℤ) + y, y⟩ :=
    lamC_eqvK hp hp9 hp2 (wdvd_pairK hp hp9 hp2 ⟨(j : ℤ), by push_cast; ring⟩ ⟨(j : ℤ), by push_cast; ring⟩)
  rw [e1]
  have e2 : Eqv (eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y)))
      (eQ 1 ((k + l) * j) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y)) := by
    rw [show 2 * k * x + (k + l) * (p * 3 * j + y) = (p * 3 - 1 + 1) * ((k + l) * j) + (2 * k * x + (k + l) * y) by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]; ring]
    refine eqv_trans (eqv_symm (eQ_mul41 _ _ _)) (mul_respects ?_ (eqv_refl _))
    exact eQ_scale (P := 1) (S := p * 3 - 1) (q0 := p * 3 * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3 * 2), Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]; ring) _
  refine eqv_trans (mul_respects (eqv_refl _) e2) ?_
  exact CE.eqv [ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re), eQ 1 ((k + l) * j), eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering2) (fun v => by cering2)

/-- The shear `x = x' − y` and the phase `e((βγ)₂/3p)`. -/
theorem xshearK (k m y : ℕ) (hy : y < p * 3) :
    Eqv (esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + 2 * m * y)) (p * 3))
      (esum (fun x => ofZ ((lamC p ⟨(x : ℤ), (y : ℤ)⟩).re) *
        phW (p * 3 - 1) (⟨(x : ℤ), (y : ℤ)⟩ * ⟨(m : ℤ), (k : ℤ)⟩)) (p * 3)) := by
  have h5 := p_ge11 hp hp9 hp2
  have hH : 0 < p * 3 := by omega
  have hH1 : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel hH
  refine eqv_trans (eqv_symm (esum_shiftN hH _ (p * 3 - y))) (esum_respects' fun x _ => ?_)
  beta_reduce
  have hd := Nat.div_add_mod (x + (p * 3 - y)) (p * 3)
  generalize (x + (p * 3 - y)) / (p * 3) = c at hd
  generalize (x + (p * 3 - y)) % (p * 3) = r at hd ⊢
  have hd' : (r : ℤ) + y - x = (p * 3 : ℕ) * (1 - (c : ℤ)) := by
    have : ((p * 3 * c + r : ℕ) : ℤ) = ((x + (p * 3 - y) : ℕ) : ℤ) := by rw [hd]
    push_cast [Nat.cast_sub (Nat.le_of_lt hy)] at this
    push_cast; linear_combination this
  refine mul_respects ?_ ?_
  · rw [lamC_eqvK hp hp9 hp2 (z' := ⟨(x : ℤ), (y : ℤ)⟩) (wdvd_pairK hp hp9 hp2 ⟨1 - (c : ℤ), by
      show (r : ℤ) + y - x = _; exact hd'⟩ ⟨0, by ring⟩)]
    exact eqv_refl _
  · rw [show 2 * k * r + 2 * m * y = (1 + 1) * (k * r + m * y) by ring]
    refine eqv_trans (eQ_scale (P := p * 3 - 1) (S := 1) (q0 := p * 3 * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3 * 2), hH1]) _) (eQ_phW ?_)
    rw [hH1]
    refine ⟨(k : ℤ) * (1 - c), ?_⟩
    simp only [ZW.im_mul]
    push_cast at hd' ⊢
    linear_combination (k : ℤ) * hd'

/-- **The transform mod `6p`**: `Û(k, l) = 2 [k ≡ l (2)] D((k + l)/2 + kω)`. -/
theorem Uh6_TCK (k l : ℕ) :
    Eqv (Uh (p * 3 * 2 - 1) (TC p) k l)
      (ofZ (if (k + l) % 2 = 0 then 2 else 0) * DRe p ⟨(((k + l) / 2 : ℕ) : ℤ), (k : ℤ)⟩) := by
  have h5 := p_ge11 hp hp9 hp2
  have hQ1 : p * 3 * 2 - 1 + 1 = p * 3 * 2 := Nat.sub_add_cancel (by omega)
  unfold Uh
  rw [hQ1]
  refine eqv_trans (esum_swap _ _ _) ?_
  refine eqv_trans (esum_respects' fun s _ => rsumK hp hp9 hp2 k l s) ?_
  have hf := esum_flat (fun j y => esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ),
    ((p * 3 * j + y : ℕ) : ℤ)⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y))) (p * 3)) (p * 3) 2
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun s _ => ?_))) ?_
  · beta_reduce
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_respects' fun x _ =>
    ssplitK hp hp9 hp2 k l j y x) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_mulR' _ _ _) (eqv_trans (mul_respects (sum2 (k + l)) (eqv_refl _)) ?_)
  by_cases hkl : (k + l) % 2 = 0
  · rw [if_pos hkl]
    refine mul_respects (eqv_refl _) ?_
    obtain ⟨m, hm⟩ : ∃ m, k + l = 2 * m := ⟨(k + l) / 2, by omega⟩
    rw [hm, Nat.mul_div_cancel_left m (by decide)]
    refine eqv_trans (esum_respects' fun y hy => ?_) (esum_swap _ _ _)
    exact xshearK hp hp9 hp2 k m y hy
  · rw [if_neg hkl]
    exact eqv_trans (ofZ0_mul _) (eqv_symm (ofZ0_mul _))

end P2

section P2b

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

/-- **`λ(β̄) = conj λ(β)`.** -/
theorem lamC_cjK (z : ZW) : lamC p (cjW z) = cjW (lamC p z) := by
  unfold lamC
  rw [kP_cj, cjW_uW_kcj _ (kP_lt7 z), ← cjW_mul (uW (kP z)) z, chiI_cj hp (p3K hp hp9 hp2),
    cjW_mul (cjW (chiI p (uW (kP z) * z))) (uW (kP z))]

theorem lamC_neg1K : lamC p (-1) = -1 := by
  unfold lamC
  rw [show kP (-1) = 3 by decide, show uW 3 * -1 = ((1 : ℤ) : ZW) by decide,
    chiI_int hp (p3K hp hp9 hp2) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge11 hp hp9 hp2; omega)]
  decide

theorem dft_splitK (g : ZW) : Eqv (dftW (p * 3 - 1) (lamC p) g) (DRe p g + Wc * DIm p g) := by
  have h5 := p_ge11 hp hp9 hp2
  have e : dftW (p * 3 - 1) (lamC p) g = bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * g)) := by
    unfold dftW; rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]
  rw [e]
  have hb : Eqv (bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * g)))
      (bsum (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g) +
        Wc * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_split _ _
  have ha := bsum_add2 (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g))
    (fun x y => Wc * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (p * 3) Wc (fun x y => ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

theorem dftC_splitK (g : ZW) : Eqv (dftC p g) (DRe p g + (-ofR (R.ofQ 1) + -Wc) * DIm p g) := by
  have hb : Eqv (dftC p g)
      (bsum (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g) +
        (-ofR (R.ofQ 1) + -Wc) * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_cj_split _ _
  have ha := bsum_add2 (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g))
    (fun x y => (-ofR (R.ofQ 1) + -Wc) * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (p * 3) (-ofR (R.ofQ 1) + -Wc)
    (fun x y => ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

theorem dftC_ptK (g : ZW) (x y : ℕ) :
    Eqv (ofW (cjW (lamC p ⟨x, y⟩)) * phW (p * 3 - 1) (⟨x, y⟩ * g))
      (ofW (lamC p (mdW (p * 3) (cjW ⟨x, y⟩))) * phW (p * 3 - 1) (mdW (p * 3) (cjW ⟨x, y⟩) * (-cjW g))) := by
  have h5 := p_ge11 hp hp9 hp2
  have hq : 0 < p * 3 := by omega
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have hd0 := mdW_dvd hq (cjW ⟨(x : ℤ), (y : ℤ)⟩)
  rw [← lamC_cjK hp hp9 hp2, lamC_eqvK hp hp9 hp2 (z := cjW ⟨x, y⟩) (z' := mdW (p * 3) (cjW ⟨x, y⟩)) (by
    have e : cjW ⟨(x : ℤ), (y : ℤ)⟩ - mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) =
      -(mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) - cjW ⟨(x : ℤ), (y : ℤ)⟩) := by ring
    rw [e]; exact wdvd_neg hd0)]
  refine mul_respects (eqv_refl _) (phW_congr ?_)
  rw [hP]
  have hd := wdvd_mul_right' (-cjW g) hd0
  obtain ⟨-, h2⟩ := wdvd_iff.mp hd
  generalize mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) = m at h2 ⊢
  have e : (⟨(x : ℤ), (y : ℤ)⟩ * g).im - (m * -cjW g).im =
      -((m - cjW ⟨(x : ℤ), (y : ℤ)⟩) * -cjW g).im := by
    simp only [ZW.im_mul, ZW.re_mul, ZW.im_sub, ZW.re_sub, ZW.im_neg, ZW.re_neg, cjW]; ring
  rw [e]; exact dvd_neg.mpr h2

/-- `TC p` is periodic mod `6p`. -/
theorem TC_perK (r s : ℕ) : TC p r s = TC p (r % (p * 3 * 2)) (s % (p * 3 * 2)) := by
  have hr := Nat.div_add_mod r (p * 3 * 2)
  have hs := Nat.div_add_mod s (p * 3 * 2)
  generalize r / (p * 3 * 2) = c1 at hr
  generalize r % (p * 3 * 2) = r' at hr ⊢
  generalize s / (p * 3 * 2) = c2 at hs
  generalize s % (p * 3 * 2) = s' at hs ⊢
  obtain ⟨W1, hW1⟩ : ∃ W, W = p * 3 * c1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W, W = p * 3 * c2 := ⟨_, rfl⟩
  have hr' : r = r' + 2 * W1 := by rw [hW1, ← hr]; ring
  have hs' : s = s' + 2 * W2 := by rw [hW2, ← hs]; ring
  unfold TC
  by_cases h : (r' + s') % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine lamC_eqvK hp hp9 hp2 (wdvd_pairK hp hp9 hp2 ⟨(c1 : ℤ) + c2, ?_⟩ ⟨2 * (c2 : ℤ), ?_⟩)
    · have e1 : (r : ℤ) + s = 2 * (W1 + W2) + (r' + s') := by rw [hr', hs']; push_cast; ring
      have e2 : ((r' : ℤ) + s') = 2 * (((r' : ℤ) + s') / 2) := by omega
      show ((r : ℤ) + s) / 2 - ((r' : ℤ) + s') / 2 = _
      rw [e1, e2, show (2 : ℤ) * (W1 + W2) + 2 * (((r' : ℤ) + s') / 2) = 2 * (W1 + W2 + ((r' : ℤ) + s') / 2) by ring,
        Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]
      push_cast; ring
    · show (s : ℤ) - s' = _
      rw [hs', hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]


end P2b

/-! ## The transform `D(γ)` for `p ≡ 2 (mod 9)` -/

theorem kcomb3_kcj : ∀ k, k < 7 → k ≠ 6 → kcomb 3 (kcj k) ≠ 6 := by decide +kernel

theorem kP_negcj {g : ZW} (h : kP g ≠ 6) : kP (-cjW g) ≠ 6 := by
  rw [show -cjW g = uW 3 * cjW g by rw [show uW 3 = -1 by decide]; ring, kP_mul, show kP (uW 3) = 3 by decide, kP_cj]
  exact kcomb3_kcj _ (kP_lt7 g) h

/-- `γ/κ` for `κ ∣ γ`. -/
def divK (g : ZW) : ZW := ⟨(2 * g.im - g.re) / 3, (g.im - 2 * g.re) / 3⟩

theorem kap_divK {g : ZW} (h : kP g = 6) : kapW * divK g = g := by
  obtain ⟨c, hc⟩ := kP6_dvd h
  have h1 := congrArg ZW.re hc
  simp only [ZW.re_mul, ZW.im_mul, re_intCast, im_intCast] at h1
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul, divK] <;> omega

theorem negcj_kap (g : ZW) : -cjW (kapW * g) = kapW * cjW g := by
  rw [cjW_mul, show cjW kapW = -kapW by decide]; ring

/-- `3D = (1 − ω)(D + ωE) + (2 + ω)(D + ω̄E)`. -/
theorem lin2K (D E : Cx) (Xz Yz : ZW) (h1 : Eqv (D + Wc * E) (ofW Xz))
    (h2 : Eqv (D + (-ofR (R.ofQ 1) + -Wc) * E) (ofW Yz)) :
    Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * D) (ofW (⟨1, -1⟩ * Xz + ⟨2, 1⟩ * Yz)) := by
  have hW := Wc_sq
  refine eqv_trans (CE.eqv [D, E, Wc] (e1 := .mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 0))
    (e2 := .add (.mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 0))
      (.mul (.add (.add (.const 1) (.var 2)) (.add (.neg (.const 1)) (.neg (.var 2)))) (.mul (.const (ofInt (-2))) (.var 1))))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (add_respects (eqv_refl _) (eqv_symm hW)) (eqv_refl _))) ?_
  refine eqv_trans (CE.eqv [D, E, Wc] (e1 := .add (.mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 0))
      (.mul (.add (.add (.const 1) (.var 2)) (.mul (.var 2) (.var 2))) (.mul (.const (ofInt (-2))) (.var 1))))
    (e2 := .add (.mul (.add (.const (ofInt 1)) (.mul (.const (ofInt (-1))) (.var 2))) (.add (.var 0) (.mul (.var 2) (.var 1))))
      (.mul (.add (.const (ofInt 2)) (.mul (.const (ofInt 1)) (.var 2)))
        (.add (.var 0) (.mul (.add (.neg (.const 1)) (.neg (.var 2))) (.var 1)))))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) h1) (mul_respects (eqv_refl _) h2)) ?_
  exact eqv_symm (eqv_trans (ofW_add _ _) (add_respects (ofW_mul _ _) (ofW_mul _ _)))

theorem cancel3 {X Y : Cx} (h : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * X) (ofZ ((2 + 1 : ℕ) : ℤ) * Y)) : Eqv X Y := by
  have h0 : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * (X + -Y)) (ofR (R.ofQ 0)) := by
    refine eqv_trans (CE.eqv [X, Y] (e1 := .mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 0)) (.neg (.mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 1))))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects h (eqv_refl _)) ?_
    exact CE.eqv [ofZ ((2 + 1 : ℕ) : ℤ) * Y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)
  have h1 := nat_cancel 2 h0
  refine eqv_trans (CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (add_respects h1 (eqv_refl _)) ?_
  exact CE.eqv [Y] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering2) (fun v => by cering2)

section P2c

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

/-- **The reflected transform is `L(−γ̄)`.** -/
theorem dftC_eqL (g : ZW) : Eqv (dftC p g) (dftW (p * 3 - 1) (lamC p) (-cjW g)) := by
  have h5 := p_ge11 hp hp9 hp2
  have hq : 0 < p * 3 := by omega
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have e1 : Eqv (dftC p g) (bsumW (p * 3) (fun β => ofW (lamC p (mdW (p * 3) (cjW β))) *
      phW (p * 3 - 1) (mdW (p * 3) (cjW β) * (-cjW g)))) :=
    bsum_respects fun x _ y _ => dftC_ptK hp hp9 hp2 g x y
  have e2 := bsumW_cj hq (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * (-cjW g)))
  have e3 : dftW (p * 3 - 1) (lamC p) (-cjW g) =
      bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * (-cjW g))) := by
    unfold dftW; rw [hP]
  rw [e3]
  exact eqv_trans e1 e2

theorem ofW_K (z : ZW) : Eqv (ofW z * (ofZ (p : ℤ) * ofW ⟨3, 6⟩)) (ofW (z * (((p : ℤ) : ZW) * ⟨3, 6⟩))) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_symm (ofW_intCast _)) (eqv_refl _)))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofW_mul _ _))) (eqv_symm (ofW_mul _ _)))

/-- **`D(κγ') = 3p (Re − Im) λ(γ') · κ`.** -/
theorem DRe_onK {g : ZW} (h6 : kP g = 6) :
    Eqv (DRe p g) (ofW ⟨((p * 3 : ℕ) : ℤ) * ((lamC p (divK g)).re - (lamC p (divK g)).im),
      2 * (((p * 3 : ℕ) : ℤ) * ((lamC p (divK g)).re - (lamC p (divK g)).im))⟩) := by
  have h5 := p_ge11 hp hp9 hp2
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have hg := kap_divK h6
  generalize divK g = g' at hg ⊢
  subst hg
  have h1 := eqv_trans (eqv_symm (dft_splitK hp hp9 hp2 (kapW * g')))
    (eqv_trans (dftW_lamK hp hp9 hp2 hP g') (ofW_K hp hp9 hp2 _))
  have h2 : Eqv (DRe p (kapW * g') + (-ofR (R.ofQ 1) + -Wc) * DIm p (kapW * g'))
      (ofW (lamC p g' * (((p : ℤ) : ZW) * ⟨3, 6⟩))) := by
    refine eqv_trans (eqv_symm (dftC_splitK hp hp9 hp2 (kapW * g'))) (eqv_trans (dftC_eqL hp hp9 hp2 _) ?_)
    rw [negcj_kap]
    refine eqv_trans (dftW_lamK hp hp9 hp2 hP (cjW g')) (eqv_trans (ofW_K hp hp9 hp2 _) ?_)
    rw [lamC_cjK hp hp9 hp2, cjW_cjW]
    exact eqv_refl _
  have h3 := lin2K _ _ _ _ h1 h2
  refine cancel3 (eqv_trans h3 ?_)
  refine eqv_trans (ofW_eq ?_) (eqv_trans (ofW_mul _ _) (mul_respects (ofW_intCast _) (eqv_refl _)))
  generalize lamC p g' = L
  obtain ⟨a, b⟩ := L
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_add, ZW.im_add, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast, cjW] <;>
    push_cast <;> ring

/-- **`D(γ) = 0` unless `κ ∣ γ`.** -/
theorem DRe_offK {g : ZW} (h6 : kP g ≠ 6) : Eqv (DRe p g) (ofR (R.ofQ 0)) := by
  have h5 := p_ge11 hp hp9 hp2
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have h1 := eqv_trans (eqv_symm (dft_splitK hp hp9 hp2 g))
    (eqv_trans (dftW_offK hp hp9 hp2 hP h6) (eqv_symm ofW_zero))
  have h2 := eqv_trans (eqv_symm (dftC_splitK hp hp9 hp2 g))
    (eqv_trans (dftC_eqL hp hp9 hp2 g) (eqv_trans (dftW_offK hp hp9 hp2 hP (kP_negcj h6)) (eqv_symm ofW_zero)))
  have h3 := lin2K _ _ _ _ h1 h2
  refine cancel3 (eqv_trans h3 ?_)
  refine eqv_trans (ofW_eq (show (⟨1, -1⟩ : ZW) * 0 + ⟨2, 1⟩ * 0 = 0 by ring)) (eqv_trans ofW_zero ?_)
  exact eqv_symm (mul_zero_eqv _)

/-- **The integer dual table** for `p ≡ 2 (mod 9)`. -/
def VK (p : ℕ) (k l : ℕ) : ℤ :=
  if k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧
      kP ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ = 6 then
    96 * p * ((lamC p (divK ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩)).re -
      (lamC p (divK ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩)).im)
  else 0

omit hp hp9 hp2 in
theorem ofW_kap (M : ℤ) : Eqv (ofW ⟨M, 2 * M⟩) ((ofR (R.ofQ 1) + ofZ 2 * Wc) * ofZ M) := by
  show Eqv (ofZ M + ofZ (2 * M) * Wc) _
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (ofZ_mul _ _) (eqv_refl _))) ?_
  exact CE.eqv [ofZ M, Wc] (e1 := .add (.var 0) (.mul (.mul (.const (ofInt 2)) (.var 0)) (.var 1)))
    (e2 := .mul (.add (.const 1) (.mul (.const (ofInt 2)) (.var 1))) (.var 0)) (fun v => by cering2) (fun v => by cering2)

/-- **The finite Fourier transform of the theta table mod `24p`**: `Û(k, l) = (1 + 2ω) V(k, l)`. -/
theorem Uh_TCK (k l : ℕ) :
    Eqv (Uh (p * 3 * 2 * 4 - 1) (TC p) k l) ((ofR (R.ofQ 1) + ofZ 2 * Wc) * ofZ (VK p k l)) := by
  have h5 := p_ge11 hp hp9 hp2
  have hN : p * 3 * 2 * 4 - 1 + 1 = p * 3 * 2 * 4 := Nat.sub_add_cancel (by omega)
  refine eqv_trans (Uh_red4 hN (TC p) (TC_perK hp hp9 hp2) k l)
    (eqv_trans (mul_respects (eqv_refl _) (Uh6_TCK hp hp9 hp2 (k / 4) (l / 4))) ?_)
  generalize hg : (⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ : ZW) = g
  unfold VK
  rw [hg]
  by_cases h : k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0
  · rw [if_pos ⟨h.1, h.2.1⟩, if_pos h.2.2]
    by_cases h6 : kP g = 6
    · rw [if_pos ⟨h.1, h.2.1, h.2.2, h6⟩]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_trans (DRe_onK hp hp9 hp2 h6) (ofW_kap _)))) ?_
      refine eqv_trans (CE.eqv [ofZ 16, ofZ 2, ofR (R.ofQ 1) + ofZ 2 * Wc,
          ofZ (((p * 3 : ℕ) : ℤ) * ((lamC p (divK g)).re - (lamC p (divK g)).im))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering2) (fun v => by cering2)) ?_
      refine mul_respects (eqv_refl _) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _))) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
      rw [show (16 : ℤ) * (2 * (((p * 3 : ℕ) : ℤ) * ((lamC p (divK g)).re - (lamC p (divK g)).im))) =
        96 * (p : ℤ) * ((lamC p (divK g)).re - (lamC p (divK g)).im) by push_cast; ring]
      exact eqv_refl _
    · rw [if_neg (show ¬ (k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧ kP g = 6) from fun h' => h6 h'.2.2.2)]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (DRe_offK hp hp9 hp2 h6))) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (eqv_trans (mul_zero_eqv _) ?_)
      exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _))
  · rw [if_neg (show ¬ (k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 ∧ kP g = 6) from fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
    refine eqv_trans ?_ (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _)))
    by_cases h1 : k % 4 = 0 ∧ l % 4 = 0
    · rw [if_pos h1, if_neg (fun h' => h ⟨h1.1, h1.2, h'⟩)]
      exact eqv_trans (mul_respects (eqv_refl _) (ofZ0_mul _)) (mul_zero_eqv _)
    · rw [if_neg h1]; exact ofZ0_mul _

end P2c

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.Uh6_TCK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Uh6_TCK

/-- info: 'TDLean.Millennium.BSD.SX.CS.DRe_onK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.DRe_onK

/-- info: 'TDLean.Millennium.BSD.SX.CS.DRe_offK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.DRe_offK

/-- info: 'TDLean.Millennium.BSD.SX.CS.Uh_TCK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Uh_TCK
