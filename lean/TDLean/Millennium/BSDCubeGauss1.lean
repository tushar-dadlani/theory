import TDLean.Millennium.BSDCubeTable
import TDLean.Millennium.BSDQGauss1

/-!
# Cube sums `x³ + y³ = p`, Gauss sums I: Fourier transforms of characters of `(ℤ[ω]/q)ˣ`,
choice-free

* `ofW : ℤ[ω] → Cx`, `a + bω ↦ a + b e(1/3)`, a ring map (`ofW_mul`, `ofW_add`), from
  `1 + e(1/3) + e(2/3) = 0` (`Wc_sq`, through `sum_eP`);
* box sums `bsumW q G = Σ_{x,y<q} G(x + yω)` and **`bsumW_mul`**: multiplication by a unit mod `q`
  permutes the box;
* for `λ : ℤ[ω] → ℤ[ω]` with the hypotheses `LocW q λ` (periodic mod `q`, multiplicative,
  `λ(1) = 1`, values `0` or units, invertible mod `q` off the zeros, and for every zero `γ` a unit
  `ν ≡ 1` along `γ` with `λ(ν) ∈ {ω, ω²}`), the transform

      L(γ) = Σ_{x,y<q} λ(x + yω) e((βγ)₂/q)          ((z)₂ = ω-coordinate)

  satisfies **`dftW_eq`**: `L(γ) = conj λ(γ) · L(1)` for every `γ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects bsum_perm md_eq md_dvd md_lt nat_cancel bsum_smul)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `ℤ[ω]` in `Cx` -/

/-- `e(1/3)`. -/
abbrev Wc : Cx := eQ 2 1

/-- `a + bω ↦ a + b e(1/3)`. -/
def ofW (z : ZW) : Cx := ofZ z.re + ofZ z.im * Wc

theorem Wc_sq : Eqv (Wc * Wc) (-ofR (R.ofQ 1) + -Wc) := by
  have h := sum_eP 2 (Or.inl rfl)
  have h2 : Eqv (eQ 2 2) (Wc * Wc) := eqv_symm (eQ_mul41 2 1 1)
  have h0 := eQ_zeroP 2
  refine eqv_trans (eqv_symm h2) ?_
  have e : Eqv (eQ 2 2) (esum (eQ 2) 3 + (-eQ 2 0 + -Wc)) := by
    show Eqv (eQ 2 2) (((ofR (R.ofQ 0) + eQ 2 0) + eQ 2 1) + eQ 2 2 + (-eQ 2 0 + -eQ 2 1))
    exact CE.eqv [eQ 2 0, eQ 2 1, eQ 2 2] (e1 := .var 2)
      (e2 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2)) (.add (.neg (.var 0)) (.neg (.var 1))))
      (fun v => by cering2) (fun v => by cering2)
  refine eqv_trans e (eqv_trans (add_respects h (add_respects (neg_respects h0) (eqv_refl _))) ?_)
  exact CE.eqv [Wc] (e1 := .add (.const 0) (.add (.neg (.const 1)) (.neg (.var 0))))
    (e2 := .add (.neg (.const 1)) (.neg (.var 0))) (fun v => by cering2) (fun v => by cering2)

theorem ofW_mul (z w : ZW) : Eqv (ofW (z * w)) (ofW z * ofW w) := by
  unfold ofW
  rw [re_mul, im_mul]
  have hW := Wc_sq
  refine eqv_symm (eqv_trans (CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im, Wc, Wc * Wc]
      (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 4))) (.add (.var 2) (.mul (.var 3) (.var 4))))
      (e2 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
        (.mul (.mul (.var 1) (.var 3)) (.mul (.var 4) (.var 4))))
      (fun v => by cering2) (fun v => by cering2)) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) hW)) ?_
  refine eqv_trans ?_ (add_respects (eqv_trans (ofZ_add _ _) (by rw [Int.sub_eq_add_neg]; exact eqv_refl _))
    (mul_respects (eqv_trans (ofZ_add _ _) (by rw [Int.sub_eq_add_neg]; exact eqv_refl _)) (eqv_refl _)))
  refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (ofZ_mul _ _) (ofZ_negE _))
    (mul_respects (add_respects (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_mul _ _) (ofZ_mul _ _)))
      (ofZ_negE _)) (eqv_refl _))))
  refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (eqv_refl _) (neg_respects (ofZ_mul _ _)))
    (mul_respects (add_respects (eqv_refl _) (neg_respects (ofZ_mul _ _))) (eqv_refl _))))
  exact CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im, Wc]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (.mul (.mul (.var 1) (.var 3)) (.add (.neg (.const 1)) (.neg (.var 4)))))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 1) (.var 3)))) (.var 4)))
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_add (z w : ZW) : Eqv (ofW (z + w)) (ofW z + ofW w) := by
  unfold ofW
  rw [re_add, im_add]
  refine eqv_trans (add_respects (eqv_symm (ofZ_add _ _)) (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl _))) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im, Wc]
    (e1 := .add (.add (.var 0) (.var 2)) (.mul (.add (.var 1) (.var 3)) (.var 4)))
    (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 4))) (.add (.var 2) (.mul (.var 3) (.var 4))))
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_zero : Eqv (ofW 0) (ofR (R.ofQ 0)) := by
  unfold ofW
  refine eqv_trans (add_respects (eqv_symm ofZ_zero) (mul_respects (eqv_symm ofZ_zero) (eqv_refl _))) ?_
  exact CE.eqv [Wc] (e1 := .add (.const 0) (.mul (.const 0) (.var 0))) (e2 := .const 0)
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_one : Eqv (ofW 1) (ofR (R.ofQ 1)) := by
  unfold ofW
  refine eqv_trans (add_respects ofZ_one (mul_respects (eqv_symm ofZ_zero) (eqv_refl _))) ?_
  exact CE.eqv [Wc] (e1 := .add (.const 1) (.mul (.const 0) (.var 0))) (e2 := .const 1)
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_intCast (n : ℤ) : Eqv (ofW (n : ZW)) (ofZ n) := by
  unfold ofW
  rw [re_intCast, im_intCast]
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_symm ofZ_zero) (eqv_refl _))) ?_
  exact CE.eqv [ofZ n, Wc] (e1 := .add (.var 0) (.mul (.const 0) (.var 1))) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_eq {z w : ZW} (h : z = w) : Eqv (ofW z) (ofW w) := by rw [h]; exact eqv_refl _

/-- `3X = (−2 − W)(WX − X)` modulo `W² = −1 − W`. -/
theorem three_alg (X Y : Cx) (hY : Eqv Y (ofR (R.ofQ 0))) (A : Cx)
    (hA : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * X) (A * Y)) : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * X) (ofR (R.ofQ 0)) :=
  eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) hY) (mul_zero_eqv _))

theorem three_W (X : Cx) : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * X)
    ((ofZ 2 * X + -(Wc * X)) + -((Wc * Wc) * X)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_symm Wc_sq) (eqv_refl _))))
  exact CE.eqv [X, Wc] (e1 := .mul (.const (ofInt ((2 + 1 : ℕ) : ℤ))) (.var 0))
    (e2 := .add (.add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.mul (.var 1) (.var 0))))
      (.neg (.mul (.add (.neg (.const 1)) (.neg (.var 1))) (.var 0))))
    (fun v => by cering2) (fun v => by cering2)

/-- `ω X ≈ X` or `ω² X ≈ X` forces `X ≈ 0` (`(ω − 1)(ω² − 1) = 3`). -/
theorem fixW_zero {X : Cx} {u : ZW} (hu : u = uW 2 ∨ u = uW 4) (h : Eqv (ofW u * X) X) :
    Eqv X (ofR (R.ofQ 0)) := by
  have hW := Wc_sq
  have h3 : Eqv (ofZ ((2 + 1 : ℕ) : ℤ) * X) (ofR (R.ofQ 0)) := by
    rcases hu with rfl | rfl
    · have hw : Eqv (ofW (uW 2) * X) (Wc * X) := mul_respects (by
        show Eqv (ofZ 0 + ofZ 1 * Wc) Wc
        refine eqv_trans (add_respects (eqv_symm ofZ_zero) (mul_respects ofZ_one (eqv_refl _))) ?_
        exact CE.eqv [Wc] (e1 := .add (.const 0) (.mul (.const 1) (.var 0))) (e2 := .var 0)
          (fun v => by cering2) (fun v => by cering2)) (eqv_refl _)
      have hz : Eqv (Wc * X + -X) (ofR (R.ofQ 0)) := eqv_trans (add_respects (eqv_trans (eqv_symm hw) h)
        (eqv_refl _)) (CE.eqv [X] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
          (fun v => by cering2) (fun v => by cering2))
      refine three_alg X _ hz (-ofZ 2 + -Wc) (eqv_trans (three_W X) ?_)
      exact CE.eqv [X, Wc]
        (e1 := .add (.add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.mul (.var 1) (.var 0)))) (.neg (.mul (.mul (.var 1) (.var 1)) (.var 0))))
        (e2 := .mul (.add (.neg (.const (ofInt 2))) (.neg (.var 1))) (.add (.mul (.var 1) (.var 0)) (.neg (.var 0))))
        (fun v => by cering2) (fun v => by cering2)
    · have hw : Eqv (ofW (uW 4) * X) ((-ofR (R.ofQ 1) + -Wc) * X) := mul_respects (by
        show Eqv (ofZ (-1) + ofZ (-1) * Wc) (-ofR (R.ofQ 1) + -Wc)
        refine eqv_trans (add_respects (ofZ_negE 1) (mul_respects (ofZ_negE 1) (eqv_refl _))) ?_
        refine eqv_trans (add_respects (neg_respects ofZ_one) (mul_respects (neg_respects ofZ_one) (eqv_refl _))) ?_
        exact CE.eqv [Wc] (e1 := .add (.neg (.const 1)) (.mul (.neg (.const 1)) (.var 0)))
          (e2 := .add (.neg (.const 1)) (.neg (.var 0))) (fun v => by cering2) (fun v => by cering2)) (eqv_refl _)
      have hz : Eqv ((-ofR (R.ofQ 1) + -Wc) * X + -X) (ofR (R.ofQ 0)) :=
        eqv_trans (add_respects (eqv_trans (eqv_symm hw) h) (eqv_refl _))
          (CE.eqv [X] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
            (fun v => by cering2) (fun v => by cering2))
      refine three_alg X _ hz (Wc + -ofR (R.ofQ 1)) (eqv_trans (three_W X) ?_)
      exact CE.eqv [X, Wc]
        (e1 := .add (.add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.mul (.var 1) (.var 0)))) (.neg (.mul (.mul (.var 1) (.var 1)) (.var 0))))
        (e2 := .mul (.add (.var 1) (.neg (.const 1))) (.add (.mul (.add (.neg (.const 1)) (.neg (.var 1))) (.var 0)) (.neg (.var 0))))
        (fun v => by cering2) (fun v => by cering2)
  exact nat_cancel 2 h3

/-! ## 2. Box sums over `ℤ[ω]/q` -/

/-- `z mod q`, coordinatewise. -/
abbrev mdW (q : ℕ) (z : ZW) : ZW := ⟨(mdP q z.re : ℤ), (mdP q z.im : ℤ)⟩

theorem mdW_dvd {q : ℕ} (hq : 0 < q) (z : ZW) : WDvd q (mdW q z - z) :=
  wdvd_iff.mpr ⟨by rw [ZW.re_sub]; exact md_dvd hq z.re, by rw [ZW.im_sub]; exact md_dvd hq z.im⟩

theorem mdW_eq {q : ℕ} {x y : ℕ} (hx : x < q) (hy : y < q) {z : ZW} (h : WDvd q (z - ⟨x, y⟩)) :
    mdW q z = ⟨x, y⟩ := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  rw [ZW.re_sub] at h1; rw [ZW.im_sub] at h2
  exact ZW.ext (by show ((mdP q z.re : ℕ) : ℤ) = x; rw [md_eq hx h1])
    (by show ((mdP q z.im : ℕ) : ℤ) = y; rw [md_eq hy h2])

theorem wdvd_neg {l : ℤ} {z : ZW} (h : WDvd l z) : WDvd l (-z) := by
  obtain ⟨w, hw⟩ := h; exact ⟨-w, by rw [hw]; ring⟩

theorem wdvd_mul_right' {l : ℤ} {z : ZW} (c : ZW) (h : WDvd l z) : WDvd l (z * c) := by
  rw [_root_.mul_comm]; exact wdvd_mul_left c h

theorem wdvd_zero (l : ℤ) : WDvd l 0 := ⟨0, by ring⟩

/-- `Σ_{x,y<q} G(x + yω)`. -/
abbrev bsumW (q : ℕ) (G : ZW → Cx) : Cx := bsum q (fun x y => G ⟨x, y⟩)

theorem mul_md_inv {q : ℕ} (hq : 0 < q) {a b : ZW} (hab : WDvd q (a * b - 1)) (x y : ℕ) (hx : x < q)
    (hy : y < q) :
    mdP q (a * ⟨((mdP q (b * ⟨(x : ℤ), (y : ℤ)⟩).re : ℕ) : ℤ), ((mdP q (b * ⟨(x : ℤ), (y : ℤ)⟩).im : ℕ) : ℤ)⟩).re = x ∧
    mdP q (a * ⟨((mdP q (b * ⟨(x : ℤ), (y : ℤ)⟩).re : ℕ) : ℤ), ((mdP q (b * ⟨(x : ℤ), (y : ℤ)⟩).im : ℕ) : ℤ)⟩).im = y := by
  have e : mdW q (a * mdW q (b * ⟨x, y⟩)) = ⟨x, y⟩ := by
    refine mdW_eq hx hy ?_
    have e : a * mdW q (b * ⟨x, y⟩) - ⟨x, y⟩ = a * (mdW q (b * ⟨x, y⟩) - b * ⟨x, y⟩) +
        (a * b - 1) * ⟨x, y⟩ := by ring
    rw [e]
    exact wdvd_add (wdvd_mul_left _ (mdW_dvd hq _)) (wdvd_mul_right' _ hab)
  have e1 := congrArg ZW.re e
  have e2 := congrArg ZW.im e
  exact ⟨Int.natCast_inj.mp e1, Int.natCast_inj.mp e2⟩

/-- **Multiplication by a unit mod `q` permutes the box.** -/
theorem bsumW_mul {q : ℕ} (hq : 0 < q) (G : ZW → Cx) {μ ν : ZW} (h : WDvd q (μ * ν - 1)) :
    Eqv (bsumW q (fun β => G (mdW q (μ * β)))) (bsumW q G) := by
  have h' : WDvd q (ν * μ - 1) := by rw [_root_.mul_comm]; exact h
  have hP := bsum_perm q (fun (a b : ℕ) => G ⟨(a : ℤ), (b : ℤ)⟩)
    (fun (x y : ℕ) => mdP q (μ * ⟨(x : ℤ), (y : ℤ)⟩).re) (fun (x y : ℕ) => mdP q (μ * ⟨(x : ℤ), (y : ℤ)⟩).im)
    (fun (x y : ℕ) => mdP q (ν * ⟨(x : ℤ), (y : ℤ)⟩).re) (fun (x y : ℕ) => mdP q (ν * ⟨(x : ℤ), (y : ℤ)⟩).im)
    (fun x y _ _ => ⟨md_lt hq _, md_lt hq _⟩) (fun x y _ _ => ⟨md_lt hq _, md_lt hq _⟩)
    (fun x y hx hy => by have := mul_md_inv hq h' x y hx hy; beta_reduce; exact this)
    (fun x y hx hy => by have := mul_md_inv hq h x y hx hy; beta_reduce; exact this)
  exact hP

/-! ## 3. The transform -/

/-- `e(z₂/q)`, `q = P + 1`. -/
def phW (P : ℕ) (z : ZW) : Cx := eQ P (mdP (P + 1) z.im)

theorem phW_congr {P : ℕ} {z z' : ZW} (h : ((P + 1 : ℕ) : ℤ) ∣ z.im - z'.im) : Eqv (phW P z) (phW P z') := by
  unfold phW
  have hq : 0 < P + 1 := Nat.succ_pos P
  rw [md_eq (md_lt hq z'.im) (show ((P + 1 : ℕ) : ℤ) ∣ z.im - ((mdP (P + 1) z'.im : ℕ) : ℤ) by
    obtain ⟨u, hu⟩ := md_dvd hq z'.im
    obtain ⟨c, hc⟩ := h
    exact ⟨c - u, by linear_combination hc - hu⟩)]
  exact eqv_refl _

/-- **`L(γ) = Σ_{x,y<q} λ(x + yω) e((βγ)₂/q)`**. -/
def dftW (P : ℕ) (lam : ZW → ZW) (g : ZW) : Cx :=
  bsumW (P + 1) (fun β => ofW (lam β) * phW P (β * g))

/-- The hypotheses on a character `λ` of `(ℤ[ω]/q)ˣ` extended by zero. -/
structure LocW (q : ℕ) (lam : ZW → ZW) : Prop where
  cong : ∀ z z' : ZW, WDvd q (z - z') → lam z = lam z'
  mul : ∀ z w : ZW, lam (z * w) = lam z * lam w
  one : lam 1 = 1
  unit : ∀ z : ZW, lam z = 0 ∨ ∃ k, k < 6 ∧ lam z = uW k
  inv : ∀ z : ZW, lam z ≠ 0 → ∃ w : ZW, WDvd q (z * w - 1)
  wit : ∀ g : ZW, lam g = 0 → ∃ ν w : ZW, WDvd q (ν * w - 1) ∧ WDvd q ((ν - 1) * g) ∧
    (lam ν = uW 2 ∨ lam ν = uW 4)

theorem uW_ne_zero : ∀ k, k < 6 → uW k ≠ 0 := by decide +kernel

section Loc

variable {P : ℕ} {lam : ZW → ZW} (H : LocW (P + 1) lam)
include H

theorem dftW_congr {g g' : ZW} (h : WDvd (P + 1 : ℕ) (g - g')) : Eqv (dftW P lam g) (dftW P lam g') :=
  bsum_respects fun x _ y _ => mul_respects (eqv_refl _) (phW_congr (by
    have := wdvd_mul_left (⟨x, y⟩ : ZW) h
    rw [mul_sub] at this
    obtain ⟨_, h2⟩ := wdvd_iff.mp this
    rwa [ZW.im_sub] at h2))

/-- **The substitution `β ↦ μβ`**: `L(γ) = λ(μ) L(μγ)` for a unit `μ` mod `q`. -/
theorem dftW_sub {μ ν : ZW} (h : WDvd (P + 1 : ℕ) (μ * ν - 1)) (g : ZW) :
    Eqv (dftW P lam g) (ofW (lam μ) * dftW P lam (μ * g)) := by
  have hq : 0 < P + 1 := Nat.succ_pos P
  refine eqv_trans (eqv_symm (bsumW_mul hq (fun β => ofW (lam β) * phW P (β * g)) h)) (eqv_trans ?_ (bsum_smul _ _ _))
  refine bsum_respects fun x _ y _ => ?_
  have hd := mdW_dvd hq (μ * ⟨x, y⟩)
  have hl : lam (mdW (P + 1) (μ * ⟨x, y⟩)) = lam μ * lam ⟨x, y⟩ := by
    rw [H.cong _ (μ * ⟨x, y⟩) hd, H.mul]
  beta_reduce
  rw [hl]
  refine eqv_trans (mul_respects (ofW_mul _ _) (phW_congr ?_)) (Cx.mul_assoc _ _ _)
  have := wdvd_mul_right' g hd
  rw [sub_mul] at this
  obtain ⟨_, h2⟩ := wdvd_iff.mp this
  rw [ZW.im_sub] at h2
  rwa [show (⟨x, y⟩ : ZW) * (μ * g) = μ * ⟨x, y⟩ * g by ring]

theorem lam_inv {g w : ZW} (hw : WDvd (P + 1 : ℕ) (g * w - 1)) {k : ℕ} (hk : k < 6) (hg : lam g = uW k) :
    lam w = cjW (lam g) := by
  have e : lam g * lam w = 1 := by rw [← H.mul, H.cong _ 1 hw, H.one]
  rw [hg] at e ⊢
  have e2 : cjW (uW k) * (uW k * lam w) = cjW (uW k) := by rw [e, _root_.mul_one]
  rwa [← _root_.mul_assoc, _root_.mul_comm (cjW (uW k)), uW_inv_fin k hk, _root_.one_mul] at e2

/-- **`L(γ) = conj λ(γ) · L(1)`** for every `γ`. -/
theorem dftW_eq (g : ZW) : Eqv (dftW P lam g) (ofW (cjW (lam g)) * dftW P lam 1) := by
  rcases H.unit g with h0 | ⟨k, hk, hg⟩
  · obtain ⟨ν, w, hνw, hνg, hν⟩ := H.wit g h0
    have hs := dftW_sub H hνw g
    have hc : Eqv (dftW P lam (ν * g)) (dftW P lam g) := dftW_congr H (by
      rw [show ν * g - g = (ν - 1) * g by ring]; exact hνg)
    have hz : Eqv (dftW P lam g) (ofR (R.ofQ 0)) :=
      fixW_zero hν (eqv_symm (eqv_trans hs (mul_respects (eqv_refl _) hc)))
    rw [h0, show cjW 0 = 0 from rfl]
    exact eqv_trans hz (eqv_symm (eqv_trans (mul_respects ofW_zero (eqv_refl _)) (zero_mul_eqv _)))
  · have hne : lam g ≠ 0 := by rw [hg]; intro h; exact uW_ne_zero k hk h
    obtain ⟨w, hw⟩ := H.inv g hne
    have hw' : WDvd (P + 1 : ℕ) (w * g - 1) := by rw [_root_.mul_comm]; exact hw
    refine eqv_trans (dftW_sub H hw' g) (mul_respects (ofW_eq (lam_inv H hw hk hg)) (dftW_congr H hw'))

end Loc

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.ofW_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.ofW_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.bsumW_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.bsumW_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_eq
