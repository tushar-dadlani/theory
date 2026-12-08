import TDLean.Millennium.BSDAdelThree2

/-!
# Adelic-lite layer over `ℤ[ω]`, place 3, III: the nine local box data, choice-free

For each class `(c, b)` (`c, b < 3`) of `BSDAdelThree1.lam3c` a box datum (`BoxD`) on the conductor box:

| class `(c, b)` | `q` | `κ`   | `f`   | `W`   | `W / f̄` | conductor exponent at `√−3` |
|----------------|-----|-------|-------|-------|---------|------------------------------|
| `(0, 0)`       | `3` | `1`   | `3`   | `3`   | `+1`    | 2                            |
| `(1, 0)`       | `3` | `1`   | `3`   | `−3`  | `−1`    | 2                            |
| `(2, 0)`       | `3` | `√−3` | `−√−3`| `−√−3`| `−1`    | 1                            |
| `(c, 1)`       | `9` | `1`   | `9`   | `−9`  | `−1`    | 4                            |
| `(c, 2)`       | `9` | `1`   | `9`   | `9`   | `+1`    | 4                            |

(`√−3 = kapW = 1 + 2ω`, `f̄ = cjW f`). Each identity `L_q(λ, κγ) = N(κ) conj λ(γ) W` (and `L_q(λ, γ) = 0` for
`κ ∤ γ`) is checked by `decide +kernel` over all residues `γ mod q` (81 for `q = 9`, through the `ζ₉`-free
form `X₀ + X₁ζ + X₂ζ²` of `BSDAdelThree2` with `X₁ = X₂ = 0`), and lifted to all `γ` by periodicity.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt bsum_smul)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option Elab.async false

/-! ## 1. Kernel tables -/

/-- The `q = 9` table condition at one residue. -/
abbrev ok9 (lam : ZW → ZW) (W : ZW) (g : ZW) : Prop :=
  X9 lam g 1 = 0 ∧ X9 lam g 2 = 0 ∧ X9 lam g 0 = cjW (lam g) * W

/-- The `q = 3`, `κ = 1` table condition at one residue. -/
abbrev ok3 (lam : ZW → ZW) (W : ZW) (g : ZW) : Prop := Y3 lam g = cjW (lam g) * W

set_option maxRecDepth 100000 in
theorem tab01 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 0 1) ((-9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem tab11 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 1 1) ((-9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem tab21 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 2 1) ((-9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem tab02 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 0 2) ((9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem tab12 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 1 2) ((9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem tab22 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c 2 2) ((9 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel

theorem tab00 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → ok3 (lam3c 0 0) ((3 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel
theorem tab10 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → ok3 (lam3c 1 0) ((-3 : ℤ) : ZW) ⟨(x : ℤ), (y : ℤ)⟩ := by decide +kernel

/-- `κ = √−3`: `Y₃(λ, κγ) = 3 conj λ(γ) · (−√−3)`. -/
theorem tab20 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 →
    Y3 (lam3c 2 0) (kapW * ⟨(x : ℤ), (y : ℤ)⟩) = ((3 : ℤ) : ZW) * (cjW (lam3c 2 0 ⟨(x : ℤ), (y : ℤ)⟩) * -kapW) := by
  decide +kernel

/-- `κ = √−3`: `Y₃(λ, γ) = 0` off `κO`. -/
theorem tab20off : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → (x + y) % 3 ≠ 0 → Y3 (lam3c 2 0) ⟨(x : ℤ), (y : ℤ)⟩ = 0 := by
  decide +kernel

/-! ## 2. Reduction to residues -/

theorem wdvd_md (q : ℕ) (hq : 0 < q) (g : ZW) : WDvd q (g - mdW q g) := by
  have h := wdvd_neg (mdW_dvd hq g)
  rwa [neg_sub] at h

theorem ofZ1_mul (X : Cx) : Eqv (ofZ (nW 1) * X) X := by
  rw [show nW 1 = 1 by decide]
  exact eqv_trans (mul_respects ofZ_one (eqv_refl _))
    (CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering2) (fun v => by cering2))

/-- The `q = 9` box identity from the table. -/
theorem onK9 {c b : ℕ} {W : ZW} (hT : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c c b) W ⟨(x : ℤ), (y : ℤ)⟩) (g : ZW) :
    Eqv (dftW 8 (lam3c c b) g) (ofW (cjW (lam3c c b g) * W)) := by
  refine eqv_trans (dftW_congrG 8 _ (g' := mdW 9 g) (wdvd_md 9 (by decide) g)) ?_
  obtain ⟨h1, h2, h0⟩ := hT _ (md_lt (show 0 < 9 by decide) g.re) _ (md_lt (show 0 < 9 by decide) g.im)
  refine eqv_trans (dft9_of _ _ h1 h2) (ofW_eq ?_)
  rw [h0, lam3c_congr9 c b (wdvd_md 9 (by decide) g)]

theorem onK3 {c : ℕ} {W : ZW} (hT : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → ok3 (lam3c c 0) W ⟨(x : ℤ), (y : ℤ)⟩) (g : ZW) :
    Eqv (dftW 2 (lam3c c 0) g) (ofW (cjW (lam3c c 0 g) * W)) := by
  refine eqv_trans (dftW_congrG 2 _ (g' := mdW 3 g) (wdvd_md 3 (by decide) g)) ?_
  refine eqv_trans (dft3_eq _ _) (ofW_eq ?_)
  rw [hT _ (md_lt (show 0 < 3 by decide) g.re) _ (md_lt (show 0 < 3 by decide) g.im), lam3c_congr3 c (wdvd_md 3 (by decide) g)]

theorem onKK (g : ZW) :
    Eqv (dftW 2 (lam3c 2 0) (kapW * g)) (ofZ (nW kapW) * ofW (cjW (lam3c 2 0 g) * -kapW)) := by
  have hd : WDvd ((2 + 1 : ℕ) : ℤ) (kapW * g - kapW * mdW 3 g) := by
    rw [← mul_sub]; exact wdvd_mul_left kapW (wdvd_md 3 (by decide) g)
  refine eqv_trans (dftW_congrG 2 _ hd) ?_
  refine eqv_trans (dft3_eq _ _) ?_
  rw [tab20 _ (md_lt (show 0 < 3 by decide) g.re) _ (md_lt (show 0 < 3 by decide) g.im), lam3c_congr3 2 (wdvd_md 3 (by decide) g),
    show nW kapW = 3 by decide]
  exact eqv_trans (ofW_mul _ _) (mul_respects (ofW_intCast 3) (eqv_refl _))

/-- `3 ∣ Re γ + Im γ ⇒ √−3 ∣ γ`. -/
theorem kdv_kapW {g : ZW} {k : ℤ} (hk : g.re + g.im = 3 * k) : KDv kapW g :=
  ⟨⟨2 * k - g.re, k - g.re⟩, ZW.ext (by rw [re_mul]; show g.re = 1 * (2 * k - g.re) - 2 * (k - g.re); ring)
    (by rw [im_mul]; show g.im = 1 * (k - g.re) + 2 * (2 * k - g.re) - 2 * (k - g.re); linear_combination hk)⟩

theorem res_sum3 {a b : ℤ} {x y : ℕ} (hx : (3 : ℤ) ∣ (x : ℤ) - a) (hy : (3 : ℤ) ∣ (y : ℤ) - b)
    (h : (x + y) % 3 = 0) : a + b = 3 * ((a + b) / 3) := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  omega

theorem offKK (g : ZW) (hg : ¬ KDv kapW g) : Eqv (dftW 2 (lam3c 2 0) g) (ofR (R.ofQ 0)) := by
  refine eqv_trans (dftW_congrG 2 _ (g' := mdW 3 g) (wdvd_md 3 (by decide) g)) ?_
  refine eqv_trans (dft3_eq _ _) ?_
  rw [tab20off _ (md_lt (show 0 < 3 by decide) g.re) _ (md_lt (show 0 < 3 by decide) g.im) (fun h =>
    hg (kdv_kapW (res_sum3 (md_dvd (by decide) g.re) (md_dvd (by decide) g.im) h)))]
  exact ofW_zero

/-! ## 3. The nine boxes -/

/-- `q = 9`, `κ = 1`. -/
def box9 (c b : ℕ) (hc : c < 3) (hb : b < 3) (W : ZW)
    (hT : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ok9 (lam3c c b) W ⟨(x : ℤ), (y : ℤ)⟩) : BoxD where
  q := 9
  κ := 1
  f := ((9 : ℕ) : ZW)
  lam := lam3c c b
  W := W
  hq := by decide
  hκf := _root_.one_mul _
  cong _ _ h := lam3c_congr9 c b h
  mul := lam3c_mul hc hb
  one := lam3c_one c hc b hb
  unit := lam3c_UZ hc hb
  onK g := by rw [_root_.one_mul]; exact eqv_trans (onK9 hT g) (eqv_symm (ofZ1_mul _))
  offK g hg := absurd (kdv_one g) hg

/-- `q = 3`, `κ = 1`. -/
def box3 (c : ℕ) (hc : c < 3) (W : ZW)
    (hT : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 → ok3 (lam3c c 0) W ⟨(x : ℤ), (y : ℤ)⟩) : BoxD where
  q := 3
  κ := 1
  f := ((3 : ℕ) : ZW)
  lam := lam3c c 0
  W := W
  hq := by decide
  hκf := _root_.one_mul _
  cong _ _ h := lam3c_congr3 c h
  mul := lam3c_mul hc (by decide)
  one := lam3c_one c hc 0 (by decide)
  unit := lam3c_UZ hc (by decide)
  onK g := by rw [_root_.one_mul]; exact eqv_trans (onK3 hT g) (eqv_symm (ofZ1_mul _))
  offK g hg := absurd (kdv_one g) hg

/-- `q = 3`, `κ = √−3`, `f = −√−3`, `W = −√−3`. -/
def boxK : BoxD where
  q := 3
  κ := kapW
  f := -kapW
  lam := lam3c 2 0
  W := -kapW
  hq := by decide
  hκf := by decide
  cong _ _ h := lam3c_congr3 2 h
  mul := lam3c_mul (by decide) (by decide)
  one := lam3c_one 2 (by decide) 0 (by decide)
  unit := lam3c_UZ (by decide) (by decide)
  onK := onKK
  offK := offKK

/-- **The local box datum of class `(c, b)`.** -/
def boxC : ℕ → ℕ → BoxD
  | 0, 0 => box3 0 (by decide) ((3 : ℤ) : ZW) tab00
  | 1, 0 => box3 1 (by decide) ((-3 : ℤ) : ZW) tab10
  | 2, 0 => boxK
  | 0, 1 => box9 0 1 (by decide) (by decide) ((-9 : ℤ) : ZW) tab01
  | 1, 1 => box9 1 1 (by decide) (by decide) ((-9 : ℤ) : ZW) tab11
  | 2, 1 => box9 2 1 (by decide) (by decide) ((-9 : ℤ) : ZW) tab21
  | 0, 2 => box9 0 2 (by decide) (by decide) ((9 : ℤ) : ZW) tab02
  | 1, 2 => box9 1 2 (by decide) (by decide) ((9 : ℤ) : ZW) tab12
  | 2, 2 => box9 2 2 (by decide) (by decide) ((9 : ℤ) : ZW) tab22
  | _, _ => unitBox

/-- Exponent of the box `q = 3^e`. -/
def e3c (b : ℕ) : ℕ := if b = 0 then 1 else 2

/-- `κ ≠ 1` exactly for the class `(2, 0)`. -/
def k3cb (c b : ℕ) : Bool := b == 0 && c == 2

def kapC (c b : ℕ) : ZW := if k3cb c b then kapW else 1

def f3C (c b : ℕ) : ZW := if k3cb c b then -kapW else ((3 ^ e3c b : ℕ) : ZW)

/-- The sign `W = s · f̄`. -/
def s3C (c b : ℕ) : ZW := if b = 0 then (if c = 0 then 1 else -1) else if b = 1 then -1 else 1

theorem lt3c {c : ℕ} (h : c < 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases Nat.lt_or_ge c 1 with h1 | h1
  · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge c 2 with h2 | h2
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

/-- **The class data.** -/
theorem boxC_spec {c b : ℕ} (hc : c < 3) (hb : b < 3) :
    (boxC c b).lam = lam3c c b ∧ (boxC c b).q = 3 ^ e3c b ∧ (boxC c b).κ = kapC c b ∧
      (boxC c b).f = f3C c b ∧ (boxC c b).W = s3C c b * cjW (f3C c b) := by
  rcases lt3c hc with rfl | rfl | rfl <;> rcases lt3c hb with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, by decide, by decide⟩

theorem s3C_UZ (c b : ℕ) : UZ (s3C c b) ∧ s3C c b ≠ 0 := by
  unfold s3C
  by_cases h0 : b = 0
  · rw [if_pos h0]
    by_cases h1 : c = 0
    · rw [if_pos h1]; exact ⟨uz_one, by decide⟩
    · rw [if_neg h1]; exact ⟨Or.inr ⟨3, by decide, rfl⟩, by decide⟩
  · rw [if_neg h0]
    by_cases h1 : b = 1
    · rw [if_pos h1]; exact ⟨Or.inr ⟨3, by decide, rfl⟩, by decide⟩
    · rw [if_neg h1]; exact ⟨uz_one, by decide⟩

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.boxC_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.boxC_spec

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.boxC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.boxC
