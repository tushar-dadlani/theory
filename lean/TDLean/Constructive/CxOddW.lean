/-
  TDLean.Constructive.CxOddW -- **W1143: Weil positivity on the mean-zero class from a pointwise inequality with the
  free atom `−sin(2au)/u`** (move 16, H2 option A).

  For `f ∈ PWL a` with sorted knots, `∫ f = 0` (`Cx.PWL.MZ`) and `2a ≤ log 3` (only the prime power `2` in the window):
  **`Cx.wb_posZ`**: if `Re W₃(u) − wpK·cos(u log 2) + c₀·(−sin(2au)/u) ≥ ε` for every real `u` (with `c₀ ∈ ℚ` of either sign,
  `Cx.ozR`), then `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith(|f̂|²)`. The new term integrates to `0` against `|f̂|²` (W1142), so the
  generation-3/4 dual form (W962, W981) gains one free coefficient on this class.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddSinc
import TDLean.Constructive.CxWeilPrimeW

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Main
variable {a : Q} (f : PWL a) (hz : f.MZ) (ha : Q.Le 0 a)

/-- The integrand with the prime term and the free atom. -/
abbrev ozF3 (K : Nat) (L : List WbX) (Y : List WbY) (c0 : Q) (u : R) : Cx := wpF3 f K L Y u + ozF f.spec.L a c0 u

def ozF3_loc (K : Nat) (L : List WbX) (Y : List WbY) (c0 : Q) : (ω : Nat → Nat → Nat) ×' LocUC (ozF3 f K L Y c0) ω :=
  ⟨_, locuc_add (wpF3_loc f ha K L Y).2 (ozF_loc f c0).2⟩

def ozF3_dec (K : Nat) (L : List WbX) (Y : List WbY) (c0 : Q) : (D : Nat) ×' TDecay (ozF3 f K L Y c0) D :=
  ⟨_, tdecay_add' (wpF3_dec f ha K L Y).2 (ozF_dec f hz ha c0).2⟩

include hz ha in
/-- **`Re ∫_ℝ H·(W₃ − wpK e^{ix log 2} + wsW) ≤ 2 Re gWArith`** for mean-zero `f`, `2a ≤ log 3`. -/
theorem oz_main (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) (K : Nat) (L : List WbX)
    (Y : List WbY) (c0 : Q) :
    R.Le (LInt (ozF3 f K L Y c0) (ozF3_loc f ha K L Y c0).2 (ozF3_dec f hz ha K L Y c0).2).re
      (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have e := (LInt_add' (wpF3_loc f ha K L Y).2 (wpF3_dec f ha K L Y).2 (ozF_loc f c0).2 (ozF_dec f hz ha c0).2
    (ozF3_loc f ha K L Y c0).2 (ozF3_dec f hz ha K L Y c0).2).1
  have z := (ozF_int f hz ha c0).1
  have m := wp_main f ha hpos hb3 K L Y
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add m (R.le_of_eqv z)) (R.le_of_eqv ?_))
  exact RE.eqv [(gWArith f.spec.adm).re] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.const 0))
    (e2 := .mul (.const (qr 2 0)) (.var 0)) fun v => by qrc

end Main

section Pos
variable {a : Q} (f : PWL a) (hz : f.MZ) (ha : Q.Le 0 a)

/-- The weight with the prime term and the free atom. -/
abbrev ozW3 (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (c0 : Q) (u : R) : Cx := wpW a K L Y u + ozW a c0 u

include hz in
theorem oz_pt (K : Nat) (L : List WbX) (Y : List WbY) (c0 : Q) (u : R) :
    Eqv (ozF3 f K L Y c0 u) (psP f.spec.adm 0 u * ozW3 a K L Y c0 u) := by
  refine eqv_trans (add_respects (wp_pt f K L Y u) (ozF_pt f hz c0 u)) ?_
  exact CE.eqv [psP f.spec.adm 0 u, wpW a K L Y u, ozW a c0 u] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by pwcer) (fun v => by pwcer)

include hz in
theorem oz_hpt (K : Nat) (L : List WbX) (Y : List WbY) (c0 ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (ozW3 a K L Y c0 u).re) (u : R) :
    R.Le (R.ofQ 0) (ozF3 f K L Y c0 u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re := by
  have p := oz_pt f hz K L Y c0 u
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have r : R.Eqv (ozF3 f K L Y c0 u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re
      ((psP f.spec.adm 0 u).re * (ozW3 a K L Y c0 u).re + R.ofQ (-ε) * (psP f.spec.adm 0 u).re) :=
    R.add_respects (R.eqv_trans p.1 (hre _)) (RE.eqv [(psP f.spec.adm 0 u).re, (psP f.spec.adm 0 u).im]
      (e1 := .add (.mul (.const (-ε)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .mul (.const (-ε)) (.var 0)) fun v => by qrc)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  have hw := hW u
  generalize (psP f.spec.adm 0 u).re = h at h0 ⊢
  generalize (ozW3 a K L Y c0 u).re = w at hw ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const ε) (.neg (.const ε)))
    fun v => by qrc)) (R.add_le_add hw (R.le_refl _)))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, w] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const ε))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const (-ε)) (.var 0))) fun v => by qrc

include hz ha in
/-- **Weil positivity on the mean-zero class from a pointwise inequality**: for sorted knots, `∫ f = 0` and `2a ≤ log 3`,
`Re W₃(u) − wpK·cos(u log 2) + c₀·(−sin(2au)/u) ≥ ε` on `ℝ` ⇒ `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith(|f̂|²)`. -/
theorem wb_posZ (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) (K : Nat) (L : List WbX)
    (Y : List WbY) (c0 ε : Q)
    (hW : ∀ u : R, R.Le (R.ofQ ε) ((wbWt3 a K L Y u).re + -(wpK * R.cos (R.lnat 1 * u)) + ozR a c0 u)) :
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have hW' : ∀ u : R, R.Le (R.ofQ ε) (ozW3 a K L Y c0 u).re := fun u =>
    R.le_trans (hW u) (R.le_of_eqv (R.eqv_symm (R.add_respects (wp_W_re a K L Y u) (R.eqv_refl _))))
  have p3 := wb_int_gen f (ozF3_loc f ha K L Y c0).2 (ozF3_dec f hz ha K L Y c0).2 ε (oz_hpt f hz K L Y c0 ε hW')
  have m := oz_main f hz ha hpos hb3 K L Y c0
  generalize (LInt (ozF3 f K L Y c0) (ozF3_loc f ha K L Y c0).2 (ozF3_dec f hz ha K L Y c0).2).re = x at p3 m
  generalize (wfI0 f).re = I at p3 ⊢
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .mul (.const ε) (.var 0))
    (e2 := .add (.const 0) (.mul (.const ε) (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p3 (R.le_refl _))
      (R.le_of_eqv (RE.eqv [x, I] (e1 := .add (.add (.var 0) (.mul (.const (-ε)) (.var 1))) (.mul (.const ε) (.var 1)))
        (e2 := .var 0) fun v => by qrc)))) m

end Pos

end Cx

end TDLean.Constructive
