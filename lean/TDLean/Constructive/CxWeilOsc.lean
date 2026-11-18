/-
  TDLean.Constructive.CxWeilOsc -- **W962: oscillatory extension atoms for the dual certificate** (move 11,
  checker generation 3).

  The extension atoms of W938 (`Cx.WbX`) have kernel centres `i·py` on the imaginary axis; their Fourier side is
  `e^{−β(|u|−2a)}` on `|u| ≥ 2a`. Here the centres get a real part: an **oscillatory pair** (`Cx.WbY`) is
  `c·i·e^{2iax}·(1/(x − (ω + i·py)) + 1/(x − (−ω + i·py)))`, `py ≤ −1/(E+1)`, whose Fourier side is
  `∝ e^{−β(|u|−2a)} cos(ω(|u|−2a))` on `|u| ≥ 2a`. Each kernel pairs to zero with `H = |f̂|²` by the Paley–Wiener
  vanishing `Cx.pw_zero` (W935, any complex centre below the real axis).

  For `f ∈ PWL a` with sorted knots, `a ≥ 0`, `2a ≤ log 2`, every `K`, every list `L` of `WbX` atoms and every list
  `Y` of `WbY` pairs, with the weight `W₃ = W + Σ_Y` (`Cx.wbWt3`, `W = Cx.wbWt` of W938):
  * **`Cx.wy_int`**: `∫_ℝ H·(pair part) = 0`;
  * **`Cx.wb_main3`**: `Re ∫_ℝ H·W₃ ≤ 2 Re gWArith(H)`;
  * **`Cx.wb_pos3`**: if `Re W₃(x) ≥ ε` for every real `x` then `ε·∫_ℝ H ≤ 2 Re gWArith(H)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFourierB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **An oscillatory pair**: kernel centres `±ω + i·py` with `py ≤ −1/(E+1)`, coefficient `c`. -/
structure WbY where
  om : Q
  py : Q
  E : Nat
  C : Nat
  c : Q
  hpy : Q.Le (invSucc E) (-py)
  hm : Q.Le (invSucc 0) (mq ((E + 1) * (E + 1)) * (py * py))
  hC1 : Q.Le (Q.abs om) (mq C)
  hC1' : Q.Le (Q.abs (-om)) (mq C)
  hC2 : Q.Le (Q.abs py) (mq C)

theorem wy_absp (e : WbY) : R.Le (R.abs (R.ofQ 0 + -R.ofQ e.py)) (R.ofQ (mq e.C)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const 0) (.neg (.const e.py))) (e2 := .neg (.const e.py))
    fun v => by qrc))) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le e.hC2)))

section Main
variable {a : Q} (f : PWL a) (ha : Q.Le 0 a)

/-- One kernel of a pair, `c·i·H(x)e^{2iax}/(x − (px + i·py))`, `px = ±ω`. -/
abbrev wyK (e : WbY) (px : Q) (u : R) : Cx := puF f.spec (a + a) px e.py e.E ⟨u, R.ofQ 0⟩

/-- **The pair atom** `c·i·H(x)e^{2iax}·(1/(x − ω − i·py) + 1/(x + ω − i·py))`. -/
abbrev wyA (e : WbY) (u : R) : Cx := (ofR (R.ofQ e.c) * cI) * (wyK f e e.om u + wyK f e (-e.om) u)

def wyK_loc (e : WbY) (px : Q) (hC : Q.Le (Q.abs px) (mq e.C)) : (ω : Nat → Nat → Nat) ×' LocUC (wyK f e px) ω :=
  pu_L0_loc f.spec (wb_hb ha) (px := px) (fun z h _ => pu_farL e.hpy z h) hC (wy_absp e)

include ha in
theorem wyK_dec (e : WbY) (px : Q) : TDecay (wyK f e px) (f.spec.CH * 2 * (2 * (e.E + 1))) :=
  pu_L0_dec f.spec (wb_hb ha) (px := px) (fun z h _ => pu_farL e.hpy z h)

include ha in
theorem wyK_int (e : WbY) (px : Q) (hC : Q.Le (Q.abs px) (mq e.C)) :
    Eqv (LInt (wyK f e px) (wyK_loc f ha e px hC).2 (wyK_dec f ha e px)) (ofR (R.ofQ 0)) :=
  pw_zero f.spec (wb_hb ha) f.freq e.hpy hC e.hC2 _ _

def wyA_loc (e : WbY) : (ω : Nat → Nat → Nat) ×' LocUC (wyA f e) ω :=
  ⟨_, locuc_cmul _ (locuc_add (wyK_loc f ha e e.om e.hC1).2 (wyK_loc f ha e (-e.om) e.hC1').2)⟩

def wyA_dec (e : WbY) : (D : Nat) ×' TDecay (wyA f e) D :=
  ⟨_, tdecay_cmul' _ (tdecay_add' (wyK_dec f ha e e.om) (wyK_dec f ha e (-e.om)))⟩

include ha in
theorem wyA_int (e : WbY) : Eqv (LInt (wyA f e) (wyA_loc f ha e).2 (wyA_dec f ha e).2) (ofR (R.ofQ 0)) := by
  have U1 := (wyK_loc f ha e e.om e.hC1).2
  have U2 := (wyK_loc f ha e (-e.om) e.hC1').2
  have D1 := wyK_dec f ha e e.om
  have D2 := wyK_dec f ha e (-e.om)
  refine eqv_trans (LInt_cmul _ (locuc_add U1 U2) (tdecay_add' D1 D2) _ _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (LInt_add' U1 D1 U2 D2 _ _) (add_respects (wyK_int f ha e e.om e.hC1) (wyK_int f ha e (-e.om) e.hC1')))) ?_)
  exact CE.eqv [] (e1 := .mul (.mul (.const e.c) .ci) (.add (.const 0) (.const 0))) (e2 := .const 0)
    (fun v => by pwcer) (fun v => by pwcer)

/-- `Σ` of the pair atoms (`0·H` for the empty list). -/
def wyS : List WbY → R → Cx
  | [] => fun u => ofR (R.ofQ 0) * psP f.spec.adm 0 u
  | e :: Y => fun u => wyA f e u + wyS Y u

def wyS_loc : (Y : List WbY) → (ω : Nat → Nat → Nat) ×' LocUC (wyS f Y) ω
  | [] => ⟨_, locuc_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2⟩
  | e :: Y => ⟨_, locuc_add (wyA_loc f ha e).2 (wyS_loc Y).2⟩

def wyS_dec : (Y : List WbY) → (D : Nat) ×' TDecay (wyS f Y) D
  | [] => ⟨_, tdecay_cmul' _ (psP_dec f.spec.adm 0 ps_abs0)⟩
  | e :: Y => ⟨_, tdecay_add' (wyA_dec f ha e).2 (wyS_dec Y).2⟩

/-- **The pairs integrate to zero against `H`.** -/
theorem wy_int : ∀ Y : List WbY, Eqv (LInt (wyS f Y) (wyS_loc f ha Y).2 (wyS_dec f ha Y).2) (ofR (R.ofQ 0))
  | [] => eqv_trans (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) _ _)
      (CE.eqv [wfI0 f] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer))
  | e :: Y => eqv_trans (LInt_add' (wyA_loc f ha e).2 (wyA_dec f ha e).2 (wyS_loc f ha Y).2 (wyS_dec f ha Y).2 _ _)
      (eqv_trans (add_respects (wyA_int f ha e) (wy_int Y)) (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
        (fun v => by pwcer) (fun v => by pwcer)))

/-- **The integrand of generation 3**: `H·W₃ = H·W + Σ_Y`. -/
abbrev wbF3 (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : Cx := wbF f K L u + wyS f Y u

def wbF3_loc (K : Nat) (L : List WbX) (Y : List WbY) : (ω : Nat → Nat → Nat) ×' LocUC (wbF3 f K L Y) ω :=
  ⟨_, locuc_add (wbF_loc f ha K L).2 (wyS_loc f ha Y).2⟩

def wbF3_dec (K : Nat) (L : List WbX) (Y : List WbY) : (D : Nat) ×' TDecay (wbF3 f K L Y) D :=
  ⟨_, tdecay_add' (wbF_dec f ha K L).2 (wyS_dec f ha Y).2⟩

include ha in
theorem wbF3_int (K : Nat) (L : List WbX) (Y : List WbY) :
    Eqv (LInt (wbF3 f K L Y) (wbF3_loc f ha K L Y).2 (wbF3_dec f ha K L Y).2)
      (LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2) :=
  eqv_trans (LInt_add' (wbF_loc f ha K L).2 (wbF_dec f ha K L).2 (wyS_loc f ha Y).2 (wyS_dec f ha Y).2 _ _)
    (eqv_trans (add_respects (eqv_refl _) (wy_int f ha Y))
      (CE.eqv [LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        (fun v => by pwcer) (fun v => by pwcer)))

include ha in
/-- **`Re ∫_ℝ H·W₃ ≤ 2 Re gWArith(H)`.** -/
theorem wb_main3 (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb : R.Le (R.ofQ (a + a)) (R.lnat 1)) (K : Nat) (L : List WbX)
    (Y : List WbY) :
    R.Le (LInt (wbF3 f K L Y) (wbF3_loc f ha K L Y).2 (wbF3_dec f ha K L Y).2).re
      (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) :=
  R.le_trans (R.le_of_eqv (wbF3_int f ha K L Y).1) (wb_main f ha hpos hb K L)

end Main

/-! ### The weight -/

/-- The pair part of the weight. -/
def wtY (a : Q) : List WbY → R → Cx
  | [] => fun _ => ofR (R.ofQ 0)
  | e :: Y => fun u => (ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ *
      (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩)) + wtY a Y u

/-- **The weight of generation 3** `W₃ = W + Σ_Y`. -/
abbrev wbWt3 (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : Cx := wbWt a K L u + wtY a Y u

section Pos
variable {a : Q} (f : PWL a) (ha : Q.Le 0 a)

theorem wtY_pt (u : R) : ∀ Y : List WbY, Eqv (wyS f Y u) (psP f.spec.adm 0 u * wtY a Y u)
  | [] => CE.eqv [psP f.spec.adm 0 u] (e1 := .mul (.const 0) (.var 0)) (e2 := .mul (.var 0) (.const 0))
      (fun v => by pwcer) (fun v => by pwcer)
  | e :: Y => by
    show Eqv (wyA f e u + wyS f Y u) (psP f.spec.adm 0 u * ((ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ *
      (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩)) + wtY a Y u))
    refine eqv_trans (add_respects (eqv_refl _) (wtY_pt u Y)) ?_
    exact CE.eqv [psP f.spec.adm 0 u, paE (spFr (a + a)) ⟨u, R.ofQ 0⟩, kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩,
        kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩, wtY a Y u]
      (e1 := .add (.mul (.mul (.const e.c) .ci) (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3))))
        (.mul (.var 0) (.var 4)))
      (e2 := .mul (.var 0) (.add (.mul (.mul (.const e.c) .ci) (.mul (.var 1) (.add (.var 2) (.var 3)))) (.var 4)))
      (fun v => by pwcer) (fun v => by pwcer)

theorem wbF3_pt (K : Nat) (L : List WbX) (Y : List WbY) (u : R) :
    Eqv (wbF3 f K L Y u) (psP f.spec.adm 0 u * wbWt3 a K L Y u) := by
  refine eqv_trans (add_respects (wbF_pt f K L u) (wtY_pt f u Y)) ?_
  exact CE.eqv [psP f.spec.adm 0 u, wbWt a K L u, wtY a Y u] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by pwcer) (fun v => by pwcer)

theorem wb_hpt3 (K : Nat) (L : List WbX) (Y : List WbY) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wbWt3 a K L Y u).re) (u : R) :
    R.Le (R.ofQ 0) (wbF3 f K L Y u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re := by
  have p := wbF3_pt f K L Y u
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have r : R.Eqv (wbF3 f K L Y u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re
      ((psP f.spec.adm 0 u).re * (wbWt3 a K L Y u).re + R.ofQ (-ε) * (psP f.spec.adm 0 u).re) :=
    R.add_respects (R.eqv_trans p.1 (hre _)) (RE.eqv [(psP f.spec.adm 0 u).re, (psP f.spec.adm 0 u).im]
      (e1 := .add (.mul (.const (-ε)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .mul (.const (-ε)) (.var 0)) fun v => by qrc)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  have hw := hW u
  generalize (psP f.spec.adm 0 u).re = h at h0 ⊢
  generalize (wbWt3 a K L Y u).re = w at hw ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const ε) (.neg (.const ε)))
    fun v => by qrc)) (R.add_le_add hw (R.le_refl _)))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, w] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const ε))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const (-ε)) (.var 0))) fun v => by qrc

include ha in
/-- **Weil positivity from a pointwise inequality, generation 3**: `Re W₃ ≥ ε` on `ℝ` ⇒
`2 Re gWArith(|f̂|²) ≥ ε·∫_ℝ |f̂|²`. -/
theorem wb_pos3 (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb : R.Le (R.ofQ (a + a)) (R.lnat 1)) (K : Nat) (L : List WbX)
    (Y : List WbY) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wbWt3 a K L Y u).re) :
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have p3 := wb_int_gen f (wbF3_loc f ha K L Y).2 (wbF3_dec f ha K L Y).2 ε (wb_hpt3 f K L Y ε hW)
  have m := wb_main3 f ha hpos hb K L Y
  generalize (LInt (wbF3 f K L Y) (wbF3_loc f ha K L Y).2 (wbF3_dec f ha K L Y).2).re = x at p3 m
  generalize (wfI0 f).re = I at p3 ⊢
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .mul (.const ε) (.var 0))
    (e2 := .add (.const 0) (.mul (.const ε) (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p3 (R.le_refl _))
      (R.le_of_eqv (RE.eqv [x, I] (e1 := .add (.add (.var 0) (.mul (.const (-ε)) (.var 1))) (.mul (.const ε) (.var 1)))
        (e2 := .var 0) fun v => by qrc)))) m

end Pos

end Cx

end TDLean.Constructive
