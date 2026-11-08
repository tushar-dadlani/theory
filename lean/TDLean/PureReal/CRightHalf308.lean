/-
  TDLean.PureReal.CRightHalf308 -- **H187: the zero count of `ξ` from the right half of the symmetric contour, with
  no axioms at all** (the parts of `TDLean.Constructive.CxRightHalf` the height-308 chain uses).

  * Reflection between two intervals (`C.side_refl2`): `H(q) = −G(c − q)` on `[a, b]` and `c − [a, b] = [a', b']` give
    `∫ₐᵇ H = −∫_{a'}^{b'} G`;
  * **`∮_{∂r} g = 2(∫_{bottom, Re ≥ 1/4} + ∫_right − ∫_{top, Re ≥ 1/4})`** for `g` odd about `1/4` on a rectangle
    symmetric under `w ↦ 1/2 − w` (`C.rint_right`, with the half sides `C.rBotR`, `C.rTopR`), hence the zero count of
    `ξ` from the right half (`C.xiCount_right`).

  Guards: `TDLean/Audit/PureRealWave227.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiGamma308
import TDLean.PureReal.CXiData308
import TDLean.PureReal.CXiSym308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def rh_algL : CE := .add (.add (.neg (.var 0)) (.var 1)) (.var 2)
def rh_algR : CE := .add (.add (.var 1) (.var 2)) (.neg (.var 0))

theorem rh_alg (T B V : C) : Eqv ((-T + B) + V) ((B + V) + -T) := by
  have e : Eqv (rh_algL.toC [T, B, V]) (rh_algR.toC [T, B, V]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **Reflection between two intervals**: `H(q) = −G(c − q)` on `[a, b]` and `c − [a, b] = [a', b']` give
  `∫ₐᵇ H = −∫_{a'}^{b'} G`. -/
theorem side_refl2 {G H : R → C} {ω ωH : Nat → Nat} {M : Nat} (c : Q)
    (hGU : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (n1 (G x + -G y)) (R.ofQ (invSucc k)))
    (hG : UCI G M ω) (hH : UCI H M ωH) (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y))
    {a b a' b' : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (ha2 : Q.Le (Q.abs a') (qn M)) (hb2 : Q.Le (Q.abs b') (qn M))
    (ea : Q.Eqv (c - b) a') (eb : Q.Eqv (c - a) b')
    (hHG : ∀ q, Q.Le a q → Q.Le q b → Eqv (H (R.ofQ q)) (-(G (R.ofQ c + -R.ofQ q)))) :
    Eqv (intI H hH ha hb) (-(intI G hG ha2 hb2)) := by
  have hGr : UCI (fun u => G (R.ofQ c + -u)) M ω := fun k x y _ _ h => hGU k _ _ (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.abs_respects (RE.eqvQ [R.ofQ c, x, y]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 2)))) (by decide +kernel))) (R.abs_neg_eqv _))) h)
  have ha' : Q.Le (Q.abs (c - b)) (qn M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' ea)) ha2
  have hb' : Q.Le (Q.abs (c - a)) (qn M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eb)) hb2
  have r := intI_refl c hG hGr hGe hab ha hb ha' hb'
  have en := intI_endpoints hG hG hGe ea eb ha' hb' ha2 hb2
  have hn := intI_neg hGr (uci_neg hGr) ha hb
  exact eqv_trans (intI_congr_on hH (uci_neg hGr) ha hb ha hb hab hHG) (eqv_trans hn (neg_respects (eqv_trans r en)))

theorem hp_gu2 {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) :
    ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) →
      R.Le (n1 (g (hp r.y2 r.x1 r.x2 x) + -g (hp r.y2 r.x1 r.x2 y))) (R.ofQ (invSucc k)) :=
  fun k x y h => hF k _ _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) x)
    (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) y) (R.le_trans (n1_hp_sub _ _ _ x y) h)

/-- The bottom side right of `Re w = 1/4`. -/
abbrev rBotR {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) : C :=
  intI (fun t => g (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M) hc hM.x2

/-- The top side right of `Re w = 1/4`. -/
abbrev rTopR {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) : C :=
  intI (fun t => g (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt' r.hy) (Q.le_refl _) M) hc hM.x2

theorem quarter_refl : Q.Eqv (invSucc 1 - invSucc 3) (invSucc 3) := by pring

/-- **`∮_{∂r} g = 2(∫_{bottom, Re ≥ 1/4} + ∫_right − ∫_{top, Re ≥ 1/4})`** for `g` odd about `1/4`. -/
theorem rint_right {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0)
    (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b))
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h1 : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2) :
    Eqv (rint g r hF hM) (((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc) +
      ((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc)) := by
  have hxR : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)
  have hyR : R.Eqv (R.ofQ r.y1 + R.ofQ r.y2) (R.ofQ 0) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)
  have hsplit := intI_split (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M)
    (fun h => hge _ _ (hp_respects _ _ _ h)) hM.x1 hc hM.x2 h1 h2
  have hL : Eqv (intI (fun t => g (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M) hM.x1 hc)
      (-rTopR hF hM hc) :=
    side_refl2 (invSucc 1) (hp_gu2 hF) _ _ (fun _ _ h => hge _ _ (hp_respects _ _ _ h)) (Q.le_of_lt' h1) _ _ _ _
      quarter_refl (q_end2 hx) fun q hq1 hq2 => odd_flip hodd hge
        ⟨refl_clamp hxR (R.ofQ_le hq1) (R.ofQ_le (Q.le_trans hq2 (Q.le_of_lt' h2))), refl_const hyR⟩
  refine eqv_trans (rint_sym hF hM hx hy hodd hge) ?_
  have hB : Eqv (rBot hF hM + rRgt hF hM) ((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc) :=
    eqv_trans (add_respects (eqv_trans hsplit (add_respects hL (eqv_refl _))) (eqv_refl _)) (rh_alg _ _ _)
  exact add_respects hB hB

/-- **The zero count of `ξ` from the right half of the symmetric contour.** -/
theorem xiCount_right {r : Rct} {M : Nat} (hM : r.Bd M) (c : Nat) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hy : Q.Eqv (r.y1 + r.y2) 0) (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h1 : Q.Lt r.x1 (invSucc 3))
    (h2 : Q.Lt (invSucc 3) r.x2) :
    Eqv (xiCount hM c)
      (((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
          -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc) +
        ((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
          -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)) :=
  rint_right _ hM hx hy (wXi_odd _) (fun _ _ e => wXi_respects _ e) hc h1 h2

def subback_algL : CE := .var 0
def subback_algR : CE := .add (.var 1) (.add (.var 0) (.neg (.var 1)))

theorem subback_alg (X Y : C) : Eqv X (Y + (X + -Y)) := by
  have e : Eqv (subback_algL.toC [X, Y]) (subback_algR.toC [X, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem of_sub_eqv {X Y D : C} (h : Eqv (X + -Y) D) : Eqv X (Y + D) :=
  eqv_trans (subback_alg X Y) (add_respects (eqv_refl _) h)

end C

end TDLean.PureReal
