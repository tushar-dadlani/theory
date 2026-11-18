/-
  TDLean.Constructive.CxPhiChk -- **W940: an interval checker for the dual-certificate weight** (move 11).

  For the explicit weight `Cx.pxR` (W939) and rational enclosures `u² ∈ [s₂L, s₂H]`, `cos θ ∈ [CL, CH]`,
  `u sin θ ∈ [UL, UH]`, `e^{a} ∈ [eL, eH]`, `c₀ ≥ c₀L`, a rational lower bound `Cx.pxLB` built from rounded
  reciprocals `1/(s₂ + p²)` and interval products, with decidable side conditions (`Cx.pxOK`):
  **`Cx.px_core`**: `pxLB ≤ pxR a K L u`. Front end on an interval `0 ≤ x₀ ≤ u ≤ x₁` with `cos`/`sin` at
  `θ₀ = 2ax₀` by the rounded Taylor sums (`Cx.cpStep`, `Cx.spStep`) and Lipschitz constant `1`:
  **`Cx.px_int`**: `pxChkI x₀ x₁ = true ⇒ ε ≤ pxR a K L u`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiExpl
import TDLean.Constructive.CxThetaEval
import TDLean.Constructive.CxCosFix
import TDLean.Constructive.CxZSign

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Reciprocal enclosures -/

/-- Upper bound of `1/(s + p²)`. -/
def pxWH (P : Nat) (s py : Q) : Q := rup P (qinvS (s + py * py))
/-- Lower bound of `1/(s + p²)`. -/
def pxWL (P : Nat) (s py : Q) : Q := rdn P (qinvS (s + py * py))

/-- **Enclosure of `w` from `w(s₂ + p²) = 1`.** -/
theorem px_wb {w s2 : R} {p2 s2L s2H wL wH : Q} (hw : R.Eqv (w * (s2 + R.ofQ p2)) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w)
    (h1 : R.Le (R.ofQ s2L) s2) (h2 : R.Le s2 (R.ofQ s2H)) (cH : Q.Le 1 (wH * (s2L + p2))) (cL : Q.Le (wL * (s2H + p2)) 1)
    (hwL : Q.Le 0 wL) (hwH : Q.Le 0 wH) : R.Le (R.ofQ wL) w ∧ R.Le w (R.ofQ wH) := by
  have dL : R.Le (R.ofQ (s2L + p2)) (s2 + R.ofQ p2) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add h1 (R.le_refl _))
  have dH : R.Le (s2 + R.ofQ p2) (R.ofQ (s2H + p2)) :=
    R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv R.ofQ_add)
  constructor
  · -- `wL = wL·(w(s₂+p²)) ≤ w·(wL·D_H) ≤ w`
    have a1 : R.Le (R.ofQ wL * (w * (s2 + R.ofQ p2))) (w * (R.ofQ wL * R.ofQ (s2H + p2))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ wL, w, s2 + R.ofQ p2] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qrc)) ?_
      refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hw0 (R.ofQ_le hwL)) dH) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ wL, w, R.ofQ (s2H + p2)] (e1 := .mul (.mul (.var 1) (.var 0)) (.var 2))
        (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc
    have a2 : R.Le (w * (R.ofQ wL * R.ofQ (s2H + p2))) (w * R.ofQ 1) :=
      R.mul_le_mul_left' hw0 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le cL))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hw)))
      (R.le_trans a1 a2)) (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ wL] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc
    · exact RE.eqv [w] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc
  · -- `w ≤ w·(wH·D_L) = wH·(w·D_L) ≤ wH·(w(s₂+p²)) = wH`
    have a1 : R.Le (w * R.ofQ 1) (w * (R.ofQ wH * R.ofQ (s2L + p2))) :=
      R.mul_le_mul_left' hw0 (R.le_trans (R.ofQ_le cH) (R.le_of_eqv (ofQ_mul2 _ _)))
    have a2 : R.Le (w * (R.ofQ wH * R.ofQ (s2L + p2))) (R.ofQ wH * (w * (s2 + R.ofQ p2))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [w, R.ofQ wH, R.ofQ (s2L + p2)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qrc)) ?_
      refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le hwH) hw0) dL) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ wH, w, s2 + R.ofQ p2] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans a1 (R.le_trans a2 (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hw))
      (R.le_of_eqv ?_))))
    · exact RE.eqv [w] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc
    · exact RE.eqv [R.ofQ wH] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc

/-- The factor identity in the form used by `px_wb`. -/
theorem px_wdsq {py : Q} {m : Nat} (h : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (u : R) :
    R.Eqv (pxw py m u * (u * u + R.ofQ (py * py))) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (ofQ_mul2 py py))) (pxw_dsq (pxw_hyp h u))

/-- **`w_p(u)` between the rounded reciprocals** (decidable conditions). -/
theorem px_w {py : Q} {m P : Nat} (h : Q.Le (invSucc 0) (mq (m * m) * (py * py))) {u : R} {s2L s2H : Q}
    (h1 : R.Le (R.ofQ s2L) (u * u)) (h2 : R.Le (u * u) (R.ofQ s2H))
    (cH : Q.Le 1 (pxWH P s2L py * (s2L + py * py))) (cL : Q.Le (pxWL P s2H py * (s2H + py * py)) 1)
    (hwL : Q.Le 0 (pxWL P s2H py)) (hwH : Q.Le 0 (pxWH P s2L py)) :
    R.Le (R.ofQ (pxWL P s2H py)) (pxw py m u) ∧ R.Le (pxw py m u) (R.ofQ (pxWH P s2L py)) := by
  have e : R.Eqv (pxw py m u * (u * u + R.ofQ (py * py))) (R.ofQ 1) := px_wdsq h u
  exact px_wb e (pxw_nn py m u) h1 h2 (by simpa only [Q.add_assoc] using cH) (by simpa only [Q.add_assoc] using cL) hwL hwH

/-- The upper half of `px_wb`. -/
theorem px_wbU {w s2 : R} {p2 s2L wH : Q} (hw : R.Eqv (w * (s2 + R.ofQ p2)) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w)
    (h1 : R.Le (R.ofQ s2L) s2) (cH : Q.Le 1 (wH * (s2L + p2))) (hwH : Q.Le 0 wH) : R.Le w (R.ofQ wH) := by
  have dL : R.Le (R.ofQ (s2L + p2)) (s2 + R.ofQ p2) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add h1 (R.le_refl _))
  have a1 : R.Le (w * R.ofQ 1) (w * (R.ofQ wH * R.ofQ (s2L + p2))) :=
    R.mul_le_mul_left' hw0 (R.le_trans (R.ofQ_le cH) (R.le_of_eqv (ofQ_mul2 _ _)))
  have a2 : R.Le (w * (R.ofQ wH * R.ofQ (s2L + p2))) (R.ofQ wH * (w * (s2 + R.ofQ p2))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [w, R.ofQ wH, R.ofQ (s2L + p2)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le hwH) hw0) dL) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ wH, w, s2 + R.ofQ p2] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans a1 (R.le_trans a2 (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hw))
    (R.le_of_eqv ?_))))
  · exact RE.eqv [w] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc
  · exact RE.eqv [R.ofQ wH] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc

theorem px_wU {py : Q} {m P : Nat} (h : Q.Le (invSucc 0) (mq (m * m) * (py * py))) {u : R} {s2L : Q}
    (h1 : R.Le (R.ofQ s2L) (u * u)) (cH : Q.Le 1 (pxWH P s2L py * (s2L + py * py))) (hwH : Q.Le 0 (pxWH P s2L py)) :
    R.Le (pxw py m u) (R.ofQ (pxWH P s2L py)) :=
  px_wbU (px_wdsq h u) (pxw_nn py m u) h1 cH hwH

/-! ## The core lower bound -/

def pxWsLB (P : Nat) (s2L : Q) : Nat → Q
  | 0 => rdn P (invSucc 0 + -((mq (4 * 0) + 1) * pxWH P s2L (psy 0)))
  | K + 1 => pxWsLB P s2L K + rdn P (invSucc (K + 1) + -((mq (4 * (K + 1)) + 1) * pxWH P s2L (psy (K + 1))))

def pxWsOK (P : Nat) (s2L : Q) : Nat → Bool
  | 0 => decide (Q.Le 1 (pxWH P s2L (psy 0) * (s2L + psy 0 * psy 0))) && decide (Q.Le 0 (pxWH P s2L (psy 0)))
  | K + 1 => pxWsOK P s2L K && (decide (Q.Le 1 (pxWH P s2L (psy (K + 1)) * (s2L + psy (K + 1) * psy (K + 1)))) &&
      decide (Q.Le 0 (pxWH P s2L (psy (K + 1)))))

theorem px_ws_term (P : Nat) (s2L : Q) (k : Nat) {u : R} (h1 : R.Le (R.ofQ s2L) (u * u))
    (cH : Q.Le 1 (pxWH P s2L (psy k) * (s2L + psy k * psy k))) (hwH : Q.Le 0 (pxWH P s2L (psy k))) :
    R.Le (R.ofQ (rdn P (invSucc k + -((mq (4 * k) + 1) * pxWH P s2L (psy k)))))
      (R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * pxw (psy k) (1 + 1) u) := by
  have hw := px_wU (wf_q4 k) h1 cH hwH
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (4 * k) + 1)) := R.ofQ_le (Q.le_trans (ofInt_nonneg _) (Q.le_add_of_nonneg_right (by decide)))
  have m := R.mul_le_mul_left' hc hw
  refine R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k + -((mq (4 * k) + 1) * pxWH P s2L (psy k))))
    (e2 := .add (.const (invSucc k)) (.neg (.mul (.const (mq (4 * k) + 1)) (.const (pxWH P s2L (psy k)))))) fun v => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg m)) (R.le_of_eqv ?_)))
  exact RE.eqv [pxw (psy k) (1 + 1) u] (e1 := .add (.const (invSucc k)) (.neg (.mul (.const (mq (4 * k) + 1)) (.var 0))))
    (e2 := .add (.const (invSucc k)) (.mul (.const (-(mq (4 * k) + 1))) (.var 0))) fun v => by qrc

theorem px_ws (P : Nat) (s2L : Q) {u : R} (h1 : R.Le (R.ofQ s2L) (u * u)) :
    ∀ K, pxWsOK P s2L K = true → R.Le (R.ofQ (pxWsLB P s2L K)) (pxWs K u)
  | 0, h => by
    simp only [pxWsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact px_ws_term P s2L 0 h1 h.1 h.2
  | K + 1, h => by
    simp only [pxWsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (px_ws P s2L h1 K (by simpa only [Bool.and_eq_true,
      decide_eq_true_eq] using h.1)) (px_ws_term P s2L (K + 1) h1 h.2.1 h.2.2))

/-! ## Extension and pole terms -/

/-- The lower bound of one extension term. -/
def pxXa (P : Nat) (s2L s2H CL CH UL UH : Q) (e : WbX) : Q :=
  rdn P (if Q.Le 0 e.c then e.c * encLo (pxWL P s2H e.py) (pxWH P s2L e.py) ((-e.py) * CL + -UH)
    else e.c * encHi (pxWL P s2H e.py) (pxWH P s2L e.py) ((-e.py) * CH + -UL))

def pxXaOK (P : Nat) (s2L s2H : Q) (e : WbX) : Bool :=
  decide (Q.Le (invSucc 0) (mq ((e.E + 1) * (e.E + 1)) * (e.py * e.py))) &&
  (decide (Q.Le 1 (pxWH P s2L e.py * (s2L + e.py * e.py))) && (decide (Q.Le (pxWL P s2H e.py * (s2H + e.py * e.py)) 1) &&
  (decide (Q.Le 0 (pxWL P s2H e.py)) && decide (Q.Le 0 (pxWH P s2L e.py)))))

def pxXsLB (P : Nat) (s2L s2H CL CH UL UH : Q) : List WbX → Q
  | [] => 0
  | e :: L => pxXa P s2L s2H CL CH UL UH e + pxXsLB P s2L s2H CL CH UL UH L

def pxXsOK (P : Nat) (s2L s2H : Q) : List WbX → Bool
  | [] => true
  | e :: L => pxXaOK P s2L s2H e && pxXsOK P s2L s2H L

theorem px_xa (a : Q) (P : Nat) {s2L s2H CL CH UL UH : Q} {u : R} (hs1 : R.Le (R.ofQ s2L) (u * u)) (hs2 : R.Le (u * u) (R.ofQ s2H))
    (hC1 : R.Le (R.ofQ CL) (pxc a u)) (hC2 : R.Le (pxc a u) (R.ofQ CH)) (hU1 : R.Le (R.ofQ UL) (u * pxs a u))
    (hU2 : R.Le (u * pxs a u) (R.ofQ UH)) (e : WbX) (hok : pxXaOK P s2L s2H e = true) :
    R.Le (R.ofQ (pxXa P s2L s2H CL CH UL UH e))
      (R.ofQ e.c * (pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)))) := by
  simp only [pxXaOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hm, cH, cL, hwL, hwH⟩ := hok
  have hw := px_w (P := P) hm hs1 hs2 cH cL hwL hwH
  have hb : Q.Le 0 (-e.py) := Q.le_trans (invSucc_nonneg _) e.hpy
  have hb' : R.Le (R.ofQ 0) (R.ofQ (-e.py)) := R.ofQ_le hb
  -- `Y = β C − uS ∈ [βCL − UH, βCH − UL]`
  have y1 : R.Le (R.ofQ ((-e.py) * CL + -UH)) (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((-e.py) * CL + -UH)) (e2 := .add (.mul (.const (-e.py)) (.const CL))
      (.neg (.const UH))) fun v => Q.eqv_refl _)) (R.add_le_add (R.mul_le_mul_left' hb' hC1) (R.neg_le_neg hU2))
  have y2 : R.Le (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)) (R.ofQ ((-e.py) * CH + -UL)) :=
    R.le_trans (R.add_le_add (R.mul_le_mul_left' hb' hC2) (R.neg_le_neg hU1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (-e.py)) (.const CH)) (.neg (.const UL))) (e2 := .const ((-e.py) * CH + -UL)) fun v => Q.eqv_refl _))
  have lo := lo_enc hw.1 hw.2 hwL y1
  have hi := hi_enc hw.1 hw.2 hwL y2
  unfold pxXa
  refine R.le_trans (R.ofQ_le (rdn_le P _)) ?_
  generalize pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)) = Z at lo hi ⊢
  by_cases hc : Q.Le 0 e.c
  · rw [if_pos hc]
    exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le hc) lo)
  · rw [if_neg hc]
    have hc' : Q.Le e.c 0 := Q.le_of_lt (Q.lt_of_not_le hc)
    have hn : R.Le (R.ofQ 0) (R.ofQ (-e.c)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (-0) by decide)) (Q.neg_le_neg' hc'))
    have m := R.mul_le_mul_left' hn hi
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg m) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (e.c * encHi (pxWL P s2H e.py) (pxWH P s2L e.py) ((-e.py) * CH + -UL)))
        (e2 := .neg (.mul (.const (-e.c)) (.const (encHi (pxWL P s2H e.py) (pxWH P s2L e.py) ((-e.py) * CH + -UL))))) fun v => by qrc
    · exact RE.eqv [Z] (e1 := .neg (.mul (.const (-e.c)) (.var 0))) (e2 := .mul (.const e.c) (.var 0)) fun v => by qrc

theorem px_xs (a : Q) (P : Nat) {s2L s2H CL CH UL UH : Q} {u : R} (hs1 : R.Le (R.ofQ s2L) (u * u)) (hs2 : R.Le (u * u) (R.ofQ s2H))
    (hC1 : R.Le (R.ofQ CL) (pxc a u)) (hC2 : R.Le (pxc a u) (R.ofQ CH)) (hU1 : R.Le (R.ofQ UL) (u * pxs a u))
    (hU2 : R.Le (u * pxs a u) (R.ofQ UH)) : ∀ L : List WbX, pxXsOK P s2L s2H L = true →
    R.Le (R.ofQ (pxXsLB P s2L s2H CL CH UL UH L)) (pxXs a L u)
  | [], _ => R.le_refl _
  | e :: L, h => by
    simp only [pxXsOK, Bool.and_eq_true] at h
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (px_xa a P hs1 hs2 hC1 hC2 hU1 hU2 e h.1)
      (px_xs a P hs1 hs2 hC1 hC2 hU1 hU2 L h.2))

/-- The lower bound of the pole term. -/
def pxPole (P : Nat) (eL eH s2L s2H CL UL : Q) : Q :=
  rdn P (encLo eL eH (rdn P (encLo (pxWL P s2H (invSucc 1)) (pxWH P s2L (invSucc 1)) (CL + mq 2 * UL))))

def pxPoleOK (P : Nat) (s2L s2H : Q) : Bool :=
  decide (Q.Le 1 (pxWH P s2L (invSucc 1) * (s2L + invSucc 1 * invSucc 1))) &&
  (decide (Q.Le (pxWL P s2H (invSucc 1) * (s2H + invSucc 1 * invSucc 1)) 1) &&
  (decide (Q.Le 0 (pxWL P s2H (invSucc 1))) && decide (Q.Le 0 (pxWH P s2L (invSucc 1)))))

theorem px_pole (a : Q) (P : Nat) {eL eH s2L s2H CL UL : Q} {u : R} (hE1 : R.Le (R.ofQ eL) (R.exp (R.ofQ a)))
    (hE2 : R.Le (R.exp (R.ofQ a)) (R.ofQ eH)) (heL : Q.Le 0 eL) (hs1 : R.Le (R.ofQ s2L) (u * u))
    (hs2 : R.Le (u * u) (R.ofQ s2H)) (hC1 : R.Le (R.ofQ CL) (pxc a u)) (hU1 : R.Le (R.ofQ UL) (u * pxs a u))
    (hok : pxPoleOK P s2L s2H = true) : R.Le (R.ofQ (pxPole P eL eH s2L s2H CL UL)) (pxP a u) := by
  simp only [pxPoleOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cH, cL, hwL, hwH⟩ := hok
  have hw := px_w (P := P) (m := 3 + 1) (by decide) hs1 hs2 cH cL hwL hwH
  have v1 : R.Le (R.ofQ (CL + mq 2 * UL)) (pxc a u + R.ofQ (mq 2) * (u * pxs a u)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (CL + mq 2 * UL)) (e2 := .add (.const CL) (.mul (.const (mq 2)) (.const UL)))
      fun v => Q.eqv_refl _)) (R.add_le_add hC1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hU1))
  have l1 := R.le_trans (R.ofQ_le (rdn_le P _)) (lo_enc hw.1 hw.2 hwL v1)
  exact R.le_trans (R.ofQ_le (rdn_le P _)) (lo_enc hE1 hE2 heL l1)

/-! ## The core -/

/-- **The lower bound of the explicit weight** from enclosures of `u²`, `cos θ`, `u sin θ`. -/
def pxLB (P K : Nat) (L : List WbX) (eL eH c0L s2L s2H CL CH UL UH : Q) : Q :=
  pxPole P eL eH s2L s2H CL UL + (c0L + (pxWsLB P s2L K + pxXsLB P s2L s2H CL CH UL UH L))

def pxOK (P K : Nat) (L : List WbX) (s2L s2H : Q) : Bool :=
  pxPoleOK P s2L s2H && (pxWsOK P s2L K && pxXsOK P s2L s2H L)

/-- **The core soundness**: `pxLB ≤ Re W(u)` under the enclosures. -/
theorem px_core (a : Q) (P K : Nat) (L : List WbX) {eL eH c0L s2L s2H CL CH UL UH : Q} {u : R}
    (hE1 : R.Le (R.ofQ eL) (R.exp (R.ofQ a))) (hE2 : R.Le (R.exp (R.ofQ a)) (R.ofQ eH)) (heL : Q.Le 0 eL)
    (hc0 : R.Le (R.ofQ c0L) (wbc0 K)) (hs1 : R.Le (R.ofQ s2L) (u * u)) (hs2 : R.Le (u * u) (R.ofQ s2H))
    (hC1 : R.Le (R.ofQ CL) (pxc a u)) (hC2 : R.Le (pxc a u) (R.ofQ CH)) (hU1 : R.Le (R.ofQ UL) (u * pxs a u))
    (hU2 : R.Le (u * pxs a u) (R.ofQ UH)) (hok : pxOK P K L s2L s2H = true) :
    R.Le (R.ofQ (pxLB P K L eL eH c0L s2L s2H CL CH UL UH)) (pxR a K L u) := by
  simp only [pxOK, Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3⟩ := hok
  refine R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (px_pole a P hE1 hE2 heL hs1 hs2 hC1 hU1 h1)
    (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hc0 (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
      (R.add_le_add (px_ws P s2L hs1 K h2) (px_xs a P hs1 hs2 hC1 hC2 hU1 hU2 L h3))))))

/-! ## The interval front end -/

/-- Parameters of a certificate. -/
structure PxPar where
  a : Q
  K : Nat
  L : List WbX
  P : Nat
  NT : Nat
  M : Nat
  M' : Nat
  eT : Q
  eL : Q
  eH : Q
  c0L : Q
  ε : Q

/-- The global hypotheses of a certificate. -/
structure PxGood (D : PxPar) : Prop where
  ha : Q.Le 0 D.a
  hNT : 2 * D.M ≤ D.NT
  heT : Q.Le (tm (mq D.M) D.NT) D.eT
  hM' : 1 ≤ D.M'
  hE1 : R.Le (R.ofQ D.eL) (R.exp (R.ofQ D.a))
  hE2 : R.Le (R.exp (R.ofQ D.a)) (R.ofQ D.eH)
  heL : Q.Le 0 D.eL
  hc0 : R.Le (R.ofQ D.c0L) (wbc0 D.K)

abbrev pxTh (D : PxPar) (x0 : Q) : Q := (D.a + D.a) * x0
abbrev pxRad (D : PxPar) (x0 x1 : Q) : Q := (D.a + D.a) * (x1 + -x0)
abbrev pxCL (D : PxPar) (x0 x1 : Q) : Q := (cpStep D.P (pxTh D x0) D.NT).2.1 + -D.eT + -pxRad D x0 x1
abbrev pxCH (D : PxPar) (x0 x1 : Q) : Q := (cpStep D.P (pxTh D x0) D.NT).2.2 + D.eT + pxRad D x0 x1
abbrev pxSL (D : PxPar) (x0 x1 : Q) : Q := (spStep D.P (pxTh D x0) D.NT).2.1 + -D.eT + -pxRad D x0 x1
abbrev pxSH (D : PxPar) (x0 x1 : Q) : Q := (spStep D.P (pxTh D x0) D.NT).2.2 + D.eT + pxRad D x0 x1

/-- The lower bound on `[x₀, x₁]`. -/
def pxLBI (D : PxPar) (x0 x1 : Q) : Q :=
  pxLB D.P D.K D.L D.eL D.eH D.c0L (x0 * x0) (x1 * x1) (pxCL D x0 x1) (pxCH D x0 x1)
    (encLo x0 x1 (pxSL D x0 x1)) (encHi x0 x1 (pxSH D x0 x1))

/-- **The interval check.** -/
def pxChkI (D : PxPar) (x0 x1 : Q) : Bool :=
  decide (Q.Le 0 x0) && (decide (Q.Le x0 x1) && (decide (Q.Le (Q.abs (pxTh D x0)) (mq D.M)) &&
  (decide (Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) && (decide (Q.Le (Q.abs (pxTh D x0)) (mq D.M')) && (pxOK D.P D.K D.L (x0 * x0) (x1 * x1) && decide (Q.Le D.ε (pxLBI D x0 x1)))))))

theorem px_lipdiff {D : PxPar} (hG : PxGood D) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) : R.Le (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))) (R.ofQ (pxRad D x0 x1)) := by
  have ha2 : R.Le (R.ofQ 0) (R.ofQ (D.a + D.a)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha))
  have hd0 : R.Le (R.ofQ 0) (u + -R.ofQ x0) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const x0) (.neg (.const x0))) fun v => by qrc)) (R.add_le_add hu0 (R.le_refl _))
  have e : R.Eqv (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0)) (R.ofQ (D.a + D.a) * (u + -R.ofQ x0)) :=
    RE.eqv [u] (e1 := .add (.mul (.const (D.a + D.a)) (.var 0)) (.neg (.const ((D.a + D.a) * x0))))
      (e2 := .mul (.const (D.a + D.a)) (.add (.var 0) (.neg (.const x0)))) fun v => by qrc
  have nn := R.mul_nonneg ha2 hd0
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by qrc) (R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg nn)))) ?_
  refine R.le_trans (R.mul_le_mul_left' ha2 (R.add_le_add hu1 (R.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (D.a + D.a)) (.add (.const x1) (.neg (.const x0)))) (e2 := .const ((D.a + D.a) * (x1 + -x0)))
    fun v => Q.eqv_refl _

theorem px_absarg {D : PxPar} (hG : PxGood D) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) :
    R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ (mq D.M')) := by
  have ha2 : R.Le (R.ofQ 0) (R.ofQ (D.a + D.a)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha))
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.mul_nonneg ha2 hu))) (R.le_trans (R.mul_le_mul_left' ha2 hu1)
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _))
      (R.ofQ_le hM)))))

theorem px_absth {D : PxPar} {x0 : Q} (h : Q.Le (Q.abs (pxTh D x0)) (mq D.M')) :
    R.Le (R.abs (R.ofQ (pxTh D x0))) (R.ofQ (mq D.M')) :=
  R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le h)

theorem px_cos {D : PxPar} (hG : PxGood D) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (h01 : Q.Le x0 x1) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) (hth : Q.Le (Q.abs (pxTh D x0)) (mq D.M)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M'))
    (hth' : Q.Le (Q.abs (pxTh D x0)) (mq D.M')) :
    R.Le (R.ofQ (pxCL D x0 x1)) (pxc D.a u) ∧ R.Le (pxc D.a u) (R.ofQ (pxCH D x0 x1)) ∧
    R.Le (R.ofQ (pxSL D x0 x1)) (pxs D.a u) ∧ R.Le (pxs D.a u) (R.ofQ (pxSH D x0 x1)) := by
  have hθ : Q.Le 0 (pxTh D x0) := Q.mul_nonneg (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha)) h0
  have cl := cos_lo_step hθ hth D.P hG.hNT
  have ch := cos_hi_step hθ hth D.P hG.hNT
  have sl := sin_lo_step hθ hth D.P hG.hNT
  have sh := sin_hi_step hθ hth D.P hG.hNT
  have ld := px_lipdiff hG h0 hu0 hu1
  have ax := px_absarg hG h0 hu0 hu1 hM
  have at0 := px_absth hth'
  have lc := cos_lip1 hG.hM' at0 ax
  have ls := sin_lip1 hG.hM' at0 ax
  have eT := R.ofQ_le hG.heT
  -- generic step: `f(y) ≥ f(θ) − r ≥ (lo − eT) − r`
  have gen_lo : ∀ (fy fx : R) (lo : Q), R.Le (R.ofQ (lo + -tm (mq D.M) D.NT)) fx →
      R.Le (R.abs (fy + -fx)) (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))) →
      R.Le (R.ofQ (lo + -D.eT + -pxRad D x0 x1)) fy := by
    intro fy fx lo h1 h2
    have h3 := R.le_trans h2 ld
    have h4 : R.Le (-(fy + -fx)) (R.ofQ (pxRad D x0 x1)) := R.le_trans (R.neg_le_abs _) h3
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lo + -D.eT + -pxRad D x0 x1))
      (e2 := .add (.add (.const lo) (.neg (.const D.eT))) (.neg (.const (pxRad D x0 x1)))) fun v => Q.eqv_refl _)) ?_
    have h5 : R.Le (R.ofQ lo + -R.ofQ D.eT) fx := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg eT))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const lo) (.neg (.const (tm (mq D.M) D.NT))))
        (e2 := .const (lo + -tm (mq D.M) D.NT)) fun v => Q.eqv_refl _)) h1)
    refine R.le_trans (R.add_le_add h5 (R.neg_le_neg h4)) (R.le_of_eqv ?_)
    exact RE.eqv [fy, fx] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0) fun v => by qrc
  have gen_hi : ∀ (fy fx : R) (hi : Q), R.Le fx (R.ofQ (hi + tm (mq D.M) D.NT)) →
      R.Le (R.abs (fy + -fx)) (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))) →
      R.Le fy (R.ofQ (hi + D.eT + pxRad D x0 x1)) := by
    intro fy fx hi h1 h2
    have h3 := R.le_trans h2 ld
    have h4 : R.Le (fy + -fx) (R.ofQ (pxRad D x0 x1)) := R.le_trans (R.le_abs_self' _) h3
    have h5 : R.Le fx (R.ofQ hi + R.ofQ D.eT) := R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (hi + tm (mq D.M) D.NT)) (e2 := .add (.const hi) (.const (tm (mq D.M) D.NT))) fun v => Q.eqv_refl _))
      (R.add_le_add (R.le_refl _) eT))
    refine R.le_trans (R.le_of_eqv (RE.eqv [fy, fx] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add h5 h4) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.add (.const hi) (.const D.eT)) (.const (pxRad D x0 x1))) (e2 := .const (hi + D.eT + pxRad D x0 x1))
      fun v => Q.eqv_refl _
  exact ⟨gen_lo _ _ _ cl lc, gen_hi _ _ _ ch lc, gen_lo _ _ _ sl ls, gen_hi _ _ _ sh ls⟩

/-- **The interval lemma**: a passing interval check gives `ε ≤ Re W(u)` on `[x₀, x₁]`. -/
theorem px_int {D : PxPar} (hG : PxGood D) {x0 x1 : Q} (hchk : pxChkI D x0 x1 = true) {u : R}
    (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) : R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  simp only [pxChkI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨h0, h01, hth, hM, hth', hok, hε⟩ := hchk
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  have trig := px_cos hG h0 h01 hu0 hu1 hth hM hth'
  have s1 : R.Le (R.ofQ (x0 * x0)) (u * u) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hu0 hu0 hu (R.ofQ_le h0))
  have s2 : R.Le (u * u) (R.ofQ (x1 * x1)) :=
    R.le_trans (rmul_le2 hu1 hu1 (R.ofQ_le (Q.le_trans h0 h01)) hu) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have u1 := lo_enc hu0 hu1 h0 trig.2.2.1
  have u2 := hi_enc hu0 hu1 h0 trig.2.2.2
  exact R.le_trans (R.ofQ_le hε) (px_core D.a D.P D.K D.L hG.hE1 hG.hE2 hG.heL hG.hc0 s1 s2 trig.1 trig.2.1 u1 u2 hok)

end Cx

end TDLean.Constructive
