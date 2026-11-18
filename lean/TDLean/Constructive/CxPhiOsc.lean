/-
  TDLean.Constructive.CxPhiOsc -- **W963: the weight of generation 3 in explicit grouped real form** (move 11).

  With `θ = 2au`, `C = cos θ`, `S = sin θ`, and for a pair `e` (`Cx.WbY`, centres `±ω + i·py`, `β = −py`)
  `w₁ = 1/((u−ω)² + β²)`, `w₂ = 1/((u+ω)² + β²)` (`Cx.pzw`, the factor `wK` of the kernels):
  the real part of the pair is `cβ(w₁ + w₂)·C + c(4ω²w₁w₂ − w₁ − w₂)·uS` (the sine part `−cS((u−ω)w₁ + (u+ω)w₂)`
  rewritten by `w₁ − w₂ = 4uω·w₁w₂`). Summed: `Re Σ_Y = A_Y(u)·C + B_Y(u)·uS` (`Cx.pzYA`, `Cx.pzYB`).
  **`Cx.pz_expl`**: `Re W₃(u) = pzR a K L Y u := pxR a K L u + A_Y(u)·C + B_Y(u)·uS` (`pxR` of W939);
  **`Cx.pz_even`**: `pzR` is even in `u`. Also the factor identity **`Cx.pzw_dsq`** (`w·((u − px)² + py²) = 1`) and the
  ungrouped form `Cx.pz_ungrp` used by the tail bound.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilOsc
import TDLean.Constructive.CxPhiExpl

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `w_{px,py}(u) = 1/((u − px)² + py²)` on the real line (the factor `wK` of `kern px py m`). -/
abbrev pzw (px py : Q) (m : Nat) (u : R) : R := wK px py m ⟨u, R.ofQ 0⟩

/-- `w₁ + w₂` of a pair. -/
abbrev pzS (e : WbY) (u : R) : R := pzw e.om e.py (e.E + 1) u + pzw (-e.om) e.py (e.E + 1) u
/-- `w₁·w₂` of a pair. -/
abbrev pzP (e : WbY) (u : R) : R := pzw e.om e.py (e.E + 1) u * pzw (-e.om) e.py (e.E + 1) u

/-- The coefficient of `cos θ` of the pairs: `Σ cβ(w₁ + w₂)`. -/
def pzYA : List WbY → R → R
  | [] => fun _ => R.ofQ 0
  | e :: Y => fun u => R.ofQ (e.c * -e.py) * pzS e u + pzYA Y u

/-- The coefficient of `u sin θ` of the pairs: `Σ c(4ω²w₁w₂ − w₁ − w₂)`. -/
def pzYB : List WbY → R → R
  | [] => fun _ => R.ofQ 0
  | e :: Y => fun u => R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) + pzYB Y u

/-- **The explicit weight of generation 3.** -/
abbrev pzR (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : R :=
  pxR a K L u + (pzYA Y u * pxc a u + pzYB Y u * (u * pxs a u))

/-! ## The factor identity -/

theorem pzw_dsq {px py : Q} {m : Nat} {u : R} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq px py ⟨u, R.ofQ 0⟩)) :
    R.Eqv (pzw px py m u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ py * R.ofQ py)) (R.ofQ 1) := by
  refine R.eqv_trans ?_ (R.mul_invC0 h)
  exact RE.eqv [R.invC 0 (R.ofQ (mq (m * m)) * dsq px py ⟨u, R.ofQ 0⟩), u]
    (e1 := .mul (.mul (.const (mq (m * m))) (.var 0)) (.add (.mul (.add (.var 1) (.neg (.const px))) (.add (.var 1) (.neg (.const px))))
      (.mul (.const py) (.const py))))
    (e2 := .mul (.mul (.const (mq (m * m))) (.add (.mul (.add (.var 1) (.neg (.const px))) (.add (.var 1) (.neg (.const px))))
      (.mul (.add (.const 0) (.neg (.const py))) (.add (.const 0) (.neg (.const py)))))) (.var 0)) fun v => by qrc

theorem pzw_hyp {px py : Q} {m : Nat} (h : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (u : R) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq px py ⟨u, R.ofQ 0⟩) := by
  refine R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m * m) * (py * py)))
    (e2 := .mul (.const (mq (m * m))) (.add (.const 0) (.mul (.add (.const 0) (.neg (.const py))) (.add (.const 0) (.neg (.const py))))))
    fun v => by qrc)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))))

/-- **`w·((u − px)² + py²) = 1`** for the kernels of a pair. -/
theorem pzw_one (e : WbY) (px : Q) (u : R) :
    R.Eqv (pzw px e.py (e.E + 1) u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ e.py * R.ofQ e.py)) (R.ofQ 1) :=
  pzw_dsq (pzw_hyp e.hm u)

theorem pzw_nn (px py : Q) (m : Nat) (u : R) : R.Le (R.ofQ 0) (pzw px py m u) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (wf_invC_nn _)

/-! ## The real part of one pair -/

theorem pz_kre (px py : Q) (m : Nat) (u : R) : R.Eqv (kern px py m ⟨u, R.ofQ 0⟩).re ((u + -R.ofQ px) * pzw px py m u) :=
  R.eqv_refl _

theorem pz_kim (px py : Q) (m : Nat) (u : R) : R.Eqv (kern px py m ⟨u, R.ofQ 0⟩).im (R.ofQ py * pzw px py m u) :=
  RE.eqv [pzw px py m u] (e1 := .neg (.mul (.add (.const 0) (.neg (.const py))) (.var 0))) (e2 := .mul (.const py) (.var 0))
    fun v => by qrc

/-- The algebra of a pair: the sine part regrouped by `w₁ − w₂ = 4uω·w₁w₂`. -/
theorem pz_palg (c om py : Q) (C S u w1 w2 : R)
    (h1 : R.Eqv (w1 * ((u + -R.ofQ om) * (u + -R.ofQ om) + R.ofQ py * R.ofQ py)) (R.ofQ 1))
    (h2 : R.Eqv (w2 * ((u + -R.ofQ (-om)) * (u + -R.ofQ (-om)) + R.ofQ py * R.ofQ py)) (R.ofQ 1)) :
    R.Eqv (-(R.ofQ c * (C * (R.ofQ py * w1 + R.ofQ py * w2) + S * ((u + -R.ofQ om) * w1 + (u + -R.ofQ (-om)) * w2))))
      (R.ofQ (c * -py) * (w1 + w2) * C + R.ofQ c * (R.ofQ (mq 4 * (om * om)) * (w1 * w2) + -(w1 + w2)) * (u * S)) := by
  -- the extra term `cSω(w₁(w₂d₂ − 1) − w₂(w₁d₁ − 1))` vanishes
  generalize hd1 : (u + -R.ofQ om) * (u + -R.ofQ om) + R.ofQ py * R.ofQ py = d1 at h1
  generalize hd2 : (u + -R.ofQ (-om)) * (u + -R.ofQ (-om)) + R.ofQ py * R.ofQ py = d2 at h2
  have z1 : R.Eqv (w1 * d1 + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects h1 (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have z2 : R.Eqv (w2 * d2 + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects h2 (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have extra : R.Eqv (R.ofQ c * (S * R.ofQ om) * (w1 * (w2 * d2 + -R.ofQ 1) + -(w2 * (w1 * d1 + -R.ofQ 1)))) (R.ofQ 0) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) z2)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) z1)))) ?_
    exact RE.eqv [S, w1, w2] (e1 := .mul (.mul (.const c) (.mul (.var 0) (.const om)))
      (.add (.mul (.var 1) (.const 0)) (.neg (.mul (.var 2) (.const 0))))) (e2 := .const 0) fun v => by qrc
  subst hd1 hd2
  refine R.eqv_trans ?_ (R.eqv_trans (R.add_respects (R.eqv_refl (R.ofQ (c * -py) * (w1 + w2) * C +
    R.ofQ c * (R.ofQ (mq 4 * (om * om)) * (w1 * w2) + -(w1 + w2)) * (u * S))) (R.neg_respects extra)) ?_)
  · exact RE.eqv [C, S, u, w1, w2]
      (e1 := .neg (.mul (.const c) (.add (.mul (.var 0) (.add (.mul (.const py) (.var 3)) (.mul (.const py) (.var 4))))
        (.mul (.var 1) (.add (.mul (.add (.var 2) (.neg (.const om))) (.var 3)) (.mul (.add (.var 2) (.neg (.const (-om)))) (.var 4)))))))
      (e2 := .add (.add (.mul (.mul (.const (c * -py)) (.add (.var 3) (.var 4))) (.var 0))
          (.mul (.mul (.const c) (.add (.mul (.const (mq 4 * (om * om))) (.mul (.var 3) (.var 4))) (.neg (.add (.var 3) (.var 4)))))
            (.mul (.var 2) (.var 1))))
        (.neg (.mul (.mul (.const c) (.mul (.var 1) (.const om)))
          (.add (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.add (.var 2) (.neg (.const (-om)))) (.add (.var 2) (.neg (.const (-om)))))
              (.mul (.const py) (.const py)))) (.neg (.const 1))))
            (.neg (.mul (.var 4) (.add (.mul (.var 3) (.add (.mul (.add (.var 2) (.neg (.const om))) (.add (.var 2) (.neg (.const om))))
              (.mul (.const py) (.const py)))) (.neg (.const 1))))))))) fun v => by qrc
  · exact RE.eqv [R.ofQ (c * -py) * (w1 + w2) * C + R.ofQ c * (R.ofQ (mq 4 * (om * om)) * (w1 * w2) + -(w1 + w2)) * (u * S)]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc

theorem pz_pair_re (a : Q) (e : WbY) (u : R) :
    R.Eqv ((ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ *
      (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩))).re
      (R.ofQ (e.c * -e.py) * pzS e u * pxc a u + R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) * (u * pxs a u)) := by
  refine R.eqv_trans (px_ext_re _ _ e.c) ?_
  have h1 := (px_paE a u).1
  have h2 := (px_paE a u).2
  have k1r := pz_kre e.om e.py (e.E + 1) u
  have k1i := pz_kim e.om e.py (e.E + 1) u
  have k2r := pz_kre (-e.om) e.py (e.E + 1) u
  have k2i := pz_kim (-e.om) e.py (e.E + 1) u
  have kre : R.Eqv (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩).re
      ((u + -R.ofQ e.om) * pzw e.om e.py (e.E + 1) u + (u + -R.ofQ (-e.om)) * pzw (-e.om) e.py (e.E + 1) u) :=
    R.add_respects k1r k2r
  have kim : R.Eqv (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩).im
      (R.ofQ e.py * pzw e.om e.py (e.E + 1) u + R.ofQ e.py * pzw (-e.om) e.py (e.E + 1) u) :=
    R.add_respects k1i k2i
  refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects h1 kim)
    (R.mul_respects h2 kre)))) ?_
  exact pz_palg e.c e.om e.py (pxc a u) (pxs a u) u _ _ (pzw_one e e.om u) (pzw_one e (-e.om) u)

theorem pz_Y (a : Q) (u : R) : ∀ Y : List WbY, R.Eqv (wtY a Y u).re (pzYA Y u * pxc a u + pzYB Y u * (u * pxs a u))
  | [] => RE.eqv [pxc a u, u * pxs a u] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1)))
      fun v => by qrc
  | e :: Y => by
    show R.Eqv (((ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ *
      (kern e.om e.py (e.E + 1) ⟨u, R.ofQ 0⟩ + kern (-e.om) e.py (e.E + 1) ⟨u, R.ofQ 0⟩))).re + (wtY a Y u).re) _
    refine R.eqv_trans (R.add_respects (pz_pair_re a e u) (pz_Y a u Y)) ?_
    show R.Eqv _ ((R.ofQ (e.c * -e.py) * pzS e u + pzYA Y u) * pxc a u +
      (R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) + pzYB Y u) * (u * pxs a u))
    exact RE.eqv [pzS e u, pzP e u, pxc a u, u * pxs a u, pzYA Y u, pzYB Y u]
      (e1 := .add (.add (.mul (.mul (.const (e.c * -e.py)) (.var 0)) (.var 2))
          (.mul (.mul (.const e.c) (.add (.mul (.const (mq 4 * (e.om * e.om))) (.var 1)) (.neg (.var 0)))) (.var 3)))
        (.add (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))))
      (e2 := .add (.mul (.add (.mul (.const (e.c * -e.py)) (.var 0)) (.var 4)) (.var 2))
        (.mul (.add (.mul (.const e.c) (.add (.mul (.const (mq 4 * (e.om * e.om))) (.var 1)) (.neg (.var 0)))) (.var 5)) (.var 3)))
      fun v => by qrc

/-- **`Re W₃(u)` in explicit form.** -/
theorem pz_expl (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : R.Eqv (wbWt3 a K L Y u).re (pzR a K L Y u) :=
  R.add_respects (px_expl a K L u) (pz_Y a u Y)

/-! ## Evenness -/

theorem pz_nn (q : Q) : Q.Eqv q (-(-q)) := by
  unfold Q.Eqv; simp only [neg_num, neg_den, Int.neg_neg]

theorem pzw_neg (px qx py : Q) (m : Nat) (hq : Q.Eqv qx (-px)) (u : R) : R.Eqv (pzw px py m (-u)) (pzw qx py m u) := by
  refine R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) (R.add_respects ?_ (R.eqv_refl _))))
  refine R.eqv_trans ?_ (R.mul_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv (Q.eqv_symm hq))))
    (R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv (Q.eqv_symm hq)))))
  exact RE.eqv [u] (e1 := .mul (.add (.neg (.var 0)) (.neg (.const px))) (.add (.neg (.var 0)) (.neg (.const px))))
    (e2 := .mul (.add (.var 0) (.neg (.const (-px)))) (.add (.var 0) (.neg (.const (-px))))) fun v => by qrc

theorem pzS_even (e : WbY) (u : R) : R.Eqv (pzS e (-u)) (pzS e u) :=
  R.eqv_trans (R.add_respects (pzw_neg e.om (-e.om) e.py _ (Q.eqv_refl _) u) (pzw_neg (-e.om) e.om e.py _ (pz_nn _) u))
    (RE.eqv [pzw (-e.om) e.py (e.E + 1) u, pzw e.om e.py (e.E + 1) u] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
      fun v => by qrc)

theorem pzP_even (e : WbY) (u : R) : R.Eqv (pzP e (-u)) (pzP e u) :=
  R.eqv_trans (R.mul_respects (pzw_neg e.om (-e.om) e.py _ (Q.eqv_refl _) u) (pzw_neg (-e.om) e.om e.py _ (pz_nn _) u))
    (RE.eqv [pzw (-e.om) e.py (e.E + 1) u, pzw e.om e.py (e.E + 1) u] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0))
      fun v => by qrc)

theorem pzYA_even (u : R) : ∀ Y : List WbY, R.Eqv (pzYA Y (-u)) (pzYA Y u)
  | [] => R.eqv_refl _
  | e :: Y => R.add_respects (R.mul_respects (R.eqv_refl _) (pzS_even e u)) (pzYA_even u Y)

theorem pzYB_even (u : R) : ∀ Y : List WbY, R.Eqv (pzYB Y (-u)) (pzYB Y u)
  | [] => R.eqv_refl _
  | e :: Y => R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) (pzP_even e u))
      (R.neg_respects (pzS_even e u)))) (pzYB_even u Y)

/-- **The explicit weight of generation 3 is even.** -/
theorem pz_even (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : R.Eqv (pzR a K L Y (-u)) (pzR a K L Y u) :=
  R.add_respects (px_even a K L u) (R.add_respects (R.mul_respects (pzYA_even u Y) (pxc_even a u))
    (R.mul_respects (pzYB_even u Y) (px_us a u)))

/-! ## The ungrouped form (for the tail) -/

/-- One pair, ungrouped: `c[(βC − (u−ω)S)w₁ + (βC − (u+ω)S)w₂]`. -/
abbrev pzU (a : Q) (e : WbY) (u : R) : R :=
  R.ofQ e.c * (pzw e.om e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ e.om) * pxs a u)) +
    pzw (-e.om) e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ (-e.om)) * pxs a u)))

def pzUs (a : Q) : List WbY → R → R
  | [] => fun _ => R.ofQ 0
  | e :: Y => fun u => pzU a e u + pzUs a Y u

theorem pz_ungrp (a : Q) (u : R) : ∀ Y : List WbY, R.Eqv (pzYA Y u * pxc a u + pzYB Y u * (u * pxs a u)) (pzUs a Y u)
  | [] => RE.eqv [pxc a u, u * pxs a u] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      fun v => by qrc
  | e :: Y => by
    show R.Eqv ((R.ofQ (e.c * -e.py) * pzS e u + pzYA Y u) * pxc a u +
      (R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) + pzYB Y u) * (u * pxs a u)) (pzU a e u + pzUs a Y u)
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_trans (R.eqv_symm (pz_palg e.c e.om e.py (pxc a u) (pxs a u) u _ _
      (pzw_one e e.om u) (pzw_one e (-e.om) u))) ?_) (pz_ungrp a u Y))
    · exact RE.eqv [pzS e u, pzP e u, pxc a u, u * pxs a u, pzYA Y u, pzYB Y u]
        (e2 := .add (.add (.mul (.mul (.const (e.c * -e.py)) (.var 0)) (.var 2))
            (.mul (.mul (.const e.c) (.add (.mul (.const (mq 4 * (e.om * e.om))) (.var 1)) (.neg (.var 0)))) (.var 3)))
          (.add (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))))
        (e1 := .add (.mul (.add (.mul (.const (e.c * -e.py)) (.var 0)) (.var 4)) (.var 2))
          (.mul (.add (.mul (.const e.c) (.add (.mul (.const (mq 4 * (e.om * e.om))) (.var 1)) (.neg (.var 0)))) (.var 5)) (.var 3)))
        fun v => by qrc
    · exact RE.eqv [pxc a u, pxs a u, u, pzw e.om e.py (e.E + 1) u, pzw (-e.om) e.py (e.E + 1) u]
        (e1 := .neg (.mul (.const e.c) (.add (.mul (.var 0) (.add (.mul (.const e.py) (.var 3)) (.mul (.const e.py) (.var 4))))
          (.mul (.var 1) (.add (.mul (.add (.var 2) (.neg (.const e.om))) (.var 3)) (.mul (.add (.var 2) (.neg (.const (-e.om)))) (.var 4)))))))
        (e2 := .mul (.const e.c) (.add (.mul (.var 3) (.add (.mul (.const (-e.py)) (.var 0)) (.neg (.mul (.add (.var 2) (.neg (.const e.om))) (.var 1)))))
          (.mul (.var 4) (.add (.mul (.const (-e.py)) (.var 0)) (.neg (.mul (.add (.var 2) (.neg (.const (-e.om)))) (.var 1))))))) fun v => by qrc

end Cx

end TDLean.Constructive
