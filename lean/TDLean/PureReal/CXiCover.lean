/-
  TDLean.PureReal.CXiCover -- **H135: covering the box by tiles, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXiCover` the RH chain uses): a quadtree over the square `|Re u|, |Im u| ≤ 2` (`C.QT`) whose
  leaves are checked tiles (`C.tileOK` on the ball of radius `2a + η` around the cell's centre), cells inside the hole
  around the zero, and cells outside the region `|Re u| ≤ 1/4 − δ'`, `|Im u| ≤ 2 − δ'`, checked by one Boolean
  (`C.chkQT`); descending the tree finds the leaf of a rational point (`C.qt_cover`), and a real point is located
  through its reading at `2³²`, clamped into the shrunk region (**`C.cover_real`**): for `|Re u| ≤ 1/4`,
  `|Im u| ≤ 2`, `‖ξ(2(w₀ + u))‖ ≥ m > 0` or `u` is in the hole. The table check from a stored moment table
  (**`C.tabOK_ofM`**: `P_b = pratCoefM M 40` degree by degree, `C.pratCoef_stepM`, each degree's six moment sums
  checked separately through `C.momT_lit`), so no single kernel check holds all 41 degrees over 2000 pieces.

  Guards: `TDLean/Audit/PureRealWave175.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiPoly

import TDLean.PureReal.CFdPoint
import TDLean.PureReal.TrigBox
import TDLean.PureReal.CFTCReal

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-! ## Rational cells -/

/-- The reading index `N = 2³²` and the clamp margin `δ' = 2⁻³⁴`. -/
abbrev rdN : Nat := 2 ^ 32
abbrev dSh : Q := ⟨1, 17179869184, by decide⟩
/-- The location margin `η = 2/(N+1) + 2δ'` (`< 2⁻³⁰`). -/
abbrev etaL : Q := (invSucc rdN + dSh) + (invSucc rdN + dSh)

/-- The region bounds, shrunk. -/
abbrev reL : Q := invSucc 3 + -dSh
abbrev imL : Q := 2 + -dSh

/-- `q` is in the closed cell of centre `c`, half-side `a`. -/
def inCell (c : CQ) (a : Q) (q : CQ) : Prop := Q.Le (Q.abs (q.1 + -c.1)) a ∧ Q.Le (Q.abs (q.2 + -c.2)) a

/-- `q` is in the shrunk region. -/
def inShr (q : CQ) : Prop := Q.Le (Q.abs q.1) reL ∧ Q.Le (Q.abs q.2) imL

/-- **The quadtree.** -/
inductive QT : Type
  | tile : QT
  | hole : QT
  | out : QT
  | split : QT → QT → QT → QT → QT

/-- `(c.1 + dx·a/2, c.2 + dy·a/2)`. -/
abbrev subC (c : CQ) (a : Q) (sx sy : Bool) : CQ :=
  (c.1 + (if sx then a * invSucc 1 else -(a * invSucc 1)), c.2 + (if sy then a * invSucc 1 else -(a * invSucc 1)))

/-- **The check of a quadtree** (centre `c`, half-side `a`), with the zero `uz` and hole radius `hR`. -/
def chkQT (b : Q) (tab : List CQ) (Eb : Q) (uz : CQ) (hR : Q) : CQ → Q → QT → Bool
  | c, a, .tile => tileOK b tab Eb c (a + a + etaL)
  | c, a, .hole => decide (Q.Le (qcNrm (c.1 + -uz.1, c.2 + -uz.2) + (a + a)) hR)
  | c, a, .out => decide (Q.Lt reL (Q.abs c.1 + -a)) || decide (Q.Lt imL (Q.abs c.2 + -a))
  | c, a, .split t1 t2 t3 t4 =>
      chkQT b tab Eb uz hR (subC c a false false) (a * invSucc 1) t1 &&
      chkQT b tab Eb uz hR (subC c a true false) (a * invSucc 1) t2 &&
      chkQT b tab Eb uz hR (subC c a false true) (a * invSucc 1) t3 &&
      chkQT b tab Eb uz hR (subC c a true true) (a * invSucc 1) t4

/-! ## Rational lemmas -/

theorem xe_bor {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem le_of_abs_le_l {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) : Q.Le x (c + a) :=
  Q.le_add_of_abs_sub_le h

theorem le_of_abs_le_r {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) : Q.Le c (x + a) :=
  Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) h)

/-- **Halving**: `|x − c| ≤ a` and `x ≤ c` give `|x − (c − a/2)| ≤ a/2`; `x ≥ c` gives the right half. -/
theorem qhalf_lo {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) (hx : Q.Le x c) :
    Q.Le (Q.abs (x + -(c + -(a * invSucc 1)))) (a * invSucc 1) :=
  Q.abs_sub_le_of (Q.le_of_le_of_eqv hx (by pring)) (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (by pring : Q.Eqv
    ((c + -a) + a * invSucc 1) (c + -(a * invSucc 1))) (Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add
      (le_of_abs_le_r h) (Q.le_refl (-a))) (by pring : Q.Eqv ((x + a) + -a) x)) (Q.le_refl _))) (Q.eqv_refl' _))

theorem qhalf_hi {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) (hx : Q.Le c x) :
    Q.Le (Q.abs (x + -(c + a * invSucc 1))) (a * invSucc 1) :=
  Q.abs_sub_le_of (Q.le_of_le_of_eqv (le_of_abs_le_l h) (by pring))
    (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_refl _)) (Q.eqv_refl' _))

theorem cell_split {c : CQ} {a : Q} {q : CQ} (h : inCell c a q) :
    ∃ sx sy : Bool, inCell (subC c a sx sy) (a * invSucc 1) q := by
  obtain ⟨h1, h2⟩ := h
  have hx : Q.Le q.1 c.1 ∨ Q.Le c.1 q.1 := by
    cases (inferInstance : Decidable (Q.Le q.1 c.1)) with
    | isTrue t => exact Or.inl t
    | isFalse t => exact Or.inr (Q.le_of_lt (Q.lt_of_not_le t))
  have hy : Q.Le q.2 c.2 ∨ Q.Le c.2 q.2 := by
    cases (inferInstance : Decidable (Q.Le q.2 c.2)) with
    | isTrue t => exact Or.inl t
    | isFalse t => exact Or.inr (Q.le_of_lt (Q.lt_of_not_le t))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨false, false, qhalf_lo h1 hx, qhalf_lo h2 hy⟩
  · exact ⟨false, true, qhalf_lo h1 hx, qhalf_hi h2 hy⟩
  · exact ⟨true, false, qhalf_hi h1 hx, qhalf_lo h2 hy⟩
  · exact ⟨true, true, qhalf_hi h1 hx, qhalf_hi h2 hy⟩

theorem norm_cqsub (a b c d : Q) : R.Le (n1 (cq a b + -cq c d)) (R.ofQ (Q.abs (a + -c) + Q.abs (b + -d))) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.add (.const a) (.neg (.const c)))) (.abs (.add (.const b) (.neg (.const d)))))
    (e2 := .const (Q.abs (a + -c) + Q.abs (b + -d))) fun _ => Q.eqv_refl' _)

theorem cell_norm {c : CQ} {a : Q} {q : CQ} (h : inCell c a q) :
    R.Le (n1 (cqc q + -cqc c)) (R.ofQ (a + a)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [] (e1 := .abs (.add (.const q.1) (.neg (.const c.1))))
      (e2 := .const (Q.abs (q.1 + -c.1))) fun _ => Q.eqv_refl' _)) (R.le_of_eqv (RE.eqv []
      (e1 := .abs (.add (.const q.2) (.neg (.const c.2)))) (e2 := .const (Q.abs (q.2 + -c.2))) fun _ => Q.eqv_refl' _)))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (Q.abs (q.1 + -c.1))) (.const (Q.abs (q.2 + -c.2))))
      (e2 := .const (Q.abs (q.1 + -c.1) + Q.abs (q.2 + -c.2))) fun _ => Q.eqv_refl' _) (R.ofQ_le (Q.add_le_add h.1 h.2)))

theorem out_absurd {c : CQ} {a : Q} {q : CQ} (h : inCell c a q) (hs : inShr q)
    (ho : (decide (Q.Lt reL (Q.abs c.1 + -a)) || decide (Q.Lt imL (Q.abs c.2 + -a))) = true) : False := by
  -- `|c| ≤ |q| + |c − q| ≤ L + a`
  have key : ∀ {x y L a : Q}, Q.Le (Q.abs (x + -y)) a → Q.Le (Q.abs x) L → Q.Lt L (Q.abs y + -a) → False :=
    fun {x y L a} hxy hx hl => by
      have t := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (x + (y + -x)) y by pring))
        (Q.abs_add_le _ _)) (Q.add_le_add hx (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) hxy))
      exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hl (Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl (-a))) (by pring)))
  rcases xe_bor ho with ho | ho
  · exact key h.1 hs.1 (of_decide_eq_true ho)
  · exact key h.2 hs.2 (of_decide_eq_true ho)

/-! ## The descent -/

theorem tri3c_alg (u q c : C) : Eqv (u + -c) ((u + -q) + (q + -c)) := tri_alg _ _ _

/-- **The quadtree covers the shrunk region.** -/
theorem qt_cover {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {uz : CQ} {hR : Q} {q : CQ} (hs : inShr q) {u : C}
    (hq : R.Le (n1 (u + -cqc q)) (R.ofQ etaL)) (hρ1 : R.Le (n1 u) (R.ofQ rhoM))
    (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    ∀ (T : QT) (c : CQ) (a : Q), chkQT b tab Eb uz hR c a T = true → inCell c a q →
      (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (n1 (Xi (vB b + u)))) ∨
        R.Le (n1 (u + -cqc uz)) (R.ofQ (hR + etaL)) := by
  intro T
  induction T with
  | tile =>
    intro c a hk hcell
    have hT : tileOK b tab Eb c (a + a + etaL) = true := hk
    have hpos : Q.Lt 0 (tileLow b tab c (a + a + etaL) + -tileErr b c (a + a + etaL) Eb) :=
      of_decide_eq_true (xe_band hT).2
    have hu : R.Le (n1 (u + -cqc c)) (R.ofQ (a + a + etaL)) :=
      R.le_of_eqv_of_le (n1_respects (tri3c_alg u (cqc q) (cqc c))) (R.le_trans (normAddB hq (cell_norm hcell))
        (R.ofQ_le (Q.le_of_eqv (by pring))))
    exact Or.inl ⟨_, hpos, tile_nz hr hl ht heR hEb hc hu hρ1 hre4⟩
  | hole =>
    intro c a hk hcell
    have hh : Q.Le (qcNrm (c.1 + -uz.1, c.2 + -uz.2) + (a + a)) hR := by
      have hk' : decide (Q.Le (qcNrm (c.1 + -uz.1, c.2 + -uz.2) + (a + a)) hR) = true := hk
      exact of_decide_eq_true hk'
    refine Or.inr (R.le_of_eqv_of_le (n1_respects (tri3c_alg u (cqc q) (cqc uz))) (R.le_trans
      (normAddB hq (R.le_of_eqv_of_le (n1_respects (tri3c_alg (cqc q) (cqc c) (cqc uz)))
        (normAddB (cell_norm hcell) (norm_cqsub _ _ _ _)))) (R.ofQ_le ?_)))
    exact Q.le_of_eqv_of_le (by pring : Q.Eqv ((Q.abs (c.1 + -uz.1) + Q.abs (c.2 + -uz.2) + (a + a)) + etaL)
      (etaL + ((a + a) + (Q.abs (c.1 + -uz.1) + Q.abs (c.2 + -uz.2))))) (Q.add_le_add hh (Q.le_refl _))
  | out =>
    intro c a hk hcell
    exact absurd (out_absurd hcell hs hk) id
  | split t1 t2 t3 t4 ih1 ih2 ih3 ih4 =>
    intro c a hk hcell
    have hk' : (chkQT b tab Eb uz hR (subC c a false false) (a * invSucc 1) t1 &&
      chkQT b tab Eb uz hR (subC c a true false) (a * invSucc 1) t2 &&
      chkQT b tab Eb uz hR (subC c a false true) (a * invSucc 1) t3 &&
      chkQT b tab Eb uz hR (subC c a true true) (a * invSucc 1) t4) = true := hk
    have a1 := xe_band hk'
    have a2 := xe_band a1.1
    have a3 := xe_band a2.1
    have k1 := a3.1
    have k2 := a3.2
    have k3 := a2.2
    have k4 := a1.2
    obtain ⟨sx, sy, hsub⟩ := cell_split hcell
    cases sx <;> cases sy
    · exact ih1 _ _ k1 hsub
    · exact ih3 _ _ k3 hsub
    · exact ih2 _ _ k2 hsub
    · exact ih4 _ _ k4 hsub

theorem eRm_ok : expOK (rhoM * 3) 30 = true := by decide +kernel

/-- The table tolerance `10⁻¹⁵` and the model error budget `9.5·10⁻⁸`, shared by both centres. -/
abbrev tolC : Q := ⟨1, 1000000000000000, by decide⟩
abbrev EbC : Q := ⟨95, 1000000000, by decide⟩
/-- The model error budget of the third centre (W565), `1.3·10⁻¹⁰`: `E₁ ≈ 1.29·10⁻¹⁰` after W564. -/
abbrev EbC2 : Q := ⟨13, 100000000000, by decide⟩
/-- The model error budget of the fourth centre (W566), `1.2·10⁻¹¹`: `E₁ ≈ 1.126·10⁻¹¹` after the 2000-piece grid
and the split tail bound. -/
abbrev EbC3 : Q := ⟨12, 1000000000000, by decide⟩

/-! ## Locating a real point -/

/-- Clamp into `[−L, L]`. -/
def clampL (L x : Q) : Q := if Q.Le x L then (if Q.Le (-L) x then x else -L) else L

theorem clampL_abs {L : Q} (hL : Q.Le 0 L) (x : Q) : Q.Le (Q.abs (clampL L x)) L := by
  unfold clampL
  split
  · split
    · rename_i h1 h2; exact Q.abs_le_of_bounds h1 h2
    · exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg hL)) (Q.le_refl _))
  · exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg hL)) (Q.le_refl _)

/-- **Clamping a reading**: for `|y| ≤ L + δ` and `|y − x| ≤ e`, `|y − clamp x| ≤ e + δ`. -/
theorem xc_re1 (v0 L : Q) :
    Q.Eqv (-((v0) + (-(-L)))) ((-(v0)) + (-(L))) := by pring

theorem xc_re2 (L δ : Q) :
    Q.Eqv ((L + δ) + (-(L))) (δ) := by pring

theorem xc_re3 (L δ : Q) :
    Q.Eqv ((L + δ) + (-(L))) (δ) := by pring

theorem xc_e0 (e : Q) : Q.Eqv (e + 0) e := by pring

theorem xc_0d (d : Q) : Q.Eqv (0 + d) d := by pring

theorem xc_nn (v0 : Q) : Q.Eqv (-(-(v0))) (v0) := by pring

theorem neg_le_to_lo {X : R} {c : Q} (h : R.Le (-X) (R.ofQ c)) : R.Le (R.ofQ (-c)) X :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c)) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [X] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => xc_nn (v 0))))

theorem clampL_real {L δ e x : Q} {y : R} (hy : R.Le (R.abs y) (R.ofQ (L + δ))) (hyx : R.Le (R.abs (y + -R.ofQ x)) (R.ofQ e))
    (hδ : Q.Le 0 δ) (he : Q.Le 0 e) : R.Le (R.abs (y + -R.ofQ (clampL L x))) (R.ofQ (e + δ)) := by
  have hyx1 := R.le_trans (R.le_abs_self' _) hyx
  have hyx2 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hyx
  have hy1 := R.le_trans (R.le_abs_self' _) hy
  have hy2 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hy
  have ee : R.Le (R.ofQ e) (R.ofQ (e + δ)) := R.ofQ_le (Q.le_of_eqv_of_le (xc_e0 e) (Q.add_le_add (Q.le_refl e) hδ))
  have dd : R.Le (R.ofQ δ) (R.ofQ (e + δ)) := R.ofQ_le (Q.le_of_eqv_of_le (xc_0d δ) (Q.add_le_add he (Q.le_refl δ)))
  unfold clampL
  cases Q.decLe x L with
  | isTrue h1 =>
    cases Q.decLe (-L) x with
    | isTrue _ => exact R.le_trans hyx ee
    | isFalse h2 =>
      -- `x < −L`: `y − (−L) ≤ y − x ≤ e`, `−L − y ≤ δ`
      have hx := Q.lt_of_not_le h2
      refine (fun u t => R.abs_le_of_two (neg_le_to_lo t) u) ?_ ?_
      · exact R.le_trans (R.add_le_add (R.le_refl y) (R.neg_le_neg (R.ofQ_le (Q.le_of_lt hx)))) (R.le_trans hyx1 ee)
      · exact R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const (-L)))))
          (e2 := .add (.neg (.var 0)) (.neg (.const L))) fun v => xc_re1 (v 0) L)) (R.le_trans (R.add_le_add hy2 (R.le_refl _))
          (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (L + δ)) (.neg (.const L))) (e2 := .const δ)
            fun v => xc_re2 L δ)) dd))
  | isFalse h1 =>
    have hx := Q.lt_of_not_le h1
    refine (fun u t => R.abs_le_of_two (neg_le_to_lo t) u) ?_ ?_
    · exact R.le_trans (R.add_le_add hy1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (L + δ)) (.neg (.const L))) (e2 := .const δ) fun v => xc_re3 L δ)) dd)
    · exact R.le_trans (R.le_of_eqv (RE.eqvQ [y, R.ofQ L]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0)))
        (by decide +kernel))) (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt hx))
          (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqvQ [y, R.ofQ x]
        (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
        (by decide +kernel))) (R.le_trans hyx2 ee)))

theorem xc_re4 (v0 ys : Q) :
    Q.Eqv ((v0) + (-(ys))) (-((ys) + (-(v0)))) := by pring

theorem reading_abs (y : R) : R.Le (R.abs (y + -R.ofQ (y.seq rdN))) (R.ofQ (invSucc rdN)) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const (y.seq rdN))))
    (e2 := .neg (.add (.const (y.seq rdN)) (.neg (.var 0)))) fun v => xc_re4 (v 0) (y.seq rdN))) (R.abs_neg_eqv _)) (abs_seq_le y rdN)

theorem cv_d1 : Q.Le 0 dSh := by decide +kernel
theorem cv_d2 : Q.Le 0 (invSucc rdN) := by decide +kernel
theorem cv_d3 : Q.Eqv (reL + dSh) (invSucc 3) := by decide +kernel
theorem cv_d4 : Q.Eqv (imL + dSh) 2 := by decide +kernel
theorem cv_d5 : Q.Le 0 reL := by decide +kernel
theorem cv_d6 : Q.Le 0 imL := by decide +kernel
theorem cv_d7 : Q.Le reL 2 := by decide +kernel
theorem cv_d8 : Q.Le imL 2 := by decide +kernel
theorem cv_d9 : Q.Eqv (invSucc 3 + 2) rhoM := by decide +kernel
theorem cv_sub0 (x : Q) : Q.Eqv (x + -0) x := by pring

set_option maxHeartbeats 4000000 in
/-- **Every point of the region is in a tile or in the hole.** -/
theorem cover_real {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {uz : CQ} {hR : Q} {T : QT} (hT : chkQT b tab Eb uz hR (0, 0) 2 T = true) {u : C}
    (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) (him : R.Le (R.abs u.im) (R.ofQ 2)) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (n1 (Xi (vB b + u)))) ∨ R.Le (n1 (u + -cqc uz)) (R.ofQ (hR + etaL)) := by
  have hδ : Q.Le 0 dSh := cv_d1
  have hE : Q.Le 0 (invSucc rdN) := cv_d2
  have h1 := clampL_real (L := reL) (δ := dSh) (x := u.re.seq rdN)
    (R.le_trans hre (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm' cv_d3)))) (reading_abs _) hδ hE
  have h2 := clampL_real (L := imL) (δ := dSh) (x := u.im.seq rdN)
    (R.le_trans him (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm' cv_d4)))) (reading_abs _) hδ hE
  have hq : R.Le (n1 (u + -cqc (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)))) (R.ofQ etaL) :=
    R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc rdN + dSh))
      (.const (invSucc rdN + dSh))) (e2 := .const etaL) fun _ => Q.eqv_refl' _))
  have hs : inShr (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)) :=
    ⟨clampL_abs cv_d5 _, clampL_abs cv_d6 _⟩
  have hcell : inCell (0, 0) 2 (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)) :=
    ⟨Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' (cv_sub0 (clampL reL (u.re.seq rdN))))) (Q.le_trans hs.1 cv_d7),
     Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' (cv_sub0 (clampL imL (u.im.seq rdN))))) (Q.le_trans hs.2 cv_d8)⟩
  have hρ1 : R.Le (n1 u) (R.ofQ rhoM) :=
    R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const 2))
      (e2 := .const rhoM) fun _ => cv_d9))
  exact qt_cover hr hl ht heR hEb hc hs hq hρ1 hre T (0, 0) 2 hT hcell

/-! ## The table check from stored moments -/

/-- One term of `P_b` from given moments `(M₀, M₁, M₂)`. -/
abbrev termPm (k : Nat) (m : CQ × CQ × CQ) : List CQ :=
  zerosP k (cx3 (tm (qn 1) k) qW2 qW3 m.1 m.2.1 m.2.2)

/-- The three stored moments of degree `k`. -/
abbrev momT (k : Nat) (ps : List PD) : CQ × CQ × CQ := (mq0 k ps, mq1 k ps, mq2 k ps)

theorem termP_eqM (k : Nat) (ps : List PD) : termP k ps = termPm k (momT k ps) := rfl

/-- **`P_b` from a moment table** `M k`, `k ≤ K`. -/
def pratCoefM (M : Nat → CQ × CQ × CQ) : Nat → List CQ
  | 0 => termPm 0 (M 0)
  | K + 1 => addP (pratCoefM M K) (termPm (K + 1) (M (K + 1)))

theorem pratCoef_zeroM {ps : List PD} {M : Nat → CQ × CQ × CQ} (hm : momT 0 ps = M 0) :
    pratCoef ps 0 = pratCoefM M 0 := by
  show termP 0 ps = termPm 0 (M 0)
  rw [termP_eqM, hm]

theorem pratCoef_stepM {ps : List PD} {M : Nat → CQ × CQ × CQ} {K : Nat} (h : pratCoef ps K = pratCoefM M K)
    (hm : momT (K + 1) ps = M (K + 1)) : pratCoef ps (K + 1) = pratCoefM M (K + 1) := by
  show addP (pratCoef ps K) (termP (K + 1) ps) = addP (pratCoefM M K) (termPm (K + 1) (M (K + 1)))
  rw [h, termP_eqM, hm]

/-- The `k`-th entry of a moment table (zero past its end). -/
def nthM : List (CQ × CQ × CQ) → Nat → CQ × CQ × CQ
  | [], _ => (qc0, qc0, qc0)
  | a :: _, 0 => a
  | _ :: L, k + 1 => nthM L k

/-- Equality test of integers as pairs. -/
def zB (a b : Z) : Bool := Nat.beq a.p b.p && Nat.beq a.n b.n

theorem zB_eq : ∀ {a b : Z}, zB a b = true → a = b
  | ⟨p, n⟩, ⟨p', n'⟩, h => by
    have h1 : Nat.beq p p' = true := by
      cases e : Nat.beq p p'
      · have h' := h; unfold zB at h'; rw [e] at h'; exact Bool.noConfusion h'
      · rfl
    have h2 : Nat.beq n n' = true := by
      cases e : Nat.beq n n'
      · have h' := h; unfold zB at h'; rw [h1, e] at h'; exact Bool.noConfusion h'
      · rfl
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]

/-- **Stored moments** from six checked sums. -/
theorem momT_lit {k : Nat} {ps : List PD} {z0 z1 z2 z3 z4 z5 : Z}
    (h0 : zB (momS k (fun p => p.2.1.1) ps) z0 = true) (h1 : zB (momS k (fun p => p.2.1.2) ps) z1 = true)
    (h2 : zB (momS k (fun p => p.2.2.1.1) ps) z2 = true) (h3 : zB (momS k (fun p => p.2.2.1.2) ps) z3 = true)
    (h4 : zB (momS k (fun p => p.2.2.2.1) ps) z4 = true) (h5 : zB (momS k (fun p => p.2.2.2.2) ps) z5 = true) :
    momT k ps = ((momQ k z0, momQ k z1), (momQ k z2, momQ k z3), (momQ k z4, momQ k z5)) := by
  show ((momQ k (momS k (fun p => p.2.1.1) ps), momQ k (momS k (fun p => p.2.1.2) ps)),
    (momQ k (momS k (fun p => p.2.2.1.1) ps), momQ k (momS k (fun p => p.2.2.1.2) ps)),
    (momQ k (momS k (fun p => p.2.2.2.1) ps), momQ k (momS k (fun p => p.2.2.2.2) ps))) = _
  rw [zB_eq h0, zB_eq h1, zB_eq h2, zB_eq h3, zB_eq h4, zB_eq h5]

/-- **The table check from a moment table**: once `P_b = pratCoefM M 40` is established, the check runs on `M`. -/
theorem tabOK_ofM {ps : List PD} {M : Nat → CQ × CQ × CQ} {tab : List CQ} {tol : Q}
    (h : pratCoef ps 40 = pratCoefM M 40)
    (hc : decide (Q.Le (bndP rhoM (addP (pratCoefM M 40) (negP tab))) tol) = true) : tabOK ps tab tol = true := by
  unfold tabOK; rw [h]; exact hc

end C

end TDLean.PureReal
