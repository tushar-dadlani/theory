/-
  TDLean.Constructive.CxXiCover -- **W282 (part c): covering the box by tiles**.

  A quadtree over the square `|Re u|, |Im u| ≤ 2` (`Cx.QT`): leaves are checked tiles (`Cx.tileOK` on the
  ball of radius `2a + η` around the cell's centre), cells inside the hole around the zero, and cells
  outside the region `|Re u| ≤ 1/4 − δ'`, `|Im u| ≤ 2 − δ'`; the kernel checks the whole tree with one
  Boolean (`Cx.chkQT`). For a rational point `q` of the shrunk region, descending the tree by
  comparisons finds its leaf (`Cx.qt_cover`); a real point `u` of the region is located through its
  reading `(Re u)_N, (Im u)_N`, clamped into the shrunk region (`Cx.cover_real`). So:

      for `|Re u| ≤ 1/4`, `|Im u| ≤ 2`:  `‖ξ(2(w₀ + u))‖ ≥ m > 0`  or  `u` is in the hole.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiPoly
import TDLean.Constructive.CxThetaMom
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational cells -/

/-- The reading index `N = 2³²` and the clamp margin `δ' = 2⁻³⁴`. -/
abbrev rdN : Nat := 2 ^ 32
abbrev dSh : Q := ⟨1, 2 ^ 34, by decide⟩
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

macro "qrq" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; try (push_cast; iring)))

/-- `qrq` without `push_cast` (core `push_cast` loops on the large constants here). -/
macro "qrqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; try iring))

theorem le_of_abs_le_l {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) : Q.Le x (c + a) :=
  Q.le_add_of_abs_sub_le h

theorem le_of_abs_le_r {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) : Q.Le c (x + a) :=
  Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) h)

/-- **Halving**: `|x − c| ≤ a` and `x ≤ c` give `|x − (c − a/2)| ≤ a/2`; `x ≥ c` gives the right half. -/
theorem qhalf_lo {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) (hx : Q.Le x c) :
    Q.Le (Q.abs (x + -(c + -(a * invSucc 1)))) (a * invSucc 1) :=
  abs_sub_le_of (Q.le_of_le_of_eqv hx (by qrq)) (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (by qrq : Q.Eqv
    ((c + -a) + a * invSucc 1) (c + -(a * invSucc 1))) (Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add
      (le_of_abs_le_r h) (Q.le_refl (-a))) (by qrq : Q.Eqv ((x + a) + -a) x)) (Q.le_refl _))) (Q.eqv_refl _))

theorem qhalf_hi {x c a : Q} (h : Q.Le (Q.abs (x + -c)) a) (hx : Q.Le c x) :
    Q.Le (Q.abs (x + -(c + a * invSucc 1))) (a * invSucc 1) :=
  abs_sub_le_of (Q.le_of_le_of_eqv (le_of_abs_le_l h) (by qrq))
    (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_refl _)) (Q.eqv_refl _))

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

theorem norm_cqsub (a b c d : Q) : R.Le (norm (cq a b + -cq c d)) (R.ofQ (Q.abs (a + -c) + Q.abs (b + -d))) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.add (.const a) (.neg (.const c)))) (.abs (.add (.const b) (.neg (.const d)))))
    (e2 := .const (Q.abs (a + -c) + Q.abs (b + -d))) fun _ => Q.eqv_refl _)

theorem cell_norm {c : CQ} {a : Q} {q : CQ} (h : inCell c a q) :
    R.Le (norm (cqc q + -cqc c)) (R.ofQ (a + a)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [] (e1 := .abs (.add (.const q.1) (.neg (.const c.1))))
      (e2 := .const (Q.abs (q.1 + -c.1))) fun _ => Q.eqv_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .abs (.add (.const q.2) (.neg (.const c.2)))) (e2 := .const (Q.abs (q.2 + -c.2))) fun _ => Q.eqv_refl _)))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (Q.abs (q.1 + -c.1))) (.const (Q.abs (q.2 + -c.2))))
      (e2 := .const (Q.abs (q.1 + -c.1) + Q.abs (q.2 + -c.2))) fun _ => Q.eqv_refl _) (R.ofQ_le (Q.add_le_add h.1 h.2)))

theorem out_absurd {c : CQ} {a : Q} {q : CQ} (h : inCell c a q) (hs : inShr q)
    (ho : (decide (Q.Lt reL (Q.abs c.1 + -a)) || decide (Q.Lt imL (Q.abs c.2 + -a))) = true) : False := by
  -- `|c| ≤ |q| + |c − q| ≤ L + a`
  have key : ∀ {x y L a : Q}, Q.Le (Q.abs (x + -y)) a → Q.Le (Q.abs x) L → Q.Lt L (Q.abs y + -a) → False :=
    fun {x y L a} hxy hx hl => by
      have t := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (x + (y + -x)) y by qrq))
        (Q.abs_add_le _ _)) (Q.add_le_add hx (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) hxy))
      exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hl (Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl (-a))) (by qrq)))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
  rcases ho with ho | ho
  · exact key h.1 hs.1 ho
  · exact key h.2 hs.2 ho

/-! ## The descent -/

theorem tri3c_alg (u q c : Cx) : Eqv (u + -c) ((u + -q) + (q + -c)) := tri_alg _ _ _

/-- **The quadtree covers the shrunk region.** -/
theorem qt_cover {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {uz : CQ} {hR : Q} {q : CQ} (hs : inShr q) {u : Cx}
    (hq : R.Le (norm (u + -cqc q)) (R.ofQ etaL)) (hρ1 : R.Le (norm u) (R.ofQ rhoM))
    (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    ∀ (T : QT) (c : CQ) (a : Q), chkQT b tab Eb uz hR c a T = true → inCell c a q →
      (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi (vB b + u)))) ∨
        R.Le (norm (u + -cqc uz)) (R.ofQ (hR + etaL)) := by
  intro T
  induction T with
  | tile =>
    intro c a hk hcell
    have hT : tileOK b tab Eb c (a + a + etaL) = true := hk
    have hpos := (by unfold tileOK at hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.2 :
      Q.Lt 0 (tileLow b tab c (a + a + etaL) + -tileErr b c (a + a + etaL) Eb))
    have hu : R.Le (norm (u + -cqc c)) (R.ofQ (a + a + etaL)) :=
      R.le_of_eqv_of_le (norm_respects (tri3c_alg u (cqc q) (cqc c))) (R.le_trans (normAddB hq (cell_norm hcell))
        (R.ofQ_le (Q.le_of_eqv (by qrqN))))
    exact Or.inl ⟨_, hpos, tile_nz hr hl ht heR hEb hc hu hρ1 hre4⟩
  | hole =>
    intro c a hk hcell
    have hh : Q.Le (qcNrm (c.1 + -uz.1, c.2 + -uz.2) + (a + a)) hR := by
      have hk' : decide (Q.Le (qcNrm (c.1 + -uz.1, c.2 + -uz.2) + (a + a)) hR) = true := hk
      simpa only [decide_eq_true_eq] using hk'
    refine Or.inr (R.le_of_eqv_of_le (norm_respects (tri3c_alg u (cqc q) (cqc uz))) (R.le_trans
      (normAddB hq (R.le_of_eqv_of_le (norm_respects (tri3c_alg (cqc q) (cqc c) (cqc uz)))
        (normAddB (cell_norm hcell) (norm_cqsub _ _ _ _)))) (R.ofQ_le ?_)))
    exact Q.le_of_eqv_of_le (by qrqN : Q.Eqv ((Q.abs (c.1 + -uz.1) + Q.abs (c.2 + -uz.2) + (a + a)) + etaL)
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
    simp only [Bool.and_eq_true] at hk'
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk'
    obtain ⟨sx, sy, hsub⟩ := cell_split hcell
    cases sx <;> cases sy
    · exact ih1 _ _ k1 hsub
    · exact ih3 _ _ k3 hsub
    · exact ih2 _ _ k2 hsub
    · exact ih4 _ _ k4 hsub

theorem eRm_ok : expOK (rhoM * 3) 30 = true := by decide +kernel

/-- The table tolerance `10⁻¹⁵` and the model error budget `9.5·10⁻⁸`, shared by both centres. -/
abbrev tolC : Q := ⟨1, 10 ^ 15, by decide⟩
abbrev EbC : Q := ⟨95, 10 ^ 9, by decide⟩
/-- The model error budget of the third centre (W565), `1.3·10⁻¹⁰`: `E₁ ≈ 1.29·10⁻¹⁰` after W564. -/
abbrev EbC2 : Q := ⟨13, 10 ^ 11, by decide⟩
/-- The model error budget of the fourth centre (W566), `1.2·10⁻¹¹`: `E₁ ≈ 1.126·10⁻¹¹` after the 2000-piece grid
and the split tail bound. -/
abbrev EbC3 : Q := ⟨12, 10 ^ 12, by decide⟩

/-! ## Locating a real point -/

/-- Clamp into `[−L, L]`. -/
def clampL (L x : Q) : Q := if Q.Le x L then (if Q.Le (-L) x then x else -L) else L

theorem clampL_abs {L : Q} (hL : Q.Le 0 L) (x : Q) : Q.Le (Q.abs (clampL L x)) L := by
  unfold clampL
  split
  · split
    · rename_i h1 h2; exact Q.abs_le_of_bounds h1 h2
    · exact Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hL)) (Q.le_refl _))
  · exact Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hL)) (Q.le_refl _)

/-- **Clamping a reading**: for `|y| ≤ L + δ` and `|y − x| ≤ e`, `|y − clamp x| ≤ e + δ`. -/
theorem clampL_real {L δ e x : Q} {y : R} (hy : R.Le (R.abs y) (R.ofQ (L + δ))) (hyx : R.Le (R.abs (y + -R.ofQ x)) (R.ofQ e))
    (hδ : Q.Le 0 δ) (he : Q.Le 0 e) : R.Le (R.abs (y + -R.ofQ (clampL L x))) (R.ofQ (e + δ)) := by
  have hyx1 := R.le_trans (R.le_abs_self' _) hyx
  have hyx2 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hyx
  have hy1 := R.le_trans (R.le_abs_self' _) hy
  have hy2 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hy
  have ee : R.Le (R.ofQ e) (R.ofQ (e + δ)) := R.ofQ_le (Q.le_of_eqv_of_le (by qrq : Q.Eqv (e + 0) e) (Q.add_le_add (Q.le_refl e) hδ))
  have dd : R.Le (R.ofQ δ) (R.ofQ (e + δ)) := R.ofQ_le (Q.le_of_eqv_of_le (by qrq : Q.Eqv (0 + δ) δ) (Q.add_le_add he (Q.le_refl δ)))
  unfold clampL
  split
  · split
    · exact R.le_trans hyx ee
    · -- `x < −L`: `y − (−L) ≤ y − x ≤ e`, `−L − y ≤ δ`
      rename_i _ h2
      have hx := Q.lt_of_not_le h2
      refine R.abs_le_of_both ?_ ?_
      · refine R.le_trans (R.add_le_add (R.le_refl y) (R.neg_le_neg (R.ofQ_le (Q.le_of_lt hx)))) (R.le_trans hyx1 ee)
      · refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const (-L)))))
          (e2 := .add (.neg (.var 0)) (.neg (.const L))) fun v => by qrc)) (R.le_trans (R.add_le_add hy2 (R.le_refl _))
          (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (L + δ)) (.neg (.const L))) (e2 := .const δ)
            fun v => by qrc)) dd))
  · rename_i h1
    have hx := Q.lt_of_not_le h1
    refine R.abs_le_of_both ?_ ?_
    · refine R.le_trans (R.add_le_add hy1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (L + δ)) (.neg (.const L))) (e2 := .const δ) fun v => by qrc)) dd)
    · refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const L))))
        (e2 := .add (.const L) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt hx))
          (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .add (.const x) (.neg (.var 0)))
            (e2 := .neg (.add (.var 0) (.neg (.const x)))) fun v => by qrc)) (R.le_trans hyx2 ee)))

theorem reading_abs (y : R) : R.Le (R.abs (y + -R.ofQ (y.seq rdN))) (R.ofQ (invSucc rdN)) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const (y.seq rdN))))
    (e2 := .neg (.add (.const (y.seq rdN)) (.neg (.var 0)))) fun v => by qrc)) (R.abs_neg_eqv _)) (abs_seq_le y rdN)

/-- **Every point of the region is in a tile or in the hole.** -/
theorem cover_real {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {uz : CQ} {hR : Q} {T : QT} (hT : chkQT b tab Eb uz hR (0, 0) 2 T = true) {u : Cx}
    (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) (him : R.Le (R.abs u.im) (R.ofQ 2)) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi (vB b + u)))) ∨ R.Le (norm (u + -cqc uz)) (R.ofQ (hR + etaL)) := by
  have hδ : Q.Le 0 dSh := by decide
  have hE : Q.Le 0 (invSucc rdN) := by decide
  have h1 := clampL_real (L := reL) (δ := dSh) (x := u.re.seq rdN)
    (R.le_trans hre (R.ofQ_le (Q.le_of_eqv (by decide)))) (reading_abs _) hδ hE
  have h2 := clampL_real (L := imL) (δ := dSh) (x := u.im.seq rdN)
    (R.le_trans him (R.ofQ_le (Q.le_of_eqv (by decide)))) (reading_abs _) hδ hE
  have hq : R.Le (norm (u + -cqc (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)))) (R.ofQ etaL) :=
    R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc rdN + dSh))
      (.const (invSucc rdN + dSh))) (e2 := .const etaL) fun _ => Q.eqv_refl _))
  have hs : inShr (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)) :=
    ⟨clampL_abs (by decide) _, clampL_abs (by decide) _⟩
  have hcell : inCell (0, 0) 2 (clampL reL (u.re.seq rdN), clampL imL (u.im.seq rdN)) :=
    ⟨Q.le_of_eqv_of_le (Q.abs_respects (by qrq)) (Q.le_trans hs.1 (by decide)),
     Q.le_of_eqv_of_le (Q.abs_respects (by qrq)) (Q.le_trans hs.2 (by decide))⟩
  have hρ1 : R.Le (norm u) (R.ofQ rhoM) :=
    R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const 2))
      (e2 := .const rhoM) fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
  exact qt_cover hr hl ht heR hEb hc hs hq hρ1 hre T (0, 0) 2 hT hcell

end Cx

end TDLean.Constructive
