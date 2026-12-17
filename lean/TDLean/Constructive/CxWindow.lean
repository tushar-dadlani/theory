/-
  TDLean.Constructive.CxWindow -- **L3: a window checker for the zeros of `ξ`, with its soundness theorem.**

  The window of height `y` (in `w = s/2`) is `W(y) = {0 ≤ Re w ≤ 1/2, y ≤ Im w ≤ y + 1/2}`, i.e. the unit window
  `0 ≤ Re s ≤ 1`, `2y ≤ Im s ≤ 2y + 1` of the critical strip. A certificate (`Cx.WinData`) is local: the theta-model data of
  one centre `w₀ = 1/4 + ib` (the 2000 checked pieces, the coefficient table, the model error), one quadtree over a
  single cell `(0, c₂) ± a` of the `u = w − w₀` plane containing the window, and a hole disc `‖u − u_z‖ ≤ hR + η`.
  **`Cx.chkW`** is one Boolean; **`Cx.chkW_sound`**: if `chkW d = true`, and the hole disc holds only zeros on the line
  (a `HoleCert`, W282), then every zero of `ξ` in `W(y)` has `Re w = 1/4`, i.e. `Re s = 1/2`. Nothing is counted from
  height `0`: the argument is the tile covering of W282 (no zero outside the hole) restricted to one window.

  The theta model of W280–W282 is valid for `|w| ≤ 121/8` only, so this checker reaches windows with `Im s ≲ 29`; higher
  windows need a different evaluation of `ξ` (see the L3 note).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The window** `0 ≤ Re w ≤ 1/2`, `y ≤ Im w ≤ y + 1/2` (in `s = 2w`: `0 ≤ Re s ≤ 1`, `2y ≤ Im s ≤ 2y + 1`). -/
def InWin (y : Q) (w : Cx) : Prop :=
  R.Le (R.ofQ 0) w.re ∧ R.Le w.re (R.ofQ (invSucc 1)) ∧ R.Le (R.ofQ y) w.im ∧ R.Le w.im (R.ofQ (y + invSucc 1))

/-- **The certificate data of one window.** -/
structure WinData where
  b : Q
  ps : List PD
  tab : List CQ
  tol : Q
  Eb : Q
  uz : CQ
  hR : Q
  y : Q
  c2 : Q
  a : Q
  T : QT

/-- **The window checker**: the model data of the centre, the quadtree over the cell `(0, c₂) ± a`, and the geometry
(the cell contains the window, with the reading margin `δ'`, inside `|Re u| ≤ 1/4`, `|Im u| ≤ 2`). One Boolean. -/
def chkW (d : WinData) : Bool :=
  runP d.b d.ps 0 && Nat.beq d.ps.length 2000 && tabOK d.ps d.tab d.tol && expOK (rhoM * 3) 30 &&
  decide (Q.Le (E1m d.ps + d.tol) d.Eb) && ctrOK d.b && chkQT d.b d.tab d.Eb d.uz d.hR (0, d.c2) d.a d.T &&
  decide (Q.Le reL d.a) && decide (Q.Le (Q.abs d.c2 + d.a) imL) &&
  decide (Q.Le (d.c2 + -(d.a + dSh)) (d.y + -d.b)) && decide (Q.Le (d.y + invSucc 1 + -d.b) (d.c2 + (d.a + dSh))) &&
  decide (Q.Le (-2) (d.c2 + -(d.a + dSh))) && decide (Q.Le (d.c2 + (d.a + dSh)) 2)


/-- **Building a passing certificate** from its separately checked parts. -/
theorem chkW_of {d : WinData} (hr : runP d.b d.ps 0 = true) (hl : d.ps.length = 2000)
    (ht : tabOK d.ps d.tab d.tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m d.ps + d.tol) d.Eb)
    (hc : ctrOK d.b = true) (hT : chkQT d.b d.tab d.Eb d.uz d.hR (0, d.c2) d.a d.T = true)
    (g1 : Q.Le reL d.a) (g2 : Q.Le (Q.abs d.c2 + d.a) imL) (g3 : Q.Le (d.c2 + -(d.a + dSh)) (d.y + -d.b))
    (g4 : Q.Le (d.y + invSucc 1 + -d.b) (d.c2 + (d.a + dSh))) (g5 : Q.Le (-2) (d.c2 + -(d.a + dSh)))
    (g6 : Q.Le (d.c2 + (d.a + dSh)) 2) : chkW d = true := by
  unfold chkW
  rw [hr, hl, ht, heR, decide_eq_true hEb, hc, hT, decide_eq_true g1, decide_eq_true g2, decide_eq_true g3,
    decide_eq_true g4, decide_eq_true g5, decide_eq_true g6]
  rfl

/-! ## Real-number helpers -/

theorem wnd_shift_le {x : R} {p q : Q} (h : R.Le (R.ofQ p) x) : R.Le (R.ofQ (p + -q)) (x + -R.ofQ q) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (p + -q)) (e2 := .add (.const p) (.neg (.const q)))
    fun _ => by qrc)) (R.add_le_add h (R.le_refl _))

theorem wnd_shift_ge {x : R} {p q : Q} (h : R.Le x (R.ofQ p)) : R.Le (x + -R.ofQ q) (R.ofQ (p + -q)) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const p) (.neg (.const q)))
    (e2 := .const (p + -q)) fun _ => by qrc))

theorem wnd_im_alg (x : R) (c s : Q) :
    R.Eqv ((x + -R.ofQ c) + -R.ofQ (s + -c)) (x + -R.ofQ s) :=
  RE.eqv [x] (e1 := .add (.add (.var 0) (.neg (.const c))) (.neg (.const (s + -c))))
    (e2 := .add (.var 0) (.neg (.const s))) fun _ => by qrc

theorem wnd_im_alg2 (x : R) (c l : Q) :
    R.Eqv ((x + -R.ofQ c) + -R.ofQ l) (x + -R.ofQ (c + l)) :=
  RE.eqv [x] (e1 := .add (.add (.var 0) (.neg (.const c))) (.neg (.const l)))
    (e2 := .add (.var 0) (.neg (.const (c + l)))) fun _ => by qrc

theorem wnd_abs0 (x : R) : R.Eqv (x + -R.ofQ 0) x :=
  RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by qrc

/-! ## The covering of one window -/

/-- **The covering of the window**: every `w ∈ W(y)` has `‖ξ(w)‖ ≥ m > 0` or lies in the hole disc. -/
theorem chkW_cover {d : WinData} (hk : chkW d = true) {w : Cx} (hw : InWin d.y w) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi w))) ∨
      R.Le (norm (w + -(vB d.b + cqc d.uz))) (R.ofQ (d.hR + etaL)) := by
  unfold chkW at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hl⟩, ht⟩, heR⟩, hEb⟩, hc⟩, hT⟩, hRa⟩, hcI⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩ := hk
  have hl' : d.ps.length = 2000 := Nat.eq_of_beq_eq_true hl
  iset u : Cx := w + -vB d.b with hu
  -- the real part
  have hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3)) := re_shiftB d.b hw.1 hw.2.1
  -- the imaginary part, `u.im = w.im − b`
  have him_lo : R.Le (R.ofQ (d.y + -d.b)) u.im := wnd_shift_le hw.2.2.1
  have him_hi : R.Le u.im (R.ofQ (d.y + invSucc 1 + -d.b)) := wnd_shift_ge hw.2.2.2
  have hcA : R.Le (R.abs (u.im + -R.ofQ d.c2)) (R.ofQ (d.a + dSh)) :=
    abs_sub_le_of_R (R.le_trans (R.ofQ_le hg1) him_lo) (R.le_trans him_hi (R.ofQ_le hg2))
  have him2 : R.Le (R.abs u.im) (R.ofQ 2) := by
    have h := abs_sub_le_of_R (x := u.im) (c := 0) (d := 2)
      (R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (by qrq)) hg3))
        (R.le_trans (R.ofQ_le hg1) him_lo))
      (R.le_trans (R.le_trans him_hi (R.ofQ_le hg2)) (R.ofQ_le (Q.le_trans hg4 (Q.le_of_eqv (by qrq)))))
    exact R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (wnd_abs0 _))) h
  -- the rational point
  have hδ : Q.Le 0 dSh := by decide
  have hE : Q.Le 0 (invSucc rdN) := by decide
  have ha0 : Q.Le 0 d.a := Q.le_trans (by decide) hRa
  iset l : Q := clampL d.a (u.im.seq rdN + -d.c2) with hlq
  have h1 := clampL_real (L := reL) (δ := dSh) (x := u.re.seq rdN)
    (R.le_trans hre (R.ofQ_le (Q.le_of_eqv (by decide)))) (reading_abs _) hδ hE
  have hyx : R.Le (R.abs ((u.im + -R.ofQ d.c2) + -R.ofQ (u.im.seq rdN + -d.c2))) (R.ofQ (invSucc rdN)) :=
    R.le_of_eqv_of_le (R.abs_respects (wnd_im_alg _ _ _)) (reading_abs _)
  have h2 := clampL_real (L := d.a) (δ := dSh) (x := u.im.seq rdN + -d.c2) hcA hyx hδ hE
  have h2' : R.Le (R.abs (u.im + -R.ofQ (d.c2 + l))) (R.ofQ (invSucc rdN + dSh)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (wnd_im_alg2 _ _ _))) h2
  have hqn : R.Le (norm (u + -cqc ((clampL reL (u.re.seq rdN), d.c2 + l) : CQ))) (R.ofQ etaL) :=
    R.le_trans (R.add_le_add h1 h2') (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc rdN + dSh))
      (.const (invSucc rdN + dSh))) (e2 := .const etaL) fun _ => Q.eqv_refl _))
  have hl_abs : Q.Le (Q.abs l) d.a := clampL_abs ha0 _
  have hs : inShr ((clampL reL (u.re.seq rdN), d.c2 + l) : CQ) :=
    ⟨clampL_abs (by decide) _, Q.le_trans (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) hl_abs)) hcI⟩
  have hcell : inCell (0, d.c2) d.a ((clampL reL (u.re.seq rdN), d.c2 + l) : CQ) :=
    ⟨Q.le_of_eqv_of_le (Q.abs_respects (by qrq)) (Q.le_trans hs.1 hRa),
     Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv l ((d.c2 + l) + -d.c2) by qrq)) hl_abs⟩
  have hρ1 : R.Le (norm u) (R.ofQ rhoM) :=
    R.le_trans (R.add_le_add hre him2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const 2))
      (e2 := .const rhoM) fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
  rcases qt_cover hr hl' ht heR hEb hc hs hqn hρ1 hre d.T (0, d.c2) d.a hT hcell with ⟨m, hm, hlow⟩ | hhole
  · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hlow (norm_respects (Xi_respects (vshift_alg w (vB d.b))))⟩
  · exact Or.inr (R.le_of_eqv_of_le (norm_respects (eqv_symm (vsub_alg w (vB d.b) (cqc d.uz)))) hhole)

/-- **Soundness of the window checker.** If `chkW d = true` and the hole disc holds only zeros on the critical line,
then every zero of `ξ` in the window `W(y)` lies on the critical line `Re w = 1/4` (`Re s = 1/2`). -/
theorem chkW_sound {d : WinData} (hk : chkW d = true)
    (hhole : ∀ w : Cx, R.Le (norm (w + -(vB d.b + cqc d.uz))) (R.ofQ (d.hR + etaL)) →
      Eqv (Xi w) (ofR (R.ofQ 0)) → R.Eqv w.re (R.ofQ (invSucc 3)))
    {w : Cx} (hw : InWin d.y w) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  rcases chkW_cover hk hw with ⟨m, hm, hlow⟩ | hin
  · exfalso
    have h0 : R.Le (R.ofQ m) (R.ofQ 0) := R.le_trans hlow (R.le_of_eqv (norm_zero_eqv hz))
    exact absurd (Q.lt_of_lt_of_le hm (R.ofQ_le_reflect h0)) (Q.lt_irrefl 0)
  · exact hhole w hin hz

end Cx

end TDLean.Constructive
