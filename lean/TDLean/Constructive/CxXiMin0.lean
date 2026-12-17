/-
  TDLean.Constructive.CxXiMin0 -- **EF7c-a: `|ξ| ≥ 1/10` uniformly on the low part of the strip**.

  The W282 certificate at centre `w₀ = 1/4 + 15/8 i` covers `|Re u| ≤ 1/4`, `|Im u| ≤ 2` by 16 tiles and no hole. Each
  tile gives `‖ξ(2(w₀+u))‖ ≥ tileLow − tileErr` (`Cx.tile_nz`); checking that every tile's margin is at least `m₀`
  (`Cx.minQT`, one kernel computation) makes the bound uniform (`Cx.cover_min`): **`‖ξ(2w)‖ ≥ 1/10` for
  `0 ≤ Re w ≤ 1/2`, `−1/8 ≤ Im w ≤ 31/8`** (`Cx.xi_low0`). The smallest margin is `0.1003…`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiCert0

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Every tile's margin is at least `m₀`**, no hole cells, outside cells as in `Cx.chkQT`. -/
def minQT (b : Q) (tab : List CQ) (Eb m0 : Q) : CQ → Q → QT → Bool
  | c, a, .tile => decide (Q.Le m0 (tileLow b tab c (a + a + etaL) + -tileErr b c (a + a + etaL) Eb))
  | _, _, .hole => false
  | c, a, .out => decide (Q.Lt reL (Q.abs c.1 + -a)) || decide (Q.Lt imL (Q.abs c.2 + -a))
  | c, a, .split t1 t2 t3 t4 =>
      minQT b tab Eb m0 (subC c a false false) (a * invSucc 1) t1 &&
      minQT b tab Eb m0 (subC c a true false) (a * invSucc 1) t2 &&
      minQT b tab Eb m0 (subC c a false true) (a * invSucc 1) t3 &&
      minQT b tab Eb m0 (subC c a true true) (a * invSucc 1) t4

theorem qt_min {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {m0 : Q} {q : CQ} (hs : inShr q) {u : Cx}
    (hq : R.Le (norm (u + -cqc q)) (R.ofQ etaL)) (hρ1 : R.Le (norm u) (R.ofQ rhoM))
    (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    ∀ (T : QT) (c : CQ) (a : Q), minQT b tab Eb m0 c a T = true → inCell c a q →
      R.Le (R.ofQ m0) (norm (Xi (vB b + u))) := by
  intro T
  induction T with
  | tile =>
    intro c a hk hcell
    have hm : Q.Le m0 (tileLow b tab c (a + a + etaL) + -tileErr b c (a + a + etaL) Eb) := by
      have hk' : decide (Q.Le m0 (tileLow b tab c (a + a + etaL) + -tileErr b c (a + a + etaL) Eb)) = true := hk
      simpa only [decide_eq_true_eq] using hk'
    have hu : R.Le (norm (u + -cqc c)) (R.ofQ (a + a + etaL)) :=
      R.le_of_eqv_of_le (norm_respects (tri3c_alg u (cqc q) (cqc c))) (R.le_trans (normAddB hq (cell_norm hcell))
        (R.ofQ_le (Q.le_of_eqv (by qrqN))))
    exact R.le_trans (R.ofQ_le hm) (tile_nz hr hl ht heR hEb hc hu hρ1 hre4)
  | hole =>
    intro c a hk _
    exact absurd hk Bool.false_ne_true
  | out =>
    intro c a hk hcell
    exact absurd (out_absurd hcell hs hk) id
  | split t1 t2 t3 t4 ih1 ih2 ih3 ih4 =>
    intro c a hk hcell
    have hk' : (minQT b tab Eb m0 (subC c a false false) (a * invSucc 1) t1 &&
      minQT b tab Eb m0 (subC c a true false) (a * invSucc 1) t2 &&
      minQT b tab Eb m0 (subC c a false true) (a * invSucc 1) t3 &&
      minQT b tab Eb m0 (subC c a true true) (a * invSucc 1) t4) = true := hk
    simp only [Bool.and_eq_true] at hk'
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk'
    obtain ⟨sx, sy, hsub⟩ := cell_split hcell
    cases sx <;> cases sy
    · exact ih1 _ _ k1 hsub
    · exact ih3 _ _ k3 hsub
    · exact ih2 _ _ k2 hsub
    · exact ih4 _ _ k4 hsub

/-- **The uniform covering**: `‖ξ(2(w₀+u))‖ ≥ m₀` on `|Re u| ≤ 1/4`, `|Im u| ≤ 2`. -/
theorem cover_min {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {m0 : Q} {T : QT} (hT : minQT b tab Eb m0 (0, 0) 2 T = true) {u : Cx}
    (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) (him : R.Le (R.abs u.im) (R.ofQ 2)) :
    R.Le (R.ofQ m0) (norm (Xi (vB b + u))) := by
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
  exact qt_min hr hl ht heR hEb hc hs hq hρ1 hre T (0, 0) 2 hT hcell

set_option maxRecDepth 100000 in
/-- **The kernel check**: every tile of the certificate at `15/8` has margin `≥ 1/10`. -/
theorem minQT0_ok : minQT bC0 tabC0 EbC (invSucc 9) ((0 : Q), (0 : Q)) (2 : Q) qt0_0 = true := by decide +kernel

/-- **`‖ξ(2(w₀+u))‖ ≥ 1/10`** on `|Re u| ≤ 1/4`, `|Im u| ≤ 2`, `w₀ = 1/4 + 15/8 i`. -/
theorem xi_low0 {u : Cx} (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) (him : R.Le (R.abs u.im) (R.ofQ 2)) :
    R.Le (R.ofQ (invSucc 9)) (norm (Xi (vB bC0 + u))) :=
  cover_min datP0_ok datP0_len tabC0_ok eRm_ok EbC0_ok ctrC0_ok minQT0_ok hre him

end Cx

end TDLean.Constructive
