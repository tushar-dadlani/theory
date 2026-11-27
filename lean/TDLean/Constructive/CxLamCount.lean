/-
  TDLean.Constructive.CxLamCount -- **W1403: every zero of `L(s, χ₅)` with `|Im s| ≤ 16.75` lies on the critical line,
  and there are exactly eight** (move 21, explicit formula, step E7c-ii-7).

  UNCONDITIONAL. On the rectangle `[−½, 1] × [−67/8, 67/8]` in `w = s/2` (`Cx.rL`: `−1 ≤ Re s ≤ 2`,
  `|Im s| ≤ 16.75`):
  * the four sides split into half-plane pieces (`Cx.CxLamTiles`: base tiles of the polynomial model of W1401 on the
    right edge and the top edge, the rest by `Λ(w̄) = conj Λ(w)` and `Λ(½ − w) = Λ(w)`) give `|Λ| ≥ 1/(4·10⁶ + 1)` on
    the boundary (`Cx.bdlow_of_sides`) and, the quarter turns adding up to `−32`, **the winding number `8`**
    (`Cx.wind_count`, W1402): **`Cx.cdLam`**, the count data `Cx.CData` of `Λ(s, χ₅)`;
  * a sign sample of `Λ(¼ + it/2)` at `t = 0, ±8, ±21/2, ±13, ±33/2` (the certified values of W1399, and
    `Λ(¼ − it/2) = Λ(¼ + it/2)`, `Cx.rlam_neg`) with signs `+, −, +, −, +, −, +, −, +`: eight sign changes;
  * eight equals the count, so by `Cx.LSample.full_listed` (W783): **`Cx.lam5_all_listed`**: every zero of
    `Λ(s, χ₅)` in the rectangle is `¼ + iγ/2` with `Λ(¼ + iγ/2) = 0` real -- **`Cx.lam5_all_online`**: every zero of
    `L(s, χ₅)` with `|Im s| ≤ 16.75` in `−1 ≤ Re s ≤ 2` has `Re s = 1/2` -- and **`Cx.lam5_all_simple`**: all are
    simple, with one positive lower bound for `|Λ'|`. These are the zeros near `±6.65, ±9.83, ±11.96, ±16.06`.

  This is a finite verification of the generalized Riemann hypothesis for one character up to one height, not progress
  on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamTiles
import TDLean.Constructive.CxLamCert

namespace TDLean.Constructive

open Q

open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The count data -/

theorem rL_x1 : Q.Eqv rL.x1 (invSucc 3 + -(mq 3 * invSucc 3)) := by decide
theorem rL_x2 : Q.Eqv rL.x2 (invSucc 3 + mq 3 * invSucc 3) := by decide
theorem rL_y1 : Q.Eqv rL.y1 (0 + -(⟨67, 8, by decide⟩ : Q)) := by decide
theorem rL_y2 : Q.Eqv rL.y2 (0 + (⟨67, 8, by decide⟩ : Q)) := by decide

/-- `rL` lies in the disc `‖z − 1/4‖ ≤ 37/4`. -/
theorem hinL : ∀ z, rL.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (36 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := mq 3 * invSucc 3)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv rL_x1)) hz.1.1) (R.le_of_le_of_eqv hz.1.2 (R.ofQ_eqv rL_x2)))
    (abs_le_half_width (c := 0) (e := ⟨67, 8, by decide⟩) (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv rL_y1)) hz.2.1)
      (R.le_of_le_of_eqv hz.2.2 (R.ofQ_eqv rL_y2))))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide)))

/-- **The boundary lower bound** `|Λ| ≥ 1/(4·10⁶ + 1)` on `∂rL`. -/
theorem lam_bdlow : BdLowF rL lam5F eLam :=
  bdlow_of_sides (lamLine5.E.holo rL_bd) rL_bd sB_ok sR_ok sT_ok sL_ok

/-- **The winding number of `Λ(s, χ₅)` around `∂rL` is `8`.** -/
theorem lam_count : Eqv (windI (lamLine5.E.holo rL_bd) (2 * (2 * eLam + 1) + 1 + 1) rL_bd) (c2pi * ofR (R.ofQ (mq 8))) :=
  wind_count (lamLine5.E.holo rL_bd) rL_bd (by decide) (Nat.le_refl _) lam_bdlow sB_ok sR_ok sT_ok sL_ok
    lam_d1 lam_d2 lam_d3 lam_d4 lam_dloop

/-- **The count data of `Λ(s, χ₅)`** on `rL`. -/
def cdLam : CData lamLine5.E rL where
  M := 9
  hM := rL_bd
  hM1 := by decide
  x0 := invSucc 3
  y0 := 0
  K := 36
  hin := hinL
  B0 := 1
  hx0 := by decide
  hy0 := by decide
  hx1 := by decide
  hx2 := by decide
  c := eLam
  hlow := lam_bdlow
  N := 8
  hcount := lam_count

/-! ## The sign sample on the line -/

/-- **`Λ(¼ − it/2) = Λ(¼ + it/2)`.** -/
theorem rlam_neg (t : R) : R.Eqv (RLam 4 chi5v chi5_bd (-t)) (RLam 4 chi5v chi5_bd t) := by
  have e : Eqv (wLine (-t)) (conj (wLine t)) :=
    ⟨R.eqv_refl _, RE.eqv [t] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0)))
      (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrc⟩
  exact R.eqv_trans (lam5F_resp e).1 (eqv_symm (cj_LamE 4 chi5v chi5_bd eps_one_chi5' (wLine t))).1

theorem rlam_negQ (x : Q) : R.Eqv (RLam 4 chi5v chi5_bd (R.ofQ (-x))) (RLam 4 chi5v chi5_bd (R.ofQ x)) := by
  have e : Eqv (wLine (R.ofQ (-x))) (wLine (-R.ofQ x)) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (-x)))
      (e2 := .mul (.const (invSucc 1)) (.neg (.const x))) fun v => by qrc⟩
  exact R.eqv_trans (lam5F_resp e).1 (rlam_neg _)

/-- The precision of the signs: `1/(5·10⁵ + 1)`. -/
abbrev mLam : Nat := 500000

theorem fpos {x lo : Q} (hlo : R.Le (R.ofQ lo) (RLam 4 chi5v chi5_bd (R.ofQ x)))
    (h : Q.Le (invSucc mLam) lo) : FSg (RLam 4 chi5v chi5_bd) mLam x .pos :=
  R.le_trans (R.ofQ_le h) hlo

theorem fneg {x hi : Q} (hhi : R.Le (RLam 4 chi5v chi5_bd (R.ofQ x)) (R.ofQ hi))
    (h : Q.Le hi (-invSucc mLam)) : FSg (RLam 4 chi5v chi5_bd) mLam x .neg :=
  R.le_trans hhi (R.ofQ_le h)

theorem fpos' {x lo : Q} (hlo : R.Le (R.ofQ lo) (RLam 4 chi5v chi5_bd (R.ofQ x)))
    (h : Q.Le (invSucc mLam) lo) : FSg (RLam 4 chi5v chi5_bd) mLam (-x) .pos :=
  R.le_trans (R.ofQ_le h) (R.le_of_le_of_eqv hlo (R.eqv_symm (rlam_negQ x)))

theorem fneg' {x hi : Q} (hhi : R.Le (RLam 4 chi5v chi5_bd (R.ofQ x)) (R.ofQ hi))
    (h : Q.Le hi (-invSucc mLam)) : FSg (RLam 4 chi5v chi5_bd) mLam (-x) .neg :=
  R.le_trans (R.le_of_eqv_of_le (rlam_negQ x) hhi) (R.ofQ_le h)

/-- The nine sample points `t = −33/2, −13, −21/2, −8, 0, 8, 21/2, 13, 33/2`. -/
def ptsLam : List (Q × Sg) :=
  [(-(lb4 + lb4), .pos), (-(lb3 + lb3), .neg), (-(lb2 + lb2), .pos), (-(lb1 + lb1), .neg), (lb0 + lb0, .pos),
    (lb1 + lb1, .neg), (lb2 + lb2, .pos), (lb3 + lb3, .neg), (lb4 + lb4, .pos)]

set_option maxRecDepth 20000 in
theorem ptsLam_ok : LWf (RLam 4 chi5v chi5_bd) rL mLam 0 17 7 ptsLam :=
  ⟨Q.le_refl _, ⟨by decide, by decide, by decide, fpos' lam5V4.1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fneg' lam5V3.2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fpos' lam5V2.1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fneg' lam5V1.2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fpos lam5V0.1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fneg lam5V1.2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fpos lam5V2.1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fneg lam5V3.2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fpos lam5V4.1 (by decide +kernel)⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The sign sample of `Λ(¼ + it/2, χ₅)` on `[−33/2, 33/2]`.** -/
def sampLam : LSample (RLam 4 chi5v chi5_bd) rL where
  pts := ptsLam
  m := mLam
  g := 0
  T := 17
  μ := 7
  hok := ptsLam_ok

/-- **Eight sign changes: as many as zeros.** -/
theorem sampLam_V : SV.V sampLam.signs = cdLam.N := by decide

/-! ## All the zeros -/

/-- **Every zero of `Λ(s, χ₅)` in the rectangle is `¼ + iγ/2` for a real zero `γ` of `Λ(¼ + it/2)`.** -/
theorem lam5_all_listed {w : Cx} (hw : rL.In w) (h0 : Eqv (lam5F w) (ofR (R.ofQ 0))) :
    ∃ γ : R, R.Eqv (RLam 4 chi5v chi5_bd γ) (R.ofQ 0) ∧ Eqv w (wLine γ) :=
  LSample.full_listed lamLine5 lam5St cdLam sampLam sampLam_V hw h0

/-- **GRH for `L(s, χ₅)` up to height 16.75**: every zero with `−1 ≤ Re s ≤ 2`, `|Im s| ≤ 16.75` has `Re s = 1/2`. -/
theorem lam5_all_online {w : Cx} (hw : rL.In w) (h0 : Eqv (lam5F w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  LSample.full_online lamLine5 lam5St cdLam sampLam sampLam_V hw h0

/-- **All these zeros are simple**, with one positive lower bound for `|Λ'|`. -/
theorem lam5_all_simple :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ w, rL.In w → Eqv (lam5F w) (ofR (R.ofQ 0)) →
      R.Le (R.ofQ q) (norm (LamE' 4 chi5v chi5_bd w)) :=
  LSample.full_simple lamLine5 lam5St cdLam sampLam sampLam_V

end Cx

end TDLean.Constructive
