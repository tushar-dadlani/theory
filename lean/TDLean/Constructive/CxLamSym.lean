/-
  TDLean.Constructive.CxLamSym -- **W1403a: half-plane data of `Λ(s, χ₅)` on the boundary of the counting rectangle**
  (move 21, explicit formula, step E7c-ii-7).

  UNCONDITIONAL. The rectangle `[−½, 1] × [−67/8, 67/8]` in `w = s/2` (`Cx.rL`: `−1 ≤ Re s ≤ 2`, `|Im s| ≤ 16.75`).
  * `Cx.LamModel b tab Eb`: a checked run of centre values, an error run, a table and an error bound at the centre
    `¼ + ib` (the hypotheses of `Cx.lam_half`, W1401); **`Cx.tile_LD`**: a checked tile gives `LD e S` for
    `i^q Λ(w)` at every point of the tile;
  * **`Cx.baseR_LD`**, **`Cx.baseT_LD`**: a tile centred on a piece of the right edge `Re w = 1` or of the top edge
    `Im w = 67/8` covers every rational point of the piece;
  * the two symmetries `Λ(w̄) = conj Λ(w)` (`Cx.cj_LamE`) and `Λ(½ − w) = Λ(w)` (`Cx.lamE_refl`) move these to the
    rest of the boundary, with the direction `q` conjugated (`Cx.qnegD`) or kept: **`Cx.sideR_pos`** … **`Cx.sideL_neg`**;
  * `Cx.SideOK_low`, **`Cx.low_real`**: the pieces bound `|Λ|` below at every rational point of a side, hence (uniform
    continuity, `R.nearAB`) at every real point: the boundary hypothesis `Cx.BdLowF` of the count.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamPoly
import TDLean.Constructive.CxWindLoop
import TDLean.Constructive.CxFejerPrep

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `qrc`, then `push_cast; iring` on what is left. -/
macro "qrcn" : tactic => `(tactic| (qrc <;> (push_cast <;> iring)))

/-- Rational identities with `invSucc`. -/
macro "lsq" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem lsym_nn (a : Q) : Q.Eqv (-(-a)) a := by unfold Q.Eqv; simp only [neg_num, neg_den]; iring

theorem lsym_z0 (y : Q) : Q.Eqv y (Q.abs 0 + y) := by
  unfold Q.Eqv; simp [Q.abs, add_num, add_den, show (0 : Q).den = 1 from rfl]
  rw [show ((num 0).natAbs : Int) = 0 from rfl]; iring

theorem lsym_z1 (y : Q) : Q.Eqv y (y + Q.abs 0) := by
  unfold Q.Eqv; simp [Q.abs, add_num, add_den, show (0 : Q).den = 1 from rfl]
  rw [show ((num 0).natAbs : Int) = 0 from rfl]; iring

/-- `Λ(s, χ₅)` as a function of `w = s/2`. -/
abbrev lam5F : Cx → Cx := LamE 4 chi5v chi5_bd

theorem lam5F_resp {a b : Cx} (h : Eqv a b) : Eqv (lam5F a) (lam5F b) := (lamEnt 4 chi5v chi5_bd).eF h

/-! ## Tiles give `LD` -/

/-- **The model at a centre**: a checked run of centre values, an error run, a table and an error bound. -/
def LamModel (b : Q) (tab : List CQ) (Eb : Q) : Prop :=
  ∃ (ps : List PD) (psE : List (Nat × Int)) (tol : Q), runK b ps 0 = true ∧ ps.length = 1000 ∧
    runEk psE 0 = true ∧ psE.length = 1000 ∧ tabOKL ps tab tol = true ∧ expOK (rhoL * 5) 60 = true ∧
    Q.Le (E1L psE ps + tol) Eb

/-- The check of a tile for `LD e S` in the direction `i^q`. -/
def tileLD (b : Q) (tab : List CQ) (Eb : Q) (q : Nat) (u0 : CQ) (r : Q) (e S : Nat) : Bool :=
  htileOK b tab Eb (dirQ q) u0 r &&
    decide (Q.Le (invSucc e) (((dirQ q).1 * (tileC tab u0).1 + -((dirQ q).2 * (tileC tab u0).2)) + -tileD tab u0 r Eb)) &&
    decide (Q.Le (qcNrm (tileC tab u0) + tileD tab u0 r Eb) (mq S))

theorem norm_uQ_mul (q : Nat) (z : Cx) : R.Le (norm (uDir q * z)) (norm z) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (dirQ_norm q) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qrc)))

/-- **A checked tile gives `LD e S` for `i^q Λ`** at every point of the tile. -/
theorem tile_LD {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModel b tab Eb) {q : Nat} {u0 : CQ} {r : Q} {e S : Nat}
    (hc : tileLD b tab Eb q u0 r e S = true) {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r))
    (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) {w : Cx} (hw : Eqv (vB b + u) w) :
    LD e S (uDir q * lam5F w) := by
  obtain ⟨ps, psE, tol, hr, hl, hE, hlE, ht, heR, hEb⟩ := hm
  unfold tileLD at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hh, hlo⟩, hhi⟩ := hc
  obtain ⟨h1, h2, _⟩ := lam_half hr hl hE hlE ht heR hEb hh hu hre
  have ew : Eqv (uDir q * lam5F (vB b + u)) (uDir q * lam5F w) := mul_respects (eqv_refl _) (lam5F_resp hw)
  refine ⟨R.le_trans (R.ofQ_le hlo) (R.le_trans h1 (R.le_of_eqv ew.1)), ?_⟩
  exact R.le_trans (R.le_of_eqv (norm_respects (eqv_symm ew))) (R.le_trans (norm_uQ_mul q _)
    (R.le_trans h2 (R.ofQ_le hhi)))

/-- `|t − (a + c)/2| ≤ (c − a)/2` for `a ≤ t ≤ c`. -/
theorem qmid_abs {a c t : Q} (h1 : Q.Le a t) (h2 : Q.Le t c) :
    Q.Le (Q.abs (t + -((a + c) * invSucc 1))) ((c + -a) * invSucc 1) := by
  refine Q.abs_le_of_bounds (Q.le_of_le_of_eqv (Q.add_le_add h2 (Q.le_refl _)) ?_)
    (Q.le_of_eqv_of_le ?_ (Q.add_le_add h1 (Q.le_refl _)))
  · unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  · unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem norm_cq_le {x y : Q} {r : Q} (h : Q.Le (Q.abs x + Q.abs y) r) : R.Le (norm (cq x y)) (R.ofQ r) :=
  R.le_trans (norm_cq x y) (R.ofQ_le h)

/-- **A tile on the right edge `Re w = 1`**: centre `1 + i(a + c)/2`, radius `(c − a)/2`. -/
theorem baseR_LD {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModel b tab Eb) {q : Nat} {a c : Q} {e S : Nat}
    (hc : tileLD b tab Eb q (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F ⟨R.ofQ 1, R.ofQ t⟩) := by
  intro t h1 h2
  have hu : R.Le (norm (cq (invSucc 3 + invSucc 1) (t + -b) + -cqc (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b)))
      (R.ofQ ((c + -a) * invSucc 1)) := by
    have e : Eqv (cq (invSucc 3 + invSucc 1) (t + -b) + -cqc (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b))
        (cq 0 (t + -((a + c) * invSucc 1))) :=
      ⟨RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1)) (.neg (.const (invSucc 3 + invSucc 1))))
        (e2 := .const 0) fun v => by qrcn,
       RE.eqv [] (e1 := .add (.const (t + -b)) (.neg (.const ((a + c) * invSucc 1 + -b))))
        (e2 := .const (t + -((a + c) * invSucc 1))) fun v => by qrcn⟩
    refine R.le_of_eqv_of_le (norm_respects e) (norm_cq_le ?_)
    exact Q.le_of_eqv_of_le (lsym_z0 _) (qmid_abs h1 h2)
  have hre : R.Le (R.abs (cq (invSucc 3 + invSucc 1) (t + -b)).re) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by decide)))
  refine tile_LD hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (invSucc 3 + invSucc 1))) (e2 := .const 1)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (t + -b))) (e2 := .const t) fun v => by qrcn⟩

/-- **A tile on the top edge `Im w = Y`**: centre `(a + c)/2 + iY`, radius `(c − a)/2`, `−½ ≤ a ≤ c ≤ 1`. -/
theorem baseT_LD {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModel b tab Eb) {q : Nat} {a c Y : Q} {e S : Nat}
    (ha : Q.Le (-invSucc 1) a) (hc1 : Q.Le c 1)
    (hc : tileLD b tab Eb q ((a + c) * invSucc 1 + -invSucc 3, Y + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F ⟨R.ofQ t, R.ofQ Y⟩) := by
  intro t h1 h2
  have hu : R.Le (norm (cq (t + -invSucc 3) (Y + -b) + -cqc ((a + c) * invSucc 1 + -invSucc 3, Y + -b)))
      (R.ofQ ((c + -a) * invSucc 1)) := by
    have e : Eqv (cq (t + -invSucc 3) (Y + -b) + -cqc ((a + c) * invSucc 1 + -invSucc 3, Y + -b))
        (cq (t + -((a + c) * invSucc 1)) 0) :=
      ⟨RE.eqv [] (e1 := .add (.const (t + -invSucc 3)) (.neg (.const ((a + c) * invSucc 1 + -invSucc 3))))
        (e2 := .const (t + -((a + c) * invSucc 1))) fun v => by qrcn,
       RE.eqv [] (e1 := .add (.const (Y + -b)) (.neg (.const (Y + -b)))) (e2 := .const 0) fun v => by qrcn⟩
    refine R.le_of_eqv_of_le (norm_respects e) (norm_cq_le ?_)
    exact Q.le_of_eqv_of_le (lsym_z1 _) (qmid_abs h1 h2)
  have hre : R.Le (R.abs (cq (t + -invSucc 3) (Y + -b)).re) (R.ofQ (invSucc 3 + invSucc 1)) := by
    show R.Le (R.abs (R.ofQ (t + -invSucc 3))) _
    refine R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (Q.abs_le_of_bounds ?_ ?_))
    · exact Q.le_trans (Q.add_le_add (Q.le_trans h2 hc1) (Q.le_refl _)) (by decide)
    · exact Q.le_trans (by decide) (Q.add_le_add (Q.le_trans ha h1) (Q.le_refl _))
  refine tile_LD hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (t + -invSucc 3))) (e2 := .const t)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (Y + -b))) (e2 := .const Y) fun v => by qrcn⟩

/-! ## The two symmetries -/

/-- The conjugate direction: `conj(i^q) = i^{qnegD q}`. -/
def qnegD (q : Nat) : Nat := (4 - q % 4) % 4

theorem cj_rot (p q : Q) (X : Cx) : Eqv (cq p (-q) * conj X) (conj (cq p q * X)) :=
  ⟨RE.eqv [X.re, X.im] (e1 := .add (.mul (.const p) (.var 0)) (.neg (.mul (.const (-q)) (.neg (.var 1)))))
      (e2 := .add (.mul (.const p) (.var 0)) (.neg (.mul (.const q) (.var 1)))) fun v => by qrcn,
    RE.eqv [X.re, X.im] (e1 := .add (.mul (.const p) (.neg (.var 1))) (.mul (.const (-q)) (.var 0)))
      (e2 := .neg (.add (.mul (.const p) (.var 1)) (.mul (.const q) (.var 0)))) fun v => by qrcn⟩

theorem conj_dir (q : Nat) (X : Cx) : Eqv (uDir (qnegD q) * conj X) (conj (uDir q * X)) := by
  have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  show Eqv (cqc (dirR ((4 - q % 4) % 4 % 4)) * conj X) (conj (cqc (dirR (q % 4)) * X))
  rcases this with h | h | h | h <;> rw [h]
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl _)) (cj_rot 1 0 X)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl _)) (cj_rot 0 1 X)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl _)) (cj_rot (-1) 0 X)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl _)) (cj_rot 0 (-1) X)

theorem LD_conj {e S : Nat} {a : Cx} (h : LD e S a) : LD e S (conj a) :=
  ⟨h.1, R.le_of_eqv_of_le (norm_conj a) h.2⟩

/-- **Conjugation**: `Λ(w) = conj Λ(z)` turns `i^q` into `i^{qnegD q}`. -/
theorem LD_cj {e S q : Nat} {z w : Cx} (h : LD e S (uDir q * lam5F z)) (hw : Eqv w (conj z)) :
    LD e S (uDir (qnegD q) * lam5F w) := by
  have e1 : Eqv (lam5F w) (conj (lam5F z)) :=
    eqv_trans (lam5F_resp hw) (eqv_symm (cj_LamE 4 chi5v chi5_bd eps_one_chi5' z))
  exact LD_resp (LD_conj h) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) e1) (conj_dir q _)))

/-- **Reflection**: `Λ(w) = Λ(z)` for `w = ½ − z`. -/
theorem LD_rf {e S q : Nat} {z w : Cx} (h : LD e S (uDir q * lam5F z)) (hw : Eqv w (hf + -z)) :
    LD e S (uDir q * lam5F w) :=
  LD_resp h (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (lam5F_resp hw) (lamE_refl 4 chi5v chi5_bd eps_one_chi5' _))))

/-! ## The counting rectangle and its sides -/

/-- `Y = 67/8`. -/
abbrev YLm : Q := ⟨67, 8, by decide⟩

/-- **The counting rectangle** `[−½, 1] × [−67/8, 67/8]` (`w = s/2`). -/
def rL : Rct := ⟨⟨-1, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨-67, 8, by decide⟩, ⟨67, 8, by decide⟩, by decide, by decide⟩

theorem rL_bd : rL.Bd 9 := ⟨by decide, by decide, by decide, by decide⟩

theorem vpR_pt {t : Q} (h1 : Q.Le rL.y1 t) (h2 : Q.Le t rL.y2) :
    Eqv (vp rL.x2 rL.y1 rL.y2 (R.ofQ t)) ⟨R.ofQ 1, R.ofQ t⟩ := ⟨R.eqv_refl _, clamp_self h1 h2⟩

theorem vpL_pt {t : Q} (h1 : Q.Le rL.y1 t) (h2 : Q.Le t rL.y2) :
    Eqv (vp rL.x1 rL.y1 rL.y2 (R.ofQ t)) ⟨R.ofQ (-invSucc 1), R.ofQ t⟩ :=
  ⟨RE.eqv [] (e1 := .const rL.x1) (e2 := .const (-invSucc 1)) fun v => by simp only [RE.ev]; decide, clamp_self h1 h2⟩

theorem hpT_pt {t : Q} (h1 : Q.Le rL.x1 t) (h2 : Q.Le t rL.x2) :
    Eqv (hp rL.y2 rL.x1 rL.x2 (R.ofQ t)) ⟨R.ofQ t, R.ofQ YLm⟩ := ⟨clamp_self h1 h2, R.eqv_refl _⟩

theorem hpB_pt {t : Q} (h1 : Q.Le rL.x1 t) (h2 : Q.Le t rL.x2) :
    Eqv (hp rL.y1 rL.x1 rL.x2 (R.ofQ t)) ⟨R.ofQ t, R.ofQ (-YLm)⟩ :=
  ⟨clamp_self h1 h2, RE.eqv [] (e1 := .const rL.y1) (e2 := .const (-YLm)) fun v => by simp only [RE.ev]; decide⟩

/-- The right-edge base predicate and the top-edge base predicate. -/
abbrev BR (e S q : Nat) (a c : Q) : Prop := ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F ⟨R.ofQ 1, R.ofQ t⟩)
abbrev BT (e S q : Nat) (a c : Q) : Prop := ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F ⟨R.ofQ t, R.ofQ YLm⟩)

section Sides
variable {e S q : Nat} {a c : Q}

theorem sideR_pos (h : BR e S q a c) (h1 : Q.Le rL.y1 a) (h2 : Q.Le c rL.y2) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F (vp rL.x2 rL.y1 rL.y2 (R.ofQ t))) := fun t u1 u2 =>
  LD_resp (h t u1 u2) (mul_respects (eqv_refl _) (lam5F_resp (eqv_symm (vpR_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)))))

theorem sideR_neg (h : BR e S q a c) {a' c' : Q} (ha : Q.Le (-c) a') (hc : Q.Le c' (-a)) (h1 : Q.Le rL.y1 a')
    (h2 : Q.Le c' rL.y2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q' * lam5F (vp rL.x2 rL.y1 rL.y2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  have b := h (-t) (Q.le_of_eqv_of_le (lsym_nn a) (Q.neg_le_neg' (Q.le_trans u2 hc)))
    (Q.le_of_le_of_eqv (Q.neg_le_neg' (Q.le_trans ha u1)) (lsym_nn c))
  refine LD_cj b (eqv_trans (vpR_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .const t) (e2 := .neg (.const (-t))) fun v => by qrcn⟩

theorem sideT_pos (h : BT e S q a c) (h1 : Q.Le rL.x1 a) (h2 : Q.Le c rL.x2) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * lam5F (hp rL.y2 rL.x1 rL.x2 (R.ofQ t))) := fun t u1 u2 =>
  LD_resp (h t u1 u2) (mul_respects (eqv_refl _) (lam5F_resp (eqv_symm (hpT_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)))))

theorem sideT_neg (h : BT e S q a c) {a' c' : Q} (ha : Q.Le (invSucc 1 + -c) a') (hc : Q.Le c' (invSucc 1 + -a))
    (h1 : Q.Le rL.x1 a') (h2 : Q.Le c' rL.x2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q' * lam5F (hp rL.y2 rL.x1 rL.x2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  have b := h (invSucc 1 + -t)
    (Q.le_of_eqv_of_le (by lsq) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans u2 hc))))
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans ha u1))) (by lsq))
  -- `t + iY = ½ − ((½ − t) − iY)`, and `(½ − t) − iY = conj((½ − t) + iY)`
  have p := hpT_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)
  have c1 : LD e S (uDir (qnegD q) * lam5F ⟨R.ofQ (invSucc 1 + -t), -R.ofQ YLm⟩) :=
    LD_cj b ⟨R.eqv_refl _, R.eqv_refl _⟩
  refine LD_rf c1 (eqv_trans p ?_)
  exact ⟨RE.eqv [] (e1 := .const t) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 1 + -t))))
      fun v => by qrcn,
    RE.eqv [] (e1 := .const YLm) (e2 := .add (.const 0) (.neg (.neg (.const YLm)))) fun v => by qrcn⟩

theorem sideB_pos (h : BT e S q a c) (h1 : Q.Le rL.x1 a) (h2 : Q.Le c rL.x2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q' * lam5F (hp rL.y1 rL.x1 rL.x2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  refine LD_cj (h t u1 u2) (eqv_trans (hpB_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-YLm)) (e2 := .neg (.const YLm)) fun v => by qrcn⟩

theorem sideB_neg (h : BT e S q a c) {a' c' : Q} (ha : Q.Le (invSucc 1 + -c) a') (hc : Q.Le c' (invSucc 1 + -a))
    (h1 : Q.Le rL.x1 a') (h2 : Q.Le c' rL.x2) :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q * lam5F (hp rL.y1 rL.x1 rL.x2 (R.ofQ t))) := by
  intro t u1 u2
  have b := h (invSucc 1 + -t)
    (Q.le_of_eqv_of_le (by lsq) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans u2 hc))))
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans ha u1))) (by lsq))
  refine LD_rf b (eqv_trans (hpB_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const t) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 1 + -t))))
      fun v => by qrcn,
    RE.eqv [] (e1 := .const (-YLm)) (e2 := .add (.const 0) (.neg (.const YLm))) fun v => by qrcn⟩

theorem sideL_pos (h : BR e S q a c) (h1 : Q.Le rL.y1 a) (h2 : Q.Le c rL.y2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q' * lam5F (vp rL.x1 rL.y1 rL.y2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  -- `−½ + it = ½ − (1 − it)`, and `1 − it = conj(1 + it)`
  have c1 : LD e S (uDir (qnegD q) * lam5F ⟨R.ofQ 1, -R.ofQ t⟩) := LD_cj (h t u1 u2) ⟨R.eqv_refl _, R.eqv_refl _⟩
  refine LD_rf c1 (eqv_trans (vpL_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const (-invSucc 1)) (e2 := .add (.const (invSucc 1)) (.neg (.const 1))) fun v => by qrcn,
    RE.eqv [] (e1 := .const t) (e2 := .add (.const 0) (.neg (.neg (.const t)))) fun v => by qrcn⟩

theorem sideL_neg (h : BR e S q a c) {a' c' : Q} (ha : Q.Le (-c) a') (hc : Q.Le c' (-a)) (h1 : Q.Le rL.y1 a')
    (h2 : Q.Le c' rL.y2) :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q * lam5F (vp rL.x1 rL.y1 rL.y2 (R.ofQ t))) := by
  intro t u1 u2
  have b := h (-t) (Q.le_of_eqv_of_le (lsym_nn a) (Q.neg_le_neg' (Q.le_trans u2 hc)))
    (Q.le_of_le_of_eqv (Q.neg_le_neg' (Q.le_trans ha u1)) (lsym_nn c))
  refine LD_rf b (eqv_trans (vpL_pt (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const (-invSucc 1)) (e2 := .add (.const (invSucc 1)) (.neg (.const 1))) fun v => by qrcn,
    RE.eqv [] (e1 := .const t) (e2 := .add (.const 0) (.neg (.const (-t)))) fun v => by qrcn⟩

end Sides

/-! ## The boundary lower bound at real points -/

theorem LD_norm {e S q : Nat} {z : Cx} (h : LD e S (uDir q * z)) : R.Le (R.ofQ (invSucc e)) (norm z) :=
  R.le_trans h.1 (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (norm_uQ_mul q z)))

/-- **The pieces bound `|γ|` below at every rational point of the side.** -/
theorem SideOK_low {γ : R → Cx} {e S : Nat} : ∀ (rest : List (Q × Nat)) (a : Q) (q : Nat) (b : Q),
    SideOK γ e S a q rest b → ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ (invSucc e)) (norm (γ (R.ofQ t)))
  | [], _, _, _, h, t, h1, h2 => LD_norm (h.2 t h1 h2)
  | (t1, q1) :: rest, _, _, b, h, t, h1, h2 => by
    by_cases ht : Q.Le t t1
    · exact LD_norm (h.2.1 t h1 ht)
    · exact SideOK_low rest t1 q1 b h.2.2.2 t (Q.le_of_not_le' ht) h2

theorem q3_omega (W : Nat) :
    Q.Le (invSucc (3 * W + 2) + (invSucc (3 * W + 2) + invSucc (3 * W + 2))) (invSucc W) := by
  refine Q.le_of_eqv ?_
  unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **From rational points to real points**: a uniformly continuous `γ` with `|γ| ≥ L` at every rational point of
`[a, b]` has `|γ| ≥ L` on `[a, b]`. -/
theorem low_real {γ : R → Cx} {M : Nat} {ω : Nat → Nat} (hγu : UCI γ M ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {L : Q}
    (hq : ∀ q : Q, Q.Le a q → Q.Le q b → R.Le (R.ofQ L) (norm (γ (R.ofQ q))))
    {s : R} (h1 : R.Le (R.ofQ a) s) (h2 : R.Le s (R.ofQ b)) : R.Le (R.ofQ L) (norm (γ s)) := by
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have hn := R.nearAB hab h1 h2 (3 * ω k + 2)
  have hqa := Q.clampAB_ge hab (s.seq (3 * ω k + 2))
  have hqb := Q.clampAB_le (a := a) (b := b) (s.seq (3 * ω k + 2))
  generalize Q.clampAB a b (s.seq (3 * ω k + 2)) = q at hn hqa hqb
  have hL := hq q hqa hqb
  have hqR : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq M)) :=
    R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv q)) (R.ofQ_le (qabs_between ha hb hqa hqb))
  have hsM : R.Le (R.abs s) (R.ofQ (mq M)) := R.abs_le_of_both
    (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (abs_ofQ_le hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
      (abs_ofQ_le ha)))
  have hd : R.Le (R.abs (R.ofQ q + -s)) (R.ofQ (invSucc (ω k))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [s]
      (e1 := .add (.const q) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.const q)))) fun v => by qrc))
      (R.abs_neg_eqv _))) (R.le_trans hn (R.ofQ_le (q3_omega _)))
  have hu := hγu k (R.ofQ q) s hqR hsM hd
  have tri : R.Le (norm (γ (R.ofQ q))) (norm (γ s) + norm (γ (R.ofQ q) + -γ s)) :=
    R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [γ (R.ofQ q), γ s] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))))
      (norm_add_le _ _)
  refine R.le_trans hL (R.le_trans tri (R.add_le_add (R.le_refl _) (R.le_trans hu (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .const (invSucc k)) (e2 := .const (ofInt ((1 : Nat) : Int) * invSucc k)) fun v => by qrcn

/-- **A horizontal side of half-plane pieces bounds `|F|` below at every real point.** -/
theorem low_side_h {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {M : Nat} (hM : r.Bd M) {y : Q}
    (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) {e S q : Nat} {rest : List (Q × Nat)}
    (hS : SideOK (fun t => F (hp y r.x1 r.x2 t)) e S r.x1 q rest r.x2) (t : R) :
    R.Le (R.ofQ (invSucc e)) (norm (F (hp y r.x1 r.x2 t))) := by
  have hs1 := R.clampQ_lo r.x1 r.x2 t
  have hs2 := R.clampQ_hi (Q.le_of_lt r.hx) t
  have ep : Eqv (hp y r.x1 r.x2 (R.clampQ r.x1 r.x2 t)) (hp y r.x1 r.x2 t) := ⟨R.clampQ_eqv hs1 hs2, R.eqv_refl _⟩
  have l := low_real (hp_uci h.uF hy1 hy2 M) (Q.le_of_lt r.hx) hM.x1 hM.x2
    (fun q h1 h2 => SideOK_low rest _ _ _ hS q h1 h2) hs1 hs2
  exact R.le_of_le_of_eqv l (norm_respects (h.eF ep))

/-- **A vertical side of half-plane pieces bounds `|F|` below at every real point.** -/
theorem low_side_v {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {M : Nat} (hM : r.Bd M) {x : Q}
    (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) {e S q : Nat} {rest : List (Q × Nat)}
    (hS : SideOK (fun t => F (vp x r.y1 r.y2 t)) e S r.y1 q rest r.y2) (t : R) :
    R.Le (R.ofQ (invSucc e)) (norm (F (vp x r.y1 r.y2 t))) := by
  have hs1 := R.clampQ_lo r.y1 r.y2 t
  have hs2 := R.clampQ_hi (Q.le_of_lt r.hy) t
  have ep : Eqv (vp x r.y1 r.y2 (R.clampQ r.y1 r.y2 t)) (vp x r.y1 r.y2 t) := ⟨R.eqv_refl _, R.clampQ_eqv hs1 hs2⟩
  have l := low_real (vp_uci0 h.uF hx1 hx2 M) (Q.le_of_lt r.hy) hM.y1 hM.y2
    (fun q h1 h2 => SideOK_low rest _ _ _ hS q h1 h2) hs1 hs2
  exact R.le_of_le_of_eqv l (norm_respects (h.eF ep))

/-- **The boundary lower bound** from the four sides. -/
theorem bdlow_of_sides {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {M : Nat} (hM : r.Bd M) {e S : Nat}
    {qB qR qT qL : Nat} {rB rR rT rL' : List (Q × Nat)}
    (hB : SideOK (fun t => F (hp r.y1 r.x1 r.x2 t)) e S r.x1 qB rB r.x2)
    (hR : SideOK (fun t => F (vp r.x2 r.y1 r.y2 t)) e S r.y1 qR rR r.y2)
    (hT : SideOK (fun t => F (hp r.y2 r.x1 r.x2 t)) e S r.x1 qT rT r.x2)
    (hL : SideOK (fun t => F (vp r.x1 r.y1 r.y2 t)) e S r.y1 qL rL' r.y2) : BdLowF r F e := fun t =>
  ⟨low_side_h h hM (Q.le_refl _) (Q.le_of_lt r.hy) hB t, low_side_h h hM (Q.le_of_lt r.hy) (Q.le_refl _) hT t,
    low_side_v h hM (Q.le_refl _) (Q.le_of_lt r.hx) hL t, low_side_v h hM (Q.le_of_lt r.hx) (Q.le_refl _) hR t⟩

end Cx

end TDLean.Constructive
