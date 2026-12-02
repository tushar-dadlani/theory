/-
  TDLean.Millennium.GRHp3SymG -- **GRH for `E_3`, counting, step 5: half-plane data of `Λ_3` on the boundary of the
  counting rectangle** (choice-free).

  In the coordinate `z = w − 3/4` the line `Re w = 1` is `Re z = 1/4` and `w ↦ 2 − w` is `z ↦ 1/2 − z`, the
  normalisation of the generic count (`CxLineCount`, `CxCountFull`, `CxWindHalf`):
  * **`FG`**: `F(z) = Λ_3(3/4 + z)` with its entire data `FEntG` (`Ent.aff`); `F(1/4 + it/2) = Λ_3(1 + it/2)` is
    real (`F3Line`, the line function `RF3 t = Λ_3(1 + it/2)`);
  * `FG_cj`: `F(z̄) = conj F(z)`, `FG_rf`: `F(1/2 − z) = F(z)`;
  * `LamModelG N ρ K b tab Eb`: a checked run of centre values at `1 + ib`, an error run, a table and an error bound;
    **`tile_LDG`**: a checked tile gives `LD e S` for `i^q F(z)` at every point of the tile;
    `baseR_LDG`, `baseT_LDG`: tiles on the right edge `Re z = 1` (`Re w = 7/4`) and on the top edge `Im z = Y`;
  * the symmetries move these to the rest of the boundary of `rG Y = [−1/2, 1] × [−Y, Y]` (`1/4 ≤ Re w ≤ 7/4`):
    `sideR_posG` … `sideL_negG`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3PolyG
import TDLean.Millennium.GRHp3CoefG
import TDLean.Constructive.CxLamSym

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `F(z) = Λ_3(3/4 + z)` -/

/-- `c = cP 3` with its bound. -/
abbrev c3S : CBd (cP 3) 6 := cP_bd (by decide)

/-- The shift `3/4`. -/
abbrev z34 : Cx := ofR (R.ofQ ⟨3, 4, by decide⟩)

theorem z34_norm : R.Le (norm z34) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))))
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

/-- **`F(z) = Λ_3(3/4 + z)`.** -/
abbrev FG (z : Cx) : Cx := LamP 3 1 (cP 3) c3S (z34 + ofR (R.ofQ (mq 1)) * z)
abbrev FG' (z : Cx) : Cx := ofR (R.ofQ (mq 1)) * LamP' 3 (cP 3) c3S 1 (z34 + ofR (R.ofQ (mq 1)) * z)

/-- **`F` as an entire function.** -/
def FEntG : Ent FG FG' := (lamEntPG 3 (cP 3) c3S 1).aff z34 z34_norm 1

theorem FG_resp {a b : Cx} (h : Eqv a b) : Eqv (FG a) (FG b) := FEntG.eF h

theorem LamP3_resp {a b : Cx} (h : Eqv a b) : Eqv (LamP 3 1 (cP 3) c3S a) (LamP 3 1 (cP 3) c3S b) :=
  (lamEntPG 3 (cP 3) c3S 1).eF h

/-- `F(1/4 + ib + u) = Λ_3(1 + ib + u)`. -/
theorem FG_vB (b : Q) (u : Cx) : Eqv (FG (vB b + u)) (LamP 3 1 (cP 3) c3S (vG b + u)) :=
  LamP3_resp ⟨RE.eqv [u.re, u.im] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1))
      (.add (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const 0) (.add (.const b) (.var 1))))))
      (e2 := .add (.const 1) (.var 0)) fun v => by qrcG,
    RE.eqv [u.re, u.im] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.add (.const b) (.var 1)))
      (.mul (.const 0) (.add (.const (invSucc 3)) (.var 0)))))
      (e2 := .add (.const b) (.var 1)) fun v => by qrcG⟩

/-- `F(1/4 + it/2) = Λ_3(1 + it/2)`. -/
theorem FG_line (t : R) : Eqv (FG (wLine t)) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ (invSucc 1) * t))) :=
  LamP3_resp ⟨RE.eqv [t] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1)) (.const (invSucc 3)))
      (.neg (.mul (.const 0) (.mul (.const (invSucc 1)) (.var 0)))))) (e2 := .const 1) fun v => by qrcG,
    RE.eqv [t] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.mul (.const (invSucc 1)) (.var 0)))
      (.mul (.const 0) (.const (invSucc 3))))) (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrcG⟩

/-- `Λ_3(1 + it/2)`, real. -/
abbrev RF3 (t : R) : R := (FG (wLine t)).re

/-- **The line function of `F`.** -/
def F3Line : LineFn FG FG' RF3 :=
  LineFn.ofReal FEntG fun t => R.eqv_trans (FG_line t).2 (LamP_line_imG 3 (cP 3) c3S _)

/-- **`F(z̄) = conj F(z)`.** -/
theorem FG_cj (z : Cx) : Eqv (FG (conj z)) (conj (FG z)) :=
  eqv_trans (LamP3_resp (eqv_symm (eqv_trans (cj_add _ _) (add_respects (cj_ofR _) (cj_Rmul _ _)))))
    (eqv_symm (cj_LamPG 3 (cP 3) c3S 1 _))

/-- **`F(1/2 − z) = F(z)`.** -/
theorem FG_rf (z : Cx) : Eqv (FG (hf + -z)) (FG z) := by
  have e : Eqv (z34 + ofR (R.ofQ (mq 1)) * (hf + -z)) (two + -(z34 + ofR (R.ofQ (mq 1)) * z)) :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1))
        (.add (.const (invSucc 1)) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.var 1)))))))
        (e2 := .add (.const (mq 2)) (.neg (.add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1)) (.var 0))
          (.neg (.mul (.const 0) (.var 1))))))) fun v => by qrcG,
     RE.eqv [z.re, z.im] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.add (.const 0) (.neg (.var 1))))
        (.mul (.const 0) (.add (.const (invSucc 1)) (.neg (.var 0))))))
        (e2 := .add (.const 0) (.neg (.add (.const 0) (.add (.mul (.const (mq 1)) (.var 1))
          (.mul (.const 0) (.var 0)))))) fun v => by qrcG⟩
  exact eqv_trans (LamP3_resp e) (eqv_trans (LamP_symm 3 1 (cP 3) c3S (by decide) _) (one_mul_eqv _))

/-! ## Tiles give `LD` -/

/-- **The model at a centre `1 + ib`**: a checked run of centre values, an error run, a table and an error bound. -/
def LamModelG (N ρ : Q) (K : Nat) (b : Q) (tab : List CQ) (Eb : Q) : Prop :=
  ∃ (ps : List PD) (psE : List (Nat × Int)) (tol : Q), runKG b ps 0 = true ∧ ps.length = 500 ∧
    runE2G N psE 0 = true ∧ psE.length = 500 ∧ tabOKG ρ K ps tab tol = true ∧ expOK (ρ * 5) 60 = true ∧
    Q.Le (EmG1G psE ps ρ K + tol) Eb

/-- The check of a tile for `LD e S` in the direction `i^q`. -/
def tileLDG (N ρ b : Q) (tab : List CQ) (Eb : Q) (q : Nat) (u0 : CQ) (r : Q) (e S : Nat) : Bool :=
  htileOKG N b ρ tab Eb (dirQ q) u0 r &&
    decide (Q.Le (invSucc e) (((dirQ q).1 * (tileCG tab u0).1 + -((dirQ q).2 * (tileCG tab u0).2)) + -tileDG tab u0 r Eb)) &&
    decide (Q.Le (qcNrm (tileCG tab u0) + tileDG tab u0 r Eb) (mq S))

/-- **A checked tile gives `LD e S` for `i^q F`** at every point of the tile. -/
theorem tile_LDG {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelG N ρ K b tab Eb) {q : Nat}
    {u0 : CQ} {r : Q} {e S : Nat} (hc : tileLDG N ρ b tab Eb q u0 r e S = true) {u : Cx}
    (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) {w : Cx}
    (hw : Eqv (vB b + u) w) : LD e S (uDir q * FG w) := by
  obtain ⟨ps, psE, tol, hr, hl, hE, hlE, ht, heR, hEb⟩ := hm
  unfold tileLDG at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hh, hlo⟩, hhi⟩ := hc
  obtain ⟨h1, h2, _⟩ := lam_halfG (cP 3) c3S cP3_ct3 hr hl hE hlE ht heR hEb hh hu hre
  have ew : Eqv (uDir q * LamP 3 1 (cP 3) c3S (vG b + u)) (uDir q * FG w) :=
    mul_respects (eqv_refl _) (eqv_trans (eqv_symm (FG_vB b u)) (FG_resp hw))
  refine ⟨R.le_trans (R.ofQ_le hlo) (R.le_trans h1 (R.le_of_eqv ew.1)), ?_⟩
  exact R.le_trans (R.le_of_eqv (norm_respects (eqv_symm ew))) (R.le_trans (norm_uQ_mul q _)
    (R.le_trans (R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_refl _))) h2) (R.ofQ_le hhi)))

/-- **A tile on the right edge `Re z = 1`**: centre `1 + i(a + c)/2`, radius `(c − a)/2`. -/
theorem baseR_LDG {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelG N ρ K b tab Eb) {q : Nat}
    {a c : Q} {e S : Nat}
    (hc : tileLDG N ρ b tab Eb q (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ 1, R.ofQ t⟩) := by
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
  refine tile_LDG hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (invSucc 3 + invSucc 1))) (e2 := .const 1)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (t + -b))) (e2 := .const t) fun v => by qrcn⟩

/-- **A tile on the top edge `Im z = Y`**: centre `(a + c)/2 + iY`, radius `(c − a)/2`, `−½ ≤ a ≤ c ≤ 1`. -/
theorem baseT_LDG {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelG N ρ K b tab Eb) {q : Nat}
    {a c Y : Q} {e S : Nat} (ha : Q.Le (-invSucc 1) a) (hc1 : Q.Le c 1)
    (hc : tileLDG N ρ b tab Eb q ((a + c) * invSucc 1 + -invSucc 3, Y + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ t, R.ofQ Y⟩) := by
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
  refine tile_LDG hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (t + -invSucc 3))) (e2 := .const t)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (Y + -b))) (e2 := .const Y) fun v => by qrcn⟩

/-! ## The two symmetries -/

/-- **Conjugation**: `F(w) = conj F(z)` turns `i^q` into `i^{qnegD q}`. -/
theorem LD_cjG {e S q : Nat} {z w : Cx} (h : LD e S (uDir q * FG z)) (hw : Eqv w (conj z)) :
    LD e S (uDir (qnegD q) * FG w) := by
  have e1 : Eqv (FG w) (conj (FG z)) := eqv_trans (FG_resp hw) (FG_cj z)
  exact LD_resp (LD_conj h) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) e1) (conj_dir q _)))

/-- **Reflection**: `F(w) = F(z)` for `w = ½ − z`. -/
theorem LD_rfG {e S q : Nat} {z w : Cx} (h : LD e S (uDir q * FG z)) (hw : Eqv w (hf + -z)) :
    LD e S (uDir q * FG w) :=
  LD_resp h (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (FG_resp hw) (FG_rf _))))

/-! ## The counting rectangle and its sides -/

/-- **The counting rectangle** `[−½, 1] × [−Y, Y]` in `z = w − 3/4`, i.e. `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ Y`. -/
def rG (Y : Q) (h : Q.Lt (-Y) Y) : Rct := ⟨⟨-1, 2, by decide⟩, ⟨1, 1, by decide⟩, -Y, Y, by decide, h⟩

section Sides

variable {Y : Q} {hY : Q.Lt (-Y) Y}

theorem vpR_ptG {t : Q} (h1 : Q.Le (rG Y hY).y1 t) (h2 : Q.Le t (rG Y hY).y2) :
    Eqv (vp (rG Y hY).x2 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t)) ⟨R.ofQ 1, R.ofQ t⟩ := ⟨R.eqv_refl _, clamp_self h1 h2⟩

theorem vpL_ptG {t : Q} (h1 : Q.Le (rG Y hY).y1 t) (h2 : Q.Le t (rG Y hY).y2) :
    Eqv (vp (rG Y hY).x1 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t)) ⟨R.ofQ (-invSucc 1), R.ofQ t⟩ :=
  ⟨RE.eqv [] (e1 := .const (rG Y hY).x1) (e2 := .const (-invSucc 1)) fun v => by
    show Q.Eqv (⟨-1, 2, by decide⟩ : Q) (-invSucc 1); decide,
    clamp_self h1 h2⟩

theorem hpT_ptG {t : Q} (h1 : Q.Le (rG Y hY).x1 t) (h2 : Q.Le t (rG Y hY).x2) :
    Eqv (hp (rG Y hY).y2 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t)) ⟨R.ofQ t, R.ofQ Y⟩ := ⟨clamp_self h1 h2, R.eqv_refl _⟩

theorem hpB_ptG {t : Q} (h1 : Q.Le (rG Y hY).x1 t) (h2 : Q.Le t (rG Y hY).x2) :
    Eqv (hp (rG Y hY).y1 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t)) ⟨R.ofQ t, R.ofQ (-Y)⟩ := ⟨clamp_self h1 h2, R.eqv_refl _⟩

/-- The right-edge base predicate and the top-edge base predicate. -/
abbrev BRG (e S q : Nat) (a c : Q) : Prop := ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ 1, R.ofQ t⟩)
abbrev BTG (Y : Q) (e S q : Nat) (a c : Q) : Prop :=
  ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ t, R.ofQ Y⟩)

variable {e S q : Nat} {a c : Q}

theorem sideR_posG (h : BRG e S q a c) (h1 : Q.Le (rG Y hY).y1 a) (h2 : Q.Le c (rG Y hY).y2) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG (vp (rG Y hY).x2 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t))) :=
  fun t u1 u2 => LD_resp (h t u1 u2) (mul_respects (eqv_refl _) (FG_resp (eqv_symm (vpR_ptG (Q.le_trans h1 u1)
    (Q.le_trans u2 h2)))))

theorem sideR_negG (h : BRG e S q a c) {a' c' : Q} (ha : Q.Le (-c) a') (hc : Q.Le c' (-a))
    (h1 : Q.Le (rG Y hY).y1 a') (h2 : Q.Le c' (rG Y hY).y2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q' * FG (vp (rG Y hY).x2 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  have b := h (-t) (Q.le_of_eqv_of_le (lsym_nn a) (Q.neg_le_neg' (Q.le_trans u2 hc)))
    (Q.le_of_le_of_eqv (Q.neg_le_neg' (Q.le_trans ha u1)) (lsym_nn c))
  refine LD_cjG b (eqv_trans (vpR_ptG (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .const t) (e2 := .neg (.const (-t))) fun v => by qrcn⟩

theorem sideT_posG (h : BTG Y e S q a c) (h1 : Q.Le (rG Y hY).x1 a) (h2 : Q.Le c (rG Y hY).x2) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG (hp (rG Y hY).y2 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t))) :=
  fun t u1 u2 => LD_resp (h t u1 u2) (mul_respects (eqv_refl _) (FG_resp (eqv_symm (hpT_ptG (Q.le_trans h1 u1)
    (Q.le_trans u2 h2)))))

theorem sideT_negG (h : BTG Y e S q a c) {a' c' : Q} (ha : Q.Le (invSucc 1 + -c) a') (hc : Q.Le c' (invSucc 1 + -a))
    (h1 : Q.Le (rG Y hY).x1 a') (h2 : Q.Le c' (rG Y hY).x2) {q' : Nat} (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q' * FG (hp (rG Y hY).y2 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  have b := h (invSucc 1 + -t)
    (Q.le_of_eqv_of_le (by lsq) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans u2 hc))))
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans ha u1))) (by lsq))
  have p := hpT_ptG (hY := hY) (Q.le_trans h1 u1) (Q.le_trans u2 h2)
  have c1 : LD e S (uDir (qnegD q) * FG ⟨R.ofQ (invSucc 1 + -t), -R.ofQ Y⟩) :=
    LD_cjG b ⟨R.eqv_refl _, R.eqv_refl _⟩
  refine LD_rfG c1 (eqv_trans p ?_)
  exact ⟨RE.eqv [] (e1 := .const t) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 1 + -t))))
      fun v => by qrcn,
    RE.eqv [] (e1 := .const Y) (e2 := .add (.const 0) (.neg (.neg (.const Y)))) fun v => by qrcn⟩

theorem sideB_posG (h : BTG Y e S q a c) (h1 : Q.Le (rG Y hY).x1 a) (h2 : Q.Le c (rG Y hY).x2) {q' : Nat}
    (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q' * FG (hp (rG Y hY).y1 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  refine LD_cjG (h t u1 u2) (eqv_trans (hpB_ptG (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-Y)) (e2 := .neg (.const Y)) fun v => by qrcn⟩

theorem sideB_negG (h : BTG Y e S q a c) {a' c' : Q} (ha : Q.Le (invSucc 1 + -c) a') (hc : Q.Le c' (invSucc 1 + -a))
    (h1 : Q.Le (rG Y hY).x1 a') (h2 : Q.Le c' (rG Y hY).x2) :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q * FG (hp (rG Y hY).y1 (rG Y hY).x1 (rG Y hY).x2 (R.ofQ t))) := by
  intro t u1 u2
  have b := h (invSucc 1 + -t)
    (Q.le_of_eqv_of_le (by lsq) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans u2 hc))))
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_trans ha u1))) (by lsq))
  refine LD_rfG b (eqv_trans (hpB_ptG (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const t) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 1 + -t))))
      fun v => by qrcn,
    RE.eqv [] (e1 := .const (-Y)) (e2 := .add (.const 0) (.neg (.const Y))) fun v => by qrcn⟩

theorem sideL_posG (h : BRG e S q a c) (h1 : Q.Le (rG Y hY).y1 a) (h2 : Q.Le c (rG Y hY).y2) {q' : Nat}
    (hq : qnegD q = q') :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q' * FG (vp (rG Y hY).x1 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t))) := by
  intro t u1 u2
  subst hq
  have c1 : LD e S (uDir (qnegD q) * FG ⟨R.ofQ 1, -R.ofQ t⟩) := LD_cjG (h t u1 u2) ⟨R.eqv_refl _, R.eqv_refl _⟩
  refine LD_rfG c1 (eqv_trans (vpL_ptG (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const (-invSucc 1)) (e2 := .add (.const (invSucc 1)) (.neg (.const 1))) fun v => by qrcn,
    RE.eqv [] (e1 := .const t) (e2 := .add (.const 0) (.neg (.neg (.const t)))) fun v => by qrcn⟩

theorem sideL_negG (h : BRG e S q a c) {a' c' : Q} (ha : Q.Le (-c) a') (hc : Q.Le c' (-a))
    (h1 : Q.Le (rG Y hY).y1 a') (h2 : Q.Le c' (rG Y hY).y2) :
    ∀ t : Q, Q.Le a' t → Q.Le t c' → LD e S (uDir q * FG (vp (rG Y hY).x1 (rG Y hY).y1 (rG Y hY).y2 (R.ofQ t))) := by
  intro t u1 u2
  have b := h (-t) (Q.le_of_eqv_of_le (lsym_nn a) (Q.neg_le_neg' (Q.le_trans u2 hc)))
    (Q.le_of_le_of_eqv (Q.neg_le_neg' (Q.le_trans ha u1)) (lsym_nn c))
  refine LD_rfG b (eqv_trans (vpL_ptG (Q.le_trans h1 u1) (Q.le_trans u2 h2)) ?_)
  exact ⟨RE.eqv [] (e1 := .const (-invSucc 1)) (e2 := .add (.const (invSucc 1)) (.neg (.const 1))) fun v => by qrcn,
    RE.eqv [] (e1 := .const t) (e2 := .add (.const 0) (.neg (.const (-t)))) fun v => by qrcn⟩

end Sides

end TDLean.Millennium.BSD.MCx
