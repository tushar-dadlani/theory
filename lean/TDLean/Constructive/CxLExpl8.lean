/-
  TDLean.Constructive.CxLExpl8 -- **W1371: the symmetry of the explicit-formula contour for `L(s, χ)`** (move 21,
  explicit formula, step E5a).

  UNCONDITIONAL. A copy of the odd-function lemma of W860 (`Cx.rint_odd`, whose module cannot be imported alongside
  the character layer), generalised to any rational centre:
  * **`Cx.rint_oddC`**: if `F(c − z) = −F(z)` and the rectangle is symmetric under `z ↦ c − z` (`x₁ + x₂ = c`,
    `y₁ + y₂ = 0`), then `∮_{∂r} F = 2·(bottom + right)`;
  * **`Cx.wFh_odd_lam`**: for an even real character with `ε = 1` and a weight with `h(1/2 − w) = h(w)`, the
    integrand `h·Λ′·kern(Λ)` of `∮ h Λ′/Λ` is odd about `w = 1/4` (`Λ(1/2 − w) = Λ(w)`, `Λ′(1/2 − w) = −Λ′(w)`,
    from `Cx.fold_fe`, `Cx.fold_fe_der`);
  * **`Cx.windh_sym_lam`**: so on every rectangle symmetric about `1/4`, `∮_{∂r} h Λ′/Λ = 2·(∫_{bottom} + ∫_{right})`;
    instances mod 5 and 8 (`Cx.windh_sym_chi5`, `Cx.windh_sym_chi8`).
  With W1364 the zero sum `2πi Σ h(ρ)` is twice the bottom side plus twice the right edge, and the right edge is in
  arithmetic form by W1369.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl7
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxRectInt
import TDLean.Constructive.CxIntervalInt
import TDLean.Constructive.CxLineShift
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.CxLineTrunc
import TDLean.Constructive.CxAvgReal
import TDLean.Constructive.CxZeroFree
import TDLean.Constructive.CxExpLog

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Odd functions on symmetric rectangles, any rational centre -/

theorem uci_reflB {g : R → Cx} {M B : Nat} {ω : Nat → Nat} (c : Q) (hc : Q.Le (Q.abs c) (mq B))
    (hg : UCI g (M + B) ω) : UCI (fun x => g (R.ofQ c + -x)) M ω := by
  intro k x y hx hy h
  have bx : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ c + -t)) (R.ofQ (mq (M + B))) := fun t ht =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le hc) (R.le_of_eqv_of_le (R.abs_neg_eqv t) ht))
      (R.le_trans (R.le_of_eqv (mq_add _ _)) (R.ofQ_le (mq_le_of (by omega)))))
  refine hg k _ _ (bx x hx) (bx y hy) (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y, R.ofQ c]
    (e1 := .add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.var 2) (.neg (.var 1))))) (e2 := .neg (.add (.var 0)
      (.neg (.var 1)))) fun v => by qrc)) (R.abs_neg_eqv _)) h)

theorem wsub_leC {c a b : Q} (h : Q.Le a b) : Q.Le (c - b) (c - a) := Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' h)

theorem refl_ptC (c q y : Q) {y' : Q} (hy : Q.Eqv (0 - y) y') :
    Eqv (ofR (R.ofQ c) + -(⟨R.ofQ q, R.ofQ y⟩ : Cx)) ⟨R.ofQ c + -R.ofQ q, R.ofQ y'⟩ :=
  ⟨R.eqv_refl _, R.eqv_trans (RE.eqv [] (e1 := .add (.const 0) (.neg (.const y))) (e2 := .const (0 - y)) fun v => by
      simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _) (R.ofQ_eqv hy)⟩

section OddC
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (c : Q) {B : Nat}
  (hc : Q.Le (Q.abs c) (mq B)) (hodd : ∀ z, Eqv (F (ofR (R.ofQ c) + -z)) (-F z))
  {r : Rct} (hxs : Q.Eqv (c - r.x2) r.x1) (hxs' : Q.Eqv (c - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
  (hys' : Q.Eqv (0 - r.y1) r.y2) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)

include hFe hc hodd hxs hxs' hys hys' in
/-- **`∮` of a function odd about `c/2` over a rectangle symmetric about `c/2`**: `= 2·(bottom + right)`. -/
theorem rint_oddC :
    Eqv (rint F r hF hM)
      ((intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) +
       (intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2)) := by
  have hxab : Q.Le r.x1 r.x2 := Q.le_of_lt r.hx
  have hyab : Q.Le r.y1 r.y2 := Q.le_of_lt r.hy
  -- the top side
  have uB1 := hp_uci hF (Q.le_refl _) hyab (M + B)
  have uB := hp_uci hF (Q.le_refl _) hyab M
  have uT := hp_uci hF hyab (Q.le_refl _) M
  have uBr := uci_reflB c hc uB1
  have geB : ∀ x y : R, R.Eqv x y → Eqv (F (hp r.y1 r.x1 r.x2 x)) (F (hp r.y1 r.x1 r.x2 y)) :=
    fun x y h => hFe (hp_resp _ _ _ h)
  have a1 : Q.Le (Q.abs (c - r.x2)) (mq (M + B)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs))
    (Q.le_trans hM.x1 (mq_le_of (Nat.le_add_right _ _)))
  have b1 : Q.Le (Q.abs (c - r.x1)) (mq (M + B)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs'))
    (Q.le_trans hM.x2 (mq_le_of (Nat.le_add_right _ _)))
  have rT := intI_refl c uB1 uBr geB hxab hM.x1 hM.x2 a1 b1
  have eT := intI_endpoints uB1 uB geB hxs hxs' a1 b1 hM.x1 hM.x2
  have cT : Eqv (intI (fun t => F (hp r.y2 r.x1 r.x2 t)) uT hM.x1 hM.x2)
      (intI (fun x => -F (hp r.y1 r.x1 r.x2 (R.ofQ c + -x))) (uci_neg uBr) hM.x1 hM.x2) := by
    refine intI_congr_on uT (uci_neg uBr) hM.x1 hM.x2 hM.x1 hM.x2 hxab fun q h0 h1 => ?_
    have hq' : Q.Le r.x1 (c - q) ∧ Q.Le (c - q) r.x2 := by
      constructor
      · exact Q.le_of_eqv_of_le hxs (wsub_leC h1)
      · exact Q.le_of_le_of_eqv (wsub_leC h0) hxs'
    have p1 : Eqv (hp r.y2 r.x1 r.x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ r.y2⟩ := ⟨clamp_self h0 h1, R.eqv_refl _⟩
    have p2 : Eqv (hp r.y1 r.x1 r.x2 (R.ofQ c + -R.ofQ q)) (ofR (R.ofQ c) + -(⟨R.ofQ q, R.ofQ r.y2⟩ : Cx)) := by
      refine eqv_symm (eqv_trans (refl_ptC c q r.y2 hys) ⟨?_, R.eqv_refl _⟩)
      show R.Eqv (R.ofQ c + -R.ofQ q) (R.clampQ r.x1 r.x2 (R.ofQ c + -R.ofQ q))
      refine R.eqv_symm (R.eqv_trans (R.clampQ_respects _ _ (RE.eqv [] (e1 := .add (.const c) (.neg (.const q)))
        (e2 := .const (c - q)) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)) (R.eqv_trans
          (clamp_self hq'.1 hq'.2) (RE.eqv [] (e1 := .const (c - q)) (e2 := .add (.const c) (.neg (.const q)))
            fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)))
    exact eqv_trans (hFe p1) (eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_trans (eqv_symm (hodd _))
      (hFe (eqv_symm p2)))))
  have hT : Eqv (intI (fun t => F (hp r.y2 r.x1 r.x2 t)) uT hM.x1 hM.x2)
      (-intI (fun t => F (hp r.y1 r.x1 r.x2 t)) uB hM.x1 hM.x2) :=
    eqv_trans cT (eqv_trans (intI_neg uBr (uci_neg uBr) hM.x1 hM.x2) (neg_respects (eqv_trans rT eT)))
  -- the left side
  have uR1 := vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) (M + 1)
  have uR := vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M
  have uL := vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M
  have uRr := uci_reflB (B := 1) 0 (zero_abs_le 1) uR1
  have geR : ∀ x y : R, R.Eqv x y → Eqv (F (vp r.x2 r.y1 r.y2 x) * cI) (F (vp r.x2 r.y1 r.y2 y) * cI) :=
    fun x y h => mul_respects (hFe (vp_resp _ _ _ h)) (eqv_refl _)
  have a2 : Q.Le (Q.abs (0 - r.y2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys))
    (Q.le_trans hM.y1 (mq_le_of (Nat.le_succ _)))
  have b2 : Q.Le (Q.abs (0 - r.y1)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys'))
    (Q.le_trans hM.y2 (mq_le_of (Nat.le_succ _)))
  have rL := intI_refl 0 uR1 uRr geR hyab hM.y1 hM.y2 a2 b2
  have eL := intI_endpoints uR1 uR geR hys hys' a2 b2 hM.y1 hM.y2
  have cL : Eqv (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) uL hM.y1 hM.y2)
      (intI (fun x => -(F (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -x)) * cI)) (uci_neg uRr) hM.y1 hM.y2) := by
    refine intI_congr_on uL (uci_neg uRr) hM.y1 hM.y2 hM.y1 hM.y2 hyab fun q h0 h1 => ?_
    have hq' : Q.Le r.y1 (0 - q) ∧ Q.Le (0 - q) r.y2 := by
      constructor
      · exact Q.le_of_eqv_of_le hys (wsub_leC h1)
      · exact Q.le_of_le_of_eqv (wsub_leC h0) hys'
    have p1 : Eqv (vp r.x1 r.y1 r.y2 (R.ofQ q)) ⟨R.ofQ r.x1, R.ofQ q⟩ := ⟨R.eqv_refl _, clamp_self h0 h1⟩
    have p2 : Eqv (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (ofR (R.ofQ c) + -(⟨R.ofQ r.x1, R.ofQ q⟩ : Cx)) := by
      refine ⟨?_, ?_⟩
      · show R.Eqv (R.ofQ r.x2) (R.ofQ c + -R.ofQ r.x1)
        exact R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (RE.eqv [] (e1 := .const (c - r.x1))
          (e2 := .add (.const c) (.neg (.const r.x1))) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)
      · show R.Eqv (R.clampQ r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (R.ofQ 0 + -R.ofQ q)
        refine R.eqv_trans (R.clampQ_respects _ _ (RE.eqv [] (e1 := .add (.const 0) (.neg (.const q)))
          (e2 := .const (0 - q)) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)) (R.eqv_trans
            (clamp_self hq'.1 hq'.2) (RE.eqv [] (e1 := .const (0 - q)) (e2 := .add (.const 0) (.neg (.const q)))
              fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _))
    refine eqv_trans (mul_respects (hFe p1) (eqv_refl cI)) ?_
    refine eqv_trans (mul_respects (eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_trans (eqv_symm (hodd _))
      (hFe (eqv_symm p2))))) (eqv_refl cI)) ?_
    exact CE.eqv [F (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)), cI] (e1 := .mul (.neg (.var 0)) (.var 1))
      (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  have hL : Eqv (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) uL hM.y1 hM.y2)
      (-intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) uR hM.y1 hM.y2) :=
    eqv_trans cL (eqv_trans (intI_neg uRr (uci_neg uRr) hM.y1 hM.y2) (neg_respects (eqv_trans rL eL)))
  unfold rint
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects hT)) (neg_respects hL)) ?_
  exact CE.eqv [intI (fun t => F (hp r.y1 r.x1 r.x2 t)) uB hM.x1 hM.x2,
      intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) uR hM.y1 hM.y2]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.neg (.var 0)))) (.neg (.neg (.var 1))))
    (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

end OddC

theorem hfQ_absL : Q.Le (Q.abs (invSucc 1)) (mq 1) := by unfold Q.Le Q.abs mq ofInt invSucc; decide

/-! ## The integrand of `∮ h Λ′/Λ` is odd about `1/4` -/

section Lam

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsT P v) (ofR (R.ofQ 1))) {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z))

include hε in
theorem lamE_refl (z : Cx) : Eqv (LamE P v hb (hf + -z)) (LamE P v hb z) :=
  eqv_symm (eqv_trans (fold_fe (ivEnt (vN P v) (vN_bd' P v hb) P) hf _ z (sq_one_of hε))
    (eqv_trans (mul_respects hε (eqv_refl _)) (one_mul_eqv' _)))

include hε in
theorem lamE'_refl (z : Cx) : Eqv (LamE' P v hb (hf + -z)) (-LamE' P v hb z) := by
  have h1 := fold_fe_der (ivEnt (vN P v) (vN_bd' P v hb) P) hf _ z (sq_one_of hε)
  have h2 : Eqv (LamE' P v hb z) (-LamE' P v hb (hf + -z)) :=
    eqv_trans h1 (neg_respects (eqv_trans (mul_respects hε (eqv_refl _)) (one_mul_eqv' _)))
  exact eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_symm h2))

include hε hh in
/-- **`h·Λ′·kern(Λ)` is odd about `1/4`** for an even real character with `ε = 1` and a symmetric weight. -/
theorem wFh_odd_lam (m : Nat) (z : Cx) :
    Eqv (wFh h (LamE P v hb) (LamE' P v hb) m (hf + -z)) (-wFh h (LamE P v hb) (LamE' P v hb) m z) := by
  show Eqv (h (hf + -z) * (LamE' P v hb (hf + -z) * kern 0 0 m (LamE P v hb (hf + -z))))
    (-(h z * (LamE' P v hb z * kern 0 0 m (LamE P v hb z))))
  refine eqv_trans (mul_respects (hh z) (mul_respects (lamE'_refl P v hb hε z)
    (kern_respects 0 0 m (lamE_refl P v hb hε z)))) ?_
  exact CE.eqv [h z, LamE' P v hb z, kern 0 0 m (LamE P v hb z)] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

include hε hh in
/-- **`∮_{∂r} h Λ′/Λ = 2·(bottom + right)`** on rectangles symmetric about `w = 1/4`. -/
theorem windh_sym_lam {r : Rct} (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamEnt P v hb).holo hM) m hM)
      ((intI (fun t => wFh h (LamE P v hb) (LamE' P v hb) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt P v hb).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE P v hb) (LamE' P v hb) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt P v hb).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamE P v hb) (LamE' P v hb) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt P v hb).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE P v hb) (LamE' P v hb) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt P v hb).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2)) :=
  rint_oddC (fun e => mul_respects (E.eF e) (mul_respects ((lamEnt P v hb).eF' e)
    (kern_respects 0 0 m ((lamEnt P v hb).eF e)))) (invSucc 1) hfQ_absL (wFh_odd_lam P v hb hε hh m)
    hxs hxs' hys hys' _ hM

end Lam

/-- **The contour symmetry for `χ` mod 5.** -/
theorem windh_sym_chi5 {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {r : Rct}
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamEnt 4 chi5v chi5_bd).holo hM) m hM)
      ((intI (fun t => wFh h (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt 4 chi5v chi5_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt 4 chi5v chi5_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt 4 chi5v chi5_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt 4 chi5v chi5_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2)) :=
  windh_sym_lam 4 chi5v chi5_bd eps_one_chi5' E hh hxs hxs' hys hys' hM m

/-- **The contour symmetry for `χ` mod 8.** -/
theorem windh_sym_chi8 {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {r : Rct}
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamEnt 7 chi8av chi8a_bd).holo hM) m hM)
      ((intI (fun t => wFh h (LamE 7 chi8av chi8a_bd) (LamE' 7 chi8av chi8a_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt 7 chi8av chi8a_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE 7 chi8av chi8a_bd) (LamE' 7 chi8av chi8a_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt 7 chi8av chi8a_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamE 7 chi8av chi8a_bd) (LamE' 7 chi8av chi8a_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamEnt 7 chi8av chi8a_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamE 7 chi8av chi8a_bd) (LamE' 7 chi8av chi8a_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamEnt 7 chi8av chi8a_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2)) :=
  windh_sym_lam 7 chi8av chi8a_bd eps_one_chi8a' E hh hxs hxs' hys hys' hM m

end Cx

end TDLean.Constructive
