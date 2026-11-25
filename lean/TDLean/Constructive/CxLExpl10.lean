/-
  TDLean.Constructive.CxLExpl10 -- **W1373: the contour symmetry for odd real characters** (move 21, explicit
  formula, step E5a, odd case).

  UNCONDITIONAL. For an odd real character with `ε = 1` and a weight with `h(3/2 − w) = h(w)`:
  `Λ(3/2 − w) = Λ(w)` and `Λ′(3/2 − w) = −Λ′(w)` (`Cx.lamOE_refl`, `Cx.lamOE'_refl`), so the integrand of
  `∮ h Λ′/Λ` is odd about `w = 3/4` (`Cx.wFh_odd_lamO`) and by `Cx.rint_oddC` (centre `3/2`):
  **`Cx.windh_sym_lamO`**: `∮_{∂r} h Λ′/Λ = 2·(∫_{bottom} + ∫_{right})` on rectangles symmetric about `3/4`;
  instances mod 3 and 4 (`Cx.windh_sym_chi3`, `Cx.windh_sym_chi4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl9

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hf3Q_abs : Q.Le (Q.abs (mq 3 * invSucc 1)) (mq 2) := by
  unfold Q.Le Q.abs mq ofInt invSucc; decide

section LamO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsO P v) (ofR (R.ofQ 1))) {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z))

include hε in
theorem lamOE_refl (z : Cx) : Eqv (LamOE P v hb (hf3 + -z)) (LamOE P v hb z) :=
  eqv_symm (eqv_trans (fold_fe (ivoEnt (vN P v) (vN_bd' P v hb) P) hf3 _ z (sq_one_of hε))
    (eqv_trans (mul_respects hε (eqv_refl _)) (one_mul_eqv' _)))

include hε in
theorem lamOE'_refl (z : Cx) : Eqv (LamOE' P v hb (hf3 + -z)) (-LamOE' P v hb z) := by
  have h1 := fold_fe_der (ivoEnt (vN P v) (vN_bd' P v hb) P) hf3 _ z (sq_one_of hε)
  have h2 : Eqv (LamOE' P v hb z) (-LamOE' P v hb (hf3 + -z)) :=
    eqv_trans h1 (neg_respects (eqv_trans (mul_respects hε (eqv_refl _)) (one_mul_eqv' _)))
  exact eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_symm h2))

include hε hh in
/-- **`h·Λ′·kern(Λ)` is odd about `3/4`** for an odd real character with `ε = 1` and a symmetric weight. -/
theorem wFh_odd_lamO (m : Nat) (z : Cx) :
    Eqv (wFh h (LamOE P v hb) (LamOE' P v hb) m (hf3 + -z)) (-wFh h (LamOE P v hb) (LamOE' P v hb) m z) := by
  show Eqv (h (hf3 + -z) * (LamOE' P v hb (hf3 + -z) * kern 0 0 m (LamOE P v hb (hf3 + -z))))
    (-(h z * (LamOE' P v hb z * kern 0 0 m (LamOE P v hb z))))
  refine eqv_trans (mul_respects (hh z) (mul_respects (lamOE'_refl P v hb hε z)
    (kern_respects 0 0 m (lamOE_refl P v hb hε z)))) ?_
  exact CE.eqv [h z, LamOE' P v hb z, kern 0 0 m (LamOE P v hb z)]
    (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

include hε hh in
/-- **`∮_{∂r} h Λ′/Λ = 2·(bottom + right)`** on rectangles symmetric about `w = 3/4` (odd `χ`). -/
theorem windh_sym_lamO {r : Rct} (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1)
    (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamOEnt P v hb).holo hM) m hM)
      ((intI (fun t => wFh h (LamOE P v hb) (LamOE' P v hb) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt P v hb).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE P v hb) (LamOE' P v hb) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt P v hb).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamOE P v hb) (LamOE' P v hb) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt P v hb).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE P v hb) (LamOE' P v hb) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt P v hb).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2)) :=
  rint_oddC (fun e => mul_respects (E.eF e) (mul_respects ((lamOEnt P v hb).eF' e)
    (kern_respects 0 0 m ((lamOEnt P v hb).eF e)))) (mq 3 * invSucc 1) hf3Q_abs (wFh_odd_lamO P v hb hε hh m)
    hxs hxs' hys hys' _ hM

end LamO

/-- **The contour symmetry for `χ` mod 3.** -/
theorem windh_sym_chi3 {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {r : Rct}
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamOEnt 2 chi3v chi3_bd).holo hM) m hM)
      ((intI (fun t => wFh h (LamOE 2 chi3v chi3_bd) (LamOE' 2 chi3v chi3_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt 2 chi3v chi3_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE 2 chi3v chi3_bd) (LamOE' 2 chi3v chi3_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt 2 chi3v chi3_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamOE 2 chi3v chi3_bd) (LamOE' 2 chi3v chi3_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt 2 chi3v chi3_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE 2 chi3v chi3_bd) (LamOE' 2 chi3v chi3_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt 2 chi3v chi3_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2)) :=
  windh_sym_lamO 2 chi3v chi3_bd epsO_one_chi3 E hh hxs hxs' hys hys' hM m

/-- **The contour symmetry for `χ` mod 4.** -/
theorem windh_sym_chi4 {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {r : Rct}
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) ((lamOEnt 3 chi4v chi4_bd).holo hM) m hM)
      ((intI (fun t => wFh h (LamOE 3 chi4v chi4_bd) (LamOE' 3 chi4v chi4_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt 3 chi4v chi4_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE 3 chi4v chi4_bd) (LamOE' 3 chi4v chi4_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt 3 chi4v chi4_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2) +
       (intI (fun t => wFh h (LamOE 3 chi4v chi4_bd) (LamOE' 3 chi4v chi4_bd) m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (E.holo hM) ((lamOEnt 3 chi4v chi4_bd).holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M)
          hM.x1 hM.x2 +
        intI (fun t => wFh h (LamOE 3 chi4v chi4_bd) (LamOE' 3 chi4v chi4_bd) m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (E.holo hM) ((lamOEnt 3 chi4v chi4_bd).holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
          hM.y1 hM.y2)) :=
  windh_sym_lamO 3 chi4v chi4_bd epsO_one_chi4 E hh hxs hxs' hys hys' hM m

end Cx

end TDLean.Constructive
