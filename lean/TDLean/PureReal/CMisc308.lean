/-
  TDLean.PureReal.CMisc308 -- **H192: small tools for the height-308 chain, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLogPoly`, `CxRootsUnity`, `CxBorelCoef`, `CxBudgetNat`, `CxBudgetTools`, `CxNewmanIdent`,
  `CxCauchyEst` and `CxNTLog` the chain uses).

  `n1 (−1) ≤ 1` (`C.norm_neg_one_le`); conjugation commutes with powers (`C.conj_pow`); associativity
  (`C.bc_assoc`); `R.Lt` from a rational gap (`C.R.lt_of_le_q`, as data, through `R.lt_of_add_le`); points of a
  rectangle are bounded (`C.in_re_abs`, `C.in_im_abs`, `C.in_pbox_gen`); `log` is monotone (`C.R.log_mono`) and
  `b (log a − log b) ≤ a − b` (`C.log_gap`).

  Guards: `TDLean/Audit/PureRealWave232.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArgSmall308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem lq_one_le : R.Le (R.ofQ 1) (R.ofQ (qn 1)) := R.ofQ_le (by decide)

theorem norm_neg_one_le : R.Le (n1 (-ofR (R.ofQ 1))) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_neg _) n1_ofR_one) lq_one_le

def ru_conj1L : CE := .conj (.ofQ 1)
def ru_conj1R : CE := .ofQ 1

theorem ru_conj1 : Eqv (conj (ofR (R.ofQ 1))) (ofR (R.ofQ 1)) := by
  have e : Eqv (ru_conj1L.toC []) (ru_conj1R.toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem conj_pow (z : C) (t : Nat) : Eqv (conj (pow z t)) (pow (conj z) t) := by
  induction t with
  | zero => exact ru_conj1
  | succ t ih => exact eqv_trans (conj_mul _ _) (mul_respects ih (eqv_refl _))

def bc_assocL : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def bc_assocR : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)

theorem bc_assoc (a P Q' : C) : Eqv (a * (P * Q')) ((a * P) * Q') := by
  have e : Eqv (bc_assocL.toC [a, P, Q']) (bc_assocR.toC [a, P, Q']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem E1_pos : 0 < E1 := one_le_E1

/-- **`R.Lt` from a rational gap**: `a ≤ p`, `p + 1/(d+1) ≤ q`, `q ≤ b` give `a < b`. -/
def R.lt_of_le_q {a b : R} {p q : Q} {d : Nat} (hp : R.Le a (R.ofQ p)) (hd : Q.Le (p + invSucc d) q)
    (hq : R.Le (R.ofQ q) b) : R.Lt a b :=
  R.lt_of_add_le (d := d) (R.le_trans (R.add_le_add hp (R.le_refl _)) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.le_trans (R.ofQ_le hd) hq)))

theorem in_re_abs {r : Rct} {M : Nat} (hM : r.Bd M) {z : C} (hz : r.In z) :
    R.Le (R.abs z.re) (R.ofQ (qn M)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.neg_le_of_abs hM.x1)) hz.1.1)
    (R.le_trans hz.1.2 (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hM.x2))))

theorem in_im_abs {r : Rct} {M : Nat} (hM : r.Bd M) {z : C} (hz : r.In z) :
    R.Le (R.abs z.im) (R.ofQ (qn M)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.neg_le_of_abs hM.y1)) hz.2.1)
    (R.le_trans hz.2.2 (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hM.y2))))

theorem abs_negq_le {q : Q} {M : Nat} (h : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.abs (-R.ofQ q)) (R.ofQ (qn M)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.abs_ofQ_eqv _))) (R.ofQ_le h)

theorem in_pbox_gen {r : Rct} {M : Nat} (hM : r.Bd M) {z : C} (hz : r.In z) {px py : Q}
    (hpx : Q.Le (Q.abs px) (qn M)) (hpy : Q.Le (Q.abs py) (qn M)) : PBox px py (M + M) z :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_re_abs hM hz) (abs_negq_le hpx)) (R.le_of_eqv (mq_addR _ _))),
   R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_im_abs hM hz) (abs_negq_le hpy)) (R.le_of_eqv (mq_addR _ _)))⟩

theorem R.log_mono {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) (h : R.Le b a) : R.Le (R.log b hb) (R.log a ha) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log b hb)) (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_log a ha)))))

/-- **`b (log a − log b) ≤ a − b`** for `0 < b ≤ a`, and `log a − log b ≥ 0`. -/
theorem log_gap {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) (hab : R.Le b a) (hb0 : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (R.log a ha + -R.log b hb) ∧ R.Le (b * (R.log a ha + -R.log b hb)) (a + -b) := by
  have hd : R.Le (R.ofQ 0) (R.log a ha + -R.log b hb) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.log b hb] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by
      show Q.Eqv 0 (v 0 + -v 0); generalize v 0 = x; pring))
      (R.add_le_add (R.log_mono ha hb hab) (R.le_refl _))
  refine ⟨hd, ?_⟩
  have he : R.Eqv (R.exp (R.log a ha + -R.log b hb) * b) a :=
    R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.exp (R.log a ha), R.exp (-R.log b hb), b]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2) (v 0 * (v 2 * v 1)); generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring)
      (R.eqv_trans (R.mul_respects (R.exp_log a ha) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_log b hb)) (R.eqv_refl _))
        (R.exp_mul_exp_neg _))) (RE.eqv [a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
          show Q.Eqv (v 0 * 1) (v 0); generalize v 0 = x; pring)))
  have h1 := R.mul_le_mul_right_r (R.one_add_le_exp hd) hb0
  refine R.le_trans (R.le_of_eqv (RE.eqv [b, R.log a ha + -R.log b hb]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.add (.const 1) (.var 1)) (.var 0)) (.neg (.var 0))) fun v => by
      show Q.Eqv (v 0 * v 1) ((1 + v 1) * v 0 + -v 0); generalize v 0 = x; generalize v 1 = y; pring))
    (R.le_trans (R.add_le_add (R.le_trans h1 (R.le_of_eqv he)) (R.le_refl _)) (R.le_refl _))

end C

end TDLean.PureReal
