/-
  TDLean.PureReal.CHardyFin308 -- **H219: a sign change of `Ξ` between rationals gives an exact zero of `ζ` on the
  line, in both directions, with no axioms at all** (the parts of `TDLean.Constructive.CxZetaLineZero`,
  `CxXiLocNZ` and `CxHardyFin` the height-308 chain uses): the zero for `Z(a) ≥ 0 ≥ Z(b)` (`C.zZero`,
  `C.zeta_line_zero`, `C.zeta_line_zero_uc`), the signs of `Z` from those of `Ξ` (`C.HZ_nn_of`, `C.HZ_np_of`), and
  **`C.zero_between`**: `Ξ(a)`, `Ξ(b)` of opposite signs give `γ ∈ [a, b]` with `ζ(½ + iγ) = 0`.

  Guards: `TDLean/Audit/PureRealWave259.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMTay308
import TDLean.PureReal.CXi15Zero
import TDLean.PureReal.CDivZero308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem zInv {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a)))
    (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) : BInv RXi a b (a, b) :=
  ⟨hab, RXi_nonpos_of hZa, RXi_nonneg_of hZb, Q.le_refl _, Q.le_refl _⟩

/-- The zero for `Z(a) ≥ 0 ≥ Z(b)`. -/
def zZero {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a)))
    (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) (H : LocNZ RXi a b) {L : Nat} (hL : Q.Le (b + -a) (qn (L + 1))) : R :=
  exactZ RXi H (zInv hab hZa hZb) hL

theorem zeta_line_zero {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(qn T)) a)
    (hTb : Q.Le b (qn T)) (hL : Q.Le (b + -a) (qn (L + 1)))
    (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a))) (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) (H : LocNZ RXi a b) :
    R.Eqv (RXi (zZero hab hZa hZb H hL)) (R.ofQ 0) ∧ Eqv (zLine (zZero hab hZa hZb H hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero hab hZa hZb H hL) ∧ R.Le (zZero hab hZa hZb H hL) (R.ofQ b) := by
  obtain ⟨h1, h2, h3⟩ := exact_ivt RXi H (zInv hab hZa hZb) hL hTa hTb (xiω (T + 1)) (fun k x y hx hy h => RXi_uc k hx hy h)
  exact ⟨h1, zeta_of_xi h1, h2, h3⟩

theorem zeta_line_zero_uc {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(qn T)) a)
    (hTb : Q.Le b (qn T)) (hL : Q.Le (b + -a) (qn (L + 1)))
    (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a))) (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) :
    R.Eqv (RXi (zZero hab hZa hZb (xiLocNZ hTa hTb) hL)) (R.ofQ 0) ∧
      Eqv (zLine (zZero hab hZa hZb (xiLocNZ hTa hTb) hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero hab hZa hZb (xiLocNZ hTa hTb) hL) ∧ R.Le (zZero hab hZa hZb (xiLocNZ hTa hTb) hL) (R.ofQ b) :=
  zeta_line_zero hab hTa hTb hL hZa hZb (xiLocNZ hTa hTb)

theorem HZ_nn_of {t : R} (h : R.Le (RXi t) (R.ofQ 0)) : R.Le (R.ofQ 0) (HZ t) := by
  show R.Le (R.ofQ 0) (-(RXi t) * hzc t)
  refine R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ =>
    show Q.Eqv 0 (-0) by decide)) (R.neg_le_neg h)) (hzc_nonneg t)

theorem HZ_np_of {t : R} (h : R.Le (R.ofQ 0) (RXi t)) : R.Le (HZ t) (R.ofQ 0) := by
  show R.Le (-(RXi t) * hzc t) (R.ofQ 0)
  have p := R.mul_nonneg h (hzc_nonneg t)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [RXi t, hzc t] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel))) (R.le_trans (R.neg_le_neg p) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)))

theorem qlt_sub_pos {a b : Q} (h : Q.Lt a b) : Q.Lt 0 (b + -a) := Q.sub_pos h

/-- **A sign change of `Ξ` between rationals gives an exact zero of `ζ` on the line.** -/
theorem zero_between {a b : Q} (hab : Q.Lt a b) {Tb : Nat} (hTa : Q.Le (-(qn Tb)) a) (hTb : Q.Le b (qn Tb))
    (hs : (R.Le (RXi (R.ofQ a)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ b))) ∨
      (R.Le (R.ofQ 0) (RXi (R.ofQ a)) ∧ R.Le (RXi (R.ofQ b)) (R.ofQ 0))) :
    ∃ γ : R, R.Le (R.ofQ a) γ ∧ R.Le γ (R.ofQ b) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  have hab' := qlt_sub_pos hab
  have q2 : Q.Le (qn Tb + qn Tb) (qn (2 * Tb + 1)) :=
    Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn Tb + qn Tb) (qn (2 * Tb)) by pring)) (mq_le_of (Nat.le_succ _))
  have hL : Q.Le (b + -a) (qn (2 * Tb + 1)) :=
    Q.le_trans (Q.add_le_add hTb (Q.le_trans (Q.neg_le_neg' hTa) (Q.le_of_eqv (show Q.Eqv (-(-(qn Tb))) (qn Tb) by pring)))) q2
  rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · obtain ⟨_, z, lo, hi⟩ := zeta_line_zero_uc hab' hTa hTb hL (HZ_nn_of s1) (HZ_np_of s2)
    exact ⟨_, lo, hi, z⟩
  · obtain ⟨_, z, lo, hi⟩ := zeta_line_zero_uc' hab' hTa hTb hL (HZ_np_of s1) (HZ_nn_of s2)
    exact ⟨_, lo, hi, z⟩

end C

end TDLean.PureReal
