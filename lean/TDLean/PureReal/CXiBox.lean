/-
  TDLean.PureReal.CXiBox -- **H138: `ξ` has no zero in the box `0 ≤ Re s ≤ 1`, `0 ≤ Im s ≤ 15` outside a small disc
  around `1/2 + 14.1347i`, with no axioms at all** (the parts of `TDLean.Constructive.CxXiBox` the RH chain uses):
  with `s = 2w`, for `0 ≤ Re w ≤ 1/2`, `0 ≤ Im w ≤ 15/2`, either `|ξ(2w)| ≥ m` for an explicit rational `m > 0`, or `w`
  lies within `0.0128` (in `|Re| + |Im|`) of `w_z = 1/4 + 7.067362i` (**`C.xi_box`**); the height is split by a
  rational reading of `Im w` between the two certified centres `1/4 + 15i/8` and `1/4 + 45i/8`.

  Guards: `TDLean/Audit/PureRealWave178.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiCert0
import TDLean.PureReal.CXiCert1

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

theorem vshift_alg (w V : C) : Eqv (V + (w + -V)) w :=
  ⟨RE.eqvQ [(w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      (e2 := (.var 1))
      (by decide +kernel)⟩

theorem vsub_alg (w V Z : C) : Eqv ((w + -V) + -Z) (w + -(V + Z)) :=
  ⟨RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))))
      (e2 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))))
      (e2 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
      (by decide +kernel)⟩

/-- `|x − c| ≤ d` from `c − d ≤ x ≤ c + d`. -/
theorem xb_re1 (c d : Q) :
    Q.Eqv ((c + d) + (-(c))) (d) := by pring

theorem xb_re2 (c d : Q) :
    Q.Eqv ((c) + (-(c + -d))) (d) := by pring

theorem xb_re5 (c d : Q) :
    Q.Eqv (-d) ((c + -d) + (-(c))) := by pring

theorem abs_sub_le_of_R {x : R} {c d : Q} (h1 : R.Le (R.ofQ (c + -d)) x) (h2 : R.Le x (R.ofQ (c + d))) :
    R.Le (R.abs (x + -R.ofQ c)) (R.ofQ d) :=
  R.abs_le_of_two
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-d)) (e2 := .add (.const (c + -d)) (.neg (.const c)))
      fun _ => xb_re5 c d)) (R.add_le_add h1 (R.le_refl _)))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (c + d)) (.neg (.const c))) (e2 := .const d) fun _ => xb_re1 c d)))

theorem xb_re3 (v0 ys : Q) :
    Q.Eqv ((ys) + (-((ys) + (-(v0))))) (v0) := by pring

theorem read_lo (y : R) : R.Le (R.ofQ (y.seq rdN + -invSucc rdN)) y := by
  have hd : R.Le (R.ofQ (y.seq rdN) + -y) (R.ofQ (invSucc rdN)) :=
    R.le_trans (R.le_abs_self' _) (abs_seq_le y rdN)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq rdN + -invSucc rdN))
    (e2 := .add (.const (y.seq rdN)) (.neg (.const (invSucc rdN)))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hd)) (R.le_of_eqv ?_))
  exact RE.eqv [y] (e1 := .add (.const (y.seq rdN)) (.neg (.add (.const (y.seq rdN)) (.neg (.var 0)))))
    (e2 := .var 0) fun v => xb_re3 (v 0) (y.seq rdN)

theorem xb_re4 (v0 ys : Q) :
    Q.Eqv (v0) ((ys) + (-((ys) + (-(v0))))) := by pring

theorem read_hi (y : R) : R.Le y (R.ofQ (y.seq rdN + invSucc rdN)) := by
  have hd : R.Le (-(R.ofQ (y.seq rdN) + -y)) (R.ofQ (invSucc rdN)) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_seq_le y rdN))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl _) hd) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (y.seq rdN)) (.const (invSucc rdN))) (e2 := .const (y.seq rdN + invSucc rdN))
    fun _ => Q.eqv_refl' _)))
  exact RE.eqv [y] (e1 := .var 0) (e2 := .add (.const (y.seq rdN)) (.neg (.add (.const (y.seq rdN)) (.neg (.var 0)))))
    fun v => xb_re4 (v 0) (y.seq rdN)

/-- The re-part of `w − w₀` on `0 ≤ Re w ≤ 1/2`. -/
theorem re_shiftB {w : C} (b : Q) (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1))) :
    R.Le (R.abs (w + -vB b).re) (R.ofQ (invSucc 3)) :=
  abs_sub_le_of_R (R.le_trans (R.ofQ_le (by decide)) h1) (R.le_trans h2 (R.ofQ_le (by decide)))

/-- **The box.** -/
theorem xi_box {w : C} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ 0) w.im) (h4 : R.Le w.im (R.ofQ (qn 15 * invSucc 1))) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (n1 (Xi w))) ∨
      R.Le (n1 (w + -(vB bC1 + cqc uzC1))) (R.ofQ (hRC1 + etaL)) := by
  cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (qn 15 * invSucc 3))) with
  | isTrue hs =>
    -- the lower centre: `−15/8 ≤ Im u ≤ 15/8 + 1/(N+1)`
    have him : R.Le (R.abs (w + -vB bC0).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC0)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (by decide)) h3)
        (R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add hs (Q.le_refl _)) (by decide))))
    rcases cover0 (re_shiftB bC0 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (n1_respects (Xi_respects (vshift_alg w _)))⟩
    · -- the dummy hole of the lower centre is far away
      exfalso
      have hn : R.Le (n1 (w + -vB bC0)) (R.ofQ rhoM) :=
        R.le_trans (R.add_le_add (re_shiftB bC0 h1 h2) him) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const 2)) (e2 := .const rhoM)
          fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
      have t : R.Le (R.ofQ (qcNrm uzC0)) (n1 (w + -vB bC0) + n1 ((w + -vB bC0) + -cqc uzC0)) :=
        R.le_trans (norm_cqc_ge uzC0) (R.le_of_eqv_of_le (n1_respects (trix_alg (w + -vB bC0) (cqc uzC0)))
          (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) (R.le_refl _)))))
      have t2 := R.le_of_ofQ_le (R.le_trans t (R.le_trans (R.add_le_add hn hh) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const rhoM) (.const (hRC0 + etaL))) (e2 := .const (rhoM + (hRC0 + etaL))) fun _ => Q.eqv_refl' _))))
      exact absurd t2 (by decide)
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    have him : R.Le (R.abs (w + -vB bC1).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC1)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hs' (Q.le_refl _))))
        (read_lo _)) (R.le_trans h4 (R.ofQ_le (by decide)))
    rcases cover1 (re_shiftB bC1 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (n1_respects (Xi_respects (vshift_alg w _)))⟩
    · exact Or.inr (R.le_of_eqv_of_le (n1_respects (eqv_symm (vsub_alg w _ _))) hh)

end C

end TDLean.PureReal
