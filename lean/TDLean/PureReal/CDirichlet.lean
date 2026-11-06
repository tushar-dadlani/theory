/-
  TDLean.PureReal.CDirichlet -- **H24: the terms `n^{-s}` of a Dirichlet series, with no axioms at all** (the parts of
  `TDLean.Constructive.DirichletTerm` and the comparison mean value inequality of `Constructive.Taylor` the RH chain
  uses).

  * **The comparison mean value inequality** (`R.mean_value_cmp`): if `F'`, `G'` are derivatives on `[−M, M]` and
    `|F' t| ≤ G' t` for `t ≥ x`, then `|F y − F x| ≤ G y − G x` for `x ≤ y` (telescoped over the steps of
    `R.mvPt`, `R.cmp_steps`).
  * `exp` inequalities from it: **`1 + t ≤ exp t`** for `t ≥ 0` (`R.one_add_le_exp`), **`1 − s ≤ exp (−s)`** for
    `s ≥ 0` (`R.one_sub_le_exp_neg`).
  * `R.lnat n = log (n+1)` (the `R.lnatP` of the tower): monotone, `log 1 = 0`, and **the gap**
    `log (n+2) − log (n+1) ≥ 1/(n+2)` (`R.lnat_gap`).
  * `R.rpowNeg σ n = (n+1)^{−σ}` and **the telescoping bound** `δ (n+2)^{−1−δ} ≤ (n+1)^{−δ} − (n+2)^{−δ}` for `δ ≥ 0`
    (`R.rpow_telescope`).
  * **`C.npowN s n = (n+1)^{−s} = exp (−s log (n+1))`** (the constructive `Cx.npow`; `C.npow` is the tower's power at a
    factor vector): `1^{−s} = 1`, `n1 ((n+1)^{−s}) ≤ 2 (n+1)^{−Re s}` (`C.n1_npowN_le`).

  Guards: `TDLean/Audit/PureRealWave62.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZero
import TDLean.PureReal.CRadius

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Order helpers -/

theorem R.abs_mul_eqv (a b : R) : R.Eqv (R.abs (a * b)) (R.abs a * R.abs b) :=
  RE.eqv [a, b] (e1 := .abs (.mul (.var 0) (.var 1))) (e2 := .mul (.abs (.var 0)) (.abs (.var 1))) fun v =>
    show Q.Eqv (Q.abs (v 0 * v 1)) (Q.abs (v 0) * Q.abs (v 1)) from Q.abs_mul _ _

theorem R.sub_nonneg {a b : R} (h : R.Le a b) : R.Le (R.ofQ 0) (b + -a) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.add_neg a)) (R.add_le_add h (R.le_refl (-a)))

/-- From `0 ≤ b − a`, `a ≤ b`. -/
theorem R.le_of_sub_nonneg {a b : R} (h : R.Le (R.ofQ 0) (b + -a)) : R.Le a b :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      show Q.Eqv (v 0) (v 0 + 0)
      generalize v 0 = x; pring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl a) h) (RE.eqv [a, b]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by
        show Q.Eqv (v 0 + (v 1 + -v 0)) (v 1)
        generalize v 0 = x; generalize v 1 = y; pring))

theorem R.not_lt_of_le {x y : R} (h : R.Le y x) (l : R.Lt x y) : False := R.not_le_of_lt l h

/-- `a ≤ b`, `0 ≤ c` give `a c ≤ b c`. -/
theorem R.mul_le_mul_right_r {a b c : R} (h : R.Le a b) (hc : R.Le (R.ofQ 0) c) : R.Le (a * c) (b * c) :=
  R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hc h) (R.mul_comm _ _))

theorem R.ofQ_mul_nonneg {c : Q} (hc : Q.Le 0 c) {d : R} (hd : R.Le (R.ofQ 0) d) : R.Le (R.ofQ 0) (R.ofQ c * d) :=
  R.mul_nonneg (R.ofQ_le hc) hd

/-- `|X − Y| ≤ E` gives `Y ≤ X + E`. -/
theorem R.ge_of_abs_add' {X Y E : R} (h : R.Le (R.abs (X + -Y)) E) : R.Le Y (X + E) :=
  R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 1) (e2 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) fun v => by
      show Q.Eqv (v 1) (-(v 0 + -v 1) + v 0)
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h)) (R.le_refl X))
      (R.le_of_eqv (RE.eqv [X, E] (e1 := .add (.var 1) (.var 0)) (e2 := .add (.var 0) (.var 1)) fun v => by
        show Q.Eqv (v 1 + v 0) (v 0 + v 1)
        generalize v 0 = a; generalize v 1 = b; pring)))

/-! ### The comparison mean value inequality -/

/-- The points lie to the right of `x` when `x ≤ y`. -/
theorem R.mvPt_ge {x y : R} (hxy : R.Le x y) (N i : Nat) : R.Le x (R.mvPt x y N i) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      show Q.Eqv (v 0) (v 0 + 0)
      generalize v 0 = a; pring)
    (R.add_le_add (R.le_refl x) (R.ofQ_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg i) (Q.invSucc_nonneg N)) (R.sub_nonneg hxy)))

theorem R.mvStep_nonneg {x y : R} (hxy : R.Le x y) (N : Nat) : R.Le (R.ofQ 0) (R.mvStep x y N) :=
  R.ofQ_mul_nonneg (Q.invSucc_nonneg _) (R.sub_nonneg hxy)

theorem R.abs_zero_of_self (a : R) : R.Eqv (R.abs (a + -a)) (R.ofQ 0) :=
  RE.eqv [a] (e1 := .abs (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0) fun v =>
    show Q.Eqv (Q.abs (v 0 + -v 0)) 0 from Q.eqv_trans' (Q.abs_respects (Q.add_neg_self (v 0))) (by decide)

/-- **The telescoped comparison**: `|F(pᵢ) − F x| ≤ (G(pᵢ) − G x) + i · 2/(k+1) · |h|`. -/
theorem R.cmp_steps {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v)) (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (qn M)) → R.Le x t → R.Le (R.abs (F' t)) (G' t))
    (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M)))
    (hxy : R.Le x y) (k : Nat) : ∀ i, i ≤ mvN M (fun j => ωF j + ωG j) k + 1 →
    R.Le (R.abs (F (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i) + -F x))
      ((G (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i) + -G x) +
        R.ofQ (qn i) * (R.ofQ (invSucc k + invSucc k) * R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))))
  | 0, _ => by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (R.add_respects (hFr (R.mvPt_zero x y _)) (R.eqv_refl _)))
      (R.abs_zero_of_self _)) (R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects
        (hGr (R.mvPt_zero x y _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_)))
    exact RE.eqv [G x, R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))]
      (e1 := .add (.add (.var 0) (.neg (.var 0))) (.mul (.const (qn 0)) (.mul (.const (invSucc k + invSucc k)) (.var 1))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 + -v 0 + qn 0 * ((invSucc k + invSucc k) * v 1)) 0
        generalize v 0 = a; generalize v 1 = b; generalize invSucc k = i; pring
  | i + 1, hi => by
    have hi' : i ≤ mvN M (fun j => ωF j + ωG j) k + 1 := Nat.le_trans (Nat.le_succ i) hi
    have hp := R.mvPt_bound hx hy (N := mvN M (fun j => ωF j + ωG j) k) (i := i) hi'
    have hpx := R.mvPt_ge hxy (mvN M (fun j => ωF j + ωG j) k) i
    have hs := R.mvStep_small hx hy (fun j => ωF j + ωG j) k
    have hsM := R.mvStep_le hM hx hy (fun j => ωF j + ωG j) k
    have hh0 := R.mvStep_nonneg hxy (mvN M (fun j => ωF j + ωG j) k)
    have DF := hF k _ _ hp hsM (R.small_mono hs (Nat.le_add_right _ _))
    have DG := hG k _ _ hp hsM (R.small_mono hs (Nat.le_add_left _ _))
    have hb := R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_of_le_of_eqv
      (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left (R.abs_nonneg _) (hFG _ hp hpx)) (R.mul_comm _ _)))
      (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' hh0)))
    have hg := R.ge_of_abs_add' DG
    have P := R.cmp_steps hF hG hGr hFr hFG hM hx hy hxy k i hi'
    have e := R.mvPt_succ x y (mvN M (fun j => ωF j + ωG j) k) i
    generalize R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i = p at hp hpx DF DG hb hg P e
    generalize R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) (i + 1) = p' at e ⊢
    generalize R.mvStep x y (mvN M (fun j => ωF j + ωG j) k) = h at e DF DG hb hg P ⊢
    have eF : R.Eqv (F p' + -F x) ((F (p + h) + -F p + -(F' p * h)) + (F' p * h + (F p + -F x))) :=
      R.eqv_trans (R.add_respects (hFr e) (R.eqv_refl _))
        (RE.eqv [F (p + h), F p, F' p * h, F x] (e1 := .add (.var 0) (.neg (.var 3)))
          (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 2) (.add (.var 1) (.neg (.var 3))))) fun v => by
            show Q.Eqv (v 0 + -v 3) ((v 0 + -v 1 + -v 2) + (v 2 + (v 1 + -v 3)))
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)
    have col : R.Eqv (R.ofQ (invSucc k) * R.abs h +
        (((G (p + h) + -G p) + R.ofQ (invSucc k) * R.abs h) +
          ((G p + -G x) + R.ofQ (qn i) * (R.ofQ (invSucc k + invSucc k) * R.abs h))))
        ((G p' + -G x) + R.ofQ (qn (i + 1)) * (R.ofQ (invSucc k + invSucc k) * R.abs h)) := by
      refine R.eqv_trans ?_ (R.add_respects (R.add_respects (hGr (R.eqv_symm e)) (R.eqv_refl _)) (R.eqv_refl _))
      exact RE.eqv [G (p + h), G p, G x, R.abs h]
        (e1 := .add (.mul (.const (invSucc k)) (.var 3))
          (.add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc k)) (.var 3)))
            (.add (.add (.var 1) (.neg (.var 2))) (.mul (.const (qn i)) (.mul (.const (invSucc k + invSucc k)) (.var 3))))))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.mul (.const (qn (i + 1))) (.mul (.const (invSucc k + invSucc k)) (.var 3))))
        fun v => by
          show Q.Eqv (invSucc k * v 3 + ((v 0 + -v 1 + invSucc k * v 3) + (v 1 + -v 2 + qn i * ((invSucc k + invSucc k) * v 3))))
            (v 0 + -v 2 + qn (i + 1) * ((invSucc k + invSucc k) * v 3))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize invSucc k = j; pring
    exact R.le_of_eqv_of_le (R.abs_respects eF) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add DF (R.le_trans (R.abs_add_le _ _) (R.add_le_add hb P)))
        (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.add_le_add hg (R.le_refl _))) col)))

/-- **The comparison mean value inequality**: if `F'`, `G'` are derivatives on `[−M, M]` (`1 ≤ M`) and
`|F' t| ≤ G' t` for `t ≥ x`, then `|F y − F x| ≤ G y − G x` for `x ≤ y`. -/
theorem R.mean_value_cmp {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (qn M)) → R.Le x t → R.Le (R.abs (F' t)) (G' t))
    (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M)))
    (hxy : R.Le x y) : R.Le (R.abs (F y + -F x)) (G y + -G x) :=
  R.le_of_le_add_small (c := 4 * M) fun k => by
    have S := R.cmp_steps hF hG hGr hFr hFG hM hx hy hxy k _ (Nat.le_refl _)
    have eF := R.abs_respects (R.add_respects (hFr (R.mvPt_last x y (mvN M (fun j => ωF j + ωG j) k))) (R.eqv_refl (-F x)))
    have eG : R.Eqv ((G (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) (mvN M (fun j => ωF j + ωG j) k + 1)) + -G x) +
        R.ofQ (qn (mvN M (fun j => ωF j + ωG j) k + 1)) *
          (R.ofQ (invSucc k + invSucc k) * R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))))
        ((G y + -G x) + R.ofQ (invSucc k + invSucc k) * R.abs (y + -x)) := by
      refine R.add_respects (R.add_respects (hGr (R.mvPt_last x y _)) (R.eqv_refl _)) ?_
      generalize mvN M (fun j => ωF j + ωG j) k = N
      exact RE.eqv [x, y]
        (e1 := .mul (.const (qn (N + 1))) (.mul (.const (invSucc k + invSucc k)) (.abs (.mul (.const (invSucc N)) (.add (.var 1) (.neg (.var 0)))))))
        (e2 := .mul (.const (invSucc k + invSucc k)) (.abs (.add (.var 1) (.neg (.var 0))))) fun v => by
          show Q.Eqv (qn (N + 1) * ((invSucc k + invSucc k) * Q.abs (invSucc N * (v 1 + -v 0))))
            ((invSucc k + invSucc k) * Q.abs (v 1 + -v 0))
          refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _)
            (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (Q.invSucc_nonneg _)) (Q.eqv_refl' _))))) ?_
          generalize Q.abs (v 1 + -v 0) = A; generalize invSucc k = j; pring
    have e3 : R.Le (R.ofQ (invSucc k + invSucc k) * R.abs (y + -x)) (R.ofQ (qn (4 * M) * invSucc k)) :=
      R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.two_inv_nonneg k)) (R.abs_sub_le_two hx hy))
        (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by generalize invSucc k = j; pring))))
    exact R.le_of_eqv_of_le (R.eqv_symm eF) (R.le_trans S (R.le_of_eqv_of_le eG (R.add_le_add (R.le_refl _) e3)))

/-! ### `exp` inequalities -/

theorem R.abs_zero_le_zero : R.Le (R.abs (R.ofQ 0)) (R.ofQ 0) := R.abs_ofQ_le (by decide)

/-- A domain `[−M, M]` holding both points. -/
def R.dom2 (x y : R) : Nat := R.bound x + R.bound y + 1

theorem R.dom2_left (x y : R) : R.Le (R.abs x) (R.ofQ (qn (R.dom2 x y))) :=
  R.le_mq (R.abs_le_bound x) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem R.dom2_right (x y : R) : R.Le (R.abs y) (R.ofQ (qn (R.dom2 x y))) :=
  R.le_mq (R.abs_le_bound y) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem R.one_le_dom2 (x y : R) : 1 ≤ R.dom2 x y := Nat.le_add_left 1 _

/-- **`exp` is monotone** (the tower's `R.exp_le_exp`). -/
theorem R.exp_mono {x y : R} (hxy : R.Le x y) : R.Le (R.exp x) (R.exp y) := R.exp_le_exp hxy

theorem R.one_le_exp {t : R} (ht : R.Le (R.ofQ 0) t) : R.Le (R.ofQ 1) (R.exp t) := R.exp_ge_one ht

/-- **`1 + t ≤ exp t`** for `t ≥ 0`. -/
theorem R.one_add_le_exp {t : R} (ht : R.Le (R.ofQ 0) t) : R.Le (R.ofQ 1 + t) (R.exp t) := by
  have m := R.mean_value_cmp (F := fun u => u) (F' := fun _ => R.ofQ 1) (G := R.exp) (G' := R.exp) (x := R.ofQ 0) (y := t)
    (R.HasDerivOnR.id (R.dom2 (R.ofQ 0) t) (fun _ => 0)) (R.exp_hasDerivR _) (fun h => h) (fun h => R.exp_respects h)
    (fun s _ hs => R.le_trans (R.abs_ofQ_le (show Q.Le (Q.abs 1) 1 by decide)) (R.one_le_exp hs))
    (R.one_le_dom2 _ _) (R.dom2_left _ t) (R.dom2_right _ t) ht
  have m2 := R.le_trans (R.le_abs_self' _) m
  generalize R.exp t = E at m2 ⊢
  have m3 := R.le_of_le_of_eqv m2 (R.add_respects (R.eqv_refl E) (R.neg_respects R.exp_zero))
  exact R.le_of_eqv_of_le (RE.eqv [t] (e1 := .add (.const 1) (.var 0)) (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 0)))) fun v => by
      show Q.Eqv (1 + v 0) (1 + (v 0 + -0))
      generalize v 0 = a; pring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) m3) (RE.eqv [E] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
      fun v => by
        show Q.Eqv (1 + (v 0 + -1)) (v 0)
        generalize v 0 = a; pring))

theorem R.neg_zero_eqv' : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ =>
  show Q.Eqv (-0) 0 by decide

/-- **`1 − s ≤ exp (−s)`** for `s ≥ 0`. -/
theorem R.one_sub_le_exp_neg {s : R} (hs : R.Le (R.ofQ 0) s) : R.Le (R.ofQ 1 + -s) (R.exp (-s)) := by
  have hFG : ∀ u : R, R.Le (R.abs u) (R.ofQ (qn (R.dom2 (R.ofQ 0) s))) → R.Le (R.ofQ 0) u →
      R.Le (R.abs (-R.exp (-u))) (R.ofQ 1) := fun u _ hu => by
    have a : R.Le (-u) (R.ofQ 0) := R.le_of_le_of_eqv (R.neg_le_neg hu) R.neg_zero_eqv'
    have b : R.Le (R.exp (-u)) (R.ofQ 1) := R.le_of_le_of_eqv (R.exp_mono a) R.exp_zero
    exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg' (R.exp_nonneg _))) b
  have dF : R.HasDerivOnR (fun u => R.exp (-u)) (fun u => -R.exp (-u)) (R.dom2 (R.ofQ 0) s) _ :=
    R.HasDerivOnR.comp_neg (R.exp_hasDerivR (R.dom2 (R.ofQ 0) s)) (fun h => R.exp_respects h)
  have dG : R.HasDerivOnR (fun u => u) (fun _ => R.ofQ 1) (R.dom2 (R.ofQ 0) s) (fun _ => 0) := R.HasDerivOnR.id _ (fun _ => 0)
  have m := R.mean_value_cmp dF dG (fun h => R.exp_respects (R.neg_respects h)) (fun h => h) hFG
    (R.one_le_dom2 _ _) (R.dom2_left _ s) (R.dom2_right _ s) hs
  have e0 : R.Eqv (R.exp (-R.ofQ 0)) (R.ofQ 1) := R.eqv_trans (R.exp_respects R.neg_zero_eqv') R.exp_zero
  generalize R.exp (-s) = E at m ⊢
  generalize R.exp (-R.ofQ 0) = E0 at m e0
  have m2 : R.Le (-(E + -E0)) (s + -R.ofQ 0) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv (E + -E0)) m)
  have m3 := R.le_of_eqv_of_le (R.eqv_symm (R.neg_respects (R.add_respects (R.eqv_refl E) (R.neg_respects e0)))) m2
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg m3) ?_)
  exact RE.eqv [E, s] (e1 := .add (.add (.var 1) (.neg (.const 0))) (.neg (.neg (.add (.var 0) (.neg (.const 1))))))
    (e2 := .add (.var 0) (.neg (.add (.const 1) (.neg (.var 1))))) fun v => by
      show Q.Eqv (v 1 + -0 + -(-(v 0 + -1))) (v 0 + -(1 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring

/-! ### `log (n+1)` -/

/-- `log (n+1)` (the tower's `R.lnatP`). -/
abbrev R.lnat (n : Nat) : R := R.lnatP n

theorem R.exp_lnat (n : Nat) : R.Eqv (R.exp (R.lnat n)) (R.ofQ (qn (n + 1))) := R.exp_lnatP n

theorem R.lnat_le {n m : Nat} (h : n ≤ m) : R.Le (R.lnat n) (R.lnat m) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_of_le_of_eqv
    (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ h)))) (R.eqv_symm (R.exp_lnat m))))

theorem R.lnat_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.lnat n) := R.lnatP_nonneg n

theorem R.eqv_of_exp_eqv {a b : R} (h : R.Eqv (R.exp a) (R.exp b)) : R.Eqv a b :=
  R.le_antisymm (R.le_of_exp_le (R.le_of_eqv h)) (R.le_of_exp_le (R.le_of_eqv (R.eqv_symm h)))

/-- `log 1 = 0`. -/
theorem R.lnat_zero : R.Eqv (R.lnat 0) (R.ofQ 0) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_lnat 0) (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (qn (0 + 1)) 1 by decide))
    (R.eqv_symm R.exp_zero)))

/-- `exp (−log (n+1)) = 1/(n+1)`. -/
theorem R.exp_neg_lnat (n : Nat) : R.Eqv (R.exp (-R.lnat n)) (R.ofQ (invSucc n)) := R.exp_neg_lnatP n

/-- **The gap**: `log (n+2) − log (n+1) ≥ 1/(n+2)`. -/
theorem R.lnat_gap (n : Nat) : R.Le (R.ofQ (invSucc (n + 1))) (R.lnat (n + 1) + -R.lnat n) := by
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have h1 := R.one_sub_le_exp_neg hL0
  have he : R.Eqv (R.exp (-(R.lnat (n + 1) + -R.lnat n)) * R.ofQ (qn (n + 1 + 1))) (R.ofQ (qn (n + 1))) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat (n + 1))))
      (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat (n + 1), R.lnat n]
        (e1 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) (e2 := .var 1) fun v => by
          show Q.Eqv (-(v 0 + -v 1) + v 0) (v 1)
          generalize v 0 = a; generalize v 1 = b; pring)) (R.exp_lnat n)))
  generalize R.exp (-(R.lnat (n + 1) + -R.lnat n)) = X at h1 he
  generalize R.lnat (n + 1) + -R.lnat n = L at h1 hL0 ⊢
  have h2 : R.Le ((R.ofQ 1 + -L) * R.ofQ (qn (n + 1 + 1))) (R.ofQ (qn (n + 1))) :=
    R.le_of_le_of_eqv (R.mul_le_mul_right_r h1 (R.ofQ_le (Q.ofNat_nonneg _))) he
  refine R.lower_of_mul_ge (R.le_of_eqv_of_le (RE.eqv [L] (e1 := .const 1)
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const (qn (n + 1 + 1))))
      (.add (.mul (.var 0) (.const (qn (n + 1 + 1)))) (.neg (.const (qn (n + 1)))))) fun v => by
        show Q.Eqv 1 ((1 + -v 0) * qn (n + 1 + 1) + (v 0 * qn (n + 1 + 1) + -qn (n + 1)))
        generalize v 0 = u; pring)
    (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (RE.eqv [L]
      (e1 := .add (.const (qn (n + 1))) (.add (.mul (.var 0) (.const (qn (n + 1 + 1)))) (.neg (.const (qn (n + 1))))))
      (e2 := .mul (.var 0) (.const (qn (n + 1 + 1)))) fun v => by
        show Q.Eqv (qn (n + 1) + (v 0 * qn (n + 1 + 1) + -qn (n + 1))) (v 0 * qn (n + 1 + 1))
        generalize v 0 = u; pring)))

theorem one_le_mq_succ (n : Nat) : Q.Le (invSucc 0) (qn (n + 1)) :=
  Q.le_trans (show Q.Le (invSucc 0) (qn 1) by decide) (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le n))))

theorem one_le_mq_succ' (n : Nat) : Q.Le 1 (qn (n + 1)) :=
  Q.le_trans (show Q.Le 1 (qn 1) by decide) (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le n))))

/-- `c a ≤ c b` for `c ≥ 0`, `a ≤ b` (the constructive name). -/
theorem R.mul_le_mul_left' {c a b : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le a b) : R.Le (c * a) (c * b) := R.mul_le_mul_left hc h

theorem R.cos_sq_le (y : R) : R.Le (R.cos y * R.cos y) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.cos y] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
    fun v => by
      show Q.Eqv (v 0 * v 0) (v 0 * v 0 + 0)
      generalize v 0 = a; pring) (R.add_le_add (R.le_refl _) (R.sq_nonneg (R.sin y)))) (R.cos_sq_add_sin_sq y)

theorem R.sin_sq_le (y : R) : R.Le (R.sin y * R.sin y) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.sin y] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.const 0) (.mul (.var 0) (.var 0)))
    fun v => by
      show Q.Eqv (v 0 * v 0) (0 + v 0 * v 0)
      generalize v 0 = a; pring) (R.add_le_add (R.sq_nonneg (R.cos y)) (R.le_refl _))) (R.cos_sq_add_sin_sq y)

/-! ### Real powers and the telescoping bound -/

/-- `(n+1)^{−σ} = exp (−σ log (n+1))`. -/
def R.rpowNeg (σ : R) (n : Nat) : R := R.exp (-(σ * R.lnat n))

/-- **Anti-monotone in `σ`**: `σ' ≤ σ` gives `(n+1)^{−σ} ≤ (n+1)^{−σ'}`. -/
theorem R.rpow_anti {σ σ' : R} (h : R.Le σ' σ) (n : Nat) : R.Le (R.rpowNeg σ n) (R.rpowNeg σ' n) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_right_r h (R.lnat_nonneg n)))

theorem R.rpow_nonneg (σ : R) (n : Nat) : R.Le (R.ofQ 0) (R.rpowNeg σ n) := R.exp_nonneg _

/-- **The telescoping bound**: `δ (n+2)^{−1−δ} ≤ (n+1)^{−δ} − (n+2)^{−δ}` for `δ ≥ 0`. -/
theorem R.rpow_telescope {δ : R} (hδ : R.Le (R.ofQ 0) δ) (n : Nat) :
    R.Le (δ * R.rpowNeg (R.ofQ 1 + δ) (n + 1)) (R.rpowNeg δ n + -R.rpowNeg δ (n + 1)) := by
  have hgap := R.lnat_gap n
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have hE0 := R.exp_nonneg (-(δ * R.lnat (n + 1)))
  have eL : R.Eqv (R.rpowNeg (R.ofQ 1 + δ) (n + 1)) (R.exp (-(δ * R.lnat (n + 1))) * R.ofQ (invSucc (n + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [δ, R.lnat (n + 1)] (e1 := .neg (.mul (.add (.const 1) (.var 0)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by
        show Q.Eqv (-((1 + v 0) * v 1)) (-(v 0 * v 1) + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat (n + 1))))
  have eR : R.Eqv (R.rpowNeg δ n) (R.exp (-(δ * R.lnat (n + 1))) * R.exp (δ * (R.lnat (n + 1) + -R.lnat n))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [δ, R.lnat (n + 1), R.lnat n] (e1 := .neg (.mul (.var 0) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))) fun v => by
        show Q.Eqv (-(v 0 * v 2)) (-(v 0 * v 1) + v 0 * (v 1 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (R.exp_add _ _)
  have g1 := R.one_add_le_exp (R.mul_nonneg hδ hL0)
  show R.Le (δ * R.rpowNeg (R.ofQ 1 + δ) (n + 1)) (R.rpowNeg δ n + -R.exp (-(δ * R.lnat (n + 1))))
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl δ) eL) (R.le_of_le_of_eqv ?_ (R.eqv_symm (R.add_respects eR (R.eqv_refl _))))
  generalize R.exp (-(δ * R.lnat (n + 1))) = E at hE0 ⊢
  generalize R.exp (δ * (R.lnat (n + 1) + -R.lnat n)) = W at g1 ⊢
  generalize R.lnat (n + 1) + -R.lnat n = L at hgap hL0 g1 ⊢
  have g2 : R.Le (δ * R.ofQ (invSucc (n + 1))) (δ * L) := R.mul_le_mul_left hδ hgap
  have g3 := R.mul_le_mul_left hE0 g2
  have g4 := R.mul_le_mul_left hE0 g1
  refine R.le_of_eqv_of_le (RE.eqv [δ, E] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc (n + 1)))))
    (e2 := .mul (.var 1) (.mul (.var 0) (.const (invSucc (n + 1))))) fun v => by
      show Q.Eqv (v 0 * (v 1 * invSucc (n + 1))) (v 1 * (v 0 * invSucc (n + 1)))
      generalize v 0 = a; generalize v 1 = b; generalize invSucc (n + 1) = i; pring)
    (R.le_trans g3 (R.le_of_eqv_of_le (RE.eqv [δ, E, L] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (e2 := .add (.mul (.var 1) (.add (.const 1) (.mul (.var 0) (.var 2)))) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 1 * (v 0 * v 2)) (v 1 * (1 + v 0 * v 2) + -v 1)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) (R.add_le_add g4 (R.le_refl _))))

/-- `|e c| ≤ e` for `e ≥ 0`, `|c| ≤ 1`. -/
theorem R.abs_mul_le_self {e c : R} (he : R.Le (R.ofQ 0) e) (hc : R.Le (R.abs c) (R.ofQ 1)) : R.Le (R.abs (e * c)) e :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' he) (R.eqv_refl _)))
    (R.le_of_le_of_eqv (R.mul_le_mul_left he hc) (RE.eqv [e] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = a; pring))

namespace C

/-! ### `n^{−s}` -/

/-- **`(n+1)^{−s} = exp (−s log (n+1))`.** -/
def npowN (s : C) (n : Nat) : C := cexp (-(s * ofR (R.lnat n)))

theorem npowN_respects {s s' : C} (h : Eqv s s') (n : Nat) : Eqv (npowN s n) (npowN s' n) :=
  cexp_respects (neg_respects (mul_respects h (eqv_refl _)))

def negZeroL : CE := .neg (.ofQ 0)
theorem neg_zero_eqv : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have e : Eqv (negZeroL.toC []) ((CE.ofQ 0).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **`1^{−s} = 1`.** -/
theorem npowN_zero (s : C) : Eqv (npowN s 0) (ofR (R.ofQ 1)) :=
  eqv_trans (cexp_respects (eqv_trans (neg_respects (eqv_trans (mul_respects (eqv_refl s)
    (ofR_respects R.lnat_zero)) (mul_zero_eqv s))) neg_zero_eqv)) cexp_zero

/-- **`n1 ((n+1)^{−s}) ≤ 2 (n+1)^{−Re s}`.** -/
theorem n1_npowN_le (s : C) (n : Nat) : R.Le (n1 (npowN s n)) (R.ofQ (qn 2) * R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have he := R.exp_respects ea
  have hcexp : Eqv (cexp (-(s * ofR (R.lnat n)))) (ofR (R.exp (-(s * ofR (R.lnat n))).re) * rot (-(s * ofR (R.lnat n))).im) :=
    eqv_refl _
  refine R.le_of_eqv_of_le (n1_respects (eqv_symm hcexp)) ?_
  refine R.le_trans (n1_mul_le _ _) ?_
  have h0 := R.exp_nonneg (-(s * ofR (R.lnat n))).re
  refine R.le_trans (R.le_of_eqv_of_le (R.mul_respects (n1_ofR _) (R.eqv_refl _)) (R.le_trans (R.mul_le_mul_left (R.abs_nonneg _)
    (n1_rot_le _)) (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg' h0) (R.eqv_refl _))))) ?_
  unfold R.rpowNeg
  exact R.le_of_eqv (R.eqv_trans (R.mul_respects he (R.eqv_refl _)) (R.mul_comm _ _))

end C

end TDLean.PureReal
