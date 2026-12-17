/-
  TDLean.Constructive.CxOddP2 -- **W1352: the shift derivative of the Gaussian periodization**
  (Dirichlet L-function layer, odd characters, rung L3b).

  UNCONDITIONAL. For rational `x > 0` (data `p', q`), rational `0 < a < 1` and a rational step `h` with
  `0 < a + h < 1`, `|h| ≤ 1`, and `g(u) = e^{−πxu²}`:
  * `Cx.oA_dbound`, `Cx.oB_dbound`: the odd terms `t g(t)` at `t = n + a` and `t = a − n − 1` are dominated;
  * **`Cx.sideA_rem`**, **`Cx.sideB_rem`**: `‖Σ_n g(n+a+h) − Σ_n g(n+a) − h Σ_n (−2πx)(n+a)g(n+a)‖ ≤ C h²`, and the
    same for `n + a ↦ a − n − 1` — the two halves of the left side of twisted Poisson summation are differentiable in
    the shift, with derivative `−2πx Σ (n+a) g(n+a)`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddP1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ofR_rem_eqv (x y h c w : R) :
    Eqv (ofR x + -ofR y + -(ofR h * (ofR c * ofR w))) (ofR (x + -y + -(h * (c * w)))) := by
  have e : Eqv (ofR x + -ofR y + -(ofR h * (ofR c * ofR w))) (ofR (x + -y + -(h * (c * w)))) :=
    ⟨RE.eqv [x, y, h, c, w]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2)
        (.add (.mul (.var 3) (.var 4)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 4))))))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.mul (.var 3) (.var 4)))))
      fun v => by qrv,
     RE.eqv [x, y, h, c, w]
      (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.var 2)
        (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 4))))
        (.mul (.const 0) (.add (.mul (.var 3) (.var 4)) (.neg (.mul (.const 0) (.const 0))))))))
      (e2 := .const 0) fun v => by qrv⟩
  exact e

theorem add3_eqv (x y z : R) : R.Eqv (x + (y + z)) ((x + y) + z) :=
  RE.eqv [x, y, z] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
    fun v => by qrv

section
variable (p' q : Nat)

theorem ga_le : R.Le (ga p' q) (R.ofQ (mq (4 * (p' + 1)))) := a_le_A (ga_norm p' q)

/-- The odd term `t g(t)`. -/
abbrev oT (t : R) : Cx := ofR (t * gRl (ga p' q) t)

/-- `(−2a) · t g(t)`. -/
abbrev oD (t : R) : Cx := ofR (-(ga p' q + ga p' q)) * oT p' q t

theorem oT_bd (t : R) {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (oT p' q t)) (R.ofQ (mq (gwK (4 * (p' + 1)) q * 6)) * r2 n) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (gauss_w_R (ga_ge p' q) (ga_le p' q) t)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (expabs_r2 hn)) (R.le_of_eqv
      (RE.eqv [r2 n] (e1 := .mul (.const (mq (gwK (4 * (p' + 1)) q))) (.mul (.const (mq 6)) (.var 0)))
        (e2 := .mul (.const (mq (gwK (4 * (p' + 1)) q * 6))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize gwK (4 * (p' + 1)) q = G; unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring))))

/-- **The Gaussian under a shift, pointwise**: `‖g(t+h) − g(t) − h(−2at)g(t)‖ ≤ h² K (n+1)^{−2}` for `|t| ≥ n`. -/
theorem gG_rem (t : R) (hq : Q) (hh : R.Le (R.abs (R.ofQ hq)) (R.ofQ 1)) {u1 : R}
    (hu1 : R.Eqv u1 (t + R.ofQ hq)) {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (gG p' q u1 + -gG p' q t + -(ofR (R.ofQ hq) * oD p' q t)))
      ((R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * r2 n) := by
  have e : Eqv (gG p' q u1 + -gG p' q t + -(ofR (R.ofQ hq) * oD p' q t))
      (ofR (gRl (ga p' q) (t + R.ofQ hq) + -gRl (ga p' q) t +
        -(R.ofQ hq * (-((ga p' q + ga p' q) * t) * gRl (ga p' q) t)))) := by
    refine eqv_trans (add_respects (add_respects (eqv_trans (gHl_ofR _ _) (ofR_respects'
      (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hu1 hu1))))))
      (neg_respects (gHl_ofR _ _))) (eqv_refl _)) (eqv_trans (ofR_rem_eqv _ _ _ _ _) (ofR_respects' ?_))
    exact R.add_respects (R.eqv_refl _) (R.neg_respects (RE.eqv [R.ofQ hq, ga p' q, t, gRl (ga p' q) t]
      (e1 := .mul (.var 0) (.mul (.neg (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 0) (.mul (.neg (.mul (.add (.var 1) (.var 1)) (.var 2))) (.var 3))) fun v => by qrv))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_of_eqv_of_le (norm_ofR _) (R.le_trans
    (gauss_rem_R (ga_ge p' q) (ga_le p' q) t (R.ofQ hq) hh) ?_))
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (expabs_r2 hn))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ hq, r2 n]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (grK (4 * (p' + 1)) q)))
      (.mul (.const (mq 6)) (.var 1))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (grK (4 * (p' + 1)) q * 6)))) (.var 1))
    fun v => by
      simp only [RE.ev]; generalize grK (4 * (p' + 1)) q = G; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-! ## The two halves -/

/-- `t = n + a`. -/
abbrev tAo (a : Q) (n : Nat) : R := R.ofQ (mq n) + R.ofQ a
/-- `t = a − n − 1`. -/
abbrev tBo (a : Q) (n : Nat) : R := -R.ofQ (mq (n + 1)) + R.ofQ a

theorem abs_tA {a : Q} (ha : Q.Le 0 a) (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (tAo a n)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq n)) (e2 := .add (.const (mq n)) (.const 0))
    fun v => by qrv)) (R.add_le_add (R.le_refl _) (R.ofQ_le ha))) (R.le_abs_self' _)

theorem abs_tB {a : Q} (ha : Q.Le a 1) (n : Nat) : R.Le (R.ofQ (mq n)) (R.abs (tBo a n)) := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq n))
    (e2 := .add (.const (mq (n + 1))) (.neg (.const 1))) fun v => by qrv)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le ha))) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ a] (e1 := .add (.const (mq (n + 1))) (.neg (.var 0)))
    (e2 := .neg (.add (.neg (.const (mq (n + 1)))) (.var 0))) fun v => by qrv

theorem oA_dbound {a : Q} (ha : Q.Le 0 a) :
    DBound (fun n => oT p' q (tAo a n)) (gwK (4 * (p' + 1)) q * 6) 0 := fun n =>
  oT_bd p' q _ (abs_tA ha n)

theorem oB_dbound {a : Q} (ha : Q.Le a 1) :
    DBound (fun n => oT p' q (tBo a n)) (gwK (4 * (p' + 1)) q * 6) 0 := fun n =>
  oT_bd p' q _ (abs_tB ha n)

theorem oDA_dbound {a : Q} (ha : Q.Le 0 a) :
    DBound (fun n => oD p' q (tAo a n)) (cxM (ofR (-(ga p' q + ga p' q))) * (gwK (4 * (p' + 1)) q * 6)) 0 :=
  DBound_cmul _ (oA_dbound p' q ha)

theorem oDB_dbound {a : Q} (ha : Q.Le a 1) :
    DBound (fun n => oD p' q (tBo a n)) (cxM (ofR (-(ga p' q + ga p' q))) * (gwK (4 * (p' + 1)) q * 6)) 0 :=
  DBound_cmul _ (oB_dbound p' q ha)

theorem hq_nonneg (hq : Q) : R.Le (R.ofQ 0) (R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) :=
  R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _))

/-- **The right half**: `‖Σ g(n+a+h) − Σ g(n+a) − h Σ (−2πx)(n+a)g(n+a)‖ ≤ 2 C h²`. -/
theorem sideA_rem (a hq : Q) (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1) (hb0 : Q.Lt 0 (a + hq)) (hb1 : Q.Lt (a + hq) 1)
    (hh : R.Le (R.abs (R.ofQ hq)) (R.ofQ 1)) :
    R.Le (norm (dLim _ (pdbA (gGs_tdecay p' q (a + hq) hb0 hb1)) + -dLim _ (pdbA (gGs_tdecay p' q a ha0 ha1)) +
        -(ofR (R.ofQ hq) * dLim _ (oDA_dbound p' q (Q.le_of_lt ha0)))))
      ((R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2))) :=
  dLim_rem _ _ _ _ (hq_nonneg p' q hq) fun n => gG_rem p' q (tAo a n) hq hh
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (ofQ_add' a hq)) (add3_eqv _ _ _))
    (abs_tA (Q.le_of_lt ha0) n)

/-- **The left half**: the same for `t = a − n − 1`. -/
theorem sideB_rem (a hq : Q) (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1) (hb0 : Q.Lt 0 (a + hq)) (hb1 : Q.Lt (a + hq) 1)
    (hh : R.Le (R.abs (R.ofQ hq)) (R.ofQ 1)) :
    R.Le (norm (dLim _ (pdbB1 (gGs_tdecay p' q (a + hq) hb0 hb1)) + -dLim _ (pdbB1 (gGs_tdecay p' q a ha0 ha1)) +
        -(ofR (R.ofQ hq) * dLim _ (oDB_dbound p' q (Q.le_of_lt ha1)))))
      ((R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2))) :=
  dLim_rem _ _ _ _ (hq_nonneg p' q hq) fun n => gG_rem p' q (tBo a n) hq hh
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (ofQ_add' a hq)) (add3_eqv _ _ _))
    (abs_tB (Q.le_of_lt ha1) n)

end

end Cx

end TDLean.Constructive
