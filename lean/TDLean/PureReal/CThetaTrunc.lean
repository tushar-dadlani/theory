/-
  TDLean.PureReal.CThetaTrunc -- **H124: truncating `I(v)` for every `v` with `Re v ≤ 1/2`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxThetaTrunc` the RH chain uses), the generalisation of `C.Iw_trunc15` to the box
  `Re w ∈ [0, 1/2]` of the polynomial model of `ξ`: the real part of a theta exponent is at most
  `x/2 − π(m+1)²eˣ` (`C.re_thV`), so `|I(v) − ∫₀³ g_v| ≤ 16·U40 + 24·U27` (`C.Iw_truncV`), and with the tail split at
  `u = 1/4`, `≤ 16·U40 + 2·U28 + 22·U34 ≈ 1.5·10⁻¹²` (**`C.Iw_truncQ`**).

  Guards: `TDLean/Audit/PureRealWave164.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCoef

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem rev_alg (a b P : Q) : Q.Eqv (invSucc 1 * a + -(b * 0) + -P) (invSucc 1 * a + -P) := by pring

/-- **The real part of a theta exponent**, for `Re v ≤ 1/2` and `x ≥ 0`. -/
theorem re_thV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) (m : Nat) :
    R.Le (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x)) := by
  show R.Le (v.re * x + -(v.im * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_right_r hv hx0) (R.le_refl _))
    (R.le_of_eqv (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _))))) (R.le_of_eqv ?_)
  exact RE.eqv [x, v.im, R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) fun v => rev_alg (v 0) (v 1) (v 2)

theorem tu_alg (U a : Q) : Q.Eqv (qn 2 * (U * a)) (qn 2 * U * a) := by pring

theorem tu2_alg (U a b : Q) : Q.Eqv (qn 2 * (U * (a * b))) (qn 2 * U * a * b) := by pring

/-- **Exponent ⇒ term**: `|thT_m(x)| ≤ 2e^{−A}·r(i)` from `Re ≤ −A − 2 log(i+1)`, `e^{−A} ≤ U`. -/
theorem thexp_termV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ A + -(R.ofQ 2 * R.lnat i)))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (n1 (thT v m x)) ((R.ofQ (qn 2) * R.ofQ U) * r2 i) := by
  have h1 := norm_exp_le2 (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re) (R.exp (-R.ofQ A) * r2 i) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thV hv hx0 m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => two_r2 (v 0)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_right_r hU (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (qn 2)) (.mul (.const U) (.var 0)))
    (e2 := .mul (.mul (.const (qn 2)) (.const U)) (.var 0)) fun v => tu_alg U (v 0)

theorem temV_alg (i : Nat) (y : Q) :
    Q.Eqv (invSucc 1 * y + -(3 * (qn 9 + qn 6 * qn i) * (1 + y)))
      (-(qn 27) + -(2 * qn i) + (-((qn 26 + invSucc 1) * y) + -(qn 16 * qn i) + -(qn 18 * (qn i * y)))) := by
  pring

theorem z3_alg (a : Q) : Q.Eqv (-(qn 27) + -a + (0 + 0 + 0)) (-(qn 27) + -a) := by pring

/-- **The exponent for the theta tail** `m = 2 + i`, `x ≥ 0`: `≤ −27 − 2 log(i+1)`. -/
theorem tail_exp_mV {x : R} (h0 : R.Le (R.ofQ 0) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) * R.exp x))
      (-R.ofQ (qn 27) + -(R.ofQ 2 * R.lnat i)) := by
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (show Q.Le 3 (qpiL + qpiL) by decide)) pi_ge_cert
  have hm : R.Le (R.ofQ (qn 9 + qn 6 * qn i)) (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) :=
    R.le_trans (R.ofQ_le (q96_le i)) (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
  have he := R.one_add_le_exp h0
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (qn 9 + qn 6 * qn i)) := R.ofQ_le (q96_nonneg i)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.add_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide)) h0
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (show Q.Le 0 3 by decide)) hpi
  have hM0 := R.le_trans hq0 hm
  have hP : R.Le ((R.ofQ 3 * R.ofQ (qn 9 + qn 6 * qn i)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r hpi hq0) h1x) (R.le_trans (R.mul_le_mul_right_r
      (R.mul_le_mul_left hpi0 hm) h1x) (R.mul_le_mul_left (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hix : R.Le (R.ofQ 0) (R.ofQ (qn i) * x) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg i)) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (qn 9 + qn 6 * qn i)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (qn 27))) (.neg (.mul (.const 2) (.const (qn i)))))
      (.add (.add (.neg (.mul (.const (qn 26 + invSucc 1)) (.var 0))) (.neg (.mul (.const (qn 16)) (.const (qn i)))))
        (.neg (.mul (.const (qn 18)) (.mul (.const (qn i)) (.var 0)))))) fun v => temV_alg i (v 0))) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hli)
  have C1 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 26 + invSucc 1) by decide)) h0)
  have C2 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 16)) (R.ofQ_le (Q.ofNat_nonneg i)))
  have C3 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 18)) hix)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) C3))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (qn 27))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.const 0))) (e2 := .add (.neg (.const (qn 27))) (.neg (.var 0)))
    fun v => z3_alg (v 0)

theorem q4_alg (U : Q) : Q.Eqv (qn 2 * U * qn (0 + 2)) (qn 4 * U) := by pring

/-- **The theta terms `m ≥ 2`**: `|Σ_{i} thT_{2+i}(u⁺)| ≤ 8·10^{−12}`. -/
theorem gv_tailV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R) {K : Nat} (hf : DBound (fun i => thTc v (2 + i) u) K 0) :
    R.Le (n1 (dLim (fun i => thTc v (2 + i) u) hf)) (R.ofQ (qn 4 * U27)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.ofQ U27) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le (show Q.Le 0 U27 by decide))
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_termV hv (rpos_nonneg u) (tail_exp_mV (rpos_nonneg u) i) exp_m27_le)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (qn 2)) (.const U27)) (.const (qn (0 + 2))))
    (e2 := .const (qn 4 * U27)) fun _ => q4_alg U27

theorem gv_split_eqv (v : C) (u : R) :
    Eqv (GV v u + -(thTc v 0 u + thTc v 1 u))
      (dLim (fun i => thTc v (2 + i) u) (DBound_shift (rpb_dbound (thTc_rpb (n1_le_cxM v)) u) 2)) := by
  have hf := rpb_dbound (thTc_rpb (n1_le_cxM v)) u
  have e := dLim_shiftM hf 2
  refine eqv_trans (add_respects e (eqv_refl _)) ?_
  show Eqv (((ofR (R.ofQ 0) + thTc v 0 u) + thTc v 1 u) + dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) +
    -(thTc v 0 u + thTc v 1 u)) _
  generalize dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) = T
  generalize thTc v 0 u = A; generalize thTc v 1 u = B
  have e3 : Eqv (gvs_algL.toC [A, B, T]) ((CE.var 2).toC [A, B, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e3

/-- **`ψ`-integrand minus its first two theta terms**: `≤ 8·10^{−12}` everywhere. -/
theorem gv_splitV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R) :
    R.Le (n1 (GV v u + -(thTc v 0 u + thTc v 1 u))) (R.ofQ (qn 4 * U27)) :=
  R.le_of_eqv_of_le (n1_respects (gv_split_eqv v u)) (gv_tailV hv u _)

/-- **Exponent ⇒ term**, with two decay factors. -/
theorem thexp_term2V {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ A + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (n1 (thT v m x)) (((R.ofQ (qn 2) * R.ofQ U) * r2 i) * r2 m) := by
  have h1 := norm_exp_le2 (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ A) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thV hv hx0 m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => two_r2 (v 0)
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => two_r2 (v 0)
  have hr0 : R.Le (R.ofQ 0) (r2 i * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_right_r hU hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i, r2 m] (e1 := .mul (.const (qn 2)) (.mul (.const U) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.mul (.const (qn 2)) (.const U)) (.var 0)) (.var 1)) fun v => tu2_alg U (v 0) (v 1)

theorem teuV_alg (m : Nat) (y : Q) :
    Q.Eqv (invSucc 1 * y + -(3 * (1 + qn 2 * qn m) * (qn 16 * (1 + (y + -qn 3)))))
      (-(qn 40) + (-(2 * (y + -qn 3)) + -(2 * qn m)) +
        (-(qn 6 + invSucc 1) + -((qn 45 + invSucc 1) * (y + -qn 3)) +
          (-(qn 94 * qn m) + -(qn 96 * (qn m * (y + -qn 3)))))) := by
  pring

theorem z4_alg (a b : Q) : Q.Eqv (-(qn 40) + (-a + -b) + (0 + 0 + (0 + 0))) (-(qn 40) + (-a + -b)) := by pring

theorem x3_alg (a : Q) : Q.Eqv a (qn 3 + (a + -qn 3)) := by pring

/-- **The exponent on `u ≥ 3 + i`**: `≤ −40 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tail_exp_uV {x : R} {i : Nat} (hx : R.Le (R.ofQ (qn (3 + i))) x) (m : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ (qn 40) + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))) := by
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (show Q.Le 3 (qpiL + qpiL) by decide)) pi_ge_cert
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (show Q.Le 0 3 by decide)) hpi
  have hm : R.Le (R.ofQ (1 + qn 2 * qn m)) (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) :=
    R.le_trans (R.ofQ_le (q12m_le m)) (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + qn 2 * qn m)) := R.ofQ_le (q12m_nonneg m)
  have hM0 := R.le_trans hq0 hm
  have hx3 : R.Le (R.ofQ 0) (x + -R.ofQ (qn 3)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (qn 3)) (.neg (.const (qn 3))))
      fun _ => show Q.Eqv 0 (qn 3 + -qn 3) by decide)) (R.add_le_add (R.le_trans (R.ofQ_le (mq_le_of (Nat.le_add_right 3 i))) hx)
        (R.le_refl _))
  have hex : R.Le (R.ofQ (qn 16) * (R.ofQ 1 + (x + -R.ofQ (qn 3)))) (R.exp x) := by
    have e : R.Eqv (R.exp x) (R.exp (R.ofQ (qn 3)) * R.exp (x + -R.ofQ (qn 3))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const (qn 3)) (.add (.var 0)
        (.neg (.const (qn 3))))) fun v => x3_alg (v 0))) (R.exp_add _ _)
    have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + (x + -R.ofQ (qn 3))) := R.add_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide)) hx3
    exact R.le_trans (R.mul_le_mul_right_r e3_ge16 h1x) (R.le_trans (R.mul_le_mul_left (R.exp_nonneg _)
      (R.one_add_le_exp hx3)) (R.le_of_eqv (R.eqv_symm e)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (qn 16) * (R.ofQ 1 + (x + -R.ofQ (qn 3)))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 16)) (R.add_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide)) hx3)
  have hP : R.Le ((R.ofQ 3 * R.ofQ (1 + qn 2 * qn m)) * (R.ofQ (qn 16) * (R.ofQ 1 + (x + -R.ofQ (qn 3)))))
      (R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r hpi hq0) hy0) (R.le_trans (R.mul_le_mul_right_r
      (R.mul_le_mul_left hpi0 hm) hy0) (R.mul_le_mul_left (R.mul_nonneg hpi0 hM0) hex))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hlm := R.lnat_le_nat m
  have hmx : R.Le (R.ofQ 0) (R.ofQ (qn m) * (x + -R.ofQ (qn 3))) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg m)) hx3
  have hxi : R.Le (R.ofQ (qn i)) (x + -R.ofQ (qn 3)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn i)) (e2 := .add (.const (qn (3 + i))) (.neg (.const (qn 3))))
      fun _ => show Q.Eqv (qn i) (qn (3 + i) + -qn 3) by pring)) (R.add_le_add hx (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + qn 2 * qn m)))
      (.mul (.const (qn 16)) (.add (.const 1) (.add (.var 0) (.neg (.const (qn 3)))))))))
    (e2 := .add (.add (.neg (.const (qn 40))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (qn 3))))))
        (.neg (.mul (.const 2) (.const (qn m))))))
      (.add (.add (.neg (.const (qn 6 + invSucc 1)))
        (.neg (.mul (.const (qn 45 + invSucc 1)) (.add (.var 0) (.neg (.const (qn 3)))))))
        (.add (.neg (.mul (.const (qn 94)) (.const (qn m))))
          (.neg (.mul (.const (qn 96)) (.mul (.const (qn m)) (.add (.var 0) (.neg (.const (qn 3)))))))))) fun v =>
      teuV_alg m (v 0))) ?_
  have A : R.Le (-(R.ofQ 2 * (x + -R.ofQ (qn 3)))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) (R.le_trans hli hxi))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hlm)
  have C1 := neg0_le (R.ofQ_le (show Q.Le 0 (qn 6 + invSucc 1) by decide))
  have C2 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 45 + invSucc 1) by decide)) hx3)
  have C3 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 94)) (R.ofQ_le (Q.ofNat_nonneg m)))
  have C4 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 96)) hmx)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (qn 40))) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (qn 40))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => z4_alg (v 0) (v 1)

theorem q4u_alg (a : Q) : Q.Eqv (qn 2 * U40 * a * qn (0 + 2)) (qn 4 * U40 * a) := by pring

theorem q8u_alg (a : Q) : Q.Eqv (qn 2 * (qn 4 * U40 * a)) (qn 8 * U40 * a) := by pring

/-- **`|ψ`-integrand| on `u ≥ 3 + i`**: `≤ 4·U40·(i+1)^{−2}`. -/
theorem GV_far_bdV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) (u : R) (hu : R.Le (R.ofQ (qn (3 + i))) u) :
    R.Le (n1 (GV v u)) (R.ofQ (qn 4 * U40) * r2 i) := by
  have hx : R.Le (R.ofQ (qn (3 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) ((R.ofQ (qn 2) * R.ofQ U40) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le (show Q.Le 0 U40 by decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (n1_le_cxM v)) u) hc
    (fun m => thexp_term2V hv (R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hx) (tail_exp_uV hx m) exp_m40_le)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (qn 2)) (.const U40)) (.var 0)) (.const (qn (0 + 2))))
    (e2 := .mul (.const (qn 4 * U40)) (.var 0)) fun v => q4u_alg (v 0)

/-- The half-line integrand's local uniform continuity, named. -/
abbrev hUV (v : C) := Gv_locuc v (n1_le_cxM v)

theorem piece_farV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) :
    R.Le (n1 (hpiece (GV v) (hUV v) (3 + i))) (R.ofQ (qn 8 * U40) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U40) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 4 * U40) by decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => GV_far_bdV hv i _ (argR_ge (3 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (qn 2)) (.mul (.const (qn 4 * U40)) (.var 0)))
    (e2 := .mul (.const (qn 8 * U40)) (.var 0)) fun v => q8u_alg (v 0)

/-- **`I(v) ≈ ∫₀³`** within `16·U40`. -/
theorem Iw_farV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (n1 (Iw v + -intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 16 * U40)) := by
  have hb := hpiece_bound (hUV v) (Gv_rdecay v (n1_le_cxM v))
  have e := dLim_shiftM hb 3
  have hd := hpiece_dsum (hUV v) 2
  have he3 : Eqv (esum (hpiece (GV v) (hUV v)) 3) (intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (eqv_symm (dsum_esum _ 2)) hd
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 8 * U40)) := R.ofQ_le (show Q.Le 0 (qn 8 * U40) by decide)
  have ht := dLim_norm_real (DBound_shift hb 3) hc (piece_farV hv)
  have e2 : Eqv (Iw v + -intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3))
      (dLim (fun i => hpiece (GV v) (hUV v) (3 + i)) (DBound_shift hb 3)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he3))) ?_
    generalize dLim (fun i => hpiece (GV v) (hUV v) (3 + i)) (DBound_shift hb 3) = T
    generalize esum (hpiece (GV v) (hUV v)) 3 = A
    have e3 : Eqv (ifar_algL.toC [A, T]) ((CE.var 1).toC [A, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e3
  refine R.le_of_eqv_of_le (n1_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (qn 8 * U40)) (.const (qn (0 + 2)))) (e2 := .const (qn 16 * U40)) fun _ =>
    show Q.Eqv (qn 8 * U40 * qn (0 + 2)) (qn 16 * U40) by decide

/-! ## The truncated integrand -/

/-- **`g_v(u) = e^{vu⁺ − πe^{u⁺}} + e^{vu⁺ − 4πe^{u⁺}}`**. -/
abbrev gT (v : C) (u : R) : C := thTc v 0 u + thTc v 1 u

/-- The modulus of the `m`-th theta term. -/
abbrev thωV (v : C) (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM v) (A + LmB m) * (cxM (cexp (-(v * ofR (R.Lm m)))) * (k + 1) + 1)

theorem gT_uci (v : C) : UCI (gT v) 3 (fun k => thωV v 0 3 (2 * k + 1) + thωV v 1 3 (2 * k + 1)) :=
  uci_add ((thTc_locuc v 0) 3) ((thTc_locuc v 1) 3)

/-- **`I(v) = ∫₀³ g_v + O(10^{−10})`** for `Re v ≤ 1/2`. -/
theorem Iw_truncV {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (n1 (Iw v + -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 16 * U40 + qn 24 * U27)) := by
  have hd := uci_add (hUV v 3) (uci_neg (gT_uci v))
  have e1 := intI_add (hUV v 3) (uci_neg (gT_uci v)) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg (gT_uci v) (uci_neg (gT_uci v)) (zero_abs_le 3) (mq_abs_le 3)
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U27)) := R.ofQ_le (show Q.Le 0 (qn 4 * U27) by decide)
  have hb := intI_bound_R hd (zero_abs_le 3) (mq_abs_le 3) hC fun y _ => gv_splitV hv y
  have hdiff : R.Le (n1 (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 24 * U27)) := by
    refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (qn 4 * U27)) (.const (Q.abs (qn 3 - 0))))
      (.mul (.const (qn 4 * U27)) (.const (Q.abs (qn 3 - 0))))) (e2 := .const (qn 24 * U27)) fun _ =>
        show Q.Eqv (qn 4 * U27 * Q.abs (qn 3 - 0) + qn 4 * U27 * Q.abs (qn 3 - 0)) (qn 24 * U27) by decide
  refine R.le_trans (R.le_of_eqv (n1_respects (tri_alg _ _ (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (Iw_farV hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

/-! ## The sharper tail, split at `u = 1/4` -/

/-- `e^{−28} ≤ 7·10^{−13}` and `e^{−34} ≤ 2·10^{−15}`. -/
abbrev U28 : Q := Q.frac 7 9999999999999
abbrev U34 : Q := Q.frac 2 999999999999999

theorem e28_lo : Q.Le (Q.frac (Z.ofNat (10 ^ 13)) 6) (tayLo 64 (qn 28) 120 + -(tm (qn (R.bound (R.ofQ (qn 28)))) 120)) := by
  decide +kernel

theorem e34_lo : Q.Le (Q.frac (Z.ofNat (10 ^ 15)) 1) (tayLo 64 (qn 34) 140 + -(tm (qn (R.bound (R.ofQ (qn 34)))) 140)) := by
  decide +kernel

theorem exp_m28_le : R.Le (R.exp (-R.ofQ (qn 28))) (R.ofQ U28) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e28_lo) (exp_lo_pos (Q.ofNat_nonneg 28) 64 (by decide)))
    (by decide) (by decide)

theorem exp_m34_le : R.Le (R.exp (-R.ofQ (qn 34))) (R.ofQ U34) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e34_lo) (exp_lo_pos (Q.ofNat_nonneg 34) 64 (by decide)))
    (by decide) (by decide)

/-- `3.12 ≤ π`. -/
theorem pi_ge_312 : R.Le (R.ofQ (Q.frac 78 24)) R.pi :=
  R.le_trans (R.ofQ_le (show Q.Le (Q.frac 78 24) (qpiL + qpiL) by decide)) pi_ge_cert

theorem teq_alg (i : Nat) (q y : Q) :
    Q.Eqv (invSucc 1 * y + -(Q.frac 78 24 * (qn 9 + qn 6 * qn i) * (1 + y)))
      (-(qn 28 + qn 27 * q) + -(2 * qn i) +
        (-(Q.frac 2 24 + Q.frac 29 49 * q) + -(Q.frac 1379 49 * (y + -q)) +
          (-(Q.frac 418 24 * qn i) + -(Q.frac 468 24 * (qn i * y))))) := by
  unfold Q.frac; pring

theorem zq_alg (c a : Q) : Q.Eqv (-c + -a + (0 + 0 + (0 + 0))) (-c + -a) := by pring

theorem sq0_alg (q : Q) : Q.Eqv 0 (q + -q) := by pring

/-- **The theta-tail exponent on `x ≥ q`**: `≤ −(28 + 27q) − 2 log(i+1)` for `m = 2 + i`. -/
theorem tail_exp_q {x : R} {q : Q} (hq0 : Q.Le 0 q) (hqx : R.Le (R.ofQ q) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) * R.exp x))
      (-R.ofQ (qn 28 + qn 27 * q) + -(R.ofQ 2 * R.lnat i)) := by
  have h0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hq0) hqx
  have hpi := pi_ge_312
  have hm : R.Le (R.ofQ (qn 9 + qn 6 * qn i)) (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) :=
    R.le_trans (R.ofQ_le (q96_le i)) (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
  have he := R.one_add_le_exp h0
  have hq0' : R.Le (R.ofQ 0) (R.ofQ (qn 9 + qn 6 * qn i)) := R.ofQ_le (q96_nonneg i)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.add_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide)) h0
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (show Q.Le 0 (Q.frac 78 24) by decide)) hpi
  have hM0 := R.le_trans hq0' hm
  have hP : R.Le ((R.ofQ (Q.frac 78 24) * R.ofQ (qn 9 + qn 6 * qn i)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r hpi hq0') h1x) (R.le_trans (R.mul_le_mul_right_r
      (R.mul_le_mul_left hpi0 hm) h1x) (R.mul_le_mul_left (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hix : R.Le (R.ofQ 0) (R.ofQ (qn i) * x) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg i)) h0
  have hxq : R.Le (R.ofQ 0) (x + -R.ofQ q) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const q) (.neg (.const q))) fun _ => sq0_alg q))
      (R.add_le_add hqx (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const (Q.frac 78 24))
      (.const (qn 9 + qn 6 * qn i))) (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (qn 28 + qn 27 * q))) (.neg (.mul (.const 2) (.const (qn i)))))
      (.add (.add (.neg (.const (Q.frac 2 24 + Q.frac 29 49 * q)))
        (.neg (.mul (.const (Q.frac 1379 49)) (.add (.var 0) (.neg (.const q))))))
        (.add (.neg (.mul (.const (Q.frac 418 24)) (.const (qn i))))
          (.neg (.mul (.const (Q.frac 468 24)) (.mul (.const (qn i)) (.var 0))))))) fun v => teq_alg i q (v 0))) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hli)
  have C1 := neg0_le (R.ofQ_le (Q.add_nonneg (show Q.Le 0 (Q.frac 2 24) by decide)
    (Q.mul_nonneg (show Q.Le 0 (Q.frac 29 49) by decide) hq0)))
  have C2 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (Q.frac 1379 49) by decide)) hxq)
  have C3 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (Q.frac 418 24) by decide)) (R.ofQ_le (Q.ofNat_nonneg i)))
  have C4 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (Q.frac 468 24) by decide)) hix)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4)))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (qn 28 + qn 27 * q))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (qn 28 + qn 27 * q))) (.neg (.var 0))) fun v => zq_alg _ (v 0)

theorem q4g_alg (U : Q) : Q.Eqv (qn 2 * U * qn (0 + 2)) (qn 4 * U) := by pring

/-- **The theta terms `m ≥ 2` on `u ≥ q`**: `|Σ_i thT_{2+i}(u⁺)| ≤ 4U` when `e^{−(28+27q)} ≤ U`. -/
theorem gv_tailQ {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) {q U : Q} (hq0 : Q.Le 0 q) (hU0 : Q.Le 0 U)
    (hU : R.Le (R.exp (-R.ofQ (qn 28 + qn 27 * q))) (R.ofQ U)) {u : R} (hu : R.Le (R.ofQ q) u) {K : Nat}
    (hf : DBound (fun i => thTc v (2 + i) u) K 0) :
    R.Le (n1 (dLim (fun i => thTc v (2 + i) u) hf)) (R.ofQ (qn 4 * U)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.ofQ U) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le hU0)
  have hqx : R.Le (R.ofQ q) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_termV hv (rpos_nonneg u) (tail_exp_q hq0 hqx i) hU)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (qn 2)) (.const U)) (.const (qn (0 + 2))))
    (e2 := .const (qn 4 * U)) fun _ => q4g_alg U

/-- **`ψ`-integrand minus its first two theta terms on `u ≥ q`**: `≤ 4U`. -/
theorem gv_splitQ {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) {q U : Q} (hq0 : Q.Le 0 q) (hU0 : Q.Le 0 U)
    (hU : R.Le (R.exp (-R.ofQ (qn 28 + qn 27 * q))) (R.ofQ U)) {u : R} (hu : R.Le (R.ofQ q) u) :
    R.Le (n1 (GV v u + -(thTc v 0 u + thTc v 1 u))) (R.ofQ (qn 4 * U)) :=
  R.le_of_eqv_of_le (n1_respects (gv_split_eqv v u)) (gv_tailQ hv hq0 hU0 hU hu _)

theorem e28_q0 : R.Le (R.exp (-R.ofQ (qn 28 + qn 27 * 0))) (R.ofQ U28) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (show Q.Le (qn 28) (qn 28 + qn 27 * 0) by decide)))) exp_m28_le

theorem e34_q4 : R.Le (R.exp (-R.ofQ (qn 28 + qn 27 * invSucc 3))) (R.ofQ U34) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (show Q.Le (qn 34) (qn 28 + qn 27 * invSucc 3) by decide)))) exp_m34_le

theorem GV_resp_u (v : C) {x y : R} (h : R.Eqv x y) : Eqv (GV v x) (GV v y) :=
  dLim_congr _ _ fun m => thT_respects_u v m (R.rpos_respects h)

theorem gT_respT (v : C) {x y : R} (h : R.Eqv x y) : Eqv (gT v x) (gT v y) :=
  add_respects (thT_respects_u v 0 (R.rpos_respects h)) (thT_respects_u v 1 (R.rpos_respects h))

/-- A bound on `[a, b]` alone bounds `∫ₐᵇ h`, through the clamped integrand. -/
theorem intI_pieceT {h : R → C} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω)
    (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y)) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {Cc : R} (hC : R.Le (R.ofQ 0) Cc)
    (hB : ∀ t, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → R.Le (n1 (h t)) Cc) :
    R.Le (n1 (intI h hh ha hb)) (Cc * R.ofQ (Q.abs (b - a)) + Cc * R.ofQ (Q.abs (b - a))) := by
  have hc := uci_clamp hh ha hb hab
  have e := intI_congr_on hh hc ha hb ha hb hab fun q h1 h2 =>
    hhe _ _ (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))
  exact R.le_of_eqv_of_le (n1_respects e) (intI_bound_R hc ha hb hC fun y _ =>
    hB _ (R.clampQ_lo a b y) (R.clampQ_hi hab y))

/-- **`I(v) = ∫₀³ g_v + O(1.5·10⁻¹²)`** for `Re v ≤ 1/2`: the theta tail `m ≥ 2` is below `4e^{−28}` on `[0, 1/4]`
and below `4e^{−34.75}` on `[1/4, 3]`. -/
theorem Iw_truncQ {v : C} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (n1 (Iw v + -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3)))
      (R.ofQ (qn 16 * U40 + (qn 2 * U28 + qn 22 * U34))) := by
  have hd := uci_add (hUV v 3) (uci_neg (gT_uci v))
  have e1 := intI_add (hUV v 3) (uci_neg (gT_uci v)) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg (gT_uci v) (uci_neg (gT_uci v)) (zero_abs_le 3) (mq_abs_le 3)
  have hresp : ∀ x y, R.Eqv x y → Eqv (GV v x + -gT v x) (GV v y + -gT v y) := fun x y h =>
    add_respects (GV_resp_u v h) (neg_respects (gT_respT v h))
  have hq : Q.Le (Q.abs (invSucc 3)) (qn 3) := by decide
  have sp := intI_split hd (fun h => hresp _ _ h) (zero_abs_le 3) hq (mq_abs_le 3)
    (show Q.Lt 0 (invSucc 3) by decide) (show Q.Lt (invSucc 3) (qn 3) by decide)
  have hC1 : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U28)) := R.ofQ_le (show Q.Le 0 (qn 4 * U28) by decide)
  have hC2 : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U34)) := R.ofQ_le (show Q.Le 0 (qn 4 * U34) by decide)
  have b1 := intI_pieceT hd hresp (show Q.Le 0 (invSucc 3) by decide) (zero_abs_le 3) hq hC1 fun t h1 _ =>
    gv_splitQ hv (q := 0) (show Q.Le 0 0 by decide) (show Q.Le 0 U28 by decide) e28_q0 h1
  have b2 := intI_pieceT hd hresp (show Q.Le (invSucc 3) (qn 3) by decide) hq (mq_abs_le 3) hC2 fun t h1 _ =>
    gv_splitQ hv (q := invSucc 3) (show Q.Le 0 (invSucc 3) by decide) (show Q.Le 0 U34 by decide) e34_q4 h1
  have b1' : R.Le (n1 (intI (fun x => GV v x + -gT v x) hd (zero_abs_le 3) hq)) (R.ofQ (qn 2 * U28)) :=
    R.le_trans b1 (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (qn 4 * U28)) (.const (Q.abs (invSucc 3 - 0))))
      (.mul (.const (qn 4 * U28)) (.const (Q.abs (invSucc 3 - 0))))) (e2 := .const (qn 2 * U28)) fun _ =>
        show Q.Eqv (qn 4 * U28 * Q.abs (invSucc 3 - 0) + qn 4 * U28 * Q.abs (invSucc 3 - 0)) (qn 2 * U28) by decide))
  have b2' : R.Le (n1 (intI (fun x => GV v x + -gT v x) hd hq (mq_abs_le 3))) (R.ofQ (qn 22 * U34)) :=
    R.le_trans b2 (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (qn 4 * U34)) (.const (Q.abs (qn 3 - invSucc 3))))
      (.mul (.const (qn 4 * U34)) (.const (Q.abs (qn 3 - invSucc 3))))) (e2 := .const (qn 22 * U34)) fun _ =>
        show Q.Eqv (qn 4 * U34 * Q.abs (qn 3 - invSucc 3) + qn 4 * U34 * Q.abs (qn 3 - invSucc 3)) (qn 22 * U34) by decide))
  have hdiff : R.Le (n1 (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 2 * U28 + qn 22 * U34)) :=
    R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_of_eqv_of_le (n1_respects sp) (normAddB b1' b2'))
  refine R.le_trans (R.le_of_eqv (n1_respects (tri_alg _ _ (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (Iw_farV hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end C

end TDLean.PureReal
