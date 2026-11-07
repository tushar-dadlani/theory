/-
  TDLean.PureReal.CXi15Trunc -- **H112: truncating `I(1/4 + 15i/2)`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXi15Trunc` the RH chain uses): the theta terms `m ≥ 2` and the range `u ≥ 3` contribute less
  than `10^{−10}`, so `I(v)` is within `10^{−10}` of `∫₀³ (e^{vu − πe^u} + e^{vu − 4πe^u}) du` (**`C.Iw_trunc15`**).
  The two small exponentials `e^{−27} ≤ 2·10^{−12}`, `e^{−40} ≤ 5·10^{−18}` are kernel checks of the rounded Taylor sums
  of H110 at `2^{−64}` (`C.e27_lo`, `C.e40_lo`).

  Guards: `TDLean/Audit/PureRealWave152.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCosFix

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The real part of a theta exponent at any height. -/
theorem re_thT (t x : R) (m : Nat) :
    R.Eqv (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x)) := by
  show R.Eqv (R.ofQ (invSucc 3) * x + -((R.ofQ (invSucc 1) * t) * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
  exact R.add_respects (RE.eqv [x, t] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
    (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
    fun v => by
      show Q.Eqv (invSucc 3 * v 0 + -(invSucc 1 * v 1 * 0)) (invSucc 3 * v 0)
      generalize v 0 = a; generalize v 1 = b; pring) (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)))

theorem two_r2 (y : Q) : Q.Eqv (-(2 * y)) (-((1 + invSucc 0) * y)) := by pring

/-- **Exponent ⇒ term**: `|thT_m(x)| ≤ 2e^{−A}·r(i)` from `Re ≤ −A − 2 log(i+1)`, `e^{−A} ≤ U`. -/
theorem thexp_term {t x : R} {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ A + -(R.ofQ 2 * R.lnat i)))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (n1 (thT (wLine t) m x)) ((R.ofQ (qn 2) * R.ofQ U) * r2 i) := by
  have h1 := norm_exp_le2 (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re) (R.exp (-R.ofQ A) * r2 i) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le (re_thT t x m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => two_r2 (v 0)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_right_r hU (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (qn 2)) (.mul (.const U) (.var 0)))
    (e2 := .mul (.mul (.const (qn 2)) (.const U)) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * (U * v 0)) (qn 2 * U * v 0)
      generalize v 0 = a; pring

theorem q96_le (i : Nat) : Q.Le (qn 9 + qn 6 * qn i) (qn (2 + i + 1) * qn (2 + i + 1)) :=
  Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg i) (Q.ofNat_nonneg i)))
    (Q.le_of_eqv (show Q.Eqv (qn 9 + qn 6 * qn i + qn i * qn i) (qn (2 + i + 1) * qn (2 + i + 1)) by pring))

theorem q96_nonneg (i : Nat) : Q.Le 0 (qn 9 + qn 6 * qn i) :=
  Q.add_nonneg (Q.ofNat_nonneg 9) (Q.mul_nonneg (Q.ofNat_nonneg 6) (Q.ofNat_nonneg i))

theorem tem_alg (i : Nat) (y : Q) :
    Q.Eqv (invSucc 3 * y + -(3 * (qn 9 + qn 6 * qn i) * (1 + y)))
      (-(qn 27) + -(2 * qn i) + (-((qn 26 + qn 3 * invSucc 3) * y) + -(qn 16 * qn i) + -(qn 18 * (qn i * y)))) := by
  pring

theorem neg0_le {a : R} (h : R.Le (R.ofQ 0) a) : R.Le (-a) (R.ofQ 0) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ =>
    show Q.Eqv (-0) 0 by decide))

/-- **The exponent for the theta tail** `m = 2 + i`, `x ≥ 0`: `≤ −27 − 2 log(i+1)`. -/
theorem tail_exp_m {x : R} (h0 : R.Le (R.ofQ 0) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (2 + i + 1)) * R.ofQ (qn (2 + i + 1))) * R.exp x))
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
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (qn 9 + qn 6 * qn i)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (qn 27))) (.neg (.mul (.const 2) (.const (qn i)))))
      (.add (.add (.neg (.mul (.const (qn 26 + qn 3 * invSucc 3)) (.var 0))) (.neg (.mul (.const (qn 16)) (.const (qn i)))))
        (.neg (.mul (.const (qn 18)) (.mul (.const (qn i)) (.var 0)))))) fun v => tem_alg i (v 0))) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hli)
  have C1 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 26 + qn 3 * invSucc 3) by decide)) h0)
  have C2 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 16)) (R.ofQ_le (Q.ofNat_nonneg i)))
  have C3 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 18)) hix)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) C3))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (qn 27))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.const 0))) (e2 := .add (.neg (.const (qn 27))) (.neg (.var 0))) fun v => by
      show Q.Eqv (-(qn 27) + -v 0 + (0 + 0 + 0)) (-(qn 27) + -v 0)
      generalize v 0 = a; pring

/-! ## Two small exponentials -/

/-- `2·10^{−12}`. -/
abbrev U27 : Q := Q.frac 1 499999999999
/-- `5·10^{−18}`. -/
abbrev U40 : Q := Q.frac 1 199999999999999999

theorem e27_lo : Q.Le (qn 500000000000) (tayLo 64 (qn 27) 120 + -(tm (qn (R.bound (R.ofQ (qn 27)))) 120)) := by
  decide +kernel

theorem e40_lo : Q.Le (qn 200000000000000000) (tayLo 64 (qn 40) 160 + -(tm (qn (R.bound (R.ofQ (qn 40)))) 160)) := by
  decide +kernel

/-- **`e^{−27} ≤ 2·10^{−12}`.** -/
theorem exp_m27_le : R.Le (R.exp (-R.ofQ (qn 27))) (R.ofQ U27) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e27_lo) (exp_lo_pos (Q.ofNat_nonneg 27) 64 (by decide)))
    (by decide) (by decide)

/-- **`e^{−40} ≤ 5·10^{−18}`.** -/
theorem exp_m40_le : R.Le (R.exp (-R.ofQ (qn 40))) (R.ofQ U40) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e40_lo) (exp_lo_pos (Q.ofNat_nonneg 40) 64 (by decide)))
    (by decide) (by decide)

/-! ## The theta tail -/

/-- `v = 1/4 + 15i/2`. -/
abbrev v15 : C := wLine (R.ofQ (qn 15))

theorem rpos_nonneg (u : R) : R.Le (R.ofQ 0) (R.rpos u) := R.rpos_nonneg u

/-- **The theta terms `m ≥ 2`**: `|Σ_{i} thT_{2+i}(u⁺)| ≤ 8·10^{−12}`. -/
theorem gv_tail15 (u : R) {K : Nat} (hf : DBound (fun i => thTc v15 (2 + i) u) K 0) :
    R.Le (n1 (dLim (fun i => thTc v15 (2 + i) u) hf)) (R.ofQ (qn 4 * U27)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.ofQ U27) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le (show Q.Le 0 U27 by decide))
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_term (tail_exp_m (rpos_nonneg u) i) exp_m27_le)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (qn 2)) (.const U27)) (.const (qn (0 + 2))))
    (e2 := .const (qn 4 * U27)) fun _ => show Q.Eqv (qn 2 * U27 * qn (0 + 2)) (qn 4 * U27) by decide

def gvs_algL : CE := .add (.add (.add (.add (.ofQ 0) (.var 0)) (.var 1)) (.var 2)) (.neg (.add (.var 0) (.var 1)))

/-- **`ψ`-integrand minus its first two theta terms**: `≤ 8·10^{−12}` everywhere. -/
theorem gv_split15 (u : R) :
    R.Le (n1 (GV v15 u + -(thTc v15 0 u + thTc v15 1 u))) (R.ofQ (qn 4 * U27)) := by
  have hf := rpb_dbound (thTc_rpb (n1_le_cxM v15)) u
  have e := dLim_shiftM hf 2
  have e2 : Eqv (GV v15 u + -(thTc v15 0 u + thTc v15 1 u)) (dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2)) := by
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    show Eqv (((ofR (R.ofQ 0) + thTc v15 0 u) + thTc v15 1 u) + dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2) +
      -(thTc v15 0 u + thTc v15 1 u)) _
    generalize dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2) = T
    generalize thTc v15 0 u = A; generalize thTc v15 1 u = B
    have e3 : Eqv (gvs_algL.toC [A, B, T]) ((CE.var 2).toC [A, B, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e3
  exact R.le_of_eqv_of_le (n1_respects e2) (gv_tail15 u _)

/-! ## The range `u ≥ 3` -/

/-- **Exponent ⇒ term**, with two decay factors. -/
theorem thexp_term2 {t x : R} {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ A + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (n1 (thT (wLine t) m x)) (((R.ofQ (qn 2) * R.ofQ U) * r2 i) * r2 m) := by
  have h1 := norm_exp_le2 (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ A) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le (re_thT t x m) hE)) (R.le_of_eqv ?_)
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
    (e2 := .mul (.mul (.mul (.const (qn 2)) (.const U)) (.var 0)) (.var 1)) fun v => by
      show Q.Eqv (qn 2 * (U * (v 0 * v 1))) (qn 2 * U * v 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; pring

theorem q12m_le (m : Nat) : Q.Le (1 + qn 2 * qn m) (qn (m + 1) * qn (m + 1)) :=
  Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg m) (Q.ofNat_nonneg m)))
    (Q.le_of_eqv (show Q.Eqv (1 + qn 2 * qn m + qn m * qn m) (qn (m + 1) * qn (m + 1)) by pring))

theorem teu_alg (m : Nat) (y : Q) :
    Q.Eqv (invSucc 3 * y + -(3 * (1 + qn 2 * qn m) * (qn 16 * (1 + (y + -qn 3)))))
      (-(qn 40) + (-(2 * (y + -qn 3)) + -(2 * qn m)) +
        (-(qn 7 + invSucc 3) + -((qn 45 + invSucc 3 + invSucc 3 + invSucc 3) * (y + -qn 3)) +
          (-(qn 94 * qn m) + -(qn 96 * (qn m * (y + -qn 3)))))) := by
  pring

/-- **The exponent on `u ≥ 3 + i`**: `≤ −40 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tail_exp_u {x : R} {i : Nat} (hx : R.Le (R.ofQ (qn (3 + i))) x) (m : Nat) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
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
        (.neg (.const (qn 3))))) fun v => by
          show Q.Eqv (v 0) (qn 3 + (v 0 + -qn 3))
          generalize v 0 = a; pring)) (R.exp_add _ _)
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
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + qn 2 * qn m)))
      (.mul (.const (qn 16)) (.add (.const 1) (.add (.var 0) (.neg (.const (qn 3)))))))))
    (e2 := .add (.add (.neg (.const (qn 40))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (qn 3))))))
        (.neg (.mul (.const 2) (.const (qn m))))))
      (.add (.add (.neg (.const (qn 7 + invSucc 3)))
        (.neg (.mul (.const (qn 45 + invSucc 3 + invSucc 3 + invSucc 3)) (.add (.var 0) (.neg (.const (qn 3)))))))
        (.add (.neg (.mul (.const (qn 94)) (.const (qn m))))
          (.neg (.mul (.const (qn 96)) (.mul (.const (qn m)) (.add (.var 0) (.neg (.const (qn 3)))))))))) fun v =>
      teu_alg m (v 0))) ?_
  have A : R.Le (-(R.ofQ 2 * (x + -R.ofQ (qn 3)))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) (R.le_trans hli hxi))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hlm)
  have C1 := neg0_le (R.ofQ_le (show Q.Le 0 (qn 7 + invSucc 3) by decide))
  have C2 := neg0_le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 45 + invSucc 3 + invSucc 3 + invSucc 3) by decide)) hx3)
  have C3 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 94)) (R.ofQ_le (Q.ofNat_nonneg m)))
  have C4 := neg0_le (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 96)) hmx)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (qn 40))) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (qn 40))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by
      show Q.Eqv (-(qn 40) + (-v 0 + -v 1) + (0 + 0 + (0 + 0))) (-(qn 40) + (-v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring

/-- **`|ψ`-integrand| on `u ≥ 3 + i`**: `≤ 4·U40·(i+1)^{−2}`. -/
theorem GV_far_bd (i : Nat) (u : R) (hu : R.Le (R.ofQ (qn (3 + i))) u) :
    R.Le (n1 (GV v15 u)) (R.ofQ (qn 4 * U40) * r2 i) := by
  have hx : R.Le (R.ofQ (qn (3 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) ((R.ofQ (qn 2) * R.ofQ U40) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le (show Q.Le 0 U40 by decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (n1_le_cxM v15)) u) hc
    (fun m => thexp_term2 (tail_exp_u hx m) exp_m40_le)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (qn 2)) (.const U40)) (.var 0)) (.const (qn (0 + 2))))
    (e2 := .mul (.const (qn 4 * U40)) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * U40 * v 0 * qn (0 + 2)) (qn 4 * U40 * v 0)
      generalize v 0 = a; pring

/-- The half-line integrand's local uniform continuity, named. -/
abbrev hU15 := Gv_locuc v15 (n1_le_cxM v15)

theorem piece_far (i : Nat) : R.Le (n1 (hpiece (GV v15) hU15 (3 + i))) (R.ofQ (qn 8 * U40) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U40) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (show Q.Le 0 (qn 4 * U40) by decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => GV_far_bd i _ (argR_ge (3 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (qn 2)) (.mul (.const (qn 4 * U40)) (.var 0)))
    (e2 := .mul (.const (qn 8 * U40)) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * (qn 4 * U40 * v 0)) (qn 8 * U40 * v 0)
      generalize v 0 = a; pring

def ifar_algL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))

/-- **`I(v) ≈ ∫₀³`** within `16·U40`. -/
theorem Iw_far15 :
    R.Le (n1 (Iw v15 + -intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 16 * U40)) := by
  have hb := hpiece_bound hU15 (Gv_rdecay v15 (n1_le_cxM v15))
  have e := dLim_shiftM hb 3
  have hd := hpiece_dsum hU15 2
  have he3 : Eqv (esum (hpiece (GV v15) hU15) 3) (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (eqv_symm (dsum_esum _ 2)) hd
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 8 * U40)) := R.ofQ_le (show Q.Le 0 (qn 8 * U40) by decide)
  have ht := dLim_norm_real (DBound_shift hb 3) hc piece_far
  have e2 : Eqv (Iw v15 + -intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3))
      (dLim (fun i => hpiece (GV v15) hU15 (3 + i)) (DBound_shift hb 3)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he3))) ?_
    generalize dLim (fun i => hpiece (GV v15) hU15 (3 + i)) (DBound_shift hb 3) = T
    generalize esum (hpiece (GV v15) hU15) 3 = A
    have e3 : Eqv (ifar_algL.toC [A, T]) ((CE.var 1).toC [A, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e3
  refine R.le_of_eqv_of_le (n1_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (qn 8 * U40)) (.const (qn (0 + 2)))) (e2 := .const (qn 16 * U40)) fun _ =>
    show Q.Eqv (qn 8 * U40 * qn (0 + 2)) (qn 16 * U40) by decide

/-! ## The truncated integrand -/

/-- **`g(u) = e^{vu⁺ − πe^{u⁺}} + e^{vu⁺ − 4πe^{u⁺}}`**. -/
abbrev g15 (u : R) : C := thTc v15 0 u + thTc v15 1 u

/-- The modulus of the `m`-th theta term. -/
abbrev thω (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM v15) (A + LmB m) * (cxM (cexp (-(v15 * ofR (R.Lm m)))) * (k + 1) + 1)

theorem g15_uci : UCI g15 3 (fun k => thω 0 3 (2 * k + 1) + thω 1 3 (2 * k + 1)) :=
  uci_add ((thTc_locuc v15 0) 3) ((thTc_locuc v15 1) 3)

/-- **`I(1/4 + 15i/2) = ∫₀³ g + O(10^{−10})`.** -/
theorem Iw_trunc15 :
    R.Le (n1 (Iw v15 + -intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 16 * U40 + qn 24 * U27)) := by
  have hd := uci_add (hU15 3) (uci_neg g15_uci)
  have e1 := intI_add (hU15 3) (uci_neg g15_uci) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg g15_uci (uci_neg g15_uci) (zero_abs_le 3) (mq_abs_le 3)
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn 4 * U27)) := R.ofQ_le (show Q.Le 0 (qn 4 * U27) by decide)
  have hb := intI_bound_R hd (zero_abs_le 3) (mq_abs_le 3) hC fun y _ => gv_split15 y
  have hdiff : R.Le (n1 (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (qn 24 * U27)) := by
    refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (qn 4 * U27)) (.const (Q.abs (qn 3 - 0))))
      (.mul (.const (qn 4 * U27)) (.const (Q.abs (qn 3 - 0))))) (e2 := .const (qn 24 * U27)) fun _ =>
        show Q.Eqv (qn 4 * U27 * Q.abs (qn 3 - 0) + qn 4 * U27 * Q.abs (qn 3 - 0)) (qn 24 * U27) by decide
  refine R.le_trans (R.le_of_eqv (n1_respects (tri_alg _ _ (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add Iw_far15 hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end C

end TDLean.PureReal
