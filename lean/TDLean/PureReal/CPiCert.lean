/-
  TDLean.PureReal.CPiCert -- **H109: certified brackets for `π` and `e`, and `Ξ(0) ≥ 1/4`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxPiCert`, `CxExpCert`, `CxXiZero0` the RH chain uses):
  * `1.5707963267 ≤ π/2` and `1.570796326794896619 ≤ π/2 ≤ 1.570796326794896620`, hence the brackets for `π`
    (`C.pi_ge_cert`, `C.pi_ge_cert2`, `C.pi_le_cert2`);
  * `|e^a − T_K(a)| ≤ M^K/K! + 1/(n+1)` at every index, so `T_K(a) − M^K/K! ≤ e^a ≤ T_K(a) + M^K/K!`
    (`R.exp_ofQ_ge`, `R.exp_ofQ_le`), and `e³ ≥ 16` (`C.e3_ge16`);
  * the theta terms of `I(1/4)` are small (`C.xi0_term`), so `|I(1/4)| ≤ 1` (`C.Iw0_bd`) and **`Ξ(0) ≥ 1/4`**
    (**`C.RXi0_pos`**).
  Changed from the original: the `π` brackets come from the tower's `PiT.z_lo`, `PiT.z_hi` (`π/2 = PiT.z`), so the
  cosine sign certificates `cos_qpiL_pos`, `cos_qpiL2_pos`, `cos_qpiU2_neg` (used only inside `CxPiCert`) are not
  needed.

  Guards: `TDLean/Audit/PureRealWave149.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiLocNZ

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## `π` (`CxPiCert`) -/

/-- `1.5707963267`. -/
abbrev qpiL : Q := Q.frac (Z.ofNat 15707963267) 9999999999

theorem piHalf_ge_cert2 : R.Le (R.ofQ qpiL2) R.piHalf := PiT.z_lo

theorem piHalf_le_cert2 : R.Le R.piHalf (R.ofQ qpiU2) := PiT.z_hi

theorem piHalf_ge_cert : R.Le (R.ofQ qpiL) R.piHalf :=
  R.le_trans (R.ofQ_le (show Q.Le qpiL qpiL2 by decide)) piHalf_ge_cert2

/-- **`3.1415926534 ≤ π`.** -/
theorem pi_ge_cert : R.Le (R.ofQ (qpiL + qpiL)) R.pi :=
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add piHalf_ge_cert piHalf_ge_cert)

/-- **`3.141592653589793238 ≤ π`.** -/
theorem pi_ge_cert2 : R.Le (R.ofQ (qpiL2 + qpiL2)) R.pi :=
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add piHalf_ge_cert2 piHalf_ge_cert2)

/-- **`π ≤ 3.141592653589793240`.** -/
theorem pi_le_cert2 : R.Le R.pi (R.ofQ (qpiU2 + qpiU2)) :=
  R.le_trans (R.add_le_add piHalf_le_cert2 piHalf_le_cert2) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-! ## `e` (`CxExpCert`) -/

theorem R.exp_ofQ_close (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) (n : Nat) :
    Q.Le (Q.abs ((R.exp (R.ofQ a)).seq n - tay a K)) (tm (qn (R.bound (R.ofQ a))) K + invSucc n) := by
  show Q.Le (Q.abs (tay a (deg (R.bound (R.ofQ a)) n) - tay a K)) _
  have hu : Q.Le (Q.abs a) (qn (R.bound (R.ofQ a))) := R.bound_spec (R.ofQ a) 0
  cases Nat.decLe K (deg (R.bound (R.ofQ a)) n) with
  | isTrue h =>
    exact Q.le_trans (tay_close hu hK h) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))
  | isFalse h =>
    have t := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ n) (Nat.le_of_lt (Nat.lt_of_not_le h)))) (tm_deg_le _ n))
      (Q.invSucc_anti (le_dbl1 n))
    exact Q.le_trans t (Q.le_add_of_nonneg_left (tm_nonneg _ K))

theorem ecert_alg1 (x t i : Q) : Q.Eqv (x + (t + i) + -t) (x + i) := by pring

theorem ecert_alg2 (T t i : Q) : Q.Eqv (T + (t + i)) (T + t + i) := by pring

/-- **`e^a ≥ T_K(a) − M^K/K!`.** -/
theorem R.exp_ofQ_ge (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) :
    R.Le (R.ofQ (tay a K + -(tm (qn (R.bound (R.ofQ a))) K))) (R.exp (R.ofQ a)) := fun n => by
  have h := Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (R.exp_ofQ_close a hK n))
  show Q.Le (tay a K + -(tm (qn (R.bound (R.ofQ a))) K)) ((R.exp (R.ofQ a)).seq n + (invSucc n + invSucc n))
  generalize (R.exp (R.ofQ a)).seq n = x at h ⊢
  exact Q.le_trans (Q.add_le_add h (Q.le_refl _)) (Q.le_trans (Q.le_of_eqv (ecert_alg1 _ _ _))
    (Q.add_le_add (Q.le_refl x) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))))

/-- **`e^a ≤ T_K(a) + M^K/K!`.** -/
theorem R.exp_ofQ_le (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) :
    R.Le (R.exp (R.ofQ a)) (R.ofQ (tay a K + tm (qn (R.bound (R.ofQ a))) K)) := fun n => by
  have h := Q.le_add_of_abs_sub_le (R.exp_ofQ_close a hK n)
  show Q.Le ((R.exp (R.ofQ a)).seq n) (tay a K + tm (qn (R.bound (R.ofQ a))) K + (invSucc n + invSucc n))
  generalize (R.exp (R.ofQ a)).seq n = x at h ⊢
  exact Q.le_trans h (Q.le_trans (Q.le_of_eqv (ecert_alg2 _ _ _))
    (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))))

/-- **`e³ ≥ 16`.** -/
theorem e3_ge16 : R.Le (R.ofQ (qn 16)) (R.exp (R.ofQ (qn 3))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (qn 3) (K := 30) (by decide))

/-! ## `Ξ(0) ≥ 1/4` (`CxXiZero0`) -/

/-- `e^{−3} ≤ 1/16`. -/
theorem exp_m3_le : R.Le (R.exp (-R.ofQ (qn 3))) (R.ofQ (invSucc 15)) := by
  have h1 : R.Eqv (R.exp (-R.ofQ (qn 3)) * R.exp (R.ofQ (qn 3))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const (qn 3)))
      (.const (qn 3))) (e2 := .const 0) fun _ => show Q.Eqv (-(qn 3) + qn 3) 0 by decide)) R.exp_zero)
  have h2 := R.mul_le_mul_left (R.exp_nonneg (-R.ofQ (qn 3))) e3_ge16
  have h3 := R.mul_le_mul_right_r (R.le_trans h2 (R.le_of_eqv h1)) (R.ofQ_le (Q.invSucc_nonneg 15))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc 15)))
    (e2 := .const (invSucc 15)) fun _ => show Q.Eqv (1 * invSucc 15) (invSucc 15) by decide)))
  exact RE.eqv [R.exp (-R.ofQ (qn 3))] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (qn 16))) (.const (invSucc 15))) fun v => by
      show Q.Eqv (v 0) (v 0 * qn 16 * invSucc 15)
      generalize v 0 = a; pring

theorem q12m_nonneg (m : Nat) : Q.Le 0 (1 + qn 2 * qn m) :=
  Q.add_nonneg (show Q.Le 0 1 by decide) (Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.ofNat_nonneg m))

theorem xi0_alg (m : Nat) (y : Q) :
    Q.Eqv (invSucc 3 * y + -(3 * (1 + qn 2 * qn m) * (1 + y)))
      (-(qn 3) + (-(2 * y) + -(2 * qn m)) + (-(qn 3 * invSucc 3 * y) + -(qn 4 * qn m) + -(qn 6 * (qn m * y)))) := by
  pring

/-- **The exponent inequality** for the theta terms at `t = 0`. -/
theorem xi0_exp {x : R} {m n : Nat} (hx : R.Le (R.ofQ (qn n)) x) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x))
      (-R.ofQ (qn 3) + (-(R.ofQ 2 * R.lnat n) + -(R.ofQ 2 * R.lnat m))) := by
  have h0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (Q.ofNat_nonneg n)) hx
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (show Q.Le 3 (qpiL + qpiL) by decide)) pi_ge_cert
  have hq : Q.Le (1 + qn 2 * qn m) (qn (m + 1) * qn (m + 1)) :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg m) (Q.ofNat_nonneg m)))
      (Q.le_of_eqv (show Q.Eqv (1 + qn 2 * qn m + qn m * qn m) (qn (m + 1) * qn (m + 1)) by pring))
  have hm : R.Le (R.ofQ (1 + qn 2 * qn m)) (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) :=
    R.le_trans (R.ofQ_le hq) (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (m + 1) * qn (m + 1)))
        (e2 := .mul (.const (qn (m + 1))) (.const (qn (m + 1)))) fun _ => Q.eqv_refl' _))
  have he := R.one_add_le_exp h0
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + qn 2 * qn m)) := R.ofQ_le (q12m_nonneg m)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.add_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide)) h0
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (show Q.Le 0 3 by decide)) hpi
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) := R.le_trans hq0 hm
  -- `3(1+2m)(1+x) ≤ π(m+1)²eˣ`
  have hP : R.Le ((R.ofQ 3 * R.ofQ (1 + qn 2 * qn m)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r hpi hq0) h1x) (R.le_trans (R.mul_le_mul_right_r
      (R.mul_le_mul_left hpi0 hm) h1x) (R.mul_le_mul_left (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hln := R.lnat_le_nat n
  have hlm := R.lnat_le_nat m
  have hmx : R.Le (R.ofQ 0) (R.ofQ (qn m) * x) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg m)) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + qn 2 * qn m)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (qn 3))) (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.const (qn m))))))
      (.add (.add (.neg (.mul (.const (qn 3 * invSucc 3)) (.var 0))) (.neg (.mul (.const (qn 4)) (.const (qn m)))))
        (.neg (.mul (.const (qn 6)) (.mul (.const (qn m)) (.var 0)))))) fun v => xi0_alg m (v 0))) ?_
  have hxn : R.Le (R.lnat n) x := R.le_trans hln hx
  have A : R.Le (-(R.ofQ 2 * x)) (-(R.ofQ 2 * R.lnat n)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hxn)
  have B : R.Le (-(R.ofQ 2 * R.ofQ (qn m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 2 by decide)) hlm)
  have C1 : R.Le (-(R.ofQ (qn 3 * invSucc 3) * x)) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg 3) (Q.invSucc_nonneg 3))) h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))
  have C2 : R.Le (-(R.ofQ (qn 4) * R.ofQ (qn m))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 4)) (R.ofQ_le (Q.ofNat_nonneg m))))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))
  have C3 : R.Le (-(R.ofQ (qn 6) * (R.ofQ (qn m) * x))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 6)) hmx))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) C3)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat n, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (qn 3))) (.add (.neg (.var 0)) (.neg (.var 1)))) (.add (.add (.const 0) (.const 0)) (.const 0)))
    (e2 := .add (.neg (.const (qn 3))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by
      show Q.Eqv (-(qn 3) + (-v 0 + -v 1) + (0 + 0 + 0)) (-(qn 3) + (-v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring

/-- The theta terms of `I(1/4)`: `|exp((1/4)x − π(m+1)²eˣ)| ≤ (1/8)(n+1)^{−2}(m+1)^{−2}` for `x ≥ n`. -/
theorem xi0_term {x : R} {m n : Nat} (hx : R.Le (R.ofQ (qn n)) x) :
    R.Le (n1 (thT (wLine (R.ofQ 0)) m x)) ((R.ofQ (invSucc 7) * r2 n) * r2 m) := by
  have hre : R.Eqv (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * R.exp x)) := by
    show R.Eqv (R.ofQ (invSucc 3) * x + -((R.ofQ (invSucc 1) * R.ofQ 0) * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
    refine R.add_respects (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
      (.neg (.mul (.mul (.const (invSucc 1)) (.const 0)) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
      fun v => by
        show Q.Eqv (invSucc 3 * v 0 + -(invSucc 1 * 0 * 0)) (invSucc 3 * v 0)
        generalize v 0 = a; pring) (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)))
  have hE := xi0_exp (m := m) hx
  have h1 := norm_exp_le2 (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ (qn 3)) * (r2 n * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le hre hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat n] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by
          show Q.Eqv (-(2 * v 0)) (-((1 + invSucc 0) * v 0))
          generalize v 0 = a; pring
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by
          show Q.Eqv (-(2 * v 0)) (-((1 + invSucc 0) * v 0))
          generalize v 0 = a; pring
  have hr0 : R.Le (R.ofQ 0) (r2 n * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_right_r exp_m3_le hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n, r2 m] (e1 := .mul (.const (qn 2)) (.mul (.const (invSucc 15)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.const (invSucc 7)) (.var 0)) (.var 1)) fun v => by
      show Q.Eqv (qn 2 * (invSucc 15 * (v 0 * v 1))) (invSucc 7 * v 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; pring

/-- **`|ψ`-integrand of `I(1/4)| ≤ (1/4)(n+1)^{−2}` on `u ≥ n`.** -/
theorem GV0_bd (n : Nat) (u : R) (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (n1 (GV (wLine (R.ofQ 0)) u)) (R.ofQ (invSucc 3) * r2 n) := by
  have hx : R.Le (R.ofQ (qn n)) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) (R.ofQ (invSucc 7) * r2 n) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 7)) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (n1_le_cxM (wLine (R.ofQ 0)))) u) hc
    (fun m => xi0_term (m := m) hx)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.mul (.const (invSucc 7)) (.var 0)) (.const (qn (0 + 2))))
    (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by
      show Q.Eqv (invSucc 7 * v 0 * qn (0 + 2)) (invSucc 3 * v 0)
      generalize v 0 = a; pring

/-- **`|I(1/4)| ≤ 1`.** -/
theorem Iw0_bd : R.Le (n1 (Iw (wLine (R.ofQ 0)))) (R.ofQ 1) :=
  R.le_trans (HInt_le _ _ (R.ofQ_le (Q.invSucc_nonneg 3)) GV0_bd) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (invSucc 3)) (.const (qn 4))) (e2 := .const 1) fun _ =>
      show Q.Eqv (invSucc 3 * qn 4) 1 by decide))

/-- **`Ξ(0) ≥ 1/4`.** -/
theorem RXi0_pos : R.Le (R.ofQ (invSucc 3)) (RXi (R.ofQ 0)) := by
  have hre : R.Le (Iw (wLine (R.ofQ 0))).re (R.ofQ 1) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) Iw0_bd)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (RXi_real (R.ofQ 0))))
  refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left
    (R.add_nonneg' (R.ofQ_le (Q.invSucc_nonneg 3)) (R.mul_self_nonneg _)) hre)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .add (.const (invSucc 1)) (.neg (.mul (.add (.const (invSucc 3)) (.mul (.const 0) (.const 0))) (.const 1))))
    fun _ => show Q.Eqv (invSucc 3) (invSucc 1 + -((invSucc 3 + 0 * 0) * 1)) by decide)

end C

end TDLean.PureReal
