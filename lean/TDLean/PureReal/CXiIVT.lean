/-
  TDLean.PureReal.CXiIVT -- **H105: `Ξ` uniformly continuous on `[−T, T]`, its sign from Hardy's `Z`, and the Taylor
  data of `ξ` with a lower bound at `s = 3 + it`, with no axioms at all** (the parts of `TDLean.Constructive.CxXiIVT`,
  `CxXiTaylor` the RH chain uses):
  * `n1 (w(x) − w(y)) ≤ |x − y|` and `n1 w(t) ≤ T + 1` on the line (`C.wLine_sub_le`, `C.wLine_ball`), so
    **`Ξ` is uniformly continuous on `[−T, T]`** with the modulus `C.xiω` (`C.RXi_uc`); `Ξ = −Z·|P|` (`C.RXi_HZ`), so
    the sign of `Z` gives the sign of `Ξ` (`C.RXi_nonpos_of`, `C.RXi_nonneg_of`);
  * the Taylor coefficients of `ξ` at `z₀` (`C.xTc`), bounded (`C.xTc_bd`), with the representation `C.xi_rep` and its
    error `≤ 128·XB/(N+1)` (`C.cR_le`);
  * **`|ξ(3 + it)|² ≥ 1/(KRt T + 1)`** for `|t| ≤ T` (`C.xi_right_low`, `C.xi_right_norm`).
  Changed from the original: `C.abs_half_le` goes through `|ab| = |a||b|`; `C.KRt_eqv` is an instance of a lemma over
  free variables (`C.krt_alg`), so the closed constant `E₁^{16} − 1` is never unfolded.

  Guards: `TDLean/Audit/PureRealWave145.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMuSeries

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## `Ξ` is uniformly continuous on `[−T, T]` (`CxXiIVT`) -/

theorem abs_half_le (u : R) : R.Le (R.abs (R.ofQ (invSucc 1) * u)) (R.abs u) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _)
    (R.ofQ_eqv (Q.abs_of_nonneg (Q.invSucc_nonneg 1)))) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.invSucc_le_one 1)) (R.abs_nonneg u))
      (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0)
        generalize v 0 = a; pring)))

/-- `n1 (w(x) − w(y)) ≤ |x − y|`. -/
theorem wLine_sub_le (x y : R) : R.Le (n1 (wLine x + -wLine y)) (R.abs (x + -y)) := by
  show R.Le (R.abs (R.ofQ (invSucc 3) + -R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * x + -(R.ofQ (invSucc 1) * y))) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.self_sub_eqv _)) R.abs_zero_eqv))
    (R.le_of_eqv (R.abs_respects (RE.eqv [x, y] (e1 := .add (.mul (.const (invSucc 1)) (.var 0))
      (.neg (.mul (.const (invSucc 1)) (.var 1)))) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1))))
        fun v => by
          show Q.Eqv (invSucc 1 * v 0 + -(invSucc 1 * v 1)) (invSucc 1 * (v 0 + -v 1))
          generalize v 0 = a; generalize v 1 = b; pring)))) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (abs_half_le _)) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
    (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0)
      generalize v 0 = a; pring))

/-- `n1 w(t) ≤ T + 1` for `|t| ≤ T`. -/
theorem wLine_ball {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn T))) : Ball (T + 1) (wLine t) := by
  show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * t)) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 3))))
    (R.le_trans (abs_half_le t) ht)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le ?_))
  exact Q.le_trans (Q.add_le_add (Q.invSucc_le_one 3) (Q.le_refl _)) (Q.le_of_eqv (show Q.Eqv (1 + qn T) (qn (T + 1)) by pring))

/-- The modulus of `Ξ` on `[−T, T]`. -/
abbrev xiω (T : Nat) : Nat → Nat := fun k => (Xi_hasDeriv (T + 1)).1 0 + (XB' (T + 1) + 1) * (k + 1)

/-- **`Ξ` is uniformly continuous on `[−T, T]`.** -/
theorem RXi_uc {T : Nat} (k : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn T)))
    (hy : R.Le (R.abs y) (R.ofQ (qn T))) (h : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (xiω T k)))) :
    R.Le (R.abs (RXi x + -RXi y)) (R.ofQ (invSucc k)) := by
  have hu := Xi_ucs (T + 1) k (wLine x) (wLine y) (wLine_ball hx) (wLine_ball hy)
    (R.le_trans (wLine_sub_le x y) h)
  have hr : R.Le (R.abs (Xi (wLine x) + -Xi (wLine y)).re) (n1 (Xi (wLine x) + -Xi (wLine y))) :=
    abs_re_le _
  show R.Le (R.abs ((Xi (wLine x)).re + -(Xi (wLine y)).re)) _
  exact R.le_trans hr hu

/-- **`Ξ(t) = −Z(t)·|P(t)|`.** -/
theorem RXi_HZ (t : R) : R.Eqv (RXi t) (-(HZ t * R.sqrtP (normSq (zPf t)) (pbP t))) := by
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  show R.Eqv (RXi t) (-(-(RXi t) * hzc t * R.sqrtP (normSq (zPf t)) (pbP t)))
  have key : ∀ (X i s : R), R.Eqv (s * i) (R.ofQ 1) → R.Eqv X (-(-X * i * s)) := fun X i s h =>
    R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = a; pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm h)) (RE.eqv [X, i, s]
        (e1 := .mul (.var 0) (.mul (.var 2) (.var 1))) (e2 := .neg (.mul (.mul (.neg (.var 0)) (.var 1)) (.var 2)))
        fun v => by
          show Q.Eqv (v 0 * (v 2 * v 1)) (-(-v 0 * v 1 * v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))
  exact key _ _ _ hi

theorem RXi_nonpos_of {t : R} (h : R.Le (R.ofQ 0) (HZ t)) : R.Le (RXi t) (R.ofQ 0) :=
  R.le_of_eqv_of_le (RXi_HZ t) (R.le_trans (R.neg_le_neg (R.mul_nonneg h (R.exp_nonneg _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)))

theorem RXi_nonneg_of {t : R} (h : R.Le (HZ t) (R.ofQ 0)) : R.Le (R.ofQ 0) (RXi t) := by
  have h1 : R.Le (HZ t * R.sqrtP (normSq (zPf t)) (pbP t)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_right_r h (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv [R.sqrtP (normSq (zPf t)) (pbP t)]
      (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (0 * v 0) 0
        generalize v 0 = a; pring))
  exact R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
    fun _ => show Q.Eqv 0 (-0) by decide)) (R.neg_le_neg h1)) (R.eqv_symm (RXi_HZ t))

/-! ## Taylor data (`CxXiTaylor`) -/

theorem ball_of_near {T0 c : Nat} {z0 w : C} (h0 : Ball T0 z0) (hw : R.Le (n1 (w + -z0)) (R.ofQ (qn c))) :
    Ball (T0 + c) w :=
  R.le_trans (norm_split_le w z0) (R.le_trans (R.add_le_add h0 hw) (R.le_of_eqv (mq_addR _ _)))

theorem ds_le4 {z0 w : C} (h : DS z0 0 w) : R.Le (n1 (w + -z0)) (R.ofQ (qn 4)) :=
  R.le_trans h (R.ofQ_le (show Q.Le (qn 3 * rho 0) (qn 4) by decide))

theorem db_le4 {z0 w : C} (h : DB z0 0 w) : R.Le (n1 (w + -z0)) (R.ofQ (qn 4)) :=
  R.le_trans h (R.ofQ_le (show Q.Le (qn 4 * rho 0) (qn 4) by decide))

/-- The modulus of `ξ` on `n1 w ≤ T₀ + 4`. -/
abbrev xωu (T0 : Nat) : Nat → Nat := fun k => (Xi_hasDeriv (T0 + 4)).1 0 + (XB' (T0 + 4) + 1) * (k + 1)

theorem xi_uc_ds {T0 : Nat} {z0 : C} (h0 : Ball T0 z0) :
    ∀ k z w, DS z0 0 z → DS z0 0 w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (xωu T0 k))) →
      R.Le (n1 (Xi z + -Xi w)) (R.ofQ (invSucc k)) := fun k z w hz hw h =>
  Xi_ucs (T0 + 4) k z w (ball_of_near h0 (ds_le4 hz)) (ball_of_near h0 (ds_le4 hw)) h

theorem xi_bd_ds {T0 : Nat} {z0 : C} (h0 : Ball T0 z0) :
    ∀ w, DS z0 0 w → R.Le (n1 (Xi w)) (R.ofQ (qn (XB (T0 + 4)))) := fun _ hw =>
  Xi_bd (ball_of_near h0 (ds_le4 hw))

/-- **The Taylor coefficients of `ξ` at `z₀`.** -/
abbrev xTc (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) : Nat → C := tcoef (xi_uc_ds h0) (xi_bd_ds h0)

theorem qpw_one1 : ∀ n, Q.Eqv (qpw (qn (0 + 1)) n) 1
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.mul_respects (qpw_one1 n) (Q.eqv_refl' _)) (show Q.Eqv (1 * qn (0 + 1)) 1 by decide)

theorem tb_gen (B n : Nat) : Q.Le (qpw (qn (0 + 1)) n * qn (2 * (B * 2))) (qn (4 * B)) :=
  Q.le_of_eqv (Q.eqv_trans' (Q.mul_respects (qpw_one1 n) (Q.eqv_refl' _))
    (show Q.Eqv (1 * qn (2 * (B * 2))) (qn (4 * B)) by pring))

theorem xTc_bd (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) (n : Nat) :
    R.Le (n1 (xTc T0 z0 h0 n)) (R.ofQ (qn (4 * XB (T0 + 4)))) := by
  have h := tcoef_bound (F := Xi) (z0 := z0) (m := 0) (ωu := xωu T0) (BS := XB (T0 + 4))
    (xi_uc_ds h0) (xi_bd_ds h0) n
  exact R.le_trans h (R.ofQ_le (tb_gen (XB (T0 + 4)) n))

/-- **The Taylor representation of `ξ` at `z₀`** on `n1 (z − z₀) ≤ 1/4`. -/
theorem xi_rep (T0 : Nat) (z0 : C) (h0 : Ball T0 z0) {z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc 3)))
    (N : Nat) :
    R.Le (n1 (Xi z + -esum (fun n => pow (z + -z0) n * xTc T0 z0 h0 n) N))
      (R.ofQ (cR 0 (XB (T0 + 4)) N + cR 0 (XB (T0 + 4)) N)) :=
  taylor_rep (m := 0) (F := Xi) (F' := Xid) (ωu := xωu T0)
    (BF := XB (T0 + 4)) (BF' := XB' (T0 + 4)) (BS := XB (T0 + 4)) hz
    (fun n a h ha hah hh => (Xi_hasDeriv (T0 + 4)).2 n a h (ball_of_near h0 (db_le4 ha))
      (ball_of_near h0 (db_le4 hah)) hh) (fun e => Xi_respects e)
    (fun e => Xid_respects e) (fun w hw => Xi_bd (ball_of_near h0 (db_le4 hw)))
    (fun w hw => Xid_bd (ball_of_near h0 (db_le4 hw))) (xi_uc_ds h0) (xi_bd_ds h0) N

/-- The error is at most `128 XB/(N+1)`. -/
theorem cR_le (B N : Nat) : Q.Le (cR 0 B N + cR 0 B N) (qn (128 * B) * invSucc N) := by
  have h := qpw_half_le N
  show Q.Le (qn B * (qpw (invSucc 1) N * qn (2 * (2 * 0 + 1 + 1))) * qn (16 * 1) +
    qn B * (qpw (invSucc 1) N * qn (2 * (2 * 0 + 1 + 1))) * qn (16 * 1)) _
  generalize qpw (invSucc 1) N = p at h
  exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn B * (p * qn (2 * (2 * 0 + 1 + 1))) * qn (16 * 1) +
    qn B * (p * qn (2 * (2 * 0 + 1 + 1))) * qn (16 * 1)) (qn (128 * B) * p) by pring))
    (Q.mul_le_mul_left' (Q.ofNat_nonneg _) h)

/-! ## `|ξ|` at `s = 3 + it` -/

/-- `w = 3/2 + it/2`, i.e. `s = 3 + it`. -/
abbrev wR (t : R) : C := ⟨R.ofQ (qn 3 * invSucc 1), R.ofQ (invSucc 1) * t⟩

theorem wR_FD {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn T))) : FD 0 (T + 2) 0 (wR t) := by
  refine ⟨R.ofQ_le (show Q.Le (invSucc 0) (qn 3 * invSucc 1) by decide), ?_, ?_⟩
  · show R.Le (R.abs (R.ofQ (qn 3 * invSucc 1)) + R.abs (R.ofQ (invSucc 1) * t)) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (show Q.Le 0 (qn 3 * invSucc 1) by decide))))
      (R.le_trans (abs_half_le t) ht)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le ?_))
    exact Q.le_trans (Q.add_le_add (show Q.Le (qn 3 * invSucc 1) 2 by decide) (Q.le_refl _))
      (Q.le_of_eqv (show Q.Eqv (2 + qn T) (qn (T + 2)) by pring))
  · show R.Le _ (R.abs (R.ofQ (qn 3 * invSucc 1) + -R.ofQ (invSucc 1)) + R.abs (R.ofQ (invSucc 1) * t + -R.ofQ 0))
    have h : R.Le (R.ofQ (invSucc 0)) (R.abs (R.ofQ (qn 3 * invSucc 1) + -R.ofQ (invSucc 1))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
        (e2 := .add (.const (qn 3 * invSucc 1)) (.neg (.const (invSucc 1)))) fun _ =>
          show Q.Eqv (invSucc 0) (qn 3 * invSucc 1 + -invSucc 1) by decide)) (R.le_abs_self' _)
    exact R.le_trans (R.le_of_eqv (add_zero_sid (R.ofQ (invSucc 0)))) (R.add_le_add h (R.abs_nonneg _))

theorem re_sq_le (z : C) : R.Le (z.re * z.re) (normSq z) :=
  R.le_trans (R.le_of_eqv (add_zero_sid _)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

/-- `(a+1)(b+1) − 1`. -/
def kprod (a b : Nat) : Nat := a * b + a + b

theorem inv_mul_eqv (a b : Nat) : Q.Eqv (invSucc a * invSucc b) (invSucc (kprod a b)) := by
  show Q.Eqv (invSucc a * invSucc b) (invSucc (a * b + a + b))
  pring

/-- The lower-bound constant at `s = 3 + it`, `|t| ≤ T`. -/
def KRt (T : Nat) : Nat :=
  kprod (kprod (E1 ^ (8 * 2) - 1) (KG 0 (T + 2))) (kprod (kprod (zK 1) (zK 1)) 1)

theorem one_mul_q (x : Q) : Q.Eqv (1 * x) x := Q.one_mul x

theorem krt_alg (a b c : Nat) : Q.Eqv (invSucc (kprod (kprod a b) (kprod (kprod c c) 1)))
    (1 * ((invSucc a * invSucc b) * (invSucc c * invSucc c * invSucc 1))) :=
  Q.eqv_symm' (Q.eqv_trans' (one_mul_q _) (Q.eqv_trans' (Q.mul_respects (inv_mul_eqv a b)
      (Q.mul_respects (inv_mul_eqv c c) (Q.eqv_refl' _))) (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _)
        (inv_mul_eqv _ 1)) (inv_mul_eqv _ _))))

theorem KRt_eqv (T : Nat) : Q.Eqv (invSucc (KRt T))
    (1 * ((invSucc (E1 ^ (8 * 2) - 1) * invSucc (KG 0 (T + 2))) * (invSucc (zK 1) * invSucc (zK 1) * invSucc 1))) :=
  krt_alg (E1 ^ (8 * 2) - 1) (KG 0 (T + 2)) (zK 1)

theorem poly_R_low (t : R) : R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (wR t * (wR t + -hf)))) := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (normSq_ofR_mul _ _)
    (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))))
  have h1 := re_sq_le (wR t)
  have h2 := re_sq_le (wR t + -hf)
  have h1' : R.Le (R.ofQ (qn 3 * invSucc 1 * (qn 3 * invSucc 1))) (normSq (wR t)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn 3 * invSucc 1 * (qn 3 * invSucc 1)))
      (e2 := .mul (.const (qn 3 * invSucc 1)) (.const (qn 3 * invSucc 1))) fun _ => Q.eqv_refl' _)) h1
  have h2' : R.Le (R.ofQ 1) (normSq (wR t + -hf)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .mul (.add (.const (qn 3 * invSucc 1)) (.neg (.const (invSucc 1))))
        (.add (.const (qn 3 * invSucc 1)) (.neg (.const (invSucc 1))))) fun _ =>
          show Q.Eqv 1 ((qn 3 * invSucc 1 + -invSucc 1) * (qn 3 * invSucc 1 + -invSucc 1)) by decide)) h2
  have h3 := lowmul h1' h2' (show Q.Le 0 (qn 3 * invSucc 1 * (qn 3 * invSucc 1)) by decide) (show Q.Le 0 1 by decide)
  have h4 := lowmul (R.le_of_eqv (RE.eqv [] (e1 := .const (2 * 2))
    (e2 := .mul (.const 2) (.const 2)) fun _ => Q.eqv_refl' _) : R.Le (R.ofQ (2 * 2)) (R.ofQ 2 * R.ofQ 2)) h3
    (show Q.Le 0 (2 * 2) by decide) (Q.mul_nonneg (show Q.Le 0 (qn 3 * invSucc 1 * (qn 3 * invSucc 1)) by decide)
      (show Q.Le 0 1 by decide))
  exact R.le_trans (R.ofQ_le (show Q.Le 1 (2 * 2 * (qn 3 * invSucc 1 * (qn 3 * invSucc 1) * 1)) by decide)) h4

theorem normSq_half_low {z : C} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (n1 z)) :
    R.Le (R.ofQ (invSucc c * invSucc c * invSucc 1)) (normSq z) := by
  have h2 := lowmul h h (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)
  have h3 := R.le_trans h2 (norm_sq_le_two z)
  have h4 := R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) h3
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc c * invSucc c * invSucc 1))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc c * invSucc c))) fun _ => Q.mul_comm _ _
  · exact RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0)
      fun v => by
        show Q.Eqv (invSucc 1 * (qn 2 * v 0)) (v 0)
        generalize v 0 = y; pring

/-- **`|ξ(s)|² ≥ 1/(KRt T + 1)` at `s = 3 + it`, `|t| ≤ T`.** -/
theorem xi_right_low {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn T))) :
    R.Le (R.ofQ (invSucc (KRt T))) (normSq (Xi (wR t))) := by
  have hw := wR_FD ht
  have e := normSq_respects (Xi_strip hw)
  have hre0 : R.Le (R.ofQ 0) (wR t).re := R.ofQ_le (show Q.Le 0 (qn 3 * invSucc 1) by decide)
  have hB := exp_lpi_low (K := 2) (w := wR t) hre0 (R.ofQ_le (show Q.Le (qn 3 * invSucc 1) (qn 2) by decide))
  have hC0 := gam_shift_low (j := 0) (w := wR t) (R.ofQ_le (show Q.Le (invSucc (2 * 0 + 1)) (qn 3 * invSucc 1) by decide)) hw.2.1
  have hC : R.Le (R.ofQ (invSucc (KG 0 (T + 2)))) (normSq (Gam 0 (T + 2) (wR t) (FD_gd hw).1 (FD_gd hw).2)) :=
    R.le_of_le_of_eqv hC0 (normSq_respects (Gam_resp (eqv_refl _) _ _ _ _))
  have hs : ZHalf 1 (wR t + wR t) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 1)))) (R.le_trans (R.ofQ_le
      (show Q.Le (1 + invSucc 1) (qn 3 * invSucc 1 + qn 3 * invSucc 1) by decide)) (R.le_of_eqv (ofQ_add' _ _)))
  have hz := zeta_eqv_zetaC hs (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩
  have hD0 := normSq_half_low (zeta_lower hs)
  have hD : R.Le (R.ofQ (invSucc (zK 1) * invSucc (zK 1) * invSucc 1))
      (normSq (zetaC 0 ((T + 2) + (T + 2)) (wR t + wR t) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩)) :=
    R.le_of_le_of_eqv hD0 (normSq_respects hz)
  have hBC := lowmul hB hC (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)
  have hBCD := lowmul hBC hD (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
    (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg _))
  have hall := lowmul (poly_R_low t) hBCD (show Q.Le 0 1 by decide)
    (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
      (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg _)))
  exact R.le_trans (R.ofQ_le (Q.le_of_eqv (KRt_eqv T))) (R.le_of_le_of_eqv hall (R.eqv_symm (R.eqv_trans e
    (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))))))

/-- **`|ξ(3 + it)| ≥ 1/(KRt T + 1)`.** -/
theorem xi_right_norm {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn T))) :
    R.Le (R.ofQ (invSucc (KRt T))) (n1 (Xi (wR t))) :=
  norm_ge_of_normSq (xi_right_low ht)

end C

end TDLean.PureReal
