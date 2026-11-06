/-
  TDLean.PureReal.CGauss -- **H51: Gauss's limit pointwise: `(1 − e^{−t})^N` against `exp(−N e^{−t})`, with no axioms
  at all** (the parts of `TDLean.Constructive.CxGauss` the RH chain uses that do not need the line integrals).

  * `0 ≤ e^{−x} − (1 − x) ≤ x² e^{−x}` on `[0, 1]` (`R.exp_gap2`), the gap of `N`-th powers (`R.pw_gap`), hence
    **`|e^{−Nx} − (1 − x)^N| ≤ N x² e^{−Nx}`** (`R.gauss_pt`).
  * The Gauss integrand `gaG w L u = exp(wu − e^{L} e^{u})` and its dominating function `gaD` (`C.gaG_norm`): on the right
    `n1 gaG ≤ Re gaD` (`C.gauss_right`) and on the left `n1 (gaG − bI) ≤ Re gaD` when `e^L = M` (`C.gauss_left`).
  * Small facts: `n < 2ⁿ`, `log(n+1) ≤ 2ⁿ`, the real form `C.ga_real` of the dominating product.

  Guards: `TDLean/Audit/PureRealWave91.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CIntDom

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.add_neg_self' (x : R) : R.Eqv (x + -x) (R.ofQ 0) :=
  RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
    show Q.Eqv (v 0 + -v 0) 0
    generalize v 0 = a; pring

theorem mq_succ_eqv' (a : Nat) : R.Eqv (R.ofQ (qn (a + 1))) (R.ofQ (qn a) + R.ofQ 1) :=
  RE.eqv [] (e1 := .const (qn (a + 1))) (e2 := .add (.const (qn a)) (.const 1)) fun _ =>
    show Q.Eqv (qn (a + 1)) (qn a + 1) by pring

theorem R.pw_mono {a b : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) : ∀ N, R.Le (R.pw a N) (R.pw b N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (R.mul_le_mul_right_r (R.pw_mono ha hab N) ha) (R.mul_le_mul_left (R.pw_nonneg (R.le_trans ha hab) N) hab)

theorem R.pw_gap {a b c : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) (hc : R.Le (R.ofQ 0) c) (hd : R.Le (b + -a) (c * b)) :
    ∀ N, R.Le (R.pw b N + -R.pw a N) (R.ofQ (qn N) * (c * R.pw b N))
  | 0 => R.le_trans (R.le_of_eqv (R.add_neg_self' _)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 0))
      (R.mul_nonneg hc (R.pw_nonneg (R.le_trans ha hab) 0)))
  | N + 1 => by
    have hb0 : R.Le (R.ofQ 0) b := R.le_trans ha hab
    have ih := R.pw_gap ha hab hc hd N
    have i1 := R.mul_le_mul_right_r ih hb0
    have i2 : R.Le (R.pw a N * (b + -a)) (R.pw b N * (c * b)) :=
      R.le_trans (R.mul_le_mul_right_r (R.pw_mono ha hab N) (R.sub_nonneg hab)) (R.mul_le_mul_left (R.pw_nonneg hb0 N) hd)
    show R.Le (R.pw b N * b + -(R.pw a N * a)) (R.ofQ (qn (N + 1)) * (c * (R.pw b N * b)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw b N, R.pw a N, b, a]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * v 3)) ((v 0 + -v 1) * v 2 + v 1 * (v 2 + -v 3))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring))
      (R.le_trans (R.add_le_add i1 i2) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (qn N), c, R.pw b N, b]
        (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (.mul (.var 2) (.mul (.var 1) (.var 3))))
        (e2 := .mul (.add (.var 0) (.const 1)) (.mul (.var 1) (.mul (.var 2) (.var 3)))) fun v => by
          show Q.Eqv (v 0 * (v 1 * v 2) * v 3 + v 2 * (v 1 * v 3)) ((v 0 + 1) * (v 1 * (v 2 * v 3)))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring))
        (R.le_of_eqv (R.mul_respects (R.eqv_symm (mq_succ_eqv' N)) (R.eqv_refl _)))))

theorem R.exp_gap2 {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ 1)) :
    R.Le (R.exp (-x) + -(R.ofQ 1 + -x)) ((x * x) * R.exp (-x)) := by
  have hb : R.Le (R.exp (-x) * (R.ofQ 1 + x)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) (R.one_add_le_exp h0))
      (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg x)))
  have hp := R.mul_le_mul_right_r hb (R.sub_nonneg h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x), x]
    (e1 := .add (.var 0) (.neg (.add (.const 1) (.neg (.var 1)))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.add (.const 1) (.var 1))) (.add (.const 1) (.neg (.var 1))))
      (.neg (.add (.const 1) (.neg (.var 1))))) (.mul (.mul (.var 1) (.var 1)) (.var 0))) fun v => by
      show Q.Eqv (v 0 + -(1 + -v 1)) (v 0 * (1 + v 1) * (1 + -v 1) + -(1 + -v 1) + v 1 * v 1 * v 0)
      generalize v 0 = a; generalize v 1 = b; pring)) (R.le_trans (R.add_le_add (R.add_le_add hp (R.le_refl _)) (R.le_refl _))
      (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-x), x]
    (e1 := .add (.add (.mul (.const 1) (.add (.const 1) (.neg (.var 1)))) (.neg (.add (.const 1) (.neg (.var 1))))) (.mul (.mul (.var 1) (.var 1)) (.var 0)))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.var 0)) fun v => by
      show Q.Eqv (1 * (1 + -v 1) + -(1 + -v 1) + v 1 * v 1 * v 0) (v 1 * v 1 * v 0)
      generalize v 0 = a; generalize v 1 = b; pring

theorem R.exp_neg_mq_mul (x : R) : ∀ N, R.Eqv (R.exp (-(R.ofQ (qn N) * x))) (R.pw (R.exp (-x)) N)
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .neg (.mul (.const (qn 0)) (.var 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (-(qn 0 * v 0)) 0
      generalize v 0 = a; pring)) R.exp_zero
  | N + 1 => by
    refine R.eqv_trans (R.exp_respects ?_) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_mq_mul x N) (R.eqv_refl _)))
    refine R.eqv_trans (R.neg_respects (R.mul_respects (mq_succ_eqv' N) (R.eqv_refl x))) ?_
    exact RE.eqv [R.ofQ (qn N), x] (e1 := .neg (.mul (.add (.var 0) (.const 1)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by
        show Q.Eqv (-((v 0 + 1) * v 1)) (-(v 0 * v 1) + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring

/-- **`|e^{−Nx} − (1 − x)^N| ≤ N x² e^{−Nx}`** on `[0, 1]`. -/
theorem R.gauss_pt {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ 1)) (N : Nat) :
    R.Le (R.abs (R.exp (-(R.ofQ (qn N) * x)) + -R.pw (R.ofQ 1 + -x) N)) (R.ofQ (qn N) * ((x * x) * R.exp (-(R.ofQ (qn N) * x)))) := by
  have ha := R.sub_nonneg h1
  have hab := R.one_sub_le_exp_neg h0
  have g := R.pw_gap ha hab (R.mul_nonneg h0 h0) (R.exp_gap2 h0 h1) N
  have e := R.exp_neg_mq_mul x N
  have nn := R.sub_nonneg (R.pw_mono ha hab N)
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects e (R.eqv_refl _)))
    (R.le_of_eqv_of_le (R.abs_of_nonneg' nn) (R.le_trans g (R.le_of_eqv (R.mul_respects
      (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))))))

namespace C

theorem n_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have h := n_lt_two_pow n
    have h1 : 1 ≤ 2 ^ n := Nat.le_trans (Nat.succ_le_of_lt (Nat.zero_lt_succ 0)) (Nat.le_trans (Nat.succ_le_of_lt (Nat.zero_lt_succ n)) h)
    show n + 1 < 2 ^ n * 2
    rw [Nat.mul_two]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add h h1)

theorem n_le_two_pow (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt (n_lt_two_pow n)

theorem lnat_le_pow (n : Nat) : R.Le (R.lnat n) (R.ofQ (qn (2 ^ n))) :=
  R.le_trans (R.lnat_le_nat n) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (n_le_two_pow n))))

theorem lnat_abs (n : Nat) : R.Le (R.abs (R.lnat n)) (R.ofQ (qn (2 ^ n))) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg' (R.lnat_nonneg n)) (lnat_le_pow n)

theorem ga_dif_alg (A : C) (p q : R) : Eqv (A * ofR p + -(A * ofR q)) (A * ofR (p + -q)) :=
  eqv_trans (ip_ps_alg A (ofR p) (ofR q)) (mul_respects (eqv_refl _) ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
    (e2 := .const 0) fun _ => show Q.Eqv (0 + -0) 0 by pring⟩)

theorem ga_rx_alg (r u E : R) : Eqv (ofR r * ofR u + -ofR E) (ofR (r * u + -E)) :=
  ⟨RE.eqv [r, u, E] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 + -(0 * 0) + -v 2) (v 0 * v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring,
    RE.eqv [r, u, E] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
      (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * 0 + 0 * v 1 + -0) 0
        generalize v 0 = a; generalize v 1 = b; pring⟩

theorem ga_exl_alg (w : C) (t : R) (M : Nat) :
    Eqv (w * ofR (-t) + -ofR (R.ofQ (qn M) * R.exp (-t))) (-(w * ofR t) + ofR (-(R.ofQ (qn M) * R.exp (-t)))) :=
  ⟨RE.eqv [w.re, w.im, t, R.ofQ (qn M) * R.exp (-t)]
      (e1 := .add (.add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (.neg (.var 3))) fun v => by
        show Q.Eqv (v 0 * -v 2 + -(v 1 * 0) + -v 3) (-(v 0 * v 2 + -(v 1 * 0)) + -v 3)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring,
    RE.eqv [w.re, w.im, t, R.ofQ (qn M) * R.exp (-t)]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))) (.neg (.const 0)))
      (e2 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.const 0)) fun v => by
        show Q.Eqv (v 0 * 0 + v 1 * -v 2 + -0) (-(v 0 * 0 + v 1 * v 2) + 0)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring⟩

theorem ga_negr (r L : R) : Eqv (-(ofR r * ofR L)) (ofR (-(r * L))) :=
  ⟨RE.eqv [r, L] (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 1)))
      fun v => by
        show Q.Eqv (-(v 0 * v 1 + -(0 * 0))) (-(v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring,
    RE.eqv [r, L] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))) (e2 := .const 0) fun v => by
        show Q.Eqv (-(v 0 * 0 + 0 * v 1)) 0
        generalize v 0 = a; generalize v 1 = b; pring⟩

theorem zs2 {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : ZStrip (2 * j + 1) (ofR (w.re + R.ofQ (qn 2))) :=
  R.le_trans hd (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    show Q.Eqv (v 0) (v 0 + 0)
    generalize v 0 = a; pring)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.ofNat_nonneg 2))))

theorem ns2 {S : Nat} {w : C} (hS : R.Le (n1 w) (R.ofQ (qn S))) : R.Le (n1 (ofR (w.re + R.ofQ (qn 2)))) (R.ofQ (qn (S + 2))) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (abs_re_le w) hS) (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg 2))))) (R.le_of_eqv (mq_add S 2))))

theorem ga_solve (Y G : C) (z : C) (h : Eqv (cexp z * Y) G) : Eqv Y (cexp (-z) * G) :=
  eqv_trans (eqv_symm (one_mul_eqv' Y)) (eqv_trans (mul_respects (eqv_symm (eqv_trans (mul_comm' _ _) (exp_mul_exp_neg' z)))
    (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) h)))

theorem re_ofR_mul_le {a : R} (ha : R.Le (R.ofQ 0) a) (z : C) : R.Le (ofR a * z).re (a * n1 z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, z.re, z.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by
      show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))
    (R.mul_le_mul_left ha (R.le_trans (R.le_abs_self' _) (abs_re_le z)))

/-- The Gauss integrand `exp(wu − e^L e^u)`. -/
abbrev gaG (w : C) (L u : R) : C := cexp (w * ofR u + -ofR (R.exp L * R.exp u))

/-- Its dominating function. -/
abbrev gaD (w : C) (L : R) (M : Nat) (u : R) : C := ofR (R.ofQ (qn 2) * R.ofQ (qn M)) * gaG (ofR (w.re + R.ofQ (qn 2))) L u

theorem gaG_real (r L u : R) : Eqv (gaG (ofR r) L u) (ofR (R.exp (r * u + -(R.exp L * R.exp u)))) :=
  eqv_trans (cexp_respects (ga_rx_alg _ _ _)) (cexp_ofR _)

theorem gaD_re (w : C) (L : R) (M : Nat) (u : R) :
    R.Eqv (gaD w L M u).re (R.ofQ (qn 2) * R.ofQ (qn M) * R.exp ((w.re + R.ofQ (qn 2)) * u + -(R.exp L * R.exp u))) :=
  (eqv_trans (mul_respects (eqv_refl _) (gaG_real _ _ _)) (eqv_symm (ofR_mul_real _ _))).1

theorem gaG_norm (w : C) (L u : R) : R.Le (n1 (gaG w L u)) (R.ofQ (qn 2) * R.exp (w.re * u + -(R.exp L * R.exp u))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) (R.le_of_eqv
    (R.exp_respects (RE.eqv [w.re, w.im, u, R.exp L * R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * 0) + -v 3) (v 0 * v 2 + -v 3)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))))

/-- **On the right**: `n1 gaG ≤ Re gaD` for `u ≥ 0`. -/
theorem gauss_right (w : C) (L : R) {M : Nat} (hM : 1 ≤ M) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (n1 (gaG w L u)) (gaD w L M u).re := by
  refine R.le_trans (gaG_norm w L u) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (gaD_re w L M u))))
  have e : R.Eqv (R.exp ((w.re + R.ofQ (qn 2)) * u + -(R.exp L * R.exp u))) (R.exp (u + u) * R.exp (w.re * u + -(R.exp L * R.exp u))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [w.re, u, R.exp L * R.exp u]
      (e1 := .add (.mul (.add (.var 0) (.const (qn 2))) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 1) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by
        show Q.Eqv ((v 0 + qn 2) * v 1 + -v 2) (v 1 + v 1 + (v 0 * v 1 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (R.exp_add _ _)
  have h1 : R.Le (R.ofQ 1) (R.exp (u + u)) := R.one_le_exp (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by pring)) (R.add_le_add hu hu))
  have hm : R.Le (R.ofQ 1) (R.ofQ (qn M)) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le hM))
  have X0 := R.exp_nonneg (w.re * u + -(R.exp L * R.exp u))
  generalize R.exp (w.re * u + -(R.exp L * R.exp u)) = X at e X0 ⊢
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm e)))
  have p1 : R.Le (R.ofQ 1 * R.ofQ 1) (R.ofQ (qn M) * R.exp (u + u)) :=
    R.le_trans (R.mul_le_mul_right_r hm (R.ofQ_le (by decide))) (R.mul_le_mul_left (R.le_trans (R.ofQ_le (by decide)) hm) h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (qn 2)) (.var 0))
    (e2 := .mul (.mul (.const (qn 2)) (.mul (.const 1) (.const 1))) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * v 0) (qn 2 * (1 * 1) * v 0)
      generalize v 0 = a; pring))
    (R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) p1) X0) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (qn M), R.exp (u + u), X]
    (e1 := .mul (.mul (.const (qn 2)) (.mul (.var 0) (.var 1))) (.var 2))
    (e2 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by
      show Q.Eqv (qn 2 * (v 0 * v 1) * v 2) (qn 2 * v 0 * (v 1 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

/-- **On the left**: `n1 (gaG − bI) ≤ Re gaD` for `e^L = M`, `t ≥ 0`. -/
theorem gauss_left (w : C) {L : R} {M : Nat} (hL : R.Eqv (R.exp L) (R.ofQ (qn M))) {t : R} (ht : R.Le (R.ofQ 0) t) :
    R.Le (n1 (gaG w L (-t) + -bI w M t)) (gaD w L M (-t)).re := by
  have hx0 : R.Le (R.ofQ 0) (R.exp (-t)) := R.exp_nonneg _
  have hx1 : R.Le (R.exp (-t)) (R.ofQ 1) := R.le_of_le_of_eqv (R.exp_mono (R.le_trans
    (R.neg_le_neg ht) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by pring)))) R.exp_zero
  have hE : R.Eqv (R.exp L * R.exp (-t)) (R.ofQ (qn M) * R.exp (-t)) := R.mul_respects hL (R.eqv_refl _)
  have eG : Eqv (gaG w L (-t)) (eL w t * ofR (R.exp (-(R.ofQ (qn M) * R.exp (-t))))) :=
    eqv_trans (cexp_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (ofR_respects' hE)))
      (ga_exl_alg w t M))) (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) (cexp_ofR _)))
  have eB : Eqv (bI w M t) (eL w t * ofR (R.pw (R.ofQ 1 + -R.exp (-t)) M)) :=
    mul_respects (cexp_respects (neg_respects (mul_respects (eqv_refl _)
      (ofR_respects' (R.rpos_of_nonneg ht))))) (eqv_trans (pow_respects (ofR_respects'
        (R.add_respects (R.eqv_refl _) (R.neg_respects (R.exp_respects (R.neg_respects
          (R.rpos_of_nonneg ht)))))) M) (pow_ofR _ M))
  have gp := R.gauss_pt hx0 hx1 M
  refine R.le_of_eqv_of_le (n1_respects (add_respects eG (neg_respects eB)))
    (R.le_of_eqv_of_le (n1_respects (ga_dif_alg _ _ _)) (R.le_trans (n1_mul_le _ _)
      (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR _))) ?_)))
  refine R.le_trans (R.mul_le_mul_right_r (norm_exp_le2 _) (R.abs_nonneg _)) (R.le_trans
    (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.exp_nonneg _)) gp)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (gaD_re w L M (-t)) ?_))))
  have e1 : R.Eqv (R.exp ((w.re + R.ofQ (qn 2)) * -t + -(R.exp L * R.exp (-t))))
      (((R.exp (-(w.re * t)) * R.exp (-t)) * R.exp (-t)) * R.exp (-(R.ofQ (qn M) * R.exp (-t)))) := by
    refine R.eqv_trans (R.exp_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hE)) (RE.eqv [w.re, t, R.ofQ (qn M) * R.exp (-t)]
      (e1 := .add (.mul (.add (.var 0) (.const (qn 2))) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) (.neg (.var 1))) (.neg (.var 2))) fun v => by
        show Q.Eqv ((v 0 + qn 2) * -v 1 + -v 2) (-(v 0 * v 1) + -v 1 + -v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))
  have e2 : R.Eqv (-(w * ofR t)).re (-(w.re * t)) :=
    RE.eqv [w.re, w.im, t] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) ?_
  refine R.eqv_symm (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e2)) (R.eqv_refl _)) ?_)
  exact RE.eqv [R.exp (-(w.re * t)), R.exp (-t), R.exp (-(R.ofQ (qn M) * R.exp (-t))), R.ofQ (qn M)]
    (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.var 3) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.const (qn 2)) (.var 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2))) fun v => by
      show Q.Eqv (qn 2 * v 0 * (v 3 * (v 1 * v 1 * v 2))) (qn 2 * v 3 * (v 0 * v 1 * v 1 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring

theorem ga_real (w : C) (n : Nat) (G : R) :
    R.Eqv ((R.ofQ (qn 2) * R.exp (w.re * R.lnat n)) * ((R.ofQ (qn 2) * R.ofQ (qn (n + 1))) *
      (R.exp (-((w.re + R.ofQ (qn 2)) * R.lnat n)) * G))) (R.ofQ (qn 4) * G * R.ofQ (invSucc n)) := by
  have e : R.Eqv (R.exp (w.re * R.lnat n) * R.exp (-((w.re + R.ofQ (qn 2)) * R.lnat n))) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [w.re, R.lnat n]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.add (.var 0) (.const (qn 2))) (.var 1))))
      (e2 := .add (.neg (.var 1)) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 1 + -((v 0 + qn 2) * v 1)) (-v 1 + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring)) (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n))))
  refine R.eqv_trans (RE.eqv [R.exp (w.re * R.lnat n), R.exp (-((w.re + R.ofQ (qn 2)) * R.lnat n)), G]
    (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.mul (.const (qn 2)) (.const (qn (n + 1)))) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.mul (.mul (.const (qn 2)) (.const (qn 2))) (.const (qn (n + 1)))) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by
      show Q.Eqv (qn 2 * v 0 * (qn 2 * qn (n + 1) * (v 1 * v 2))) (qn 2 * qn 2 * qn (n + 1) * (v 0 * v 1) * v 2)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize qn (n + 1) = d; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) e) (R.eqv_refl _)) ?_
  show R.Eqv (R.ofQ (qn 2) * R.ofQ (qn 2) * R.ofQ (qn (n + 1)) * (R.ofQ (invSucc n) * R.ofQ (invSucc n)) * G) _
  exact RE.eqv [G] (e1 := .mul (.mul (.mul (.mul (.const (qn 2)) (.const (qn 2))) (.const (qn (n + 1))))
      (.mul (.const (invSucc n)) (.const (invSucc n)))) (.var 0))
    (e2 := .mul (.mul (.const (qn 4)) (.var 0)) (.const (invSucc n))) fun v => by
      show Q.Eqv (qn 2 * qn 2 * qn (n + 1) * (invSucc n * invSucc n) * v 0) (qn 4 * v 0 * invSucc n)
      generalize v 0 = x; pring

end C

end TDLean.PureReal
