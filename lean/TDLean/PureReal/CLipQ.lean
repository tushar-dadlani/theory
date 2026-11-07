/-
  TDLean.PureReal.CLipQ -- **H133: Lipschitz constants for polynomials and power series, with no axioms at all** (the
  parts of `TDLean.Constructive.CxLipQ` the RH chain uses): `‖p(x) − p(y)‖ ≤ L_r(p) ‖x − y‖` on `‖x‖, ‖y‖ ≤ r` with the
  rational Horner constant `L_r(c :: p) = r L_r(p) + B_r(p)` (**`C.evalP_lip`**); `Mⁿ ‖xⁿ − yⁿ‖ ≤ tₙ ‖x − y‖` with
  `tₙ = Mⁿ n rⁿ⁻¹` (`C.pow_lipM`); for `‖aₙ‖ ≤ C Mⁿ` the partial sums are `C Σ tₙ`-Lipschitz (**`C.psumN_lip`**), and
  `Σ_{n ≤ N} tₙ ≤ β` for every `N` once `(1+α)q ≤ α` and `(1+α)M ≤ β(1 − q)`, `q = Mr` (**`C.tS_le`**). The tower has
  one `qpw`, so the constructive file's two copies (`C.qpw_cx`) are not needed. Norms are `n1 = |re| + |im|`.

  Guards: `TDLean/Audit/PureRealWave173.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiPoly
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CCircle

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-! ## Polynomials -/

/-- `L_r(p)`: `‖p(x) − p(y)‖ ≤ L_r(p) ‖x − y‖` on `‖x‖, ‖y‖ ≤ r`. -/
def lipP (r : Q) : List CQ → Q
  | [] => 0
  | _ :: cs => r * lipP r cs + bndP r cs

theorem lipq_alg (Cc x y P P' : C) : Eqv ((Cc + x * P) + -(Cc + y * P')) (x * (P + -P') + (x + -y) * P') :=
  ⟨RE.eqvQ [(Cc).re, (Cc).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9)))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 9))))))
      (by decide +kernel),
    RE.eqvQ [(Cc).re, (Cc).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 8)))))
      (by decide +kernel)⟩

/-- **Polynomials are `L_r(p)`-Lipschitz.** -/
theorem evalP_lip {r : Q} (hr : Q.Le 0 r) {x y : C} (hx : R.Le (n1 x) (R.ofQ r)) (hy : R.Le (n1 y) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (n1 (evalP p x + -evalP p y)) (R.ofQ (lipP r p) * n1 (x + -y))
  | [] => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.mul_nonneg (R.le_refl _) (n1_nonneg _))
  | c :: cs => by
    have ih := evalP_lip hr hx hy cs
    have hb := evalP_bound hy cs
    refine R.le_of_eqv_of_le (n1_respects (lipq_alg _ _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (n1_mul_le _ _) (rmul_le2 hx ih (R.ofQ_le hr) (n1_nonneg _)))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) hb))) (R.le_of_eqv ?_)))
    exact RE.eqv [n1 (x + -y)] (e1 := .add (.mul (.const r) (.mul (.const (lipP r cs)) (.var 0)))
      (.mul (.var 0) (.const (bndP r cs)))) (e2 := .mul (.const (r * lipP r cs + bndP r cs)) (.var 0)) fun v => by show Q.Eqv (((r) * ((lipP r cs) * (v 0))) + ((v 0) * (bndP r cs))) ((r * lipP r cs + bndP r cs) * (v 0)); generalize v 0 = v0; pring

/-! ## Powers, weighted -/

/-- `tₙ = Mⁿ n rⁿ⁻¹`: `t₀ = 0`, `tₙ₊₁ = M (Mr)ⁿ + (Mr) tₙ`. -/
def tM (M r : Q) : Nat → Q
  | 0 => 0
  | n + 1 => M * qpw (M * r) n + (M * r) * tM M r n

theorem tM_nonneg {M r : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) : ∀ n, Q.Le 0 (tM M r n)
  | 0 => Q.le_refl _
  | n + 1 => Q.add_nonneg (Q.mul_nonneg hM (qpw_nn (Q.mul_nonneg hM hr) n))
      (Q.mul_nonneg (Q.mul_nonneg hM hr) (tM_nonneg hM hr n))

theorem powd_alg (X Y x y : C) : Eqv (X * x + -(Y * y)) (X * (x + -y) + (X + -Y) * y) :=
  ⟨RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 5) (.neg (.var 7)))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 4) (.neg (.var 6))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6)))))
      (by decide +kernel)⟩

/-- **`Mⁿ ‖xⁿ − yⁿ‖ ≤ tₙ ‖x − y‖`** on `‖x‖, ‖y‖ ≤ r`. -/
theorem pow_lipM {M r : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) {x y : C} (hx : R.Le (n1 x) (R.ofQ r))
    (hy : R.Le (n1 y) (R.ofQ r)) :
    ∀ n, R.Le (R.ofQ (qpw M n) * n1 (pow x n + -pow y n)) (R.ofQ (tM M r n) * n1 (x + -y))
  | 0 => R.le_trans (R.mul_le_mul_left (R.ofQ_le (qpw_nn hM 0)) (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))))
      (R.le_of_eqv (RE.eqv [n1 (x + -y)] (e1 := .mul (.const (qpw M 0)) (.const 0)) (e2 := .mul (.const 0) (.var 0))
        fun v => by show Q.Eqv ((qpw M 0) * (0)) ((0) * (v 0)); generalize v 0 = v0; pring))
  | n + 1 => by
    have ih := pow_lipM hM hr hx hy n
    have hA : R.Le (n1 (pow x n)) (R.ofQ (qpw r n)) := by
      exact norm_pow_le hx n
    have hPn := qpw_nn hM n
    have s1 : R.Le (n1 (pow x (n + 1) + -pow y (n + 1)))
        (n1 (pow x n) * n1 (x + -y) + n1 (pow x n + -pow y n) * n1 y) :=
      R.le_of_eqv_of_le (n1_respects (powd_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
        (R.add_le_add (n1_mul_le _ _) (n1_mul_le _ _)))
    have s2 : R.Le (R.ofQ (qpw M n) * n1 (pow x n)) (R.ofQ (qpw (M * r) n)) :=
      R.le_trans (R.mul_le_mul_left (R.ofQ_le hPn) hA) (R.le_of_eqv (R.eqv_trans (RE.eqv []
        (e1 := .mul (.const (qpw M n)) (.const (qpw r n))) (e2 := .const (qpw M n * qpw r n)) fun _ => Q.eqv_refl' _)
        (R.ofQ_eqv (Q.eqv_symm' (qpw_mul M r n)))))
    have s3 : R.Le ((R.ofQ (qpw M n) * n1 (pow x n + -pow y n)) * n1 y) ((R.ofQ (tM M r n) * n1 (x + -y)) * R.ofQ r) :=
      rmul_le2 ih hy (R.mul_nonneg (R.ofQ_le (tM_nonneg hM hr n)) (n1_nonneg _)) (n1_nonneg _)
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg hPn hM)) s1) (R.le_trans (R.le_of_eqv ?_)
      (R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le hM) (R.mul_le_mul_right_r s2 (n1_nonneg (x + -y))))
        (R.mul_le_mul_left (R.ofQ_le hM) s3)) (R.le_of_eqv ?_)))
    · exact RE.eqv [R.ofQ (qpw M n) * n1 (pow x n), n1 (x + -y), R.ofQ (qpw M n) * n1 (pow x n + -pow y n), n1 y,
          n1 (pow x n), n1 (pow x n + -pow y n)]
        (e1 := .mul (.const (qpw M n * M)) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 3))))
        (e2 := .add (.mul (.const M) (.mul (.mul (.const (qpw M n)) (.var 4)) (.var 1)))
          (.mul (.const M) (.mul (.mul (.const (qpw M n)) (.var 5)) (.var 3)))) fun v => by show Q.Eqv ((qpw M n * M) * (((v 4) * (v 1)) + ((v 5) * (v 3)))) (((M) * (((qpw M n) * (v 4)) * (v 1))) + ((M) * (((qpw M n) * (v 5)) * (v 3)))); generalize v 0 = v0; generalize v 1 = v1; generalize v 2 = v2; generalize v 3 = v3; generalize v 4 = v4; generalize v 5 = v5; pring
    · exact RE.eqv [n1 (x + -y)]
        (e1 := .add (.mul (.const M) (.mul (.const (qpw (M * r) n)) (.var 0)))
          (.mul (.const M) (.mul (.mul (.const (tM M r n)) (.var 0)) (.const r))))
        (e2 := .mul (.const (M * qpw (M * r) n + (M * r) * tM M r n)) (.var 0)) fun v => by show Q.Eqv (((M) * ((qpw (M * r) n) * (v 0))) + ((M) * (((tM M r n) * (v 0)) * (r)))) ((M * qpw (M * r) n + (M * r) * tM M r n) * (v 0)); generalize v 0 = v0; pring

/-! ## Power series -/

/-- `Σ_{n ≤ N} tₙ`. -/
def tS (M r : Q) : Nat → Q
  | 0 => tM M r 0
  | N + 1 => tS M r N + tM M r (N + 1)

theorem psd_alg (S T a X Y : C) : Eqv ((S + a * X) + -(T + a * Y)) ((S + -T) + (a * X + -(a * Y))) :=
  ⟨RE.eqvQ [(S).re, (S).im, (T).re, (T).im, (a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.add (.var 2) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.neg (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (by decide +kernel),
    RE.eqvQ [(S).re, (S).im, (T).re, (T).im, (a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.neg (.add (.var 3) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.neg (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (by decide +kernel)⟩

theorem muld_alg (a X Y : C) : Eqv (a * X + -(a * Y)) (a * (X + -Y)) :=
  ⟨RE.eqvQ [(a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      (by decide +kernel)⟩

theorem lq_re1 (v0 Cc T : Q) :
    Q.Eqv ((Cc) * ((T) * (v0))) ((Cc * T) * (v0)) := by pring

theorem term_lipM {a : Nat → C} {M Cc r : Q} (hM : Q.Le 0 M) (hC : Q.Le 0 Cc) (hr : Q.Le 0 r)
    (hA : ∀ n, R.Le (n1 (a n)) (R.ofQ (qpw M n * Cc))) {x y : C} (hx : R.Le (n1 x) (R.ofQ r))
    (hy : R.Le (n1 y) (R.ofQ r)) (n : Nat) :
    R.Le (n1 (a n * pow x n + -(a n * pow y n))) (R.ofQ (Cc * tM M r n) * n1 (x + -y)) := by
  have p := pow_lipM hM hr hx hy n
  refine R.le_of_eqv_of_le (n1_respects (muld_alg _ _ _)) (R.le_trans (n1_mul_le _ _) (R.le_trans
    (R.mul_le_mul_right_r (hA n) (n1_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le hC) p) (R.le_of_eqv ?_)))))
  · exact RE.eqv [n1 (pow x n + -pow y n)] (e1 := .mul (.const (qpw M n * Cc)) (.var 0))
      (e2 := .mul (.const Cc) (.mul (.const (qpw M n)) (.var 0))) fun v => by show Q.Eqv ((qpw M n * Cc) * (v 0)) ((Cc) * ((qpw M n) * (v 0))); generalize v 0 = v0; pring
  · exact RE.eqv [n1 (x + -y)] (e1 := .mul (.const Cc) (.mul (.const (tM M r n)) (.var 0)))
      (e2 := .mul (.const (Cc * tM M r n)) (.var 0)) fun v => lq_re1 (v 0) Cc (tM M r n)

/-- **The partial sums are `C Σ tₙ`-Lipschitz** for `‖aₙ‖ ≤ C Mⁿ`. -/
theorem psumN_lip {a : Nat → C} {M Cc r : Q} (hM : Q.Le 0 M) (hC : Q.Le 0 Cc) (hr : Q.Le 0 r)
    (hA : ∀ n, R.Le (n1 (a n)) (R.ofQ (qpw M n * Cc))) {x y : C} (hx : R.Le (n1 x) (R.ofQ r))
    (hy : R.Le (n1 y) (R.ofQ r)) :
    ∀ N, R.Le (n1 (psumN a x N + -psumN a y N)) (R.ofQ (Cc * tS M r N) * n1 (x + -y))
  | 0 => term_lipM hM hC hr hA hx hy 0
  | N + 1 => by
    have ih := psumN_lip hM hC hr hA hx hy N
    have t := term_lipM hM hC hr hA hx hy (N + 1)
    refine R.le_of_eqv_of_le (n1_respects (psd_alg _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add ih t) (R.le_of_eqv ?_)))
    exact RE.eqv [n1 (x + -y)] (e1 := .add (.mul (.const (Cc * tS M r N)) (.var 0)) (.mul (.const (Cc * tM M r (N + 1))) (.var 0)))
      (e2 := .mul (.const (Cc * (tS M r N + tM M r (N + 1)))) (.var 0)) fun v => by show Q.Eqv (((Cc * tS M r N) * (v 0)) + ((Cc * tM M r (N + 1)) * (v 0))) ((Cc * (tS M r N + tM M r (N + 1))) * (v 0)); generalize v 0 = v0; pring

theorem tsi_base (α β : Q) : Q.Eqv (0 + α * 0 + β * 1) β := by pring

/-- **`Σ_{n ≤ N} tₙ ≤ β` for every `N`**, from the invariant `Σ + α tₙ + β qⁿ ≤ β`. -/
theorem tS_inv {M r α β : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r)
    (hc1 : Q.Le ((1 + α) * (M * r) + -α) 0) (hc2 : Q.Le ((1 + α) * M + (β * (M * r) + -β)) 0) :
    ∀ N, Q.Le (tS M r N + α * tM M r N + β * qpw (M * r) N) β
  | 0 => Q.le_of_eqv (tsi_base α β)
  | N + 1 => by
    have ih := tS_inv hM hr hc1 hc2 N
    have hT := tM_nonneg hM hr N
    have hP := qpw_nn (Q.mul_nonneg hM hr) N
    refine Q.le_trans (R.le_of_ofQ_le ?_) ih
    have k1 : R.Le (R.ofQ ((1 + α) * (M * r) + -α) * R.ofQ (tM M r N)) (R.ofQ 0) :=
      R.le_trans (R.mul_le_mul_right_r (R.ofQ_le hc1) (R.ofQ_le hT)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 0) (.const (tM M r N))) (e2 := .const 0) fun v => by show Q.Eqv ((0) * (tM M r N)) (0); pring))
    have k2 : R.Le (R.ofQ ((1 + α) * M + (β * (M * r) + -β)) * R.ofQ (qpw (M * r) N)) (R.ofQ 0) :=
      R.le_trans (R.mul_le_mul_right_r (R.ofQ_le hc2) (R.ofQ_le hP)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 0) (.const (qpw (M * r) N))) (e2 := .const 0) fun v => by show Q.Eqv ((0) * (qpw (M * r) N)) (0); pring))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (tS M r N + α * tM M r N + β * qpw (M * r) N))) (R.add_le_add k1 k2))
      (R.le_of_eqv ?_))
    · show R.Eqv (R.ofQ ((tS M r N + (M * qpw (M * r) N + (M * r) * tM M r N)) +
          α * (M * qpw (M * r) N + (M * r) * tM M r N) + β * (qpw (M * r) N * (M * r)))) _
      exact RE.eqv [] (e1 := .const ((tS M r N + (M * qpw (M * r) N + (M * r) * tM M r N)) +
          α * (M * qpw (M * r) N + (M * r) * tM M r N) + β * (qpw (M * r) N * (M * r))))
        (e2 := .add (.const (tS M r N + α * tM M r N + β * qpw (M * r) N))
          (.add (.mul (.const ((1 + α) * (M * r) + -α)) (.const (tM M r N)))
            (.mul (.const ((1 + α) * M + (β * (M * r) + -β))) (.const (qpw (M * r) N))))) fun v => by show Q.Eqv ((tS M r N + (M * qpw (M * r) N + (M * r) * tM M r N)) + α * (M * qpw (M * r) N + (M * r) * tM M r N) + β * (qpw (M * r) N * (M * r))) ((tS M r N + α * tM M r N + β * qpw (M * r) N) + ((((1 + α) * (M * r) + -α) * (tM M r N)) + (((1 + α) * M + (β * (M * r) + -β)) * (qpw (M * r) N)))); pring
    · exact RE.eqv [] (e1 := .add (.const (tS M r N + α * tM M r N + β * qpw (M * r) N)) (.add (.const 0) (.const 0)))
        (e2 := .const (tS M r N + α * tM M r N + β * qpw (M * r) N)) fun v => by show Q.Eqv ((tS M r N + α * tM M r N + β * qpw (M * r) N) + ((0) + (0))) (tS M r N + α * tM M r N + β * qpw (M * r) N); pring

theorem lq_re2 (S : Q) :
    Q.Eqv (S) (((S) + (0)) + (0)) := by pring

theorem tS_le {M r α β : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) (hα : Q.Le 0 α) (hβ : Q.Le 0 β)
    (hc1 : Q.Le ((1 + α) * (M * r) + -α) 0) (hc2 : Q.Le ((1 + α) * M + (β * (M * r) + -β)) 0) (N : Nat) :
    Q.Le (tS M r N) β := by
  refine Q.le_trans ?_ (tS_inv hM hr hc1 hc2 N)
  refine R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (tS M r N))
    (e2 := .add (.add (.const (tS M r N)) (.const 0)) (.const 0)) fun v => lq_re2 (tS M r N))) (R.le_trans (R.add_le_add
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg hα (tM_nonneg hM hr N))))
      (R.ofQ_le (Q.mul_nonneg hβ (qpw_nn (Q.mul_nonneg hM hr) N)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (tS M r N)) (.const (α * tM M r N))) (.const (β * qpw (M * r) N)))
        (e2 := .const (tS M r N + α * tM M r N + β * qpw (M * r) N)) fun v => by show Q.Eqv (((tS M r N) + (α * tM M r N)) + (β * qpw (M * r) N)) (tS M r N + α * tM M r N + β * qpw (M * r) N); pring))))

end C

end TDLean.PureReal
