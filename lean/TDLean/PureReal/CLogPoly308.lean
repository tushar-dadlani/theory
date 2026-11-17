/-
  TDLean.PureReal.CLogPoly308 -- **H351: `log(1 − v)` as a polynomial, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLogPoly` that the Hurwitz chain uses): the truncated series `S_K(w) = −Σ_{k≤K} wᵏ/k` and its
  derivative on the ball of radius `2` (`C.lS_hasD`, the power rule `C.pow_hasD`), `Φ_K(w) = (1 − w)e^{−S_K(w)}`
  with `Φ_K' = −w^K e^{−S_K}` (`C.lPhi_hasD`), the bound `‖S_K(w)‖ ≤ m + 1` for `‖w‖ + 1/(m+1) ≤ 1` (`C.lS_bd`),
  the remainder along a line (`C.along`, `C.line_reG`, `C.line_imG`) and **`C.lPhi_err`**:
  `‖Φ_K(v) − 1‖ ≤ 2·2e_{m+1}·q^{K+1}` for `‖v‖ ≤ q`, `q + 1/(m+1) ≤ 1`.

  Guards: `TDLean/Audit/PureRealWave451.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArgSeg308
import TDLean.PureReal.CGamFac308
import TDLean.PureReal.CPoly
import TDLean.PureReal.CPolyApprox308
import TDLean.PureReal.CHurA308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `x ≤ q`, `0 ≤ q` give `xᵏ ≤ qᵏ` (a local copy of `R.pw_le_qpw`). -/
theorem lp_pw_le_qpw {r : R} {q : Q} (hr0 : R.Le (R.ofQ 0) r) (hr : R.Le r (R.ofQ q)) (hq : Q.Le 0 q) :
    ∀ k, R.Le (R.pw r k) (R.ofQ (qpw q k))
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (R.mul_le_mul_right_r (lp_pw_le_qpw hr0 hr hq k) hr0) (R.le_trans
      (R.mul_le_mul_left (R.ofQ_le (qpw_nonneg' hq k)) hr) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (qpw q k)) (.const q)) (e2 := .const (qpw q (k + 1)))
        fun _ => Q.eqv_refl' _)))

theorem lp_mul (a P z : C) : Eqv ((a * P) * z + (P * z) * ofR (R.ofQ 1)) ((a + ofR (R.ofQ 1)) * (P * z)) :=
  ⟨RE.eqvQ [a.re, a.im, P.re, P.im, z.re, z.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.const 1)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.const 0))))))
    (e2 := (.add (.mul (.add (.var 0) (.const 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.add (.var 1) (.const 0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (by decide +kernel),
  RE.eqvQ [a.re, a.im, P.re, P.im, z.re, z.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.const 0)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.const 1)))))
    (e2 := (.add (.mul (.add (.var 0) (.const 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.add (.var 1) (.const 0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (by decide +kernel)⟩
theorem lp_neg (c P : C) : Eqv (-c * P) (-(c * P)) :=
  ⟨RE.eqvQ [c.re, c.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (by decide +kernel),
  RE.eqvQ [c.re, c.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) (by decide +kernel)⟩
theorem lp_negm (c d P : C) : Eqv (-c * (d * P)) (-((c * d) * P)) :=
  ⟨RE.eqvQ [c.re, c.im, d.re, d.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))) (by decide +kernel),
  RE.eqvQ [c.re, c.im, d.re, d.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))) (by decide +kernel)⟩
theorem lp_ph1 (m E A X : C) : Eqv (m * E + A * (E * X)) (E * (m + A * X)) :=
  ⟨RE.eqvQ [m.re, m.im, E.re, E.im, A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 3) (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (by decide +kernel),
  RE.eqvQ [m.re, m.im, E.re, E.im, A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 3) (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))) (by decide +kernel)⟩
theorem lp_ph2 (P : C) : Eqv (-ofR (R.ofQ 1) + (ofR (R.ofQ 1) + -P)) (-P) :=
  ⟨RE.eqvQ [P.re, P.im]
    (e1 := (.add (.neg (.const 1)) (.add (.const 1) (.neg (.var 0)))))
    (e2 := (.neg (.var 0))) (by decide +kernel),
  RE.eqvQ [P.re, P.im]
    (e1 := (.add (.neg (.const 0)) (.add (.const 0) (.neg (.var 1)))))
    (e2 := (.neg (.var 1))) (by decide +kernel)⟩
theorem lp_geo1 (w L P : C) : Eqv ((ofR (R.ofQ 1) + -w) * -(L + -P)) ((ofR (R.ofQ 1) + -w) * -L + (P + -(P * w))) :=
  ⟨RE.eqvQ [w.re, w.im, L.re, L.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 3) (.neg (.var 5))))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 2))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 3))))) (.add (.var 4) (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))) (by decide +kernel),
  RE.eqvQ [w.re, w.im, L.re, L.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 3) (.neg (.var 5))))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 4)))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 3))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 2)))) (.add (.var 5) (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))) (by decide +kernel)⟩
theorem lp_geo2 (P w : C) : Eqv ((ofR (R.ofQ 1) + -P) + (P + -(P * w))) (ofR (R.ofQ 1) + -(P * w)) :=
  ⟨RE.eqvQ [P.re, P.im, w.re, w.im]
    (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))))
    (e2 := (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))) (by decide +kernel),
  RE.eqvQ [P.re, P.im, w.re, w.im]
    (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) (by decide +kernel)⟩
theorem lp_geo0 (w : C) : Eqv ((ofR (R.ofQ 1) + -w) * -ofR (R.ofQ 0)) (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ [w.re, w.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.const 0))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.const 0))))))
    (e2 := (.add (.const 1) (.neg (.const 1)))) (by decide +kernel),
  RE.eqvQ [w.re, w.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.const 0))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.const 0)))))
    (e2 := (.add (.const 0) (.neg (.const 0)))) (by decide +kernel)⟩
theorem lp_z0 (L c P : C) : Eqv (L + -(c * (P * ofR (R.ofQ 0)))) L :=
  ⟨RE.eqvQ [L.re, L.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))))))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [L.re, L.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.var 1) (.neg (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))))))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem lp_f0 (E : C) : Eqv ((ofR (R.ofQ 1) + -ofR (R.ofQ 0)) * E) E :=
  ⟨RE.eqvQ [E.re, E.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.const 0))) (.var 0)) (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.var 1)))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [E.re, E.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.const 0))) (.var 1)) (.mul (.add (.const 0) (.neg (.const 0))) (.var 0))))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem lp_negone (L : C) : Eqv (-ofR (R.ofQ 1) * L) (-L) :=
  ⟨RE.eqvQ [L.re, L.im]
    (e1 := (.add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))))
    (e2 := (.neg (.var 0))) (by decide +kernel),
  RE.eqvQ [L.re, L.im]
    (e1 := (.add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var 0))))
    (e2 := (.neg (.var 1))) (by decide +kernel)⟩
theorem lp_cnst (w : C) : Eqv (ofR (R.ofQ 0) + -ofR (R.ofQ 1) * ofR (R.ofQ 1)) (-ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ []
    (e1 := (.add (.const 0) (.add (.mul (.neg (.const 1)) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))))
    (e2 := (.neg (.const 1))) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.add (.const 0) (.add (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.const 1)))))
    (e2 := (.neg (.const 0))) (by decide +kernel)⟩
theorem lp_re (G c : C) (h : R) : R.Eqv (-((G * (ofR h * c)).re)) (-((G * c).re * h)) :=
  RE.eqvQ [G.re, G.im, h, c.re, c.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))))))))
    (e2 := (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 4)))) (.var 2)))) (by decide +kernel)
theorem lp_im (G c : C) (h : R) : R.Eqv (-((G * (ofR h * c)).im)) (-((G * c).im * h)) :=
  RE.eqvQ [G.re, G.im, h, c.re, c.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))))
    (e2 := (.neg (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.var 2)))) (by decide +kernel)

/-- The closed ball of radius `2`. -/
abbrev D2 (z : C) : Prop := R.Le (n1 z) (R.ofQ (qn 2))

theorem zzdlog_re1  (a b : Nat) :
    Q.Eqv ((qn a) * (qn b)) (qn (a * b)) := by pring

theorem zzdlog_re2  (a b : Nat) :
    Q.Eqv ((qn a) + (qn b)) (qn (a + b)) := by pring

theorem mq_add_eqv (a b : Nat) : R.Eqv (R.ofQ (qn a) + R.ofQ (qn b)) (R.ofQ (qn (a + b))) :=
  RE.eqv [] (e1 := .add (.const (qn a)) (.const (qn b))) (e2 := .const (qn (a + b))) fun v => zzdlog_re2 a b

theorem pow_D2 {z : C} (hz : D2 z) : ∀ n, R.Le (n1 (pow z n)) (R.ofQ (qn (2 ^ n)))
  | 0 => R.le_of_eqv_of_le n1_ofR_one lq_one_le
  | n + 1 => R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (pow_D2 hz n) hz
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (by rw [Nat.pow_succ]; exact lq_mul_eqv _ _))

theorem ofR_mq_succ (n : Nat) :
    Eqv (ofR (R.ofQ (qn (n + 1))) + ofR (R.ofQ 1)) (ofR (R.ofQ (qn (n + 2)))) :=
  ⟨R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)),
    RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

theorem zzdlog_re3  :
    Q.Eqv (1) (((qn 1) * (1)) + (-((0) * (0)))) := by pring

theorem zzdlog_re4  :
    Q.Eqv (0) (((qn 1) * (0)) + ((0) * (1))) := by pring

theorem one_mq1_eqv : Eqv (ofR (R.ofQ 1)) (ofR (R.ofQ (qn 1)) * ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const (qn 1)) (.const 1)) (.neg (.mul (.const 0) (.const 0))))
      fun v => zzdlog_re3 ,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const (qn 1)) (.const 0)) (.mul (.const 0) (.const 1)))
      fun v => zzdlog_re4 ⟩

/-- **The power rule** on the ball of radius `2`. -/
theorem pow_hasD : ∀ n, ∃ ω, HasDerivOnD D2 (fun z _ => pow z (n + 1))
    (fun z _ => ofR (R.ofQ (qn (n + 1))) * pow z n) ω
  | 0 => ⟨_, hasDerivOnD_congrG (hasDerivOnD_congr (id_hasDerivOnD D2)
      (fun z _ => eqv_symm (one_mul_eqv' z))) (fun _ _ => one_mq1_eqv)⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := pow_hasD n
    refine ⟨_, hasDerivOnD_congrG (mulD (BF := 2 ^ (n + 1)) (BF' := (n + 1) * 2 ^ n) (BG := 2) (BG' := 1)
      h (id_hasDerivOnD D2) (fun z hz => pow_D2 hz (n + 1)) (fun z hz => ?_) (fun z hz => hz)
      (fun _ _ => R.le_of_eqv_of_le n1_ofR_one lq_one_le)) (fun z _ => ?_)⟩
    · exact R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_ofQ_le (n + 1)) (pow_D2 hz n)
        (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (lq_mul_eqv _ _))
    · exact eqv_trans (lp_mul _ _ _) (mul_respects (ofR_mq_succ n) (eqv_refl _))

/-- **`S_K(w) = −Σ_{k=1}^{K} wᵏ/k`**. -/
def lS : Nat → C → C
  | 0, _ => ofR (R.ofQ 0)
  | K + 1, w => lS K w + -(ofR (R.ofQ (invSucc K)) * pow w (K + 1))

/-- **`S_K'(w) = −Σ_{k<K} wᵏ`**. -/
def lSd : Nat → C → C
  | 0, _ => ofR (R.ofQ 0)
  | K + 1, w => lSd K w + -pow w K

theorem norm_neg_invSucc_le (K : Nat) : R.Le (n1 (-ofR (R.ofQ (invSucc K)))) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (n1_neg _) (R.le_trans (norm_invSucc_le K) lq_one_le)

theorem lS_hasD : ∀ K, ∃ ω, HasDerivOnD D2 (fun z _ => lS K z) (fun z _ => lSd K z) ω
  | 0 => ⟨_, const_hasDerivOnD D2 _⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := lS_hasD K
    obtain ⟨ω2, h2⟩ := pow_hasD K
    have h3 := cmulD h2 (-ofR (R.ofQ (invSucc K))) (norm_neg_invSucc_le K)
    exact ⟨_, addD h1 (hasDerivOnD_congrG (hasDerivOnD_congr h3 (fun z _ => lp_neg _ _))
      (fun z _ => eqv_trans (lp_negm _ _ _) (neg_respects (eqv_trans (mul_respects (eta_k K) (eqv_refl _))
        (one_mul_eqv' _)))))⟩

theorem lq_zero_le (B : Nat) : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn B)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.le_refl _))) (R.ofQ_le (Q.ofNat_nonneg _))

theorem two_pow_add (n : Nat) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := (Nat.mul_two (2 ^ n)).symm.trans (Nat.pow_succ 2 n).symm

theorem zzdlog_re5 (K : Nat) :
    Q.Eqv ((1) * (qn (2 ^ (K + 1)))) (qn (2 ^ (K + 1))) := by pring

theorem lS_D2 {z : C} (hz : D2 z) : ∀ K, R.Le (n1 (lS K z)) (R.ofQ (qn (2 ^ (K + 1))))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (n1_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (lS_D2 hz K)
      (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
        (norm_invSucc_le K) (pow_D2 hz (K + 1)) (R.ofQ_le (by unfold Q.Le; decide)) (n1_nonneg _))
          (RE.eqv [] (e1 := .mul (.const 1) (.const (qn (2 ^ (K + 1))))) (e2 := .const (qn (2 ^ (K + 1))))
            fun v => zzdlog_re5 K)))))
      (R.eqv_trans (mq_add_eqv _ _) (R.ofQ_eqv (by rw [two_pow_add]; exact Q.eqv_refl' _))))

theorem lSd_D2 {z : C} (hz : D2 z) : ∀ K, R.Le (n1 (lSd K z)) (R.ofQ (qn (2 ^ K)))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (n1_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (lSd_D2 hz K)
      (R.le_of_eqv_of_le (n1_neg _) (pow_D2 hz K)))
      (R.eqv_trans (mq_add_eqv _ _) (R.ofQ_eqv (by rw [two_pow_add]; exact Q.eqv_refl' _))))

/-- `(1 − w) · (−S_K'(w)) = 1 − w^K`. -/
theorem lS_geo (z : C) : ∀ K, Eqv ((ofR (R.ofQ 1) + -z) * -(lSd K z)) (ofR (R.ofQ 1) + -pow z K)
  | 0 => lp_geo0 z
  | K + 1 => eqv_trans (lp_geo1 z _ _) (eqv_trans (add_respects (lS_geo z K) (eqv_refl _)) (lp_geo2 _ _))

/-- **`Φ_K(w) = (1 − w) e^{−S_K(w)}`**. -/
def lPhi (K : Nat) (w : C) : C := (ofR (R.ofQ 1) + -w) * cexp (-(lS K w))

theorem lPhi_hasD (K : Nat) : ∃ ω, HasDerivOnD D2 (fun z _ => lPhi K z)
    (fun z _ => (-pow z K) * cexp (-(lS K z))) ω := by
  obtain ⟨ωS, hS⟩ := lS_hasD K
  have hA := hasDerivOnD_congrG (hasDerivOnD_congr (addD (const_hasDerivOnD D2 (ofR (R.ofQ 1)))
    (cmulD (id_hasDerivOnD D2) (-ofR (R.ofQ 1)) norm_neg_one_le))
    (fun z _ => add_respects (eqv_refl _) (lp_negone z))) (fun z _ => lp_cnst z)
  have hK := hasDerivOnD_congrG (hasDerivOnD_congr (cmulD hS (-ofR (R.ofQ 1)) norm_neg_one_le)
    (fun z _ => lp_negone _)) (fun z _ => lp_negone _)
  have hE := compD (E := fun y => R.Le (n1 y) (R.ofQ (qn (2 ^ (K + 1)))))
    (fun h hy => R.le_of_eqv_of_le (n1_respects (eqv_symm h)) hy)
    (exp_hasDerivOnD (2 ^ (K + 1))) (fun h => cexp_respects h) hK
    (fun z hz => R.le_of_eqv_of_le (n1_neg _) (lS_D2 hz K)) (B := 2 * eB (2 ^ (K + 1)) + 2 ^ K)
    (fun z hz => R.le_mq_up (norm_exp_ball (R.le_of_eqv_of_le (n1_neg _) (lS_D2 hz K))) (Nat.le_add_right _ _))
    (fun z hz => R.le_mq_up (R.le_of_eqv_of_le (n1_neg _) (lSd_D2 hz K)) (Nat.le_add_left _ _))
  refine ⟨_, hasDerivOnD_congrG (mulD (BF := 3) (BF' := 1) (BG := 2 * eB (2 ^ (K + 1)))
    (BG' := 2 * eB (2 ^ (K + 1)) * 2 ^ K) hA hE (fun z hz => ?_) (fun _ _ => norm_neg_one_le)
    (fun z hz => norm_exp_ball (R.le_of_eqv_of_le (n1_neg _) (lS_D2 hz K))) (fun z hz => ?_)) (fun z _ => ?_)⟩
  · exact R.le_trans (n1_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.le_of_eqv_of_le n1_ofR_one lq_one_le)
      (R.le_of_eqv_of_le (n1_neg _) hz)) (mq_add_eqv 1 2))
  · exact R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
      (norm_exp_ball (R.le_of_eqv_of_le (n1_neg _) (lS_D2 hz K))) (R.le_of_eqv_of_le (n1_neg _) (lSd_D2 hz K))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (lq_mul_eqv _ _))
  · exact eqv_trans (lp_ph1 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
      (add_respects (eqv_refl _) (lS_geo z K)) (lp_ph2 _))) (mul_comm _ _))

theorem lS_respects : ∀ K {a b : C}, Eqv a b → Eqv (lS K a) (lS K b)
  | 0, _, _, _ => eqv_refl _
  | K + 1, _, _, h => add_respects (lS_respects K h) (neg_respects (mul_respects (eqv_refl _) (pow_respects h _)))

theorem lPhi_respects (K : Nat) {a b : C} (h : Eqv a b) : Eqv (lPhi K a) (lPhi K b) :=
  mul_respects (add_respects (eqv_refl _) (neg_respects h)) (cexp_respects (neg_respects (lS_respects K h)))

theorem lS_zero : ∀ K, Eqv (lS K (ofR (R.ofQ 0))) (ofR (R.ofQ 0))
  | 0 => eqv_refl _
  | K + 1 => eqv_trans (lp_z0 _ _ _) (lS_zero K)

theorem lp_nz : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel),
    RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

theorem lPhi_zero (K : Nat) : Eqv (lPhi K (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (cexp_respects (eqv_trans (neg_respects (lS_zero K)) lp_nz))
    cexp_zero)) (lp_f0 _)

theorem hasDerivOn_of_D2 {F G : C → C} {ω : Nat → Nat}
    (h : HasDerivOnD D2 (fun z _ => F z) (fun z _ => G z) ω) : HasDerivOn F G 1 ω :=
  fun k z h' hz hh hs => h k z h' (R.le_trans hz (R.ofQ_le (by decide)))
    (R.le_trans (n1_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hz hh) (mq_add_eqv 1 1))) hs

/-- The remainder of `F` along the line `t ↦ t c`. -/
theorem along {F G : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) (k : Nat) (x h : R)
    (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hh : R.Le (R.abs h) (R.ofQ (qn 1)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (M * (ω (M * (k + 1)) + 1))))) :
    R.Le (n1 (F (ofR (x + h) * c) + -F (ofR x * c) + -(G (ofR x * c) * (ofR h * c))))
      (R.ofQ (invSucc k) * R.abs h) := by
  have hz := n1_ofR_le_one hx hc
  have hw := n1_ofR_le_one hh hc
  have hws : R.Le (n1 (ofR h * c)) (R.ofQ (invSucc (ω (M * (k + 1))))) :=
    R.le_trans (n1_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hs)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn M))
        (.const (invSucc (M * (ω (M * (k + 1)) + 1)))))
        (e2 := .const (qn M * invSucc (M * (ω (M * (k + 1)) + 1)))) fun _ =>
          Q.eqv_refl' _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))
  have D := hD (M * (k + 1)) _ _ hz hw hws
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hF (ofR_add_mul x h c))
    (eqv_refl _)) (eqv_refl _))) (R.le_trans D (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _)
      (n1_ofR_mul_le hc)) ?_))
  have ha := R.abs_nonneg h
  generalize R.abs h = η at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (invSucc (M * (k + 1))))
    (.mul (.const (qn M)) (.var 0))) (e2 := .mul (.const (qn M * invSucc (M * (k + 1))))
      (.var 0)) fun vv => by show Q.Eqv ((invSucc (M * (k + 1))) * ((qn M) * (vv 0))) ((qn M * invSucc (M * (k + 1))) * (vv 0)); generalize vv 0 = v0; pring)) (R.mul_le_mul_right_r (R.ofQ_le (Q.ofNat_mul_invSucc_le
        (Nat.le_succ _))) ha)

theorem line_reG {F G : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).re) (fun t => (G (ofR t * c) * c).re) 1
      (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  dsimp only
  have A := along hD hF hc k x h hx hh hs
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  generalize G (ofR x * c) = Q at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (lp_re Q c h))))
    (R.le_trans (abs_re_le (P + -W + -(Q * (ofR h * c)))) A)

theorem line_imG {F G : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).im) (fun t => (G (ofR t * c) * c).im) 1
      (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  dsimp only
  have A := along hD hF hc k x h hx hh hs
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  generalize G (ofR x * c) = Q at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (lp_im Q c h))))
    (R.le_trans (abs_im_le (P + -W + -(Q * (ofR h * c)))) A)

/-- `(1/(m+1)) ‖S_K(w)‖ ≤ ‖w‖ − ‖w‖^{K+1}` when `‖w‖ + 1/(m+1) ≤ 1`. -/
theorem zzdlog_re6 (v0 : Q) (m : Nat) :
    Q.Eqv ((invSucc m) * (0)) ((v0) + (-((1) * (v0)))) := by pring

theorem zzdlog_re7 (v0 v1 : Q) (m : Nat) :
    Q.Eqv ((invSucc m) * ((v0) + (v1))) (((invSucc m) * (v0)) + ((invSucc m) * (v1))) := by pring

theorem zzdlog_re8 (v0 v1 : Q) (m : Nat) :
    Q.Eqv (((v0) + (-(v1))) + ((invSucc m) * (v1))) ((((v0) + (-(v1))) + (-((v1) * (v0)))) + ((v1) * ((v0) + (invSucc m)))) := by pring

theorem lS_small {w : C} {m : Nat} (h1 : R.Le (n1 w + R.ofQ (invSucc m)) (R.ofQ 1)) : ∀ K,
    R.Le (R.ofQ (invSucc m) * n1 (lS K w)) (n1 w + -R.pw (n1 w) (K + 1))
  | 0 => R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.le_refl _))))
      (R.le_of_eqv (RE.eqv [n1 w] (e1 := .mul (.const (invSucc m)) (.const 0))
        (e2 := .add (.var 0) (.neg (.mul (.const 1) (.var 0)))) fun v => zzdlog_re6 (v 0) m))
  | K + 1 => by
    have r0 := n1_nonneg w
    have P0 := R.pw_nonneg r0 (K + 1)
    have hc : R.Le (n1 (ofR (R.ofQ (invSucc K)) * pow w (K + 1))) (R.pw (n1 w) (K + 1)) :=
      R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_invSucc_le K) (n1_pow_le_pw w (K + 1))
        (R.ofQ_le (by unfold Q.Le; decide)) (n1_nonneg _))
        (RE.eqvQ [R.pw (n1 w) (K + 1)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)))
    have hA : R.Le (n1 (lS (K + 1) w)) (n1 (lS K w) + R.pw (n1 w) (K + 1)) :=
      R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) hc))
    have H : R.Le (R.pw (n1 w) (K + 1) * (n1 w + R.ofQ (invSucc m))) (R.pw (n1 w) (K + 1) * R.ofQ 1) :=
      R.mul_le_mul_left P0 h1
    have ih := lS_small h1 K
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg m)) hA) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (lS K w), R.pw (n1 w) (K + 1)]
      (e1 := .mul (.const (invSucc m)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const (invSucc m)) (.var 0)) (.mul (.const (invSucc m)) (.var 1))) fun v => zzdlog_re7 (v 0) (v 1) m)) ?_
    refine R.le_trans (R.add_le_add ih (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [n1 w, R.pw (n1 w) (K + 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc m)) (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0))))
        (.mul (.var 1) (.add (.var 0) (.const (invSucc m))))) fun v => zzdlog_re8 (v 0) (v 1) m)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) H) (R.le_of_eqv ?_)
    exact RE.eqvQ [n1 w, R.pw (n1 w) (K + 1)]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0)))) (.mul (.var 1) (.const 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 0)))) (by decide +kernel)

theorem zzdlog_re9 (v0 : Q) (m : Nat) :
    Q.Eqv (v0) ((qn (m + 1)) * ((invSucc m) * (v0))) := by pring

theorem zzdlog_re10  (m : Nat) :
    Q.Eqv ((qn (m + 1)) * (1)) (qn (m + 1)) := by pring

theorem lS_bd {w : C} {m : Nat} (h1 : R.Le (n1 w + R.ofQ (invSucc m)) (R.ofQ 1)) (K : Nat) :
    R.Le (n1 (lS K w)) (R.ofQ (qn (m + 1))) := by
  have hs := lS_small h1 K
  have hw1 : R.Le (n1 w + -R.pw (n1 w) (K + 1)) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.pw_nonneg (n1_nonneg w) (K + 1))))
      (R.le_of_eqv (RE.eqvQ [n1 w] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.var 0) (.const 0))
        (by decide +kernel)))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg m))) h1)
  refine R.le_of_eqv_of_le (RE.eqv [n1 (lS K w)] (e1 := .var 0)
    (e2 := .mul (.const (qn (m + 1))) (.mul (.const (invSucc m)) (.var 0))) fun v => zzdlog_re9 (v 0) m)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans hs hw1)) (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (qn (m + 1))) (.const 1)) (e2 := .const (qn (m + 1))) fun v => zzdlog_re10 m)))

/-- **`log(1 − v)` as a polynomial**: `‖(1 − v) e^{−S_K(v)} − 1‖ ≤ 2·2e^{m+1}-bound·q^{K+1}`
  for `‖v‖ ≤ q`, `q + 1/(m+1) ≤ 1`. -/
theorem zzdlog_re11 (q : Q) :
    Q.Eqv ((qn 1) * (q)) (q) := by pring

theorem zzdlog_re12 (q : Q) (K m : Nat) :
    Q.Eqv (((qpw q K) * (qn (2 * eB (m + 1)))) * (q)) (qn (2 * eB (m + 1)) * qpw q (K + 1)) := by pring

theorem zzdlog_re13 (q : Q) (K m : Nat) :
    Q.Eqv (((qn (2 * eB (m + 1)) * qpw q (K + 1)) * (1)) + ((qn (2 * eB (m + 1)) * qpw q (K + 1)) * (1))) (qn (2 * eB (m + 1)) * qpw q (K + 1) + qn (2 * eB (m + 1)) * qpw q (K + 1)) := by pring

theorem lPhi_err {v : C} {q : Q} {m : Nat} (hq0 : Q.Le 0 q) (hq : R.Le (R.ofQ q + R.ofQ (invSucc m)) (R.ofQ 1))
    (hv : R.Le (n1 v) (R.ofQ q)) (K : Nat) :
    R.Le (n1 (lPhi K v + -ofR (R.ofQ 1)))
      (R.ofQ (qn (2 * eB (m + 1)) * qpw q (K + 1) + qn (2 * eB (m + 1)) * qpw q (K + 1))) := by
  obtain ⟨ω, hD2⟩ := lPhi_hasD K
  have hD := hasDerivOn_of_D2 hD2
  have hFe : ∀ {a b : C}, Eqv a b → Eqv (lPhi K a) (lPhi K b) := fun h => lPhi_respects K h
  have hq1 : R.Le (R.ofQ q) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const q)
      (e2 := .add (.const q) (.const 0))
      fun _ => by dsimp only [RE.ev]; pring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg m))) hq)
  have hv1 : R.Le (n1 v) (R.ofQ (qn 1)) := R.le_trans hv (R.le_trans hq1 lq_one_le)
  have hre := line_reG hD hFe hv1
  have him := line_imG hD hFe hv1
  have hB0 : Q.Le 0 (qn (2 * eB (m + 1)) * qpw q (K + 1)) := Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _)
  have hG : ∀ z, R.Le (R.abs z) (R.ofQ (qn 1)) → R.Le (n1 (((-pow (ofR z * v) K) * cexp (-(lS K (ofR z * v)))) * v))
      (R.ofQ (qn (2 * eB (m + 1)) * qpw q (K + 1))) := fun z hz => by
    have hw : R.Le (n1 (ofR z * v)) (R.ofQ q) :=
      R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_of_le_of_eqv (rmul_le2 hz hv (R.ofQ_le (Q.ofNat_nonneg _))
        (n1_nonneg _)) (RE.eqv [] (e1 := .mul (.const (qn 1)) (.const q)) (e2 := .const q) fun v => zzdlog_re11 q))
    have h1 : R.Le (n1 (ofR z * v) + R.ofQ (invSucc m)) (R.ofQ 1) := R.le_trans (R.add_le_add hw (R.le_refl _)) hq
    have hP : R.Le (n1 (-pow (ofR z * v) K)) (R.ofQ (qpw q K)) :=
      R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_pow_le_pw _ K) (lp_pw_le_qpw (n1_nonneg _) hw hq0 K))
    have hE : R.Le (n1 (cexp (-(lS K (ofR z * v))))) (R.ofQ (qn (2 * eB (m + 1)))) :=
      norm_exp_ball (R.le_of_eqv_of_le (n1_neg _) (lS_bd h1 K))
    refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (n1_mul_le _ _)
      (rmul_le2 hP hE (R.le_trans (n1_nonneg _) hP) (n1_nonneg _))) hv
      (R.le_trans (n1_nonneg _) (R.le_trans (n1_mul_le _ _) (rmul_le2 hP hE (R.le_trans (n1_nonneg _) hP)
        (n1_nonneg _)))) (n1_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (qpw q K)) (.const (qn (2 * eB (m + 1))))) (.const q))
      (e2 := .const (qn (2 * eB (m + 1)) * qpw q (K + 1))) fun v => zzdlog_re12 q K m
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) := R.abs_zero_le 1
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by unfold Q.Le; decide)
  have mre := R.mean_value_le hre (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).1) (fun z hz => R.le_trans (abs_re_le _) (hG z hz)) hB0 (Nat.le_refl 1) h0 h1
  have mim := R.mean_value_le him (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).2) (fun z hz => R.le_trans (abs_im_le _) (hG z hz)) hB0 (Nat.le_refl 1) h0 h1
  have ha : R.Eqv (R.abs (R.ofQ 1 + -R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.abs_respects (RE.eqvQ [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) (by decide +kernel))) (R.abs_of_nonneg' (R.ofQ_le (by unfold Q.Le; decide)))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (hFe (eqv_symm (one_mul_eqv' v)))
    (neg_respects (eqv_symm (eqv_trans (hFe (zero_mul_eqv v)) (lPhi_zero K)))))) ?_
  refine R.le_trans (R.add_le_add mre mim) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) ha)
    (R.mul_respects (R.eqv_refl _) ha)) ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (2 * eB (m + 1)) * qpw q (K + 1))) (.const 1))
      (.mul (.const (qn (2 * eB (m + 1)) * qpw q (K + 1))) (.const 1)))
    (e2 := .const (qn (2 * eB (m + 1)) * qpw q (K + 1) + qn (2 * eB (m + 1)) * qpw q (K + 1))) fun v => zzdlog_re13 q K m

end C

end TDLean.PureReal
