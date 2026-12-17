/-
  TDLean.Constructive.CxLogPoly -- **`log(1 − v)` as an explicit polynomial**, toward Borel–Carathéodory.

  With `S_K(v) = −Σ_{k=1}^{K} vᵏ/k` (`Cx.lS`), `Φ_K(v) = (1 − v) e^{−S_K(v)}` has the derivative
  `Φ_K'(v) = −v^K e^{−S_K(v)}` (`Cx.lPhi_hasD`, from the product, chain and power rules), so the mean value
  inequality along `t ↦ tv` gives, for `‖v‖ ≤ q` and `q + 1/(m+1) ≤ 1`,
  **`‖(1 − v) e^{−S_K(v)} − 1‖ ≤ 4·eB(m+1)·q^{K+1}`** (`Cx.lPhi_err`, `eB B` a bound for `e^B`): `S_K(v)` is `log(1 − v)` up to
  an error that is geometric in `K`, with no complex logarithm and no infinite series.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJensenCount
import TDLean.Constructive.CxEMMonic
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lp_mul (a P z : Cx) : Eqv ((a * P) * z + (P * z) * ofR (R.ofQ 1)) ((a + ofR (R.ofQ 1)) * (P * z)) :=
  ⟨RE.eqv [a.re, a.im, P.re, P.im, z.re, z.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.const 1)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.const 0))))))
    (e2 := (.add (.mul (.add (.var 0) (.const 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.add (.var 1) (.const 0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [a.re, a.im, P.re, P.im, z.re, z.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.const 0)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.const 1)))))
    (e2 := (.add (.mul (.add (.var 0) (.const 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.add (.var 1) (.const 0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_neg (c P : Cx) : Eqv (-c * P) (-(c * P)) :=
  ⟨RE.eqv [c.re, c.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [c.re, c.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_negm (c d P : Cx) : Eqv (-c * (d * P)) (-((c * d) * P)) :=
  ⟨RE.eqv [c.re, c.im, d.re, d.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [c.re, c.im, d.re, d.im, P.re, P.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_ph1 (m E A X : Cx) : Eqv (m * E + A * (E * X)) (E * (m + A * X)) :=
  ⟨RE.eqv [m.re, m.im, E.re, E.im, A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 3) (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [m.re, m.im, E.re, E.im, A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 3) (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_ph2 (P : Cx) : Eqv (-ofR (R.ofQ 1) + (ofR (R.ofQ 1) + -P)) (-P) :=
  ⟨RE.eqv [P.re, P.im]
    (e1 := (.add (.neg (.const 1)) (.add (.const 1) (.neg (.var 0)))))
    (e2 := (.neg (.var 0))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [P.re, P.im]
    (e1 := (.add (.neg (.const 0)) (.add (.const 0) (.neg (.var 1)))))
    (e2 := (.neg (.var 1))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_geo1 (w L P : Cx) : Eqv ((ofR (R.ofQ 1) + -w) * -(L + -P)) ((ofR (R.ofQ 1) + -w) * -L + (P + -(P * w))) :=
  ⟨RE.eqv [w.re, w.im, L.re, L.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 3) (.neg (.var 5))))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 2))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 3))))) (.add (.var 4) (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [w.re, w.im, L.re, L.im, P.re, P.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.add (.var 3) (.neg (.var 5))))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 4)))))))
    (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.var 3))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.var 2)))) (.add (.var 5) (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_geo2 (P w : Cx) : Eqv ((ofR (R.ofQ 1) + -P) + (P + -(P * w))) (ofR (R.ofQ 1) + -(P * w)) :=
  ⟨RE.eqv [P.re, P.im, w.re, w.im]
    (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))))
    (e2 := (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [P.re, P.im, w.re, w.im]
    (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_geo0 (w : Cx) : Eqv ((ofR (R.ofQ 1) + -w) * -ofR (R.ofQ 0)) (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) :=
  ⟨RE.eqv [w.re, w.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.const 0))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.const 0))))))
    (e2 := (.add (.const 1) (.neg (.const 1)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [w.re, w.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.var 0))) (.neg (.const 0))) (.mul (.add (.const 0) (.neg (.var 1))) (.neg (.const 0)))))
    (e2 := (.add (.const 0) (.neg (.const 0)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_z0 (L c P : Cx) : Eqv (L + -(c * (P * ofR (R.ofQ 0)))) L :=
  ⟨RE.eqv [L.re, L.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))))))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [L.re, L.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.var 1) (.neg (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))))))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_f0 (E : Cx) : Eqv ((ofR (R.ofQ 1) + -ofR (R.ofQ 0)) * E) E :=
  ⟨RE.eqv [E.re, E.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.const 0))) (.var 0)) (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.var 1)))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [E.re, E.im]
    (e1 := (.add (.mul (.add (.const 1) (.neg (.const 0))) (.var 1)) (.mul (.add (.const 0) (.neg (.const 0))) (.var 0))))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_negone (L : Cx) : Eqv (-ofR (R.ofQ 1) * L) (-L) :=
  ⟨RE.eqv [L.re, L.im]
    (e1 := (.add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))))
    (e2 := (.neg (.var 0))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [L.re, L.im]
    (e1 := (.add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var 0))))
    (e2 := (.neg (.var 1))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_cnst (w : Cx) : Eqv (ofR (R.ofQ 0) + -ofR (R.ofQ 1) * ofR (R.ofQ 1)) (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.const 0) (.add (.mul (.neg (.const 1)) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))))
    (e2 := (.neg (.const 1))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.const 0) (.add (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.const 1)))))
    (e2 := (.neg (.const 0))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem lp_re (G c : Cx) (h : R) : R.Eqv (-((G * (ofR h * c)).re)) (-((G * c).re * h)) :=
  RE.eqv [G.re, G.im, h, c.re, c.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))))))))
    (e2 := (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 4)))) (.var 2)))) fun v => by first | qr2 | qrh2 | qringc
theorem lp_im (G c : Cx) (h : R) : R.Eqv (-((G * (ofR h * c)).im)) (-((G * c).im * h)) :=
  RE.eqv [G.re, G.im, h, c.re, c.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))))
    (e2 := (.neg (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.var 2)))) fun v => by first | qr2 | qrh2 | qringc

/-- The closed ball of radius `2`. -/
abbrev D2 (z : Cx) : Prop := R.Le (norm z) (R.ofQ (mq 2))

theorem lq_mul_eqv (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem mq_add_eqv (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem lq_one_le : R.Le (R.ofQ 1) (R.ofQ (mq 1)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)

theorem pow_D2 {z : Cx} (hz : D2 z) : ∀ n, R.Le (norm (pow z n)) (R.ofQ (mq (2 ^ n)))
  | 0 => R.le_of_eqv_of_le norm_ofR_one lq_one_le
  | n + 1 => R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (pow_D2 hz n) hz
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (by rw [Nat.pow_succ]; exact lq_mul_eqv _ _))

theorem ofR_mq_succ (n : Nat) :
    Eqv (ofR (R.ofQ (mq (n + 1))) + ofR (R.ofQ 1)) (ofR (R.ofQ (mq (n + 2)))) :=
  ⟨R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))),
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc⟩

theorem one_mq1_eqv : Eqv (ofR (R.ofQ 1)) (ofR (R.ofQ (mq 1)) * ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const (mq 1)) (.const 1)) (.neg (.mul (.const 0) (.const 0))))
      fun v => by first | qr2 | qrh2 | qringc,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.const 1)))
      fun v => by first | qr2 | qrh2 | qringc⟩

/-- **The power rule** on the ball of radius `2`. -/
theorem pow_hasD : ∀ n, ∃ ω, HasDerivOnD D2 (fun z _ => pow z (n + 1))
    (fun z _ => ofR (R.ofQ (mq (n + 1))) * pow z n) ω
  | 0 => ⟨_, hasDerivOnD_congrG (hasDerivOnD_congr (id_hasDerivOnD D2)
      (fun z _ => eqv_symm (one_mul_eqv' z))) (fun _ _ => one_mq1_eqv)⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := pow_hasD n
    refine ⟨_, hasDerivOnD_congrG (mulD (BF := 2 ^ (n + 1)) (BF' := (n + 1) * 2 ^ n) (BG := 2) (BG' := 1)
      h (id_hasDerivOnD D2) (fun z hz => pow_D2 hz (n + 1)) (fun z hz => ?_) (fun z hz => hz)
      (fun _ _ => R.le_of_eqv_of_le norm_ofR_one lq_one_le)) (fun z _ => ?_)⟩
    · exact R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_ofQ_le (n + 1)) (pow_D2 hz n)
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (lq_mul_eqv _ _))
    · exact eqv_trans (lp_mul _ _ _) (mul_respects (ofR_mq_succ n) (eqv_refl _))

/-- **`S_K(w) = −Σ_{k=1}^{K} wᵏ/k`**. -/
def lS : Nat → Cx → Cx
  | 0, _ => ofR (R.ofQ 0)
  | K + 1, w => lS K w + -(ofR (R.ofQ (invSucc K)) * pow w (K + 1))

/-- **`S_K'(w) = −Σ_{k<K} wᵏ`**. -/
def lSd : Nat → Cx → Cx
  | 0, _ => ofR (R.ofQ 0)
  | K + 1, w => lSd K w + -pow w K

theorem norm_neg_invSucc_le (K : Nat) : R.Le (norm (-ofR (R.ofQ (invSucc K)))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_invSucc_le K) lq_one_le)

theorem norm_neg_one_le : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) norm_ofR_one) lq_one_le

theorem lS_hasD : ∀ K, ∃ ω, HasDerivOnD D2 (fun z _ => lS K z) (fun z _ => lSd K z) ω
  | 0 => ⟨_, const_hasDerivOnD D2 _⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := lS_hasD K
    obtain ⟨ω2, h2⟩ := pow_hasD K
    have h3 := cmulD h2 (-ofR (R.ofQ (invSucc K))) (norm_neg_invSucc_le K)
    exact ⟨_, addD h1 (hasDerivOnD_congrG (hasDerivOnD_congr h3 (fun z _ => lp_neg _ _))
      (fun z _ => eqv_trans (lp_negm _ _ _) (neg_respects (eqv_trans (mul_respects (eta_k K) (eqv_refl _))
        (one_mul_eqv' _)))))⟩

theorem lq_zero_le (B : Nat) : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq B)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg _))

theorem two_pow_add (n : Nat) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega

theorem lS_D2 {z : Cx} (hz : D2 z) : ∀ K, R.Le (norm (lS K z)) (R.ofQ (mq (2 ^ (K + 1))))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (lS_D2 hz K)
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
        (norm_invSucc_le K) (pow_D2 hz (K + 1)) (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
          (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (2 ^ (K + 1))))) (e2 := .const (mq (2 ^ (K + 1))))
            fun v => by first | qr2 | qrh2 | qringc)))))
      (R.eqv_trans (mq_add_eqv _ _) (R.ofQ_eqv (by rw [two_pow_add]; exact Q.eqv_refl _))))

theorem lSd_D2 {z : Cx} (hz : D2 z) : ∀ K, R.Le (norm (lSd K z)) (R.ofQ (mq (2 ^ K)))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (lSd_D2 hz K)
      (R.le_of_eqv_of_le (norm_neg _) (pow_D2 hz K)))
      (R.eqv_trans (mq_add_eqv _ _) (R.ofQ_eqv (by rw [two_pow_add]; exact Q.eqv_refl _))))

/-- `(1 − w) · (−S_K'(w)) = 1 − w^K`. -/
theorem lS_geo (z : Cx) : ∀ K, Eqv ((ofR (R.ofQ 1) + -z) * -(lSd K z)) (ofR (R.ofQ 1) + -pow z K)
  | 0 => lp_geo0 z
  | K + 1 => eqv_trans (lp_geo1 z _ _) (eqv_trans (add_respects (lS_geo z K) (eqv_refl _)) (lp_geo2 _ _))

/-- **`Φ_K(w) = (1 − w) e^{−S_K(w)}`**. -/
def lPhi (K : Nat) (w : Cx) : Cx := (ofR (R.ofQ 1) + -w) * exp (-(lS K w))

theorem lPhi_hasD (K : Nat) : ∃ ω, HasDerivOnD D2 (fun z _ => lPhi K z)
    (fun z _ => (-pow z K) * exp (-(lS K z))) ω := by
  obtain ⟨ωS, hS⟩ := lS_hasD K
  have hA := hasDerivOnD_congrG (hasDerivOnD_congr (addD (const_hasDerivOnD D2 (ofR (R.ofQ 1)))
    (cmulD (id_hasDerivOnD D2) (-ofR (R.ofQ 1)) norm_neg_one_le))
    (fun z _ => add_respects (eqv_refl _) (lp_negone z))) (fun z _ => lp_cnst z)
  have hK := hasDerivOnD_congrG (hasDerivOnD_congr (cmulD hS (-ofR (R.ofQ 1)) norm_neg_one_le)
    (fun z _ => lp_negone _)) (fun z _ => lp_negone _)
  have hE := compD (E := fun y => R.Le (norm y) (R.ofQ (mq (2 ^ (K + 1)))))
    (fun h hy => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) hy)
    (exp_hasDerivOnD (2 ^ (K + 1))) (fun h => exp_respects h) hK
    (fun z hz => R.le_of_eqv_of_le (norm_neg _) (lS_D2 hz K)) (B := 2 * eB (2 ^ (K + 1)) + 2 ^ K)
    (fun z hz => R.le_mq_up (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_D2 hz K))) (Nat.le_add_right _ _))
    (fun z hz => R.le_mq_up (R.le_of_eqv_of_le (norm_neg _) (lSd_D2 hz K)) (Nat.le_add_left _ _))
  refine ⟨_, hasDerivOnD_congrG (mulD (BF := 3) (BF' := 1) (BG := 2 * eB (2 ^ (K + 1)))
    (BG' := 2 * eB (2 ^ (K + 1)) * 2 ^ K) hA hE (fun z hz => ?_) (fun _ _ => norm_neg_one_le)
    (fun z hz => norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_D2 hz K))) (fun z hz => ?_)) (fun z _ => ?_)⟩
  · exact R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.le_of_eqv_of_le norm_ofR_one lq_one_le)
      (R.le_of_eqv_of_le (norm_neg _) hz)) (mq_add_eqv 1 2))
  · exact R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
      (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_D2 hz K))) (R.le_of_eqv_of_le (norm_neg _) (lSd_D2 hz K))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (lq_mul_eqv _ _))
  · exact eqv_trans (lp_ph1 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
      (add_respects (eqv_refl _) (lS_geo z K)) (lp_ph2 _))) (mul_comm _ _))

theorem lS_respects : ∀ K {a b : Cx}, Eqv a b → Eqv (lS K a) (lS K b)
  | 0, _, _, _ => eqv_refl _
  | K + 1, _, _, h => add_respects (lS_respects K h) (neg_respects (mul_respects (eqv_refl _) (pow_respects h _)))

theorem lPhi_respects (K : Nat) {a b : Cx} (h : Eqv a b) : Eqv (lPhi K a) (lPhi K b) :=
  mul_respects (add_respects (eqv_refl _) (neg_respects h)) (exp_respects (neg_respects (lS_respects K h)))

theorem lS_zero : ∀ K, Eqv (lS K (ofR (R.ofQ 0))) (ofR (R.ofQ 0))
  | 0 => eqv_refl _
  | K + 1 => eqv_trans (lp_z0 _ _ _) (lS_zero K)

theorem lp_nz : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc,
    RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc⟩

theorem lPhi_zero (K : Nat) : Eqv (lPhi K (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (eqv_trans (neg_respects (lS_zero K)) lp_nz))
    exp_zero)) (lp_f0 _)

theorem hasDerivOn_of_D2 {F G : Cx → Cx} {ω : Nat → Nat}
    (h : HasDerivOnD D2 (fun z _ => F z) (fun z _ => G z) ω) : HasDerivOn F G 1 ω :=
  fun k z h' hz hh hs => h k z h' (R.le_trans hz (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    (R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hz hh) (mq_add_eqv 1 1))) hs

/-- The remainder of `F` along the line `t ↦ t c`. -/
theorem along {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) (k : Nat) (x h : R)
    (hx : R.Le (R.abs x) (R.ofQ (mq 1))) (hh : R.Le (R.abs h) (R.ofQ (mq 1)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (M * (ω (M * (k + 1)) + 1))))) :
    R.Le (norm (F (ofR (x + h) * c) + -F (ofR x * c) + -(G (ofR x * c) * (ofR h * c))))
      (R.ofQ (invSucc k) * R.abs h) := by
  have hz := norm_ofR_le_one hx hc
  have hw := norm_ofR_le_one hh hc
  have hws : R.Le (norm (ofR h * c)) (R.ofQ (invSucc (ω (M * (k + 1))))) :=
    R.le_trans (norm_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq M))
        (.const (invSucc (M * (ω (M * (k + 1)) + 1)))))
        (e2 := .const (ofInt (M : Int) * invSucc (M * (ω (M * (k + 1)) + 1)))) fun _ =>
          Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have D := hD (M * (k + 1)) _ _ hz hw hws
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hF (ofR_add_mul x h c))
    (eqv_refl _)) (eqv_refl _))) (R.le_trans D (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
      (norm_ofR_mul_le hc)) ?_))
  have ha := R.abs_nonneg h
  generalize R.abs h = η at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (invSucc (M * (k + 1))))
    (.mul (.const (mq M)) (.var 0))) (e2 := .mul (.const (ofInt (M : Int) * invSucc (M * (k + 1))))
      (.var 0)) fun v => by qring)) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le
        (Nat.le_succ _))) ha)

theorem line_reG {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) :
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

theorem line_imG {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F G M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) :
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
theorem lS_small {w : Cx} {m : Nat} (h1 : R.Le (norm w + R.ofQ (invSucc m)) (R.ofQ 1)) : ∀ K,
    R.Le (R.ofQ (invSucc m) * norm (lS K w)) (norm w + -R.pw (norm w) (K + 1))
  | 0 => R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))))
      (R.le_of_eqv (RE.eqv [norm w] (e1 := .mul (.const (invSucc m)) (.const 0))
        (e2 := .add (.var 0) (.neg (.mul (.const 1) (.var 0)))) fun v => by qringc))
  | K + 1 => by
    have r0 := norm_nonneg w
    have P0 := R.pw_nonneg r0 (K + 1)
    have hc : R.Le (norm (ofR (R.ofQ (invSucc K)) * pow w (K + 1))) (R.pw (norm w) (K + 1)) :=
      R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_invSucc_le K) (norm_pow_le_pw w (K + 1))
        (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
        (RE.eqv [R.pw (norm w) (K + 1)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
    have hA : R.Le (norm (lS (K + 1) w)) (norm (lS K w) + R.pw (norm w) (K + 1)) :=
      R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) hc))
    have H : R.Le (R.pw (norm w) (K + 1) * (norm w + R.ofQ (invSucc m))) (R.pw (norm w) (K + 1) * R.ofQ 1) :=
      R.mul_le_mul_left' P0 h1
    have ih := lS_small h1 K
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg m)) hA) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (lS K w), R.pw (norm w) (K + 1)]
      (e1 := .mul (.const (invSucc m)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const (invSucc m)) (.var 0)) (.mul (.const (invSucc m)) (.var 1))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add ih (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm w, R.pw (norm w) (K + 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc m)) (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0))))
        (.mul (.var 1) (.add (.var 0) (.const (invSucc m))))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) H) (R.le_of_eqv ?_)
    exact RE.eqv [norm w, R.pw (norm w) (K + 1)]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0)))) (.mul (.var 1) (.const 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 0)))) fun v => by qringc

theorem lS_bd {w : Cx} {m : Nat} (h1 : R.Le (norm w + R.ofQ (invSucc m)) (R.ofQ 1)) (K : Nat) :
    R.Le (norm (lS K w)) (R.ofQ (mq (m + 1))) := by
  have hs := lS_small h1 K
  have hw1 : R.Le (norm w + -R.pw (norm w) (K + 1)) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.pw_nonneg (norm_nonneg w) (K + 1))))
      (R.le_of_eqv (RE.eqv [norm w] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg m))) h1)
  refine R.le_of_eqv_of_le (RE.eqv [norm (lS K w)] (e1 := .var 0)
    (e2 := .mul (.const (mq (m + 1))) (.mul (.const (invSucc m)) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hs hw1)) (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const 1)) (e2 := .const (mq (m + 1))) fun v => by
        first | qr2 | qrh2 | qringc)))

/-- **`log(1 − v)` as a polynomial**: `‖(1 − v) e^{−S_K(v)} − 1‖ ≤ 2·2e^{m+1}-bound·q^{K+1}`
  for `‖v‖ ≤ q`, `q + 1/(m+1) ≤ 1`. -/
theorem lPhi_err {v : Cx} {q : Q} {m : Nat} (hq0 : Q.Le 0 q) (hq : R.Le (R.ofQ q + R.ofQ (invSucc m)) (R.ofQ 1))
    (hv : R.Le (norm v) (R.ofQ q)) (K : Nat) :
    R.Le (norm (lPhi K v + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * eB (m + 1)) * qpw q (K + 1) + mq (2 * eB (m + 1)) * qpw q (K + 1))) := by
  obtain ⟨ω, hD2⟩ := lPhi_hasD K
  have hD := hasDerivOn_of_D2 hD2
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (lPhi K a) (lPhi K b) := fun h => lPhi_respects K h
  have hq1 : R.Le (R.ofQ q) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const q) (.const 0)) fun v => by
      first | qr2 | qrh2 | qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg m))) hq)
  have hv1 : R.Le (norm v) (R.ofQ (mq 1)) := R.le_trans hv (R.le_trans hq1 lq_one_le)
  have hre := line_reG hD hFe hv1
  have him := line_imG hD hFe hv1
  have hB0 : Q.Le 0 (mq (2 * eB (m + 1)) * qpw q (K + 1)) := Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)
  have hG : ∀ z, R.Le (R.abs z) (R.ofQ (mq 1)) → R.Le (norm (((-pow (ofR z * v) K) * exp (-(lS K (ofR z * v)))) * v))
      (R.ofQ (mq (2 * eB (m + 1)) * qpw q (K + 1))) := fun z hz => by
    have hw : R.Le (norm (ofR z * v)) (R.ofQ q) :=
      R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_of_le_of_eqv (rmul_le2 hz hv (R.ofQ_le (ofInt_nonneg _))
        (norm_nonneg _)) (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const q)) (e2 := .const q) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring)))
    have h1 : R.Le (norm (ofR z * v) + R.ofQ (invSucc m)) (R.ofQ 1) := R.le_trans (R.add_le_add hw (R.le_refl _)) hq
    have hP : R.Le (norm (-pow (ofR z * v) K)) (R.ofQ (qpw q K)) :=
      R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_pow_le_pw _ K) (R.pw_le_qpw (norm_nonneg _) hw hq0 K))
    have hE : R.Le (norm (exp (-(lS K (ofR z * v))))) (R.ofQ (mq (2 * eB (m + 1)))) :=
      norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_bd h1 K))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hP hE (R.le_trans (norm_nonneg _) hP) (norm_nonneg _))) hv
      (R.le_trans (norm_nonneg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hP hE (R.le_trans (norm_nonneg _) hP)
        (norm_nonneg _)))) (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (qpw q K)) (.const (mq (2 * eB (m + 1))))) (.const q))
      (e2 := .const (mq (2 * eB (m + 1)) * qpw q (K + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, qpw]; first | iring | (push_cast; iring)
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.abs_zero_le 1
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le (by unfold Q.Le; decide)
  have mre := R.mean_value_le hre (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).1) (fun z hz => R.le_trans (abs_re_le _) (hG z hz)) hB0 (Nat.le_refl 1) h0 h1
  have mim := R.mean_value_le him (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).2) (fun z hz => R.le_trans (abs_im_le _) (hG z hz)) hB0 (Nat.le_refl 1) h0 h1
  have ha : R.Eqv (R.abs (R.ofQ 1 + -R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by
      first | qr2 | qrh2 | qringc)) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (hFe (eqv_symm (one_mul_eqv' v)))
    (neg_respects (eqv_symm (eqv_trans (hFe (zero_mul_eqv v)) (lPhi_zero K)))))) ?_
  refine R.le_trans (R.add_le_add mre mim) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) ha)
    (R.mul_respects (R.eqv_refl _) ha)) ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (2 * eB (m + 1)) * qpw q (K + 1))) (.const 1))
      (.mul (.const (mq (2 * eB (m + 1)) * qpw q (K + 1))) (.const 1)))
    (e2 := .const (mq (2 * eB (m + 1)) * qpw q (K + 1) + mq (2 * eB (m + 1)) * qpw q (K + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
