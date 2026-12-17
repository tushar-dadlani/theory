/-
  TDLean.Constructive.CxGamma -- **the Gamma function**, `Γ(s) = ∫_ℝ e^{su − e^u} du`.

  The integral over `ℝ` is a series of unit integrals: `Γ(s) = Σ_{n≥0} ∫_n^{n+1} + Σ_{n≥0}
  ∫_{−n−1}^{−n}` (`Cx.gR`, `Cx.gL`). Here: `|e^a − e^b| ≤ |e^b| |a − b| (1 + W e^W)`
  (`Cx.exp_sub_le`), the integrand `g_s(u) = e^{su − e^u}` is Lipschitz on `[−A, A]`
  (`Cx.gu_lip`), so the unit integrands have explicit moduli (`Cx.phiR_uc`, `Cx.phiL_uc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTermwise
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ex_alg (B W : Cx) : Eqv (B * W + -B) (B * (W + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [B.re, B.im, W.re, W.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add
      (.var 3) (.neg (.const 0)))))))
    fun v => by qringc,
  RE.eqv [B.re, B.im, W.re, W.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 2)
      (.neg (.const 1))))))
    fun v => by qringc⟩

theorem ab_alg (a b : Cx) : Eqv a (b + (a + -b)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.var 0))
    (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.var 1))
    (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
    fun v => by qring⟩

theorem w1_alg (E w : Cx) : Eqv (E + -ofR (R.ofQ 1)) ((E + -(ofR (R.ofQ 1) + w)) + w) :=
  ⟨RE.eqv [E.re, E.im, w.re, w.im]
    (e1 := (.add (.var 0) (.neg (.const 1))))
    (e2 := (.add (.add (.var 0) (.neg (.add (.const 1) (.var 2)))) (.var 2)))
    fun v => by qringc,
  RE.eqv [E.re, E.im, w.re, w.im]
    (e1 := (.add (.var 1) (.neg (.const 0))))
    (e2 := (.add (.add (.var 1) (.neg (.add (.const 0) (.var 3)))) (.var 3)))
    fun v => by qringc⟩

/-- **`|e^a − e^b| ≤ |e^b| (1 + W e^W) |a − b|`** for `|a − b| ≤ W`. -/
theorem exp_sub_le (a b : Cx) {W : Nat} (hw : R.Le (norm (a + -b)) (R.ofQ (mq W))) :
    R.Le (norm (exp a + -exp b))
      (norm (exp b) * (R.ofQ (mq (1 + W * eB W)) * norm (a + -b))) := by
  have hn := norm_nonneg (a + -b)
  have ea : Eqv (exp a) (exp b * exp (a + -b)) :=
    eqv_trans (exp_respects (ab_alg a b)) (exp_add _ _)
  have hE : R.Le (R.exp (norm (a + -b))) (R.ofQ (mq (eB W))) :=
    R.le_trans (R.exp_mono hw) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
  have h1 : R.Le (norm (exp (a + -b) + -ofR (R.ofQ 1)))
      (R.ofQ (mq (1 + W * eB W)) * norm (a + -b)) := by
    refine R.le_of_eqv_of_le (norm_respects (w1_alg _ (a + -b))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (exp_rem_sharp _) (R.le_refl _)) ?_))
    have h2 : R.Le (norm (a + -b) * norm (a + -b) * R.exp (norm (a + -b)))
        (norm (a + -b) * (R.ofQ (mq W) * R.ofQ (mq (eB W)))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [norm (a + -b), R.exp (norm (a + -b))]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
        (e2 := .mul (.var 0) (.mul (.var 0) (.var 1))) fun v => by qring))
        (R.mul_le_mul_left' hn (rmul_le2 hw hE (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [norm (a + -b)] (e1 := .add (.mul (.var 0) (.mul (.const (mq W))
      (.const (mq (eB W))))) (.var 0)) (e2 := .mul (.const (mq (1 + W * eB W))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize eB W = E; unfold Q.Eqv; simp only
          [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects ea (eqv_refl _))
    (ex_alg _ _))) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) h1))

/-! ## The integrand `g_s(u) = e^{su − e^u}` -/

/-- **The integrand** `g_s(u) = e^{su − e^u}` (`= t^{s} e^{−t}` with `t = e^u`). -/
abbrev gu (s : Cx) (u : R) : Cx := exp (s * ofR u + -ofR (R.exp u))

theorem dif_alg (s x y ex ey : Cx) :
    Eqv (s * x + -ex + -(s * y + -ey)) (s * (x + -y) + -(ex + -ey)) :=
  ⟨RE.eqv [s.re, s.im, x.re, x.im, y.re, y.im, ex.re, ex.im, ey.re, ey.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      6))) (.neg (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.var
      8))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add
      (.var 3) (.neg (.var 5)))))) (.neg (.add (.var 6) (.neg (.var 8))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, x.re, x.im, y.re, y.im, ex.re, ex.im, ey.re, ey.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 7)))
      (.neg (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.var 9))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var
      2) (.neg (.var 4))))) (.neg (.add (.var 7) (.neg (.var 9))))))
    fun v => by qring⟩

/-- The Lipschitz constant of `e^x` on `[−A, A]` for steps `≤ 1`, plus `S`. -/
abbrev gW (S A : Nat) : Nat := S + 2 * eB A * (1 + 1 * eB 1)

/-- **The Lipschitz constant of `g_s`** on `[−A, A]`, `‖s‖ ≤ S`. -/
abbrev Lg (S A : Nat) : Nat := 2 * eB (S * A + eB A) * ((1 + gW S A * eB (gW S A)) * gW S A)

theorem rexp_le_eB {A : Nat} {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq A))) :
    R.Le (norm (ofR (R.exp y))) (R.ofQ (mq (eB A))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' _) hy)) (R.le_trans (R.le_abs_self' _)
      (R.abs_le_bound _))))

/-- **`g_s` is Lipschitz** on `[−A, A]`. -/
theorem gu_lip {s : Cx} {S A : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq A)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (mq 1))) :
    R.Le (norm (gu s x + -gu s y)) (R.ofQ (mq (Lg S A)) * R.abs (x + -y)) := by
  have hd := R.abs_nonneg (x + -y)
  have hxy' : R.Le (norm (ofR x + -ofR y)) (R.abs (x + -y)) := norm_ofR_sub x y
  -- `|e^x − e^y| ≤ 2 e^A (1 + e) |x − y|`
  have hey : R.Le (norm (exp (ofR y))) (R.ofQ (mq (2 * eB A))) :=
    norm_exp_ball (R.le_of_eqv_of_le (norm_ofR _) hy)
  have hE : R.Le (norm (ofR (R.exp x) + -ofR (R.exp y)))
      (R.ofQ (mq (2 * eB A * (1 + 1 * eB 1))) * R.abs (x + -y)) := by
    have e := exp_sub_le (ofR x) (ofR y) (W := 1) (R.le_trans hxy' hxy)
    refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (exp_ofR x))
      (neg_respects (eqv_symm (exp_ofR y))))) (R.le_trans e (R.le_trans (rmul_le2 hey
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy') (R.ofQ_le (ofInt_nonneg _))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq (2 * eB A)))
      (.mul (.const (mq (1 + 1 * eB 1))) (.var 0)))
      (e2 := .mul (.const (mq (2 * eB A * (1 + 1 * eB 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = z; generalize eB A = E; generalize eB 1 = F
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
  -- `|w| ≤ W |x − y| ≤ W`
  have hw : R.Le (norm (s * ofR x + -ofR (R.exp x) + -(s * ofR y + -ofR (R.exp y))))
      (R.ofQ (mq (gW S A)) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (norm_respects (dif_alg _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (rmul_le2 hS hxy'
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv_of_le (norm_neg _) hE))
        (R.le_of_eqv ?_)))
    exact RE.eqv [R.abs (x + -y)] (e1 := .add (.mul (.const (mq S)) (.var 0))
      (.mul (.const (mq (2 * eB A * (1 + 1 * eB 1)))) (.var 0)))
      (e2 := .mul (.const (mq (gW S A))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = z; unfold gW; generalize eB A = E
        generalize eB 1 = F; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring)
  have hw1 : R.Le (norm (s * ofR x + -ofR (R.exp x) + -(s * ofR y + -ofR (R.exp y))))
      (R.ofQ (mq (gW S A))) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (gW S A))) (.const (mq 1)))
        (e2 := .const (mq (gW S A))) fun v => by
          simp only [RE.ev]; generalize gW S A = G; unfold Q.Eqv; simp only [mul_num, mul_den,
            mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))
  have hg : R.Le (norm (gu s y)) (R.ofQ (mq (2 * eB (S * A + eB A)))) :=
    norm_exp_ball (bd_add (bd_mul hS (R.le_of_eqv_of_le (norm_ofR _) hy))
      (bd_neg (rexp_le_eB hy)))
  have e := exp_sub_le _ _ hw1
  refine R.le_trans e (R.le_trans (rmul_le2 hg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    hw) (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
    (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq (2 * eB (S * A + eB A))))
    (.mul (.const (mq (1 + gW S A * eB (gW S A)))) (.mul (.const (mq (gW S A))) (.var 0))))
    (e2 := .mul (.const (mq (Lg S A))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Lg; generalize eB (S * A + eB A) = E1
      generalize gW S A = G; generalize eB G = E2
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## The unit integrals -/

theorem clamp01_lo (τ : R) : R.Le (R.ofQ 0) (R.clampQ 0 1 τ) := R.clampQ_lo 0 1 τ
theorem clamp01_hi (τ : R) : R.Le (R.clampQ 0 1 τ) (R.ofQ 1) :=
  R.clampQ_hi (show Q.Le 0 1 by unfold Q.Le; decide) τ

/-- **Uniform continuity of `τ ↦ g_s(a + τ)`** on `[0, 1]`, with an explicit modulus. -/
theorem phi_uc (s : Cx) (a : R) {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq A))) :
    UCI (fun τ => gu s (a + R.clampQ 0 1 τ)) 1 (fun k => Lg (cxM s) A * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((a + R.clampQ 0 1 x) + -(a + R.clampQ 0 1 y)))
      (R.ofQ (invSucc (Lg (cxM s) A * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)))
      (R.le_trans (R.abs_clampQ_sub _ _ x y) h)
  have hc1 : R.Le (R.abs ((a + R.clampQ 0 1 x) + -(a + R.clampQ 0 1 y))) (R.ofQ (mq 1)) :=
    R.le_trans hc (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  refine R.le_trans (gu_lip (norm_le_cxM s) (ha x) (ha y) hc1) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hc) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (Lg (cxM s) A))) (.const (invSucc (Lg (cxM s) A * (k + 1)))))
      (e2 := .const (ofInt ((Lg (cxM s) A : Nat) : Int) * invSucc (Lg (cxM s) A * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem argR_abs (n : Nat) (τ : R) :
    R.Le (R.abs (R.ofQ (mq n) + R.clampQ 0 1 τ)) (R.ofQ (mq (n + 1))) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq n)) (.const 1)) (e2 := .const (mq (n + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
    (R.le_trans (R.neg_le_neg (R.add_le_add (R.ofQ_le (ofInt_nonneg n)) (clamp01_lo τ)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const 0) (.const 0)))
        (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))

theorem argL_abs (n : Nat) (τ : R) :
    R.Le (R.abs (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) (R.ofQ (mq (n + 1))) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_trans
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const (mq (n + 1)))) (.const 1))
      (e2 := .neg (.const (mq n))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))))
    (R.le_trans (R.neg_le_neg (R.add_le_add (R.le_refl _) (clamp01_lo τ))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.neg (.const (mq (n + 1)))) (.const 0))) (e2 := .const (mq (n + 1)))
      fun v => by qr2)))

/-- **`∫_n^{n+1} e^{su − e^u} du`.** -/
def gR (s : Cx) (n : Nat) : Cx :=
  intI (fun τ => gu s (R.ofQ (mq n) + R.clampQ 0 1 τ)) (phi_uc s _ (argR_abs n)) q_abs0 q_abs1

/-- **`∫_{−n−1}^{−n} e^{su − e^u} du`.** -/
def gL (s : Cx) (n : Nat) : Cx :=
  intI (fun τ => gu s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) (phi_uc s _ (argL_abs n))
    q_abs0 q_abs1

/-! ## Bounds: `e^{e^u} ≥ e^{mu}/m!` -/

theorem tm_fact : ∀ m, Q.Eqv (mq (fact m) * tm (mq 1) m) 1
  | 0 => by unfold Q.Eqv mq ofInt tm fact; decide
  | m + 1 => by
    refine Q.eqv_trans ?_ (tm_fact m)
    show Q.Eqv (mq ((m + 1) * fact m) * (tm (mq 1) m * mq 1 * invSucc m)) (mq (fact m) * tm (mq 1) m)
    generalize tm (mq 1) m = T; generalize fact m = F
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem term_le_exp {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ m,
    R.Le (R.ofQ (tm (mq 1) m) * R.pw x m) (R.exp x)
  | 0 => R.esum_le_exp hx 0
  | m + 1 => R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (tm (mq 1) (m + 1)) * R.pw x (m + 1)]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add
        (R.esum_nonneg hx m) (R.le_refl _))) (R.esum_le_exp hx (m + 1))

/-- **`x^m ≤ m! e^x`** for `x ≥ 0`. -/
theorem pw_le_fact_exp {x : R} (hx : R.Le (R.ofQ 0) x) (m : Nat) :
    R.Le (R.pw x m) (R.ofQ (mq (fact m)) * R.exp x) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.eqv_trans (R.mul_respects (R.ofQ_eqv
    (tm_fact m)) (R.eqv_refl _)) (RE.eqv [R.pw x m] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qr2))) (RE.eqv [R.pw x m]
        (e1 := .mul (.const (mq (fact m) * tm (mq 1) m)) (.var 0))
        (e2 := .mul (.const (mq (fact m))) (.mul (.const (tm (mq 1) m)) (.var 0))) fun v => by
          qr2))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (term_le_exp hx m))

theorem pw_exp (u : R) : ∀ m, R.Eqv (R.pw (R.exp u) m) (R.exp (R.ofQ (mq m) * u))
  | 0 => R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun v => by qr2)) R.exp_zero)
  | m + 1 => R.eqv_trans (R.mul_respects (pw_exp u m) (R.eqv_refl _)) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [u]
        (e1 := .add (.mul (.const (mq m)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (m + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den,
            mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- **`e^{σu − e^u} ≤ m! e^{(σ−m)u}`.** -/
theorem gexp_bound (σ u : R) (m : Nat) :
    R.Le (R.exp (σ * u + -R.exp u)) (R.ofQ (mq (fact m)) * R.exp ((σ + -R.ofQ (mq m)) * u)) := by
  have e1 : R.Eqv (R.exp (σ * u + -R.exp u))
      (R.exp ((σ + -R.ofQ (mq m)) * u) * (R.exp (R.ofQ (mq m) * u) * R.exp (-R.exp u))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [σ, u, R.exp u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const (mq m)))) (.var 1))
        (.add (.mul (.const (mq m)) (.var 1)) (.neg (.var 2)))) fun v => by qring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  have h2 : R.Le (R.exp (R.ofQ (mq m) * u) * R.exp (-R.exp u)) (R.ofQ (mq (fact m))) := by
    have hp := pw_le_fact_exp (R.exp_nonneg u) m
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.eqv_symm (pw_exp u m)))
      hp) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (R.exp u),
        R.exp (-R.exp u)] (e1 := .mul (.mul (.const (mq (fact m))) (.var 0)) (.var 1))
        (e2 := .mul (.const (mq (fact m))) (.mul (.var 0) (.var 1))) fun v => by qr2)
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv []
          (e1 := .mul (.const (mq (fact m))) (.const 1)) (e2 := .const (mq (fact m)))
          fun v => by qr2))))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h2)
    (R.le_of_eqv (R.mul_comm _ _)))

/-- `‖g_s(u)‖ ≤ 2 e^{σu − e^u}`. -/
theorem gu_norm (s : Cx) (u : R) :
    R.Le (norm (gu s u)) (R.ofQ (mq 2) * R.exp (s.re * u + -R.exp u)) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
    (R.exp_respects (RE.eqv [s.re, s.im, u, R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc))))

/-! ## Summability -/

theorem re_le_S {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le s.re (R.ofQ (mq S)) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le s) hS)

theorem two_rpow (n : Nat) :
    R.Eqv (R.exp (-(R.ofQ (mq 2) * R.lnat n))) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [] (e1 := .const (mq 2))
    (e2 := .add (.const 1) (.const (invSucc 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide) (R.eqv_refl _)))

theorem q10_eqv (C : R) : R.Eqv (C * R.ofQ (Q.abs (1 - 0)) + C * R.ofQ (Q.abs (1 - 0)))
    (R.ofQ (mq 2) * C) :=
  RE.eqv [C] (e1 := .add (.mul (.var 0) (.const (Q.abs (1 - 0))))
      (.mul (.var 0) (.const (Q.abs (1 - 0)))))
    (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, mq, ofInt, show (Q.abs (1 - 0)).num = 1 from rfl,
        show (Q.abs (1 - 0)).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The right half is summable**: `‖∫_n^{n+1}‖ ≤ 4 (S+2)! (n+1)^{−2}`. -/
theorem gR_bound {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    DBound (gR s) (4 * fact (S + 2)) 0 := by
  intro n
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fact (S + 2))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hr
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => ?_) (R.le_of_eqv (R.eqv_trans
    (q10_eqv _) (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (2 * fact (S + 2)))) (.var 0)))
      (e2 := .mul (.const (mq (4 * fact (S + 2)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize fact (S + 2) = F; unfold Q.Eqv
        simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))
  -- the pointwise bound at `u = n + τ`
  have hu0 : R.Le (R.ofQ (mq n)) (R.ofQ (mq n) + R.clampQ 0 1 τ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq n)) (e2 := .add (.const (mq n))
      (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (clamp01_lo τ))
  have hu : R.Le (R.ofQ 0) (R.ofQ (mq n) + R.clampQ 0 1 τ) :=
    R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu0
  have hσ : R.Le (s.re + -R.ofQ (mq (S + 2))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add (re_le_S hS) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.neg (.const (mq (S + 2))))) (e2 := .neg (.const (mq 2)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
        first | iring | (push_cast; iring)))
  have he : R.Le ((s.re + -R.ofQ (mq (S + 2))) * (R.ofQ (mq n) + R.clampQ 0 1 τ))
      (-(R.ofQ (mq 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg hσ hu) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (mq n) + R.clampQ 0 1 τ] (e1 := .mul (.neg (.const (mq 2))) (.var 0))
      (e2 := .neg (.mul (.const (mq 2)) (.var 0))) fun v => by qring)) (R.neg_le_neg
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.lnat_le_nat n) hu0))))
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (gexp_bound _ _ (S + 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono he) (R.le_of_eqv (two_rpow n)))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (fact (S + 2)))) (.var 0)))
    (e2 := .mul (.const (mq (2 * fact (S + 2)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize fact (S + 2) = F; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem inv_sq_rpow (n : Nat) :
    R.Eqv (R.ofQ (invSucc n * invSucc n)) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.eqv_symm (R.eqv_trans (R.eqv_symm (two_rpow n)) (R.eqv_trans (R.exp_respects (RE.eqv
    [R.lnat n] (e1 := .neg (.mul (.const (mq 2)) (.var 0)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
        neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat n)
      (R.exp_neg_lnat n)) (RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const (invSucc n)))
        (e2 := .const (invSucc n * invSucc n)) fun _ => Q.eqv_refl _)))))

/-- `e^{−n/(j+1)} ≤ 6(j+1)² (n+1)^{−2}`. -/
theorem exp_neg_lin_le (j n : Nat) :
    R.Le (R.exp (-R.ofQ (invSucc j * mq n)))
      (R.ofQ (mq (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ (invSucc j * mq n)) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))
  have he0 := R.exp_nonneg (-R.ofQ (invSucc j * mq n))
  have he1 : R.Le (R.exp (-R.ofQ (invSucc j * mq n))) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg hx) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))) (R.le_of_eqv R.exp_zero)
  -- `x² e^{−x} ≤ 2`
  have hx2 : R.Le (R.ofQ (invSucc j * mq n) * R.ofQ (invSucc j * mq n) *
      R.exp (-R.ofQ (invSucc j * mq n))) (R.ofQ (mq 2)) := by
    have hp := pw_le_fact_exp hx 2
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (invSucc j * mq n)] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qringc)) hp) he0)
      (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (R.ofQ (invSucc j * mq n)),
        R.exp (-R.ofQ (invSucc j * mq n))] (e1 := .mul (.mul (.const (mq (fact 2))) (.var 0))
        (.var 1)) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by
          simp only [RE.ev]; rw [show fact 2 = 2 from rfl]; generalize v 0 = a; generalize v 1 = b
          unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv []
          (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by qr2))))
  -- `(n+1)² ≤ 2 + 2(j+1)² x²`
  have hnat : (n + 1) * (n + 1) ≤ 2 + 2 * (n * n) := by
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide
    · have : 2 * n ≤ n * n := Nat.mul_le_mul_right n h
      have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by iring
      omega
  have hq : Q.Le (mq ((n + 1) * (n + 1)))
      (2 + mq (2 * (j + 1) * (j + 1)) * ((invSucc j * mq n) * (invSucc j * mq n))) :=
    Q.le_trans (ofInt_le (Int.ofNat_le.2 hnat)) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, Int.natCast_mul]
      first | iring | (push_cast; iring)))
  -- `e^{−x} (n+1)² ≤ 2 + 4(j+1)² ≤ 6(j+1)²`
  have hA : R.Le (R.exp (-R.ofQ (invSucc j * mq n)) * R.ofQ (mq ((n + 1) * (n + 1))))
      (R.ofQ (mq (6 * (j + 1) * (j + 1)))) := by
    refine R.le_trans (R.mul_le_mul_left' he0 (R.ofQ_le hq)) ?_
    have hsplit : R.Eqv (R.exp (-R.ofQ (invSucc j * mq n)) * R.ofQ (2 + mq (2 * (j + 1) * (j + 1)) *
        ((invSucc j * mq n) * (invSucc j * mq n))))
        (R.ofQ 2 * R.exp (-R.ofQ (invSucc j * mq n)) + R.ofQ (mq (2 * (j + 1) * (j + 1))) *
          (R.ofQ (invSucc j * mq n) * R.ofQ (invSucc j * mq n) *
            R.exp (-R.ofQ (invSucc j * mq n)))) :=
      RE.eqv [R.exp (-R.ofQ (invSucc j * mq n))]
        (e1 := .mul (.var 0) (.const (2 + mq (2 * (j + 1) * (j + 1)) *
          ((invSucc j * mq n) * (invSucc j * mq n)))))
        (e2 := .add (.mul (.const 2) (.var 0)) (.mul (.const (mq (2 * (j + 1) * (j + 1))))
          (.mul (.mul (.const (invSucc j * mq n)) (.const (invSucc j * mq n))) (.var 0))))
        fun v => by qr2
    refine R.le_trans (R.le_of_eqv hsplit) (R.le_trans (R.add_le_add (R.mul_le_mul_left'
      (R.ofQ_le (by unfold Q.Le; decide)) he1) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        hx2)) (R.ofQ_le ?_ |> fun h => R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.mul (.const 2) (.const 1)) (.mul (.const (mq (2 * (j + 1) * (j + 1))))
            (.const (mq 2))))
          (e2 := .const (2 * 1 + mq (2 * (j + 1) * (j + 1)) * mq 2)) fun _ => Q.eqv_refl _)) h))
    unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    push_cast; iring_nf
    have : (0 : Int) ≤ (j : Int) ^ 2 := by
      exact Int.pow_nonneg (Int.natCast_nonneg _)
    omega
  have hI : Q.Eqv (mq ((n + 1) * (n + 1)) * (invSucc n * invSucc n)) 1 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-R.ofQ (invSucc j * mq n))]
    (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2) (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm hI))) (RE.eqv
        [R.exp (-R.ofQ (invSucc j * mq n))]
        (e1 := .mul (.var 0) (.const (mq ((n + 1) * (n + 1)) * (invSucc n * invSucc n))))
        (e2 := .mul (.mul (.var 0) (.const (mq ((n + 1) * (n + 1)))))
          (.const (invSucc n * invSucc n))) fun v => by qr2))))
    (R.le_trans (R.mul_le_mul_nonneg hA (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _)))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_of_eqv (inv_sq_rpow n))))

/-- **The left half is summable**: `‖∫_{−n−1}^{−n}‖ ≤ 24(j+1)² (n+1)^{−2}` on `Re s ≥ 1/(j+1)`. -/
theorem gL_bound {j : Nat} {s : Cx} (hs : ZStrip j s) :
    DBound (gL s) (24 * (j + 1) * (j + 1)) 0 := by
  intro n
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (12 * (j + 1) * (j + 1))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hr
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => ?_) (R.le_of_eqv (R.eqv_trans
    (q10_eqv _) (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (12 * (j + 1) * (j + 1)))) (.var 0)))
      (e2 := .mul (.const (mq (24 * (j + 1) * (j + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv
        simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))
  -- the pointwise bound at `u = −(n+1) + τ ≤ −n`
  have hun : R.Le (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ) (-R.ofQ (mq n)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.neg (.const (mq (n + 1)))) (.const 1)) (e2 := .neg (.const (mq n)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  have hu0 : R.Le (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ) (R.ofQ 0) :=
    R.le_trans hun (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))
  have hre : R.Le (s.re * (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ) +
      -R.exp (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) (-R.ofQ (invSucc j * mq n)) := by
    have hδ : R.Le (R.ofQ 0) (s.re + -R.ofQ (invSucc j)) := R.sub_nonneg hs
    have hnu : R.Le (R.ofQ 0) (-(-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
        fun v => by qr2)) (R.neg_le_neg hu0)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re, -R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0)
        (.neg (.const (invSucc j)))) (.neg (.var 1))))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg j)) hun)
      (R.neg_le_neg (R.mul_nonneg hδ hnu))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n))))
      (.neg (.const 0))) (e2 := .neg (.const (invSucc j * mq n))) fun v => by qr2
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hre) (exp_neg_lin_le j n))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (12 * (j + 1) * (j + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## `Γ` -/

/-- **The Gamma function** `Γ(s) = ∫_ℝ e^{su − e^u} du = ∫_0^∞ t^{s−1} e^{−t} dt` on
  `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`. -/
def Gam (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  dLim (gR s) (gR_bound hS) + dLim (gL s) (gL_bound hs)

end Cx

end TDLean.Constructive
