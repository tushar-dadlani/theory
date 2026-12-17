/-
  TDLean.Constructive.CxZetaDeriv -- `ζ' = −Σ log n · n^{−s}` on `Re s ≥ 1 + 1/(j+1)`.

  * **The sharp `exp` remainder** (`Cx.exp_rem_sharp`): `‖eʷ − 1 − w‖ ≤ ‖w‖² e^{‖w‖}` for every
    `w`, with no bound on `w` assumed: the complex partial sums are bounded termwise by the
    real ones, and the real partial sums of `exp x` lie below `exp x` for `x ≥ 0`
    (`R.esum_le_exp`).
  * `log (n+1) ≤ (q+1) (n+1)^{1/(q+1)}` (`R.lnat_le_exp`, from `t ≤ 1 + t ≤ eᵗ`).
  * **The per-term remainder**: on `Re s ≥ 1 + δ`, `‖h‖ ≤ δ/4`,
    `‖(n+1)^{−s−h} − (n+1)^{−s} + log(n+1)(n+1)^{−s} h‖ ≤ 2(8j+8)² ‖h‖² (n+1)^{−1−δ/2}`
    (`Cx.zterm_rem`); summed, `‖ζ(s+h) − ζ(s) − ζ'(s) h‖ ≤ C ‖h‖²` (`Cx.zeta_rem`).
  * **`ζ` is differentiable** on each closed half-plane, with an explicit modulus
    (`Cx.zeta_hasDeriv`, for `Cx.HasDerivOnD`, a derivative on a set for functions defined
    there).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaCont
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Real powers and the real partial sums of `exp` -/

/-- `xᵏ`. -/
def R.pw (x : R) : Nat → R
  | 0 => R.ofQ 1
  | k + 1 => R.pw x k * x

theorem R.pw_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ k, R.Le (R.ofQ 0) (R.pw x k)
  | 0 => R.ofQ_le (by unfold Q.Le; decide)
  | k + 1 => R.mul_nonneg (R.pw_nonneg hx k) hx

/-- `Σ_{k ≤ N} xᵏ/k!`. -/
def R.esum (x : R) : Nat → R
  | 0 => R.ofQ (tm (mq 1) 0) * R.pw x 0
  | N + 1 => R.esum x N + R.ofQ (tm (mq 1) (N + 1)) * R.pw x (N + 1)

theorem R.eterm_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) (k : Nat) :
    R.Le (R.ofQ 0) (R.ofQ (tm (mq 1) k) * R.pw x k) :=
  R.ofQ_mul_nonneg (tm_nonneg 1 k) (R.pw_nonneg hx k)

theorem R.esum_mono {x : R} (hx : R.Le (R.ofQ 0) x) (N : Nat) : ∀ d,
    R.Le (R.esum x N) (R.esum x (N + d))
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (R.esum_mono hx N d) (R.le_of_eqv_of_le (RE.eqv [R.esum x (N + d)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_le_add (R.le_refl _) (R.eterm_nonneg hx _)))

theorem R.esum_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) (N : Nat) : R.Le (R.ofQ 0) (R.esum x N) :=
  R.le_trans (R.eterm_nonneg hx 0) (R.le_of_eqv_of_le (R.eqv_refl _)
    (by have := R.esum_mono hx 0 N; rwa [Nat.zero_add] at this))

namespace Cx

theorem pow_ofR (x : R) : ∀ k, Eqv (pow (ofR x) k) (ofR (R.pw x k))
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (mul_respects (pow_ofR x k) (eqv_refl _)) (eqv_symm (ofR_mul_real _ _))

theorem psumN_ofR (x : R) : ∀ N, Eqv (psumN ecoef (ofR x) N) (ofR (R.esum x N))
  | 0 => eqv_trans (mul_respects (eqv_refl _) (pow_ofR x 0)) (eqv_symm (ofR_mul_real _ _))
  | N + 1 => eqv_trans (add_respects (psumN_ofR x N) (eqv_trans (mul_respects (eqv_refl _)
      (pow_ofR x _)) (eqv_symm (ofR_mul_real _ _)))) (eqv_symm (ofR_add _ _))

end Cx

/-- **The real partial sums of `exp x` lie below `exp x`**, for `x ≥ 0`. -/
theorem R.esum_le_exp {x : R} (hx : R.Le (R.ofQ 0) x) (N : Nat) : R.Le (R.esum x N) (R.exp x) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := Cx.psum_spec Cx.ecoef_exp (Cx.ofR x) k (N + Cx.psumμ 1 (Cx.cxM (Cx.ofR x)) k)
    (Nat.le_add_left _ _)
  have hP := Cx.psumN_ofR x (N + Cx.psumμ 1 (Cx.cxM (Cx.ofR x)) k)
  have hE : Cx.Eqv (Cx.psum Cx.ecoef 1 Cx.ecoef_exp (Cx.ofR x)) (Cx.ofR (R.exp x)) :=
    Cx.eqv_trans (Cx.eqv_symm (Cx.exp_eqv_expS _)) (Cx.exp_ofR x)
  have hm := R.esum_mono hx N (Cx.psumμ 1 (Cx.cxM (Cx.ofR x)) k)
  generalize Cx.psumN Cx.ecoef (Cx.ofR x) (N + Cx.psumμ 1 (Cx.cxM (Cx.ofR x)) k) = P at e hP
  generalize Cx.psum Cx.ecoef 1 Cx.ecoef_exp (Cx.ofR x) = E at e hE
  generalize R.esum x (N + Cx.psumμ 1 (Cx.cxM (Cx.ofR x)) k) = EM at hm hP
  have hre : R.Le (P.re + -E.re) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (Cx.abs_re_le (P + -E)) e)
  have h2 : R.Le EM (R.exp x + R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (R.eqv_symm hP.1) (R.le_of_eqv_of_le (RE.eqv [P.re, E.re]
      (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring)
      (R.add_le_add (R.le_of_eqv hE.1) hre))
  exact R.le_trans hm (R.le_of_le_of_eqv h2 (R.add_respects (R.eqv_refl _) (R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)))))

namespace Cx

/-! ## The sharp `exp` remainder -/

theorem norm_pow_le_pw (w : Cx) : ∀ k, R.Le (norm (pow w k)) (R.pw (norm w) k)
  | 0 => R.le_of_eqv norm_ofR_one
  | k + 1 => R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_pow_le_pw w k)
      (norm_nonneg w))

theorem norm_eterm_le (w : Cx) (k : Nat) :
    R.Le (norm (ecoef k * pow w k)) (R.ofQ (tm (mq 1) k) * R.pw (norm w) k) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans
    (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (tm_nonneg 1 k))))) (norm_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 k)) (norm_pow_le_pw w k)))

theorem s1_alg (w : Cx) :
    Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) + ofR (R.ofQ 1) * (ofR (R.ofQ 1) * w))
      (ofR (R.ofQ 1) + w) :=
  ⟨RE.eqv [w.re, w.im]
    (e1 := (.add (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add
      (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg
      (.mul (.const 0) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))))))
    (e2 := (.add (.const 1) (.var 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [w.re, w.im]
    (e1 := (.add (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul
      (.const 1) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0)
      (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))))
    (e2 := (.add (.const 0) (.var 1)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem psumN_one (w : Cx) : Eqv (psumN ecoef w 1) (ofR (R.ofQ 1) + w) := by
  have e0 : Eqv (ecoef 0) (ofR (R.ofQ 1)) := eqv_refl _
  have e1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ⟨R.ofQ_eqv (by
    unfold Q.Eqv; simp only [tm, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide), R.eqv_refl _⟩
  exact eqv_trans (add_respects (mul_respects e0 (eqv_refl _)) (mul_respects e1 (eqv_refl _)))
    (s1_alg w)

/-- `‖S_{N+2}(w) − 1 − w‖ ≤ ‖w‖² Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_rem2 (w : Cx) : ∀ N,
    R.Le (norm (psumN ecoef w (N + 2) + -(ofR (R.ofQ 1) + w)))
      (norm w * norm w * R.esum (norm w) N)
  | 0 => by
    have hx := norm_nonneg w
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (psum_step_eqv _ _ _) (add_respects
      (eqv_trans (add_respects (psumN_one w) (eqv_refl _)) (sub_self_zero _)) (eqv_refl _))))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (norm_zero_eqv
        (eqv_refl _))) (norm_eterm_le w 2)) ?_))
    generalize norm w = x at hx ⊢
    exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.const 0) (.mul (.const (tm (mq 1) 2))
      (.mul (.mul (.const 1) (.var 0)) (.var 0))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.const (tm (mq 1) 2))) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) 2 = T; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
      (R.mul_le_mul_left' (R.mul_self_nonneg x) (R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans
        (tm_succ_le 1) (tm_succ_le 0))) (RE.eqv [] (e1 := .const (tm (mq 1) 0))
          (e2 := .mul (.const (tm (mq 1) 0)) (.const 1)) fun v => by
            simp only [RE.ev]; exact Q.eqv_symm (qmul_one _))))
  | N + 1 => by
    have hx := norm_nonneg w
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (psumN_rem2 w N) (norm_eterm_le w (N + 1 + 2))) ?_))
    have hp := R.pw_nonneg hx (N + 1)
    change R.Le _ (norm w * norm w * (R.esum (norm w) N +
      R.ofQ (tm (mq 1) (N + 1)) * R.pw (norm w) (N + 1)))
    change R.Le (_ + R.ofQ (tm (mq 1) (N + 1 + 2)) * (R.pw (norm w) (N + 1) * norm w * norm w)) _
    generalize R.esum (norm w) N = Es
    generalize R.pw (norm w) (N + 1) = P at hp ⊢
    generalize norm w = x at hx ⊢
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans
      (tm_succ_le _) (tm_succ_le (N + 1)))) (R.mul_nonneg (R.mul_nonneg hp hx) hx)))
      (R.le_of_eqv (RE.eqv [x, Es, P]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.var 1))
          (.mul (.const (tm (mq 1) (N + 1))) (.mul (.mul (.var 2) (.var 0)) (.var 0))))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.var 1)
          (.mul (.const (tm (mq 1) (N + 1))) (.var 2)))) fun v => by qring))

theorem exp_lim_alg (Ew S w : Cx) :
    Eqv (Ew + -(ofR (R.ofQ 1) + w)) (-(S + -Ew) + (S + -(ofR (R.ofQ 1) + w))) :=
  ⟨RE.eqv [Ew.re, Ew.im, S.re, S.im, w.re, w.im]
    (e1 := (.add (.var 0) (.neg (.add (.const 1) (.var 4)))))
    (e2 := (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.add (.const 1)
      (.var 4))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [Ew.re, Ew.im, S.re, S.im, w.re, w.im]
    (e1 := (.add (.var 1) (.neg (.add (.const 0) (.var 5)))))
    (e2 := (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.add (.const 0)
      (.var 5))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **The sharp `exp` remainder**: `‖eʷ − 1 − w‖ ≤ ‖w‖² e^{‖w‖}`, for every `w`. -/
theorem exp_rem_sharp (w : Cx) :
    R.Le (norm (exp w + -(ofR (R.ofQ 1) + w))) (norm w * norm w * R.exp (norm w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + 2) (Nat.le_add_right _ _)
  have hr := psumN_rem2 w (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (norm_nonneg w) (psumμ 1 (cxM w) k)
  have hx2 := R.mul_self_nonneg (norm w)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + 2) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hE (eqv_refl _))
    (exp_lim_alg E S w))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_trans hr (R.mul_le_mul_left' hx2 hle))) ?_))
  exact R.le_of_eqv (RE.eqv [norm w * norm w * R.exp (norm w)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))

/-! ## `log (n+1) ≤ (q+1) (n+1)^{1/(q+1)}` -/

theorem _root_.TDLean.Constructive.R.lnat_le_exp (q n : Nat) :
    R.Le (R.lnat n) (R.ofQ (mq (q + 1)) * R.exp (R.ofQ (invSucc q) * R.lnat n)) := by
  have ht := R.ofQ_mul_nonneg (invSucc_nonneg q) (R.lnat_nonneg n)
  have h1 : R.Le (R.ofQ (invSucc q) * R.lnat n) (R.exp (R.ofQ (invSucc q) * R.lnat n)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ (invSucc q) * R.lnat n] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by
        simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
      (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) (R.one_add_le_exp ht)
  exact R.le_of_eqv_of_le (RE.eqv [R.lnat n] (e1 := .var 0)
    (e2 := .mul (.const (mq (q + 1))) (.mul (.const (invSucc q)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)) (R.mul_le_mul_ofQ (ofInt_nonneg _) h1)

theorem _root_.TDLean.Constructive.R.sq_le {x y : R} (hx : R.Le (R.ofQ 0) x) (hxy : R.Le x y) :
    R.Le (x * x) (y * y) :=
  R.le_trans (R.mul_le_mul_nonneg hxy hx) (R.mul_le_mul_left' (R.le_trans hx hxy) hxy)

/-! ## The terms of `ζ'` and the per-term remainder -/

/-- The term `−log (n+1) (n+1)^{−s}` of `ζ'(s)`. -/
def gterm (s : Cx) (n : Nat) : Cx := -(ofR (R.lnat n) * npow s n)

theorem gterm_respects {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (gterm s n) (gterm s' n) :=
  neg_respects (mul_respects (eqv_refl _) (npow_respects h n))

theorem neg_dist_alg (s h A : Cx) : Eqv (-((s + h) * A)) (-(s * A) + -(h * A)) :=
  ⟨RE.eqv [s.re, s.im, h.re, h.im, A.re, A.im]
    (e1 := (.neg (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var
      3)) (.var 5))))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg
      (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, h.re, h.im, A.re, A.im]
    (e1 := (.neg (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3))
      (.var 4)))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.neg (.add (.mul
      (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
    fun v => by qring⟩

theorem term_id_alg (E W A h : Cx) :
    Eqv (E * W + -E + -((-(A * E)) * h)) (E * (W + -(ofR (R.ofQ 1) + -(h * A)))) :=
  ⟨RE.eqv [E.re, E.im, W.re, W.im, A.re, A.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      0))) (.neg (.add (.mul (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var
      1))))) (.var 6)) (.neg (.mul (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))
      (.var 7)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1) (.neg (.add (.mul (.var 6)
      (.var 4)) (.neg (.mul (.var 7) (.var 5))))))))) (.neg (.mul (.var 1) (.add (.var 3) (.neg
      (.add (.const 0) (.neg (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [E.re, E.im, W.re, W.im, A.re, A.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (.neg (.add (.mul (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))
      (.var 7)) (.mul (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.var
      6))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.add (.const 0) (.neg (.add (.mul (.var 6)
      (.var 5)) (.mul (.var 7) (.var 4)))))))) (.mul (.var 1) (.add (.var 2) (.neg (.add (.const
      1) (.neg (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5)))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem norm_mul_ofR_le (h : Cx) {a : R} (ha : R.Le (R.ofQ 0) a) :
    R.Le (norm (h * ofR a)) (norm h * a) :=
  R.le_trans (norm_mul_le _ _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg ha))))

/-- `−σ a + (δ/8 + δ/8 + δ/4) a ≤ −(1 + δ/2) a` for `σ ≥ 1 + δ`, `a ≥ 0`. -/
theorem expo_rem_le {j : Nat} {σ a : R} (hs : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) σ)
    (ha : R.Le (R.ofQ 0) a) :
    R.Le (-(σ * a) + (R.ofQ (invSucc (8 * j + 7)) * a + (R.ofQ (invSucc (8 * j + 7)) * a +
      R.ofQ (invSucc (4 * j + 3)) * a))) (-((R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * a)) :=
  R.le_of_eqv_of_le (RE.eqv [σ, a]
    (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.add (.mul (.const (invSucc (8 * j + 7)))
      (.var 1)) (.add (.mul (.const (invSucc (8 * j + 7))) (.var 1))
        (.mul (.const (invSucc (4 * j + 3))) (.var 1)))))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.const (invSucc (2 * j + 1))) (.var 1)))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.le_of_le_of_eqv (R.add_le_add (R.neg_le_neg (R.mul_le_mul_nonneg hs ha)) (R.le_refl _))
      (RE.eqv [a] (e1 := .add (.neg (.mul (.add (.const 1) (.const (invSucc j))) (.var 0)))
        (.mul (.const (invSucc (2 * j + 1))) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0))) fun v => by
          simp only [RE.ev]; generalize v 0 = y
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
            Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
          first | iring | (push_cast; iring)))

/-- The constant `2 (8j+8)²`. -/
def zC0 (j : Nat) : Nat := 2 * (8 * j + 8) * (8 * j + 8)

/-- **The per-term remainder**: on `Re s ≥ 1 + δ`, `‖h‖ ≤ δ/4`,
  `‖(n+1)^{−s−h} − (n+1)^{−s} + log(n+1) (n+1)^{−s} h‖ ≤ 2(8j+8)² ‖h‖² (n+1)^{−1−δ/2}`. -/
theorem zterm_rem {j : Nat} {s h : Cx} (hs : ZHalf j s)
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) (n : Nat) :
    R.Le (norm (npow (s + h) n + -npow s n + -(gterm s n * h)))
      (R.ofQ (mq (zC0 j)) * (norm h * norm h) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) := by
  have ha := R.lnat_nonneg n
  have hid : Eqv (npow (s + h) n + -npow s n + -(gterm s n * h))
      (npow s n * (exp (-(h * ofR (R.lnat n))) + -(ofR (R.ofQ 1) + -(h * ofR (R.lnat n))))) :=
    eqv_trans (add_respects (add_respects (eqv_trans (exp_respects (neg_dist_alg _ _ _))
      (exp_add _ _)) (eqv_refl _)) (eqv_refl _)) (term_id_alg _ _ _ _)
  have hw : R.Le (norm (-(h * ofR (R.lnat n)))) (norm h * R.lnat n) :=
    R.le_of_eqv_of_le (norm_neg _) (norm_mul_ofR_le h ha)
  have hrem := exp_rem_sharp (-(h * ofR (R.lnat n)))
  have hE := norm_npow_le s n
  have hlog := R.lnat_le_exp (8 * j + 7) n
  have hx0 := norm_nonneg (-(h * ofR (R.lnat n)))
  have hh0 := norm_nonneg h
  have hP0 := R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_of_eqv_of_le (norm_respects hid) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg hE (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' hP0 hrem) ?_)))
  have hy : R.Le (norm h * R.lnat n) (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) :=
    R.mul_le_mul_nonneg hh ha
  have hyn := R.mul_nonneg hh0 ha
  unfold R.rpowNeg at hP0 ⊢
  generalize norm (-(h * ofR (R.lnat n))) = x at hw hx0 ⊢
  have s1 : R.Le (x * x * R.exp x) ((norm h * R.lnat n) * (norm h * R.lnat n) *
      R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.sq_le hx0 hw) (R.exp_nonneg _))
      (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.exp_mono (R.le_trans hw hy)))
  have s2 := R.sq_le ha hlog
  have hEx := R.exp_add (-(s.re * R.lnat n)) (R.ofQ (invSucc (8 * j + 7)) * R.lnat n +
    (R.ofQ (invSucc (8 * j + 7)) * R.lnat n + R.ofQ (invSucc (4 * j + 3)) * R.lnat n))
  have hEx2 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
    (R.ofQ (invSucc (8 * j + 7)) * R.lnat n + R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hEx3 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
    (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hmono := R.exp_mono (expo_rem_le hs ha)
  have he0 := R.exp_nonneg (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
  have hr0 := R.exp_nonneg (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  generalize R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = e at s2 hEx2 hEx3 he0
  generalize R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) = Er at s1 hEx3 hr0
  generalize R.exp (-(s.re * R.lnat n)) = P at hP0 hEx
  generalize norm h = H at hh0 hyn s1 ⊢
  generalize R.lnat n = a at ha hyn s1 s2 hEx hEx2 hEx3 hmono ⊢
  -- `2P (x² eˣ) ≤ 2P (H a)² Er ≤ 2P H² (m e)² Er = 2m² H² (P e e Er) ≤ 2m² H² P'`
  refine R.le_trans (R.mul_le_mul_left' hP0 s1) (R.le_trans (R.mul_le_mul_left' hP0
    (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (RE.eqv [H, a] (e1 := .mul (.mul (.var 0) (.var 1))
      (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      fun v => by qring) (R.mul_le_mul_left' (R.mul_self_nonneg H) s2)) hr0)) ?_)
  have hPe : R.Eqv (P * (e * (e * Er))) _ := R.eqv_symm (R.eqv_trans hEx
    (R.mul_respects (R.eqv_refl P) (R.eqv_trans hEx2 (R.mul_respects (R.eqv_refl e) hEx3))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [P, H, e, Er]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1))
      (.mul (.mul (.const (mq (8 * j + 8))) (.var 2)) (.mul (.const (mq (8 * j + 8))) (.var 2))))
      (.var 3)))
    (e2 := .mul (.mul (.const (mq (zC0 j))) (.mul (.var 1) (.var 1)))
      (.mul (.var 0) (.mul (.var 2) (.mul (.var 2) (.var 3))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv zC0; simp only [mul_num, mul_den, mq, ofInt,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.mul_self_nonneg H))
      (R.le_of_eqv_of_le hPe hmono))

/-- `‖log(n+1) (n+1)^{−s}‖ ≤ 2(8j+8) (n+1)^{−1−δ/2}` on `Re s ≥ 1 + δ`. -/
theorem gterm_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (gterm s) (2 * (8 * j + 8)) (2 * j + 1) := by
  intro n
  have ha := R.lnat_nonneg n
  have hlog := R.lnat_le_exp (8 * j + 7) n
  have hP0 := R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg ha)))
      (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' ha (norm_npow_le s n))
        (R.le_trans (R.mul_le_mul_nonneg hlog hP0) ?_))))
  have hEx := R.exp_add (-(s.re * R.lnat n)) (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
  have hexp : R.Le (-(s.re * R.lnat n) + R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
      (-((R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * R.lnat n)) := by
    refine R.le_trans (R.add_le_add (R.neg_le_neg (R.mul_le_mul_nonneg hs ha)) (R.le_refl _)) ?_
    refine R.le_of_eqv_of_le (RE.eqv [R.lnat n]
      (e1 := .add (.neg (.mul (.add (.const 1) (.const (invSucc j))) (.var 0)))
        (.mul (.const (invSucc (8 * j + 7))) (.var 0)))
      (e2 := .add (.neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0)))
        (.neg (.mul (.const (ofInt 3 * invSucc (8 * j + 7))) (.var 0)))) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
          ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)) ?_
    refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv (R.neg_le_neg
      (R.ofQ_mul_nonneg (Q.mul_nonneg (ofInt_nonneg 3) (invSucc_nonneg _)) ha)) (RE.eqv []
        (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))) (RE.eqv
      [(R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * R.lnat n] (e1 := .add (.neg (.var 0)) (.const 0))
      (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
  unfold R.rpowNeg at hP0 ⊢
  have hmono := R.exp_mono hexp
  generalize R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = e at hEx
  generalize R.exp (-(s.re * R.lnat n)) = P at hEx hP0
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [e, P]
    (e1 := .mul (.mul (.const (mq (8 * j + 8))) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * (8 * j + 8)))) (.mul (.var 1) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hEx))))
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hmono)

/-! ## `ζ'` and the remainder of `ζ` -/

/-- **`ζ'(s) = −Σ log(n+1) (n+1)^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def zetaD (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (gterm s) (2 * (8 * j + 8)) (2 * j + 1) (gterm_bound hs)).lim

theorem zetaD_spec {j : Nat} {s : Cx} (hs : ZHalf j s) (k N : Nat)
    (hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N) :
    R.Le (norm (dsum (gterm s) N + -zetaD j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (gterm s) (2 * (8 * j + 8)) (2 * j + 1) (gterm_bound hs)).lim_spec k N hN

theorem zetaD_eqv {j j' : Nat} {s s' : Cx} (hs : ZHalf j s) (hs' : ZHalf j' s') (h : Eqv s s') :
    Eqv (zetaD j s hs) (zetaD j' s' hs') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => gterm_respects h n))

/-- `Σ_{n ≤ N} f n` for real terms. -/
def _root_.TDLean.Constructive.R.rsum (f : Nat → R) : Nat → R
  | 0 => f 0
  | N + 1 => R.rsum f N + f (N + 1)

/-- `Σ_{n ≤ N} (n+1)^{−1−δ} ≤ (j+2)` for `δ = 1/(j+1)`, via
  `S_N + (j+1)(N+1)^{−δ} ≤ j + 2`. -/
theorem rsum_rpow_le (j : Nat) : ∀ N,
    R.Le (R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N +
      R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (mq (j + 2)))
  | 0 => R.le_trans (R.add_le_add (rpow_le_one _ (R.le_trans (R.ofQ_le (invSucc_nonneg j))
      (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.const 0)
        (.const (invSucc j))) fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
        (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _)))) 0)
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) 0)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (mq (j + 1))) (.const 1)))
        (e2 := .const (mq (j + 2))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
            ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  | N + 1 => by
    refine R.le_trans ?_ (rsum_rpow_le j N)
    have t := R.rpow_tele' j N
    change R.Le ((R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N +
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1)) +
        R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) (N + 1)) _
    generalize R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N = Sn
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1) = r at t
    generalize R.rpowNeg (R.ofQ (invSucc j)) N = Pn at t ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) (N + 1) = Pn1 at t ⊢
    exact R.le_trans (R.add_le_add (R.add_le_add (R.le_refl Sn) t) (R.le_refl _)) (R.le_of_eqv
      (RE.eqv [Sn, Pn, Pn1] (e1 := .add (.add (.var 0) (.mul (.const (mq (j + 1)))
        (.add (.var 1) (.neg (.var 2))))) (.mul (.const (mq (j + 1))) (.var 2)))
        (e2 := .add (.var 0) (.mul (.const (mq (j + 1))) (.var 1))) fun v => by qring))

theorem rsum_rpow_le' (j N : Nat) :
    R.Le (R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N) (R.ofQ (mq (j + 2))) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add (R.le_refl _) (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.rpow_nonneg _ N))))
    (rsum_rpow_le j N)

theorem sum_id_alg (Z1 t1 Z0 t0 G g h : Cx) :
    Eqv (((Z1 + t1) + -(Z0 + t0)) + -((G + g) * h))
      ((Z1 + -Z0 + -(G * h)) + (t1 + -t0 + -(g * h))) :=
  ⟨RE.eqv [Z1.re, Z1.im, t1.re, t1.im, Z0.re, Z0.im, t0.re, t0.im, G.re, G.im, g.re, g.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 12)) (.neg (.mul (.add (.var 9) (.var 11)) (.var 13)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.var 8) (.var 12)) (.neg
      (.mul (.var 9) (.var 13)))))) (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.var
      10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))
    fun v => by qring,
  RE.eqv [Z1.re, Z1.im, t1.re, t1.im, Z0.re, Z0.im, t0.re, t0.im, G.re, G.im, g.re, g.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 13)) (.mul (.add (.var 9) (.var 11)) (.var 12))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul
      (.var 9) (.var 12))))) (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))))
    fun v => by qring⟩

/-- The partial sums' remainder: `≤ C₀ ‖h‖² Σ_{n ≤ N} (n+1)^{−1−δ/2}`. -/
theorem zsum_rem {j : Nat} {s h : Cx} (hs : ZHalf j s)
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) : ∀ N,
    R.Le (norm (zsum (s + h) N + -zsum s N + -(dsum (gterm s) N * h)))
      (R.ofQ (mq (zC0 j)) * (norm h * norm h) *
        R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N)
  | 0 => zterm_rem hs hh 0
  | N + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
      (norm_add_le _ _) (R.le_trans (R.add_le_add (zsum_rem hs hh N) (zterm_rem hs hh (N + 1)))
        (R.le_of_eqv ?_)))
    exact RE.eqv [norm h * norm h, R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N,
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) (N + 1)]
      (e1 := .add (.mul (.mul (.const (mq (zC0 j))) (.var 0)) (.var 1))
        (.mul (.mul (.const (mq (zC0 j))) (.var 0)) (.var 2)))
      (e2 := .mul (.mul (.const (mq (zC0 j))) (.var 0)) (.add (.var 1) (.var 2))) fun v => by
        qring

/-- The remainder constant `C = 2(8j+8)² (2j+3)`. -/
def zC (j : Nat) : Nat := zC0 j * (2 * j + 3)

/-- **The remainder of `ζ`**: `‖ζ(s+h) − ζ(s) − ζ'(s) h‖ ≤ C ‖h‖²` on `Re s, Re (s+h) ≥ 1 + δ`,
  `‖h‖ ≤ δ/4`. -/
theorem zeta_rem {j : Nat} {s h : Cx} (hs : ZHalf j s) (hsh : ZHalf j (s + h))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (zeta j (s + h) hsh + -zeta j s hs + -(zetaD j s hs * h)))
      (R.ofQ (mq (zC j)) * (norm h * norm h)) := by
  have hh1 : R.Le (norm h) (R.ofQ (mq 1)) := R.le_trans hh (R.ofQ_le (Q.le_of_le_of_eqv
    (invSucc_le_one _) (by unfold Q.Eqv; simp only [mq, ofInt]; decide)))
  refine R.le_of_le_add_small (c := 6) fun k => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = zμ j k + dμ (2 * (8 * j + 8)) (2 * j + 1) k := ⟨_, rfl⟩
  have e1 := zeta_spec hsh k N (by omega)
  have e2 := zeta_spec hs k N (by omega)
  have e3 := zetaD_spec hs k N (by omega)
  have D := R.le_trans (zsum_rem hs hh N) (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg _)
    (R.mul_self_nonneg _)) (rsum_rpow_le' (2 * j + 1) N))
  have t3 := R.le_trans (norm_mul_le _ h) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le
    (norm_sub_comm _ _) e3) (norm_nonneg h)) (R.mul_le_mul_ofQ (add_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _)) hh1))
  refine R.le_of_eqv_of_le (norm_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add D (R.le_of_eqv_of_le (norm_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (norm_neg _) t3)) ?_))
  have hn := R.mul_self_nonneg (norm h)
  generalize norm h * norm h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.mul (.const (mq (zC0 j))) (.var 0))
      (.const (mq (2 * j + 1 + 2)))) (.const (invSucc k + invSucc k)))
      (.const (invSucc k + invSucc k))) (.mul (.const (invSucc k + invSucc k)) (.const (mq 1))))
    (e2 := .add (.mul (.const (mq (zC j))) (.var 0))
      (.const (ofInt ((6 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv zC; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))

/-! ## Differentiability -/

/-- **A derivative on a set `D`**, for functions defined on `D`: from `‖h‖ ≤ 1/(ω k + 1)` on
  (with `z, z + h ∈ D`), `‖F(z+h) − F z − G z h‖ ≤ ‖h‖/(k+1)`. -/
def HasDerivOnD (D : Cx → Prop) (F G : (z : Cx) → D z → Cx) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z h : Cx) (hz : D z) (hzh : D (z + h)),
    R.Le (norm h) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (F (z + h) hzh + -F z hz + -(G z hz * h))) (R.ofQ (invSucc k) * norm h)

/-- **`ζ` is differentiable** on `Re s ≥ 1 + 1/(j+1)`, with `ζ' = −Σ log n · n^{−s}` and the
  modulus `ω k = C (k+1) + 4j + 3`. -/
theorem zeta_hasDeriv (j : Nat) :
    HasDerivOnD (ZHalf j) (zeta j) (zetaD j) (fun k => zC j * (k + 1) + (4 * j + 3)) := by
  intro k s h hs hsh hsm
  have hn := norm_nonneg h
  have hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs2 : R.Le (norm h) (R.ofQ (invSucc (zC j * (k + 1)))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hsq : R.Le (norm h * norm h) (R.ofQ (invSucc (zC j * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hs2 hn
  refine R.le_trans (zeta_rem hs hsh hh) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hsq) ?_)
  generalize norm h = η at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq (zC j))) (.mul (.const (invSucc (zC j * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((zC j : Nat) : Int) * invSucc (zC j * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

end Cx

end TDLean.Constructive
