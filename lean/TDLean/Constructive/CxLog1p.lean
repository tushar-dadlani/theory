/-
  TDLean.Constructive.CxLog1p -- **`log(1 + u) = u − u²/2 + O(|u|³)`** and the logarithm of a shift.

  * The third-order `exp` remainder `‖eʷ − 1 − w − w²/2‖ ≤ ‖w‖³ e^{‖w‖}` (`Cx.exp_rem3`).
  * `eᵛ = 1 + u`, `‖v‖ ≤ 1` give `‖v − u + u²/2‖ ≤ C‖v‖³`, from
    `v − u + u²/2 = −R₃ + 2c vP + cP²` with `P = v²/2 + R₃`, `c = 1/2` (`Cx.log_cubic`).
  * `log 1 = 0`, `‖log(1 + u)‖ ≤ K‖u‖` (`Cx.log_one`, `Cx.log1p_lip`); `eᵃ = eᵇ` with
    `|Im a − Im b| ≤ π + 1/4` gives `a = b` (`Cx.exp_inj_small`), hence
    `log(z + 1) − log z = log(1 + 1/z)` (`Cx.log_shift`) and `log(Mv) = log M + log v` for real
    `M > 0` (`Cx.log_scale`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGauss
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1 + w + w²/2`. -/
abbrev q2 (w : Cx) : Cx := (ofR (R.ofQ 1) + w) + ecoef 2 * pow w 2

/-- `‖S_{N+3}(w) − 1 − w − w²/2‖ ≤ ‖w‖³ Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_rem3 (w : Cx) : ∀ N,
    R.Le (norm (psumN ecoef w (N + 3) + -q2 w)) (norm w * norm w * norm w * R.esum (norm w) N)
  | 0 => by
    have hx := norm_nonneg w
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (psum_step_eqv _ _ _) (add_respects
      (eqv_trans (add_respects (add_respects (psumN_one w) (eqv_refl _)) (eqv_refl _))
        (sub_self_zero _)) (eqv_refl _))))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (norm_zero_eqv
        (eqv_refl _))) (norm_eterm_le w 3)) ?_))
    generalize norm w = x at hx ⊢
    exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.const 0) (.mul (.const (tm (mq 1) 3))
      (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (tm (mq 1) 3))) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) 3 = T; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
      (R.mul_le_mul_left' (R.mul_nonneg (R.mul_self_nonneg x) hx) (R.le_of_le_of_eqv (R.ofQ_le
        (Q.le_trans (tm_succ_le 2) (Q.le_trans (tm_succ_le 1) (tm_succ_le 0))))
        (RE.eqv [] (e1 := .const (tm (mq 1) 0))
          (e2 := .mul (.const (tm (mq 1) 0)) (.const 1)) fun v => by
            simp only [RE.ev]; exact Q.eqv_symm (qmul_one _))))
  | N + 1 => by
    have hx := norm_nonneg w
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (psumN_rem3 w N) (norm_eterm_le w (N + 1 + 3))) ?_))
    have hp := R.pw_nonneg hx (N + 1)
    change R.Le _ (norm w * norm w * norm w * (R.esum (norm w) N +
      R.ofQ (tm (mq 1) (N + 1)) * R.pw (norm w) (N + 1)))
    change R.Le (_ + R.ofQ (tm (mq 1) (N + 1 + 3)) *
      (R.pw (norm w) (N + 1) * norm w * norm w * norm w)) _
    generalize R.esum (norm w) N = Es
    generalize R.pw (norm w) (N + 1) = P at hp ⊢
    generalize norm w = x at hx ⊢
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans
      (tm_succ_le _) (Q.le_trans (tm_succ_le _) (tm_succ_le (N + 1)))))
      (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hp hx) hx) hx)))
      (R.le_of_eqv (RE.eqv [x, Es, P]
        (e1 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1))
          (.mul (.const (tm (mq 1) (N + 1))) (.mul (.mul (.mul (.var 2) (.var 0)) (.var 0)) (.var 0))))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.var 1)
          (.mul (.const (tm (mq 1) (N + 1))) (.var 2)))) fun v => by qring))

theorem er3_lim_alg (Ew S T : Cx) : Eqv (Ew + -T) (-(S + -Ew) + (S + -T)) :=
  ⟨RE.eqv [Ew.re, S.re, T.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring,
    RE.eqv [Ew.im, S.im, T.im] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring⟩

/-- **The third-order `exp` remainder**: `‖eʷ − 1 − w − w²/2‖ ≤ ‖w‖³ e^{‖w‖}`. -/
theorem exp_rem3 (w : Cx) :
    R.Le (norm (exp w + -q2 w)) (norm w * norm w * norm w * R.exp (norm w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + 3) (Nat.le_add_right _ _)
  have hr := psumN_rem3 w (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (norm_nonneg w) (psumμ 1 (cxM w) k)
  have hx3 := R.mul_nonneg (R.mul_self_nonneg (norm w)) (norm_nonneg w)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + 3) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hE (eqv_refl _))
    (er3_lim_alg E S _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_trans hr (R.mul_le_mul_left' hx3 hle))) ?_))
  exact R.le_of_eqv (RE.eqv [norm w * norm w * norm w * R.exp (norm w)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))

theorem l1p_hu (u v c : Cx) :
    Eqv (v + (c * ((ofR (R.ofQ 1) * v) * v) + ((ofR (R.ofQ 1) + u) +
      -((ofR (R.ofQ 1) + v) + c * ((ofR (R.ofQ 1) * v) * v))))) u :=
  ⟨RE.eqv [u.re, u.im, v.re, v.im, c.re, c.im]
      (e1 := (.add (.var 2) (.add (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))))) (.add (.add (.const 1) (.var 0)) (.neg (.add (.add (.const 1) (.var 2)) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2))))))))))))
      (e2 := (.var 0)) fun v => by qringc,
    RE.eqv [u.re, u.im, v.re, v.im, c.re, c.im]
      (e1 := (.add (.var 3) (.add (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 5) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3)))))) (.add (.add (.const 0) (.var 1)) (.neg (.add (.add (.const 0) (.var 3)) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 5) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))))))))))
      (e2 := (.var 1)) fun v => by qringc⟩

theorem l1p_main (v c P : Cx) :
    Eqv (v + -(v + P) + c * ((ofR (R.ofQ 1) * (v + P)) * (v + P)))
      ((-P + c * ((ofR (R.ofQ 1) * v) * v)) + ((c + c) * v) * P + (c * P) * P) :=
  ⟨RE.eqv [v.re, v.im, c.re, c.im, P.re, P.im]
      (e1 := (.add (.add (.var 0) (.neg (.add (.var 0) (.var 4)))) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.add (.var 0) (.var 4))) (.neg (.mul (.const 0) (.add (.var 1) (.var 5))))) (.add (.var 0) (.var 4))) (.neg (.mul (.add (.mul (.const 1) (.add (.var 1) (.var 5))) (.mul (.const 0) (.add (.var 0) (.var 4)))) (.add (.var 1) (.var 5)))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.add (.var 0) (.var 4))) (.neg (.mul (.const 0) (.add (.var 1) (.var 5))))) (.add (.var 1) (.var 5))) (.mul (.add (.mul (.const 1) (.add (.var 1) (.var 5))) (.mul (.const 0) (.add (.var 0) (.var 4)))) (.add (.var 0) (.var 4)))))))))
      (e2 := (.add (.add (.add (.neg (.var 4)) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))))) (.add (.mul (.add (.mul (.add (.var 2) (.var 2)) (.var 0)) (.neg (.mul (.add (.var 3) (.var 3)) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.var 2) (.var 2)) (.var 1)) (.mul (.add (.var 3) (.var 3)) (.var 0))) (.var 5))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 5)))))) fun v => by qringc,
    RE.eqv [v.re, v.im, c.re, c.im, P.re, P.im]
      (e1 := (.add (.add (.var 1) (.neg (.add (.var 1) (.var 5)))) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.add (.var 0) (.var 4))) (.neg (.mul (.const 0) (.add (.var 1) (.var 5))))) (.add (.var 1) (.var 5))) (.mul (.add (.mul (.const 1) (.add (.var 1) (.var 5))) (.mul (.const 0) (.add (.var 0) (.var 4)))) (.add (.var 0) (.var 4))))) (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.add (.var 0) (.var 4))) (.neg (.mul (.const 0) (.add (.var 1) (.var 5))))) (.add (.var 0) (.var 4))) (.neg (.mul (.add (.mul (.const 1) (.add (.var 1) (.var 5))) (.mul (.const 0) (.add (.var 0) (.var 4)))) (.add (.var 1) (.var 5)))))))))
      (e2 := (.add (.add (.add (.neg (.var 5)) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0)))) (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))))) (.add (.mul (.add (.mul (.add (.var 2) (.var 2)) (.var 0)) (.neg (.mul (.add (.var 3) (.var 3)) (.var 1)))) (.var 5)) (.mul (.add (.mul (.add (.var 2) (.var 2)) (.var 1)) (.mul (.add (.var 3) (.var 3)) (.var 0))) (.var 4)))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 4))))) fun v => by qringc⟩

theorem l1p_pr (v c T : Cx) :
    Eqv (-(c * ((ofR (R.ofQ 1) * v) * v) + T) + c * ((ofR (R.ofQ 1) * v) * v)) (-T) :=
  ⟨RE.eqv [v.re, v.im, c.re, c.im, T.re, T.im]
      (e1 := (.add (.neg (.add (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0)))))) (.var 4))) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))))))
      (e2 := (.neg (.var 4))) fun v => by qringc,
    RE.eqv [v.re, v.im, c.re, c.im, T.re, T.im]
      (e1 := (.add (.neg (.add (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0)))) (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1)))))) (.var 5))) (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0)))) (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))))))
      (e2 := (.neg (.var 5))) fun v => by qringc⟩

theorem norm_ecoef2 : R.Le (norm (ecoef 2)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (tm_nonneg 1 2)))
    (R.ofQ_le (Q.le_trans (tm_succ_le 1) (Q.le_trans (tm_succ_le 0) (by unfold Q.Le mq ofInt tm; decide)))))

/-- The constant `E + 2(1+E) + (1+E)²` of the cubic remainder. -/
abbrev lcK (E : Nat) : R :=
  R.ofQ (mq E) + R.ofQ (mq 2) * R.ofQ (mq (1 + E)) + R.ofQ (mq (1 + E)) * R.ofQ (mq (1 + E))

theorem cubic_combine {b r p : R} {E : Nat} (hb0 : R.Le (R.ofQ 0) b) (hb1 : R.Le b (R.ofQ (mq 1)))
    (hr : R.Le r (R.ofQ (mq E) * (b * b * b))) (hp0 : R.Le (R.ofQ 0) p)
    (hp : R.Le p (R.ofQ (mq (1 + E)) * (b * b))) :
    R.Le (r + R.ofQ (mq 2) * b * p + p * p) (lcK E * (b * b * b)) := by
  have hX : R.Le (R.ofQ 0) (R.ofQ (mq (1 + E))) := R.ofQ_le (ofInt_nonneg _)
  have hbb := R.mul_self_nonneg b
  have t1 := R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hb0) hp
  have t2 : R.Le (p * p) ((R.ofQ (mq (1 + E)) * (b * b)) * (R.ofQ (mq (1 + E)) * (b * b))) :=
    R.le_trans (R.mul_le_mul_left' hp0 hp) (R.mul_le_mul_nonneg hp (R.mul_nonneg hX hbb))
  have t3 : R.Le ((b * b) * (b * b)) (b * b * b) :=
    R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hbb hb0) hb1) (R.le_of_eqv (RE.eqv [b]
      (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (mq 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.var 0)) fun v => by qrh2)) |>
    fun h => R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qring)) h
  have t4 := R.mul_le_mul_left' (R.mul_nonneg hX hX) t3
  refine R.le_trans (R.add_le_add (R.add_le_add hr t1) (R.le_trans t2 (R.le_trans (R.le_of_eqv
    (RE.eqv [R.ofQ (mq (1 + E)), b * b] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring)) t4)))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq E), R.ofQ (mq (1 + E)), b]
    (e1 := .add (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.mul (.const (mq 2)) (.var 2)) (.mul (.var 1) (.mul (.var 2) (.var 2)))))
      (.mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 2))))
    (e2 := .mul (.add (.add (.var 0) (.mul (.const (mq 2)) (.var 1))) (.mul (.var 1) (.var 1)))
      (.mul (.mul (.var 2) (.var 2)) (.var 2))) fun v => by qring

/-- **The cubic logarithm remainder**: `eᵛ = 1 + u` and `‖v‖ ≤ 1` give
  `‖v − u + u²/2‖ ≤ C ‖v‖³`. -/
theorem log_cubic {u v : Cx} (h : Eqv (exp v) (ofR (R.ofQ 1) + u)) (hv : R.Le (norm v) (R.ofQ (mq 1))) :
    R.Le (norm (v + -u + ecoef 2 * pow u 2)) (lcK (eB 1) * (norm v * norm v * norm v)) := by
  have hb0 := norm_nonneg v
  have hR : R.Le (norm (exp v + -q2 v)) (R.ofQ (mq (eB 1)) * (norm v * norm v * norm v)) :=
    R.le_trans (exp_rem3 v) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.mul_self_nonneg _) hb0)
      (rexp_le_eB' hv)) (R.le_of_eqv (R.mul_comm _ _)))
  have hu : Eqv (v + (ecoef 2 * pow v 2 + (exp v + -q2 v))) u :=
    eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects h (eqv_refl _))))
      (l1p_hu u v (ecoef 2))
  have hc := norm_ecoef2
  have hP : R.Le (norm (ecoef 2 * pow v 2 + (exp v + -q2 v)))
      (R.ofQ (mq (1 + eB 1)) * (norm v * norm v)) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (R.le_trans (R.mul_le_mul_nonneg hc (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
        [norm (pow v 2)] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qrh2))
        (norm_pow_le_pw v 2)))) hR) ?_)
    have hb1 : R.Le (norm v * norm v * norm v) (norm v * norm v) :=
      R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) hv) (R.le_of_eqv (RE.eqv [norm v]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.const (mq 1))) (e2 := .mul (.var 0) (.var 0))
        fun v => by qrh2))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb1))
      (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [norm v] (e1 := .add (.mul (.mul (.const 1) (.var 0)) (.var 0))
      (.mul (.const (mq (eB 1))) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.add (.const 1) (.const (mq (eB 1)))) (.mul (.var 0) (.var 0))) fun v => by qringc)
      (R.mul_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_refl _))
        (RE.eqv [] (e1 := .add (.const 1) (.const (mq (eB 1)))) (e2 := .const (mq (1 + eB 1)))
          fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
            first | iring | (push_cast; iring))) (R.eqv_refl _))
  have hm := l1p_main v (ecoef 2) (ecoef 2 * pow v 2 + (exp v + -q2 v))
  have hpr := l1p_pr v (ecoef 2) (exp v + -q2 v)
  have e1 : Eqv (v + -u + ecoef 2 * pow u 2)
      (v + -(v + (ecoef 2 * pow v 2 + (exp v + -q2 v))) + ecoef 2 * ((ofR (R.ofQ 1) *
        (v + (ecoef 2 * pow v 2 + (exp v + -q2 v)))) * (v + (ecoef 2 * pow v 2 + (exp v + -q2 v))))) :=
    add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hu)))
      (mul_respects (eqv_refl _) (pow_respects (eqv_symm hu) 2))
  have hcc : R.Le (norm (ecoef 2 + ecoef 2)) (R.ofQ (mq 2)) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hc hc) (R.le_of_eqv (mq_add 1 1)))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 hm)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (norm_add_le _ _) (R.le_refl _)) ?_))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_of_eqv (R.eqv_trans (norm_respects hpr)
    (norm_neg _))) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg hcc hb0)) (norm_nonneg _)))) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_nonneg (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hc (norm_nonneg _)))
          (norm_nonneg _)))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (RE.eqv
    [norm (ecoef 2 * pow v 2 + (exp v + -q2 v))]
    (e1 := .mul (.mul (.const (mq 1)) (.var 0)) (.var 0)) (e2 := .mul (.var 0) (.var 0))
    fun v => by qrh2))) ?_
  exact cubic_combine hb0 hv hR (norm_nonneg _) hP

/-- **`log 1 = 0`.** -/
theorem log_one (hp : R.PosBound (ofR (R.ofQ 1)).re) : Eqv (Cx.log (ofR (R.ofQ 1)) hp) (ofR (R.ofQ 0)) := by
  refine ⟨?_, ?_⟩
  · change R.Eqv (R.ofQ qhalf * R.log _ _) (R.ofQ 0)
    have h0 : R.Eqv (R.log (R.ofQ 1 * R.ofQ 1 + R.ofQ 0 * R.ofQ 0) (hp.sumSq (R.ofQ 0))) (R.ofQ 0) :=
      R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_trans (RE.eqv []
        (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
        fun v => by qr2) (R.eqv_symm R.exp_zero)))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) h0) (RE.eqv [] (e1 := .mul (.const qhalf) (.const 0))
      (e2 := .const 0) fun v => by qr2)
  · change R.Eqv (R.arctan (R.ofQ 0 * R.inv (R.ofQ 1) hp)) (R.ofQ 0)
    exact R.eqv_trans (R.arctan_respects (RE.eqv [R.inv (R.ofQ 1) hp] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qringc)) R.arctan_zero

theorem ld1 : LD 1 2 (ofR (R.ofQ 1)) :=
  ⟨R.ofQ_le (by unfold Q.Le invSucc; decide), R.le_of_eqv_of_le (norm_ofR _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide))) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))⟩

theorem ld1p {u : Cx} (hu : R.Le (norm u) (R.ofQ (invSucc 1))) : LD 1 2 (ofR (R.ofQ 1) + u) := by
  refine ⟨?_, ?_⟩
  · have h1 : R.Le (-u.re) (R.ofQ (invSucc 1)) := R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_re_le u) hu)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by qrh2)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [u.re]
        (e1 := .add (.const 1) (.neg (.neg (.var 0)))) (e2 := .add (.const 1) (.var 0)) fun v => by qringc)))
  · refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_ofR _)
      (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide))))) (R.le_trans hu
        (R.ofQ_le (by unfold Q.Le invSucc; decide)))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1))
          (e2 := .const (mq 2)) fun v => by qrh2)))

/-- **`‖log(1 + u)‖ ≤ K‖u‖`** for `‖u‖ ≤ 1/2`. -/
theorem log1p_lip {u : Cx} (hu : R.Le (norm u) (R.ofQ (invSucc 1))) :
    R.Le (norm (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))) (R.ofQ (mq (lgK 1 2)) * norm u) := by
  have l := lg_lip ld1 (ld1p hu)
  have e0 := log_one (R.posBound_of_ge 1 ld1.1)
  refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))
    (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu) + -lgD 1 2 (ofR (R.ofQ 1)) ld1) from ?_))) (R.le_trans l ?_)
  · refine eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects e0)) ?_)
    exact ⟨RE.eqv [(lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu)).re] (e1 := .add (.var 0) (.neg (.const 0)))
        (e2 := .var 0) fun v => by qringc,
      RE.eqv [(lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu)).im] (e1 := .add (.var 0) (.neg (.const 0)))
        (e2 := .var 0) fun v => by qringc⟩
  · refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (norm_respects ?_))
    exact ⟨RE.eqv [u.re] (e1 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) (e2 := .var 0)
        fun v => by qringc,
      RE.eqv [u.im] (e1 := .add (.add (.const 0) (.var 0)) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qringc⟩

/-- **`exp` is injective up to `2πi`**: `eᵃ = eᵇ` and `|Im a − Im b| ≤ π + 1/4` give `a = b`. -/
theorem exp_inj_small {a b : Cx} (h : Eqv (exp a) (exp b))
    (hi : R.Le (R.abs (a.im + -b.im)) (R.pi + R.ofQ (invSucc 3))) : Eqv a b := by
  have h1 : Eqv (exp (a + -b)) (ofR (R.ofQ 1)) :=
    eqv_trans (exp_add _ _) (eqv_trans (mul_respects h (eqv_refl _)) (exp_mul_exp_neg' b))
  have hp := exp_one_parts h1
  have hy := R.cos_one_zero hp.2.1 hi
  exact eqv_of_sub_zero ⟨hp.1, hy⟩

theorem dm_alg (z u : Cx) : Eqv ((z + ofR (R.ofQ 1)) * u) (z * u + ofR (R.ofQ 1) * u) :=
  ⟨RE.eqv [z.re, z.im, u.re, u.im]
      (e1 := (.add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 3)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) fun v => by qringc,
    RE.eqv [z.re, z.im, u.re, u.im]
      (e1 := (.add (.mul (.add (.var 0) (.const 1)) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 2))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))))) fun v => by qringc⟩

theorem exp_neg_log (z : Cx) (hz : R.PosBound z.re) (a : Apart0 z) :
    Eqv (exp (-Cx.log z hz)) (inv z a) :=
  inv_unique (eqv_trans (mul_respects (eqv_symm (Cx.exp_log z hz)) (eqv_refl _))
    (exp_mul_exp_neg' _)) (mul_inv z a)

theorem abs_im_log (z : Cx) (hz : R.PosBound z.re) : R.Le (R.abs (Cx.log z hz).im) R.piHalf :=
  R.abs_arctan_le_piHalf _

/-- **The logarithm of a shift**: `log(z + 1) − log z = log(1 + 1/z)` for `Re z > 0` and small
  `1/z`. -/
theorem log_shift {z : Cx} (hz : R.PosBound z.re) (hz1 : R.PosBound (z + ofR (R.ofQ 1)).re)
    (a : Apart0 z) (hu : R.Le (norm (inv z a)) (R.ofQ (invSucc 1)))
    (hK : R.Le (R.ofQ (mq (lgK 1 2)) * norm (inv z a)) (R.ofQ (invSucc 3))) :
    Eqv (Cx.log (z + ofR (R.ofQ 1)) hz1 + -Cx.log z hz) (lgD 1 2 (ofR (R.ofQ 1) + inv z a) (ld1p hu)) := by
  have hv := R.le_trans (log1p_lip hu) hK
  refine exp_inj_small ?_ ?_
  · refine eqv_trans (exp_add _ _) (eqv_trans (mul_respects (Cx.exp_log _ _) (exp_neg_log z hz a))
      (eqv_trans (dm_alg z _) (eqv_trans (add_respects (mul_inv z a) (one_mul_eqv' _))
        (eqv_symm (Cx.exp_log _ _)))))
  · refine R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (abs_im_log _ _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_im_log _ _))))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) hv)))

/-- **Real scaling**: `log(Mv) = log M + log v` for real `M > 0` and `Re v > 0`. -/
theorem log_scale {M : R} (hM : R.PosBound M) {v : Cx} (hv : R.PosBound v.re)
    (hMv : R.PosBound (ofR M * v).re) :
    Eqv (Cx.log (ofR M * v) hMv) (ofR (R.log M hM) + Cx.log v hv) := by
  refine exp_inj_small ?_ ?_
  · exact eqv_trans (Cx.exp_log _ _) (eqv_symm (eqv_trans (exp_add _ _) (mul_respects
      (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_log M hM))) (Cx.exp_log v hv))))
  · refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_im_log _ _)
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [(Cx.log v hv).im]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc)) (abs_im_log _ _))))
      (R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.var 0) (.var 0))
        (e2 := .add (.add (.var 0) (.var 0)) (.const 0)) fun v => by qringc))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 3)))))

end Cx

end TDLean.Constructive
