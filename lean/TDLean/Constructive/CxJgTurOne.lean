/-
  TDLean.Constructive.CxJgTurOne -- **W1084: the Turán inequality at `n = 1`, and `turan_all` from `JgLC`** (move 15, P4).

  * `Cx.jn_rec0`: the boundary integration by parts `A·μ₀(c+1) = e^{−A} + c·μ₀(c)` for `μ₀(c) = ∫₀^∞ e^{cu − Aeᵘ} du`
    (`Cx.jm_ftc` with `G = e^{cu − Aeᵘ}`, `G(0) = e^{−A}`);
  * **`Cx.jn_beta0`**: `β₀(A) = ∫₀^∞ φ_A = (A − 1/4)e^{−A} − μ₀(1/4)/16`;
  * summed over the theta terms and with the identity `Σₘ (Aₘ − 1/4)e^{−Aₘ} = 1/8` (`Cx.jo_id_n1`, W1083):
    `Σₘ β₀(Aₘ) → 1/8 − m₀/16 = b₀/4` with an explicit rate (`Cx.jn_x_tail`);
  * **`Cx.jn_cnv1`** (given `JgLC`): `X·β₄ ≤ 3β₂²` with `X = 1/8 − m₀/16`, by the truncated inequality `Cx.jt_trunc`
    at `a = 1` and the perturbation lemmas of W1081;
  * **`Cx.turan_one`** (given `JgLC`): `γ(0)γ(2) ≤ γ(1)²`, and **`Cx.turan_all_of`**: `∀ n ≥ 1, γ(n−1)γ(n+1) ≤ γ(n)²`.

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH. Here they are proved conditionally on the log-concavity
  statement `Cx.JgLC`, which is still open in the tower. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgOddB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The boundary integration by parts -/

/-- The derivative of `e^{cu − Aeᵘ}` is `c e^{cu − Aeᵘ} − A e^{(c+1)u − Aeᵘ}`. -/
theorem jn_der0 (c : Cx) (A : R) (M : Nat) :
    ∃ ω, HasDerivRM (jmF c A 0) (fun x => c * jmF c A 0 x + (-(ofR A)) * jmF (c + ofR (R.ofQ 1)) A 0 x) M ω := by
  have d := eE_hasDerivRM' c (-(ofR A)) M
  refine ⟨_, fun k x h hx hh hs => R.le_of_eqv_of_le (norm_respects ?_) (d k x h hx hh hs)⟩
  have e1 := eE_mul_exp1 c (ofR A) x
  show Eqv (ofR (R.ofQ 1) * eE c (-(ofR A)) (x + h) + -(ofR (R.ofQ 1) * eE c (-(ofR A)) x) +
      -((c * (ofR (R.ofQ 1) * eE c (-(ofR A)) x) + (-(ofR A)) * (ofR (R.ofQ 1) * eE (c + ofR (R.ofQ 1)) (-(ofR A)) x)) * ofR h))
    (eE c (-(ofR A)) (x + h) + -eE c (-(ofR A)) x +
      -(eE c (-(ofR A)) x * (c * ofR (R.ofQ 1) + (-(ofR A)) * exp (ofR x)) * ofR h))
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm e1)))) (eqv_refl _)))) ?_
  exact CE.eqv [eE c (-(ofR A)) (x + h), eE c (-(ofR A)) x, c, ofR A, exp (ofR x), ofR h]
    (e1 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (.neg (.mul (.add (.mul (.var 2) (.mul (.const 1) (.var 1))) (.mul (.neg (.var 3)) (.mul (.const 1)
        (.mul (.var 1) (.var 4))))) (.var 5))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 1) (.add (.mul (.var 2) (.const 1))
      (.mul (.neg (.var 3)) (.var 4)))) (.var 5))))
    (fun v => by cering) (fun v => by cering)

/-- `e^{c·0 − A e⁰} = e^{−A}`. -/
theorem jn_at0 (c : Cx) (A : R) : Eqv (jmF c A 0 (R.ofQ 0)) (ofR (R.exp (-A))) := by
  show Eqv (ofR (R.ofQ 1) * exp (c * ofR (R.ofQ 0) + (-(ofR A)) * exp (ofR (R.ofQ 0)))) _
  have e0 : Eqv (exp (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) := eqv_trans (exp_ofR _) (ofR_respects' R.exp_zero)
  refine eqv_trans (mul_respects (eqv_refl _) (exp_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e0)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (exp_respects (CE.eqv [c, ofR A]
    (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const 1))) (e2 := .neg (.var 1))
    (fun v => by cering) (fun v => by cering)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (eqv_symm (ofR_negA A))) (exp_ofR _))) ?_
  exact CE.eqv [ofR (R.exp (-A))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem jn_rec_alg (G c A X Y : Cx) (h : Eqv (c * X + (-A) * Y) (-G)) : Eqv (A * Y) (G + c * X) := by
  have e1 : Eqv (A * Y) (-(c * X + (-A) * Y) + c * X) :=
    CE.eqv [c, A, X, Y] (e1 := .mul (.var 1) (.var 3))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) ?_)
  exact CE.eqv [G, c * X] (e1 := .add (.neg (.neg (.var 0))) (.var 1)) (e2 := .add (.var 0) (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- **`A·μ₀(c+1) = e^{−A} + c·μ₀(c)`.** -/
theorem jn_rec0 (c : Cx) {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) :
    Eqv (ofR A * jmu (c + ofR (R.ofQ 1)) hA 0) (ofR (R.exp (-A)) + c * jmu c hA 0) := by
  have hU2 := locuc_cmul c (jm_locuc c A 0)
  have hD2 := rdecay_cmul' c (jm_rdecay c hA 0)
  have hU3 := locuc_cmul (-(ofR A)) (jm_locuc (c + ofR (R.ofQ 1)) A 0)
  have hD3 := rdecay_cmul' (-(ofR A)) (jm_rdecay (c + ofR (R.ofQ 1)) hA 0)
  have hUg := locuc_add hU2 hU3
  have hDg := rdecay_add hD2 hD3
  have hF := jm_ftc (fun M => jn_der0 c A (M + 1)) (jm_resp c A 0) hUg hDg (jm_rdecay c hA 0)
  have s1 := HInt_add hU2 hD2 hU3 hD3 hUg hDg
  have c2 := HInt_cmul c (jm_locuc c A 0) (jm_rdecay c hA 0) hU2 hD2
  have c3 := HInt_cmul (-(ofR A)) (jm_locuc (c + ofR (R.ofQ 1)) A 0) (jm_rdecay (c + ofR (R.ofQ 1)) hA 0) hU3 hD3
  refine jn_rec_alg _ _ _ _ _ ?_
  exact eqv_trans (eqv_symm (eqv_trans s1 (add_respects c2 c3))) (eqv_trans hF (neg_respects (jn_at0 c A)))

theorem jn_beta_alg (A G P2 P1 P0 : Cx) (h1 : Eqv (A * P2) (G + jmc1 * P1)) (h2 : Eqv (A * P1) (G + jq * P0)) :
    Eqv (A * (A * P2) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * P1)))
      (A * G + -(ofR (R.ofQ (invSucc 3)) * G) + -(ofR (R.ofQ (invSucc 15)) * P0)) := by
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) h1) (neg_respects (mul_respects (eqv_refl _) h2))) ?_
  refine eqv_trans (add_respects (eqv_trans (CE.eqv [A, G, jmc1, P1] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering) (fun v => by cering))
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) h2))) (eqv_refl _)) ?_
  show Eqv (A * G + (ofR (R.ofQ (invSucc 3)) + ofR (R.ofQ 1)) * (G + ofR (R.ofQ (invSucc 3)) * P0) +
      -(ofR (R.ofQ (1 + invSucc 1)) * (G + ofR (R.ofQ (invSucc 3)) * P0))) _
  exact CE.eqv [A, G, P0]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.add (.const (invSucc 3)) (.const 1)) (.add (.var 1)
      (.mul (.const (invSucc 3)) (.var 2))))) (.neg (.mul (.const (1 + invSucc 1)) (.add (.var 1) (.mul (.const (invSucc 3)) (.var 2))))))
    (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const (invSucc 3)) (.var 1)))) (.neg (.mul (.const (invSucc 15)) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- **`β₀(A) = (A − 1/4) e^{−A} − μ₀(1/4)/16`.** -/
theorem jn_beta0 {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) :
    Eqv (jtB hA 0) (ofR A * ofR (R.exp (-A)) + -(ofR (R.ofQ (invSucc 3)) * ofR (R.exp (-A))) +
      -(ofR (R.ofQ (invSucc 15)) * jmu jq hA 0)) :=
  jn_beta_alg _ _ _ _ _ (jn_rec0 jmc1 hA) (jn_rec0 jq hA)

/-! ## The sum over the theta terms -/

/-- `X = 1/8 − m₀/16` (`= b₀/4`). -/
abbrev jnX : R := R.ofQ (invSucc 7) + -(R.ofQ (invSucc 15) * jM 0)

theorem jn_term (m : Nat) :
    Eqv (jtB (jmAh m) 0) (jTm jcN1 m + -(ofR (R.ofQ (invSucc 15)) * jmu jq (jmAh m) 0)) := by
  refine eqv_trans (jn_beta0 (jmAh m)) (add_respects ?_ (eqv_refl _))
  refine eqv_trans ?_ (ofR_respects' (R.mul_respects (R.eqv_symm (jo_Ps_n1 (lamN m))) (R.eqv_refl _)))
  refine eqv_trans (add_respects (eqv_symm (ofR_mul' _ _)) (neg_respects (eqv_symm (ofR_mul' _ _)))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (ofR_negA _))) (eqv_trans (eqv_symm (ofR_add' _ _))
    (ofR_respects' ?_))
  exact RE.eqv [jmA m, R.exp (-jmA m)] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const (invSucc 3)) (.var 1))))
    (e2 := .mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.var 1)) fun v => by joqr

theorem jn_dsum_sub (f g : Nat → Cx) (c : Cx) : ∀ N,
    Eqv (dsum (fun m => f m + -(c * g m)) N) (dsum f N + -(c * dsum g N))
  | 0 => eqv_refl _
  | N + 1 => by
    show Eqv (dsum (fun m => f m + -(c * g m)) N + (f (N + 1) + -(c * g (N + 1))))
      (dsum f N + f (N + 1) + -(c * (dsum g N + g (N + 1))))
    refine eqv_trans (add_respects (jn_dsum_sub f g c N) (eqv_refl _)) ?_
    exact CE.eqv [dsum f N, dsum g N, f (N + 1), g (N + 1), c]
      (e1 := .add (.add (.var 0) (.neg (.mul (.var 4) (.var 1)))) (.add (.var 2) (.neg (.mul (.var 4) (.var 3)))))
      (e2 := .add (.add (.var 0) (.var 2)) (.neg (.mul (.var 4) (.add (.var 1) (.var 3))))) (fun v => by cering)
      (fun v => by cering)

theorem jn_BP0 (M : Nat) :
    Eqv (jBP M 0) (dsum (jTm jcN1) M + -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M)) :=
  eqv_trans (dsum_respects jn_term M) (jn_dsum_sub _ _ _ M)

theorem jn_q_le (C : Nat) : Q.Le (mq 2 + invSucc 15 * mq (4 * C)) (mq (2 + C)) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem jn_tail_alg (D Lm S Sm c : Cx) :
    Eqv (D + -(c * Lm) + -(S + -(c * Sm))) ((D + -S) + -(c * (Lm + -Sm))) :=
  CE.eqv [D, Lm, S, Sm, c]
    (e1 := .add (.add (.var 0) (.neg (.mul (.var 4) (.var 1)))) (.neg (.add (.var 2) (.neg (.mul (.var 4) (.var 3))))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.add (.var 1) (.neg (.var 3))))))
    (fun v => by cering) (fun v => by cering)

/-- **The rate**: `|X − Σ_{m≤M} β₀(Aₘ)| ≤ (2 + C₀)/(n+1)` once `M ≥ n` and `M ≥ dμ(102, 0, n)`. -/
theorem jn_x_tail (n M : Nat) (hM : dμ (1 * 102) 0 n ≤ M) (hn : n ≤ M) :
    R.Le (R.abs (jnX + -(jBP M 0).re)) (R.ofQ (mq (2 + jmCk 0)) * R.ofQ (invSucc n)) := by
  have hD := jo_id_n1 jo_dbT_n1
  have t1 := dLim_spec jo_dbT_n1 n M hM
  have t2 := jm_mom_tail 0 M
  have eZ := jn_tail_alg (dLim _ jo_dbT_n1) (liMom jq 0) (dsum (jTm jcN1) M) (dsum (fun m => jmu jq (jmAh m) 0) M)
    (ofR (R.ofQ (invSucc 15)))
  have hre : R.Eqv (jnX + -(jBP M 0).re) ((dLim _ jo_dbT_n1 + -(ofR (R.ofQ (invSucc 15)) * liMom jq 0) +
      -(dsum (jTm jcN1) M + -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M))).re) := by
    have e1 : R.Eqv (jBP M 0).re (dsum (jTm jcN1) M + -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M)).re :=
      (jn_BP0 M).1
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm hD.1) (R.eqv_refl _)) (R.neg_respects e1)) ?_
    show R.Eqv ((dLim _ jo_dbT_n1).re + -(R.ofQ (invSucc 15) * (liMom jq 0).re) + -(dsum (jTm jcN1) M +
      -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M)).re)
      ((dLim _ jo_dbT_n1).re + -(R.ofQ (invSucc 15) * (liMom jq 0).re + -(R.ofQ 0 * (liMom jq 0).im)) +
        -(dsum (jTm jcN1) M + -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M)).re)
    exact RE.eqv [(dLim _ jo_dbT_n1).re, (liMom jq 0).re, (liMom jq 0).im, (dsum (jTm jcN1) M +
        -(ofR (R.ofQ (invSucc 15)) * dsum (fun m => jmu jq (jmAh m) 0) M)).re]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 15)) (.var 1)))) (.neg (.var 3)))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.const (invSucc 15)) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
        (.neg (.var 3))) fun v => by joqr
  refine R.le_trans (R.le_of_eqv (R.abs_respects hre)) (R.le_trans (abs_re_le _) (R.le_trans (R.le_of_eqv
    (norm_respects eZ)) (R.le_trans (norm_add_le _ _) ?_)))
  have hc : R.Eqv (norm (ofR (R.ofQ (invSucc 15)))) (R.ofQ (invSucc 15)) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
  have hMn : R.Le (R.ofQ (invSucc M)) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_anti hn)
  have a1 : R.Le (norm (dLim _ jo_dbT_n1 + -dsum (jTm jcN1) M)) (R.ofQ (invSucc n + invSucc n)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (CE.eqv [dLim _ jo_dbT_n1, dsum (jTm jcN1) M]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (fun v => by cering)
      (fun v => by cering))) (norm_neg _))) t1
  have a2 : R.Le (norm (-(ofR (R.ofQ (invSucc 15)) * (liMom jq 0 + -dsum (fun m => jmu jq (jmAh m) 0) M))))
      (R.ofQ (invSucc 15) * (R.ofQ (mq (4 * jmCk 0)) * R.ofQ (invSucc n))) :=
    R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects hc
      (R.eqv_refl _))) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_trans t2 (R.mul_le_mul_left'
        (R.ofQ_le (ofInt_nonneg _)) hMn)))))
  refine R.le_trans (R.add_le_add a1 a2) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc n + invSucc n)) (.mul (.const (invSucc 15)) (.mul (.const (mq (4 * jmCk 0))) (.const (invSucc n)))))
    (e2 := .mul (.const (mq 2 + invSucc 15 * mq (4 * jmCk 0))) (.const (invSucc n))) fun v => by joqr))
    (R.mul_le_mul_nonneg (R.ofQ_le (jn_q_le _)) (R.ofQ_le (invSucc_nonneg _)))

/-! ## Signs -/

theorem jn_B0_nonneg (m : Nat) : R.Le (R.ofQ 0) (jtB (jmAh m) 0).re := by
  obtain ⟨ω, hU, K, hD, e⟩ := jm_hcomb (jmAh m) 0
  have hge := jm_hint_ge hU hD (δ := R.ofQ 0)
    (fun u hu => R.le_trans (jm_V_nonneg (jmA2 m) 0 hu) (R.le_of_eqv (R.eqv_symm (jm_H_re _ _ u))))
    (fun u hu1 _ => R.le_trans (jm_V_nonneg (jmA2 m) 0 (R.le_trans (R.ofQ_le (by decide)) hu1))
      (R.le_of_eqv (R.eqv_symm (jm_H_re _ _ u))))
  exact R.le_trans hge (R.le_of_eqv e.1)

/-- **`Σ_{m≤M} β₀(Aₘ) ≥ 0`.** -/
theorem jn_BP0_nonneg (M : Nat) : R.Le (R.ofQ 0) (jBP M 0).re :=
  jm_dsum_ge0 (p := fun m => jtB (jmAh m) 0) jn_B0_nonneg (jn_B0_nonneg 0) M

/-- **`X ≥ 0`** (from `m₀ ≤ 1`). -/
theorem jn_X_nonneg : R.Le (R.ofQ 0) jnX := by
  refine R.le_trans (R.ofQ_le (by decide : Q.Le 0 (invSucc 7 + -(invSucc 15 * 1)))) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 7 + -(invSucc 15 * 1))) (e2 := .add (.const (invSucc 7)) (.neg (.mul (.const (invSucc 15)) (.const 1))))
    fun _ => Q.eqv_refl _)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
      jg_jM0))))

/-! ## The inequality at `n = 1` -/

/-- **`X·β₄ ≤ 3β₂²`**, given `JgLC` (`X = b₀/4`). -/
theorem jn_cnv1 (hLC : JgLC) :
    R.Le (R.ofQ (mq (0 + 1)) * (jnX * jβ 2)) (R.ofQ (mq (2 + 1)) * (jβ 0 * jβ 0)) := by
  have hK1 : R.Le (R.ofQ 0) (R.ofQ (mq (2 + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hK2 : R.Le (R.ofQ 0) (R.ofQ (mq (0 + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hB : ∀ j, R.Le (R.ofQ 0) (R.ofQ (mq (jmB j))) := fun j => R.ofQ_le (ofInt_nonneg _)
  have hBX : R.Le (R.ofQ 0) (R.ofQ (mq (2 + jmCk 0))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_of_sub_nonneg (jt_half ?_)
  refine R.le_of_le_add_small (c := R.bound ((
      (R.ofQ (mq (2 + 1)) * (R.ofQ (mq (jmB 0)) * (jβ 0 + jβ 0 + R.ofQ (mq (jmB 0)))) +
        R.ofQ (mq (0 + 1)) * (R.ofQ (mq (2 + jmCk 0)) * jβ 2 + R.ofQ (mq (jmB 2)) * (jnX + R.ofQ (mq (2 + jmCk 0))))) +
      (R.ofQ (mq (2 + 1)) * (R.ofQ (mq (jmB 0)) * (jβ 0 + jβ 0 + R.ofQ (mq (jmB 0)))) +
        R.ofQ (mq (0 + 1)) * (R.ofQ (mq (2 + jmCk 0)) * jβ 2 + R.ofQ (mq (jmB 2)) * (jnX + R.ofQ (mq (2 + jmCk 0)))))) +
      jΩ 1 * jΩ 1)) fun n => ?_
  obtain ⟨M0, hM⟩ := hLC n
  have hn : n ≤ M0 + n + dμ (1 * 102) 0 n := Nat.le_trans (Nat.le_add_left n M0) (Nat.le_add_right _ _)
  have hd : dμ (1 * 102) 0 n ≤ M0 + n + dμ (1 * 102) 0 n := Nat.le_add_left _ _
  have tr := jt_trunc (M0 + n + dμ (1 * 102) 0 n) 1 n (hM _ (Nat.le_trans (Nat.le_add_right M0 n) (Nat.le_add_right _ _)))
  have hτ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg _)
  have hτ1 : R.Le (R.ofQ (invSucc n)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one _)
  have q0 := jt_ibpS (M0 + n + dμ (1 * 102) 0 n) 0
  have q2 := jt_ibpS (M0 + n + dμ (1 * 102) 0 n) 2
  have hx'0 := jn_BP0_nonneg (M0 + n + dμ (1 * 102) 0 n)
  have hy'0 : R.Le (R.ofQ 0) (jBP (M0 + n + dμ (1 * 102) 0 n) 2).re := jt_BP_nonneg _ 0
  have ex := jn_x_tail n _ hd hn
  have ey : R.Le (R.abs (jβ 0 + -(jBP (M0 + n + dμ (1 * 102) 0 n) 2).re)) (R.ofQ (mq (jmB 0)) * R.ofQ (invSucc n)) :=
    R.le_trans (jt_tail_re 0 _) (jt_tail_le _ _ _ hn)
  have ez : R.Le (R.abs (jβ 2 + -(jBP (M0 + n + dμ (1 * 102) 0 n) 4).re)) (R.ofQ (mq (jmB 2)) * R.ofQ (invSucc n)) :=
    R.le_trans (jt_tail_re 2 _) (jt_tail_le _ _ _ hn)
  have tr2 := R.le_trans tr (R.le_of_eqv (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) q0) (R.mul_respects (R.neg_respects q2) (R.eqv_refl _)))
    (R.mul_respects (R.eqv_refl _) q2)) (R.mul_respects q0 (R.eqv_refl _))) (jt_T_alg _ _ _ _ _)))
  have pe := jt_pert hK1 hK2 hx'0 (jt_β_nonneg _) hy'0 (jt_β_nonneg _) ex ey ez
  have pb := jt_penb hK1 hK2 jn_X_nonneg (jt_β_nonneg 0) hx'0 hy'0 hBX (hB _) (hB _) hτ0 hτ1
    (jt_le_of_abs ey) (jt_le_of_abs ex) (z := jβ 2) (BZ := R.ofQ (mq (jmB 2)))
  have fin := jt_final tr2 pe pb
  refine R.le_trans fin (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_left' hτ0
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (RE.eqv [R.ofQ (invSucc n), R.ofQ (mq (R.bound _))] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 1) (.var 0)) fun v => by joqr) (R.eqv_symm (ofQ_mul2 _ _))

theorem jn_g0_alg (M : R) : R.Eqv (R.ofQ (mq (8 * 1) * 1) * (R.ofQ (invSucc 1) + -(R.ofQ (invSucc 7) * (R.ofQ (mq 2 * 1) * M))))
    (R.ofQ (mq 32) * (R.ofQ (invSucc 7) + -(R.ofQ (invSucc 15) * M))) :=
  RE.eqv [M] (e1 := .mul (.const (mq (8 * 1) * 1)) (.add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 7))
    (.mul (.const (mq 2 * 1)) (.var 0)))))) (e2 := .mul (.const (mq 32)) (.add (.const (invSucc 7))
      (.neg (.mul (.const (invSucc 15)) (.var 0))))) fun v => by joqr

/-- `γ(0) = 32 X`. -/
theorem jn_gam0 : R.Eqv (jgam 0) (R.ofQ (mq 32) * jnX) := jn_g0_alg (jM 0)

theorem jn_eL_alg (X b : R) : R.Eqv (R.ofQ (mq 32) * X * (R.ofQ (invSucc 5) * b))
    (R.ofQ (mq 16 * invSucc 2) * (R.ofQ (mq (0 + 1)) * (X * b))) :=
  RE.eqv [X, b] (e1 := .mul (.mul (.const (mq 32)) (.var 0)) (.mul (.const (invSucc 5)) (.var 1)))
    (e2 := .mul (.const (mq 16 * invSucc 2)) (.mul (.const (mq (0 + 1))) (.mul (.var 0) (.var 1)))) fun v => by joqr

theorem jn_eR_alg (b : R) : R.Eqv (R.ofQ (mq 4) * b * (R.ofQ (mq 4) * b))
    (R.ofQ (mq 16 * invSucc 2) * (R.ofQ (mq (2 + 1)) * (b * b))) :=
  RE.eqv [b] (e1 := .mul (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 0)))
    (e2 := .mul (.const (mq 16 * invSucc 2)) (.mul (.const (mq (2 + 1))) (.mul (.var 0) (.var 0)))) fun v => by joqr

theorem jn_q0 : Q.Eqv (jgq 0) (mq 4) := by decide +kernel
theorem jn_q1 : Q.Eqv (jgq 1) (invSucc 5) := by decide +kernel

/-- **Turán at `n = 1`: `γ(0)γ(2) ≤ γ(1)²`**, given `JgLC`. -/
theorem turan_one (hLC : JgLC) : R.Le (jgam 0 * jgam (1 + 1)) (jgam (0 + 1) * jgam (0 + 1)) := by
  have c := jn_cnv1 hLC
  have e1 := jt_gam_eqv 0
  have e2 := jt_gam_eqv 1
  have eL : R.Eqv (jgam 0 * jgam (1 + 1)) (R.ofQ (mq 16 * invSucc 2) * (R.ofQ (mq (0 + 1)) * (jnX * jβ (2 * 1)))) :=
    R.eqv_trans (R.mul_respects jn_gam0 (R.eqv_trans e2 (R.mul_respects (R.ofQ_eqv jn_q1) (R.eqv_refl _))))
      (jn_eL_alg _ _)
  have eR : R.Eqv (R.ofQ (mq 16 * invSucc 2) * (R.ofQ (mq (2 + 1)) * (jβ (2 * 0) * jβ (2 * 0)))) (jgam (0 + 1) * jgam (0 + 1)) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_trans e1 (R.mul_respects (R.ofQ_eqv jn_q0) (R.eqv_refl _)))
      (R.eqv_trans e1 (R.mul_respects (R.ofQ_eqv jn_q0) (R.eqv_refl _)))) (jn_eR_alg _))
  exact R.le_trans (R.le_of_eqv eL) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) c) (R.le_of_eqv eR))

/-- **Turán for every `n ≥ 1`, given the log-concavity `JgLC`**: `γ(n−1)γ(n+1) ≤ γ(n)²`. (An unconditional family in the
  literature, Csordas–Norfolk–Varga 1986; it does not bear on RH. `JgLC` is open in the tower.) -/
theorem turan_all_of (hLC : JgLC) : ∀ n, 1 ≤ n → R.Le (jgam (n - 1) * jgam (n + 1)) (jgam n * jgam n)
  | 0, h => absurd h (by decide)
  | 1, _ => turan_one hLC
  | n + 2, _ => turan_ge2 hLC (n + 2) (Nat.le_add_left 2 n)

end Cx

end TDLean.Constructive
