/-
  TDLean.Constructive.CxJgPos1 -- **W1078: `γ(n) > 0` for every `n`, and `jensen_rh`** (move 15, P1, P2).

  The moments `m_k = m_k(1/4)` of `Cx.liMom` are the sums over `m` of the one-term moments `μ_k(1/4; A_m)`,
  `A_m = π(m+1)² = e^{L_m}` (`Cx.jmA`): `‖m_k − Σ_{m≤M} μ_k(A_m)‖ ≤ C_k/(M+1)` (`Cx.jm_mom_tail`, via the tail of the
  theta series under the weight `uᵏ ≤ k! eᵘ`). Each term of `D = (j+2)(j+1)m_j − m_{j+2}/16` is `≥ 0` and the
  `m = 0` term is `≥ e^{−32}` (W1077), so **`e^{−32} ≤ Re D`** (`Cx.jm_Dtot_ge`). Since
  `b_{n+1} = 4·Re D/(2n+2)!` (with `j = 2n`),

      **`Cx.jg_gam_pos : ∀ n, ∃ e, 1/(e+1) ≤ γ(n+1)`**,   **`Cx.jg_gam_nonneg : ∀ n, 0 ≤ γ(n)`**,

  with no numerics beyond `e² ≤ 8`. With `Cx.jensen_rh_of0` (W1075):

      **`Cx.jensen_rh : (∀ d, 1 ≤ d → JHyp d 0) → RiemannHypothesis`**

  (Pólya's criterion, the direction "all Jensen polynomials of `Ξ` hyperbolic ⇒ RH"; a reformulation).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgPos
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The theta parameters `A_m = π(m+1)²` -/

/-- `A_m = e^{L_m} = π(m+1)²`. -/
abbrev jmA (m : Nat) : R := R.exp (R.Lm m)

theorem jmA2 (m : Nat) : R.Le (R.ofQ 2) (jmA m) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (m + 1))) := R.ofQ_le (Q.le_trans (by decide : Q.Le 1 (mq 1)) (li_mq_le (by omega)))
  have h11 := rmul_le2 h1 h1 (R.le_trans (R.ofQ_le (by decide)) h1) (R.ofQ_le (by decide))
  have h2 := rmul_le2 R.two_le_pi h11 (R.le_trans (R.ofQ_le (by decide)) R.two_le_pi)
    (R.mul_nonneg (R.ofQ_le (by decide : Q.Le 0 1)) (R.ofQ_le (by decide : Q.Le 0 1)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .mul (.const 2) (.mul (.const 1) (.const 1)))
    fun v => by qr2)) (R.le_trans h2 (R.le_of_eqv (R.eqv_symm (R.exp_Lm m))))

theorem jmA4 : R.Le (jmA 0) (R.ofQ 4) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_Lm 0) (RE.eqv [R.pi]
    (e1 := .mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (e2 := .var 0) fun v => by qrc)))
    R.pi_le_four

abbrev jmAh (m : Nat) : R.Le (R.ofQ (invSucc 0)) (jmA m) := jm_hA2 (jmA2 m)

/-! ## The theta series term by term -/

theorem jm_negmul (A E : R) (z : Cx) (hz : Eqv z (ofR E)) : Eqv (-ofR (A * E)) ((-(ofR A)) * z) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl _) hz)
    ⟨RE.eqv [A, E] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc,
     RE.eqv [A, E] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .neg (.const 0)) fun v => by qrc⟩)

/-- **The `m`-th theta term is the integrand `jmF` on `u ≥ 0`.** -/
theorem jm_term_eqv (m k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (ofR (R.pw u k) * thTc jq m u) (jmF jq (jmA m) k u) :=
  mul_respects (eqv_refl _) (eqv_trans (thT_respects_u jq m (R.rpos_of_nonneg hu))
    (exp_respects (add_respects (eqv_refl _) (jm_negmul _ _ _ (exp_ofR u)))))

theorem jm_shift_alg (T X : Cx) :
    Eqv (-T + (jmc1 * T + -X)) (jq * T + -X) :=
  CE.eqv [T, X] (e1 := .add (.neg (.var 0)) (.add (.mul (.add (.const (invSucc 3)) (.const 1)) (.var 0)) (.neg (.var 1))))
    (e2 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)

theorem jm_assoc_alg (P E T : Cx) : Eqv (P * (E * T)) ((P * E) * T) :=
  CE.eqv [P, E, T] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- **`‖uᵏ θ_m(u)‖ ≤ 2k!·K (n+1)^{−2} (m+1)^{−2}`** for `u ≥ n` (from the decay of the `c₁ = 5/4` theta terms). -/
theorem jm_term_bd (m k n : Nat) {u : R} (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR (R.pw u k) * thTc jq m u))
      ((R.ofQ (mq (2 * fact k)) * (R.ofQ (mq (thKR (cxM jmc1))) * r2 n)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ht : R.Eqv (R.rpos u) u := R.rpos_of_nonneg hu0
  have eT : Eqv (thTc jq m u) (exp (-(ofR (R.rpos u))) * thTc jmc1 m u) :=
    eqv_symm (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (jm_shift_alg _ _)))
  have e := eqv_trans (mul_respects (eqv_refl (ofR (R.pw u k))) eT) (jm_assoc_alg _ _ _)
  have hp : R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (fact k)) * R.exp u) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hu0 k))) (pw_le_fact_exp hu0 k)
  have hx : R.Le (norm (exp (-(ofR (R.rpos u))))) (R.ofQ (mq 2) * R.exp (-(R.rpos u))) := norm_exp_le2 _
  have h1 : R.Le (R.exp u * R.exp (-(R.rpos u))) (R.ofQ 1) :=
    R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects ht)) (R.sub_self_eqv u))) R.exp_zero))
  have hPE : R.Le (norm (ofR (R.pw u k) * exp (-(ofR (R.rpos u))))) (R.ofQ (mq (2 * fact k))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hp hx (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _)) (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp u, R.exp (-(R.rpos u))]
      (e1 := .mul (.mul (.const (mq (fact k))) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq (2 * fact k))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize fact k = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * fact k))) (.const 1)) (e2 := .const (mq (2 * fact k))) fun v => by qr2)))
  have hT := rpb_at (thTc_rpb (norm_le_cxM jmc1)) (R.le_trans hu (R.le_rpos u)) m
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 hPE hT (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [r2 n, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .mul (.const (mq (2 * fact k))) (.mul (.mul (.const (mq (thKR (cxM jmc1)))) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (2 * fact k))) (.mul (.const (mq (thKR (cxM jmc1)))) (.var 0))) (.var 1))
    fun v => by qring

/-- The tail constant `C_k = 2k!·K`. -/
abbrev jmCk (k : Nat) : Nat := 2 * fact k * thKR (cxM jmc1)

/-- **`‖m_k − Σ_{m≤M} μ_k(A_m)‖ ≤ 4·C_k/(M+1)`.** -/
theorem jm_mom_tail (k M : Nat) :
    R.Le (norm (liMom jq k + -dsum (fun m => jmu jq (jmAh m) k) M))
      (R.ofQ (mq (4 * jmCk k)) * R.ofQ (invSucc M)) := by
  have hU : ∀ m, LocUC (jmF jq (jmA m) k) (jmω jq (jmA m) k) := fun m => jm_locuc jq (jmA m) k
  have hD : ∀ m, RDecay (jmF jq (jmA m) k) (jmK jq k) := fun m => jm_rdecay jq (jmAh m) k
  have e := ls_HInt_dsum hU hD M
  have hc : R.Le (R.ofQ 0) ((R.ofQ (mq (2 * fact k)) * R.ofQ (mq (thKR (cxM jmc1)))) *
      (R.ofQ (mq (0 + 1)) * R.rpowNeg (R.ofQ (invSucc 0)) M)) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ M))
  have d := HInt_diff_le (momF_locuc jq k) (momF_rdecay jq k) (locuc_dsum hU M) (ls_rdecay_dsum hD M) hc
    (fun n u hu => by
      have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
      have hf := rpb_dbound (thTc_rpb (norm_le_cxM jq)) u
      have hcf := DBound_cmul (ofR (R.pw u k)) hf
      have e2 : Eqv (liMomF jq k u) (dLim (fun m => ofR (R.pw u k) * thTc jq m u) hcf) := eqv_symm (dLim_cmul _ hf hcf)
      have hcn : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fact k)) * (R.ofQ (mq (thKR (cxM jmc1))) * r2 n)) :=
        R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (c_nonneg _ n)
      have t3 := dLim_tail_real hcf hcn (fun m => jm_term_bd m k n hu) M
      have e4 := dsum_respects (fun m => jm_term_eqv m k hu0) M
      refine R.le_of_eqv_of_le (norm_respects (add_respects e2 (neg_respects (eqv_symm e4)))) (R.le_trans t3
        (R.le_of_eqv ?_))
      exact RE.eqv [r2 n, R.rpowNeg (R.ofQ (invSucc 0)) M]
        (e1 := .mul (.mul (.const (mq (2 * fact k))) (.mul (.const (mq (thKR (cxM jmc1)))) (.var 0)))
          (.mul (.const (mq (0 + 1))) (.var 1)))
        (e2 := .mul (.mul (.mul (.const (mq (2 * fact k))) (.const (mq (thKR (cxM jmc1)))))
          (.mul (.const (mq (0 + 1))) (.var 1))) (.var 0)) fun v => by qring)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans d
    (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (rpow1_eqv M)))
    (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq (2 * fact k))) (.const (mq (thKR (cxM jmc1)))))
      (.mul (.const (mq (0 + 1))) (.const (invSucc M)))) (.const (mq 4)))
    (e2 := .mul (.const (mq (4 * jmCk k))) (.const (invSucc M))) fun v => by
      simp only [RE.ev]; unfold jmCk; generalize fact k = F; generalize thKR (cxM jmc1) = K
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The total difference -/

/-- **`D = (j+2)(j+1)m_j − m_{j+2}/16`.** -/
abbrev jmDt (j : Nat) : Cx :=
  ofR (R.ofQ (mq (j + 1 + 1))) * (ofR (R.ofQ (mq (j + 1))) * liMom jq j) + -(ofR (R.ofQ (invSucc 15)) * liMom jq (j + 1 + 1))

theorem jm_dsum_lin (a b c : Cx) (f g : Nat → Cx) : ∀ N,
    Eqv (dsum (fun m => a * (b * f m) + -(c * g m)) N) (a * (b * dsum f N) + -(c * dsum g N))
  | 0 => eqv_refl _
  | N + 1 => by
    show Eqv (dsum (fun m => a * (b * f m) + -(c * g m)) N + (a * (b * f (N + 1)) + -(c * g (N + 1)))) _
    refine eqv_trans (add_respects (jm_dsum_lin a b c f g N) (eqv_refl _)) ?_
    exact CE.eqv [a, b, c, dsum f N, dsum g N, f (N + 1), g (N + 1)]
      (e1 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.neg (.mul (.var 2) (.var 4))))
        (.add (.mul (.var 0) (.mul (.var 1) (.var 5))) (.neg (.mul (.var 2) (.var 6)))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.add (.var 3) (.var 5)))) (.neg (.mul (.var 2) (.add (.var 4) (.var 6)))))
      (fun v => by cering) (fun v => by cering)

theorem jm_diff_alg (a b c X Y S T : Cx) :
    Eqv ((a * (b * X) + -(c * Y)) + -(a * (b * S) + -(c * T))) (a * (b * (X + -S)) + -(c * (Y + -T))) :=
  CE.eqv [a, b, c, X, Y, S, T]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.neg (.mul (.var 2) (.var 4))))
      (.neg (.add (.mul (.var 0) (.mul (.var 1) (.var 5))) (.neg (.mul (.var 2) (.var 6))))))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))
      (.neg (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))))) (fun v => by cering) (fun v => by cering)

theorem jm_dsum_ge0 {p : Nat → Cx} {δ : R} (h0 : ∀ n, R.Le (R.ofQ 0) (p n).re) (h1 : R.Le δ (p 0).re) :
    ∀ N, R.Le δ (dsum p N).re
  | 0 => h1
  | N + 1 => by
    show R.Le δ ((dsum p N).re + (p (N + 1)).re)
    exact R.le_trans (R.le_of_eqv (RE.eqv [δ] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (jm_dsum_ge0 h0 h1 N) (h0 _))

theorem jm_norm_mq (n : Nat) : R.Le (norm (ofR (R.ofQ (mq n)))) (R.ofQ (mq n)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

/-- The constant of the total error. -/
abbrev jmB (j : Nat) : Nat := (j + 1 + 1) * ((j + 1) * (4 * jmCk j)) + 4 * jmCk (j + 1 + 1)

/-- **`e^{−32} ≤ Re((j+2)(j+1)m_j − m_{j+2}/16)`.** -/
theorem jm_Dtot_ge (j : Nat) : R.Le jmδ (jmDt j).re := by
  refine R.le_of_le_add_small (c := jmB j) fun M => ?_
  have hDM := jm_dsum_ge0 (p := fun m => jmD (jmAh m) j) (fun m => jm_D_nonneg (jmA2 m) j)
    (jm_D_ge (jmA2 0) jmA4 j) M
  have eL := jm_dsum_lin (ofR (R.ofQ (mq (j + 1 + 1)))) (ofR (R.ofQ (mq (j + 1)))) (ofR (R.ofQ (invSucc 15)))
    (fun m => jmu jq (jmAh m) j) (fun m => jmu jq (jmAh m) (j + 1 + 1)) M
  have t1 := jm_mom_tail j M
  have t2 := jm_mom_tail (j + 1 + 1) M
  -- the error
  have hE : R.Le (norm (jmDt j + -dsum (fun m => jmD (jmAh m) j) M)) (R.ofQ (ofInt ((jmB j : Nat) : Int) * invSucc M)) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects eL))
      (jm_diff_alg _ _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
        (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (jm_norm_mq _) (R.le_trans (norm_mul_le _ _)
          (rmul_le2 (jm_norm_mq _) t1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
          (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_refl _)))
        (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _)
          (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))) t2 (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _)))))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.ofQ_le (by decide : Q.Le (invSucc 15) 1))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))))) (R.le_of_eqv ?_))))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq (j + 1 + 1))) (.mul (.const (mq (j + 1)))
        (.mul (.const (mq (4 * jmCk j))) (.const (invSucc M)))))
        (.mul (.const 1) (.mul (.const (mq (4 * jmCk (j + 1 + 1)))) (.const (invSucc M)))))
      (e2 := .const (ofInt ((jmB j : Nat) : Int) * invSucc M)) fun v => by
        simp only [RE.ev]; unfold jmB; generalize jmCk j = a; generalize jmCk (j + 1 + 1) = b
        unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  -- `Re D ≥ Re D_M − ‖D − D_M‖`
  generalize jmDt j = X at hE ⊢
  generalize dsum (fun m => jmD (jmAh m) j) M = Y at hE hDM
  have hre : R.Le (Y.re + -X.re) (norm (X + -Y)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [X.re, Y.re]
      (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
      (R.abs_neg_eqv _))) (abs_re_le _))
  refine R.le_trans hDM (R.le_trans (R.le_of_eqv (RE.eqv [X.re, Y.re] (e1 := .var 1)
    (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qring)) (R.add_le_add (R.le_refl _)
      (R.le_trans hre hE)))

/-! ## `γ(n) > 0` -/

theorem jm_tm_rec (k : Nat) : Q.Eqv (tm (mq 1) k) (mq ((k + 1) * (k + 1 + 1)) * tm (mq 1) (k + 1 + 1)) := by
  show Q.Eqv (tm (mq 1) k) (mq ((k + 1) * (k + 1 + 1)) * (tm (mq 1) k * mq 1 * invSucc k * mq 1 * invSucc (k + 1)))
  generalize tm (mq 1) k = t
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jm_jP_succ (n : Nat) : jP (n + 1) = R.ofQ (mq 2 * tm (mq 1) (2 * n + 1 + 1)) * jM (2 * n + 1 + 1) := by
  show R.ofQ (mq 2 * tm (mq 1) (2 * (n + 1))) * jM (2 * (n + 1)) = _
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega]

theorem jm_jb_alg (p q : Nat) (s t : Q) (x y : R) (et : Q.Eqv s (mq (p * q) * t)) :
    R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq 2 * s) * x) + -(R.ofQ (invSucc 7) * (R.ofQ (mq 2 * t) * y)))
      (R.ofQ (mq 4 * t) * (R.ofQ (mq q) * (R.ofQ (mq p) * x) + -(R.ofQ (invSucc 15) * y))) := by
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects
    (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) et)) (R.eqv_refl _))) (R.eqv_refl _)) ?_
  refine RE.eqv [x, y]
    (e1 := .add (.mul (.const (mq 2)) (.mul (.const (mq 2 * (mq (p * q) * t))) (.var 0)))
      (.neg (.mul (.const (invSucc 7)) (.mul (.const (mq 2 * t)) (.var 1)))))
    (e2 := .mul (.const (mq 4 * t)) (.add (.mul (.const (mq q)) (.mul (.const (mq p)) (.var 0)))
      (.neg (.mul (.const (invSucc 15)) (.var 1))))) fun v => ?_
  simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]
  push_cast; iring

theorem jm_re_alg (a b c : Q) (z w : Cx) :
    R.Eqv (ofR (R.ofQ a) * (ofR (R.ofQ b) * z) + -(ofR (R.ofQ c) * w)).re
      (R.ofQ a * (R.ofQ b * z.re) + -(R.ofQ c * w.re)) :=
  RE.eqv [z.re, z.im, w.re, w.im]
    (e1 := .add (.add (.mul (.const a) (.add (.mul (.const b) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const b) (.var 1)) (.mul (.const 0) (.var 0))))))
      (.neg (.add (.mul (.const c) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
    (e2 := .add (.mul (.const a) (.mul (.const b) (.var 0))) (.neg (.mul (.const c) (.var 2)))) fun v => by qrc

/-- `b_{n+1} = 4·tm(2n+2)·Re D(2n)`. -/
theorem jm_jb_eqv (n : Nat) : R.Eqv (jb (n + 1)) (R.ofQ (mq 4 * tm (mq 1) (2 * n + 1 + 1)) * (jmDt (2 * n)).re) := by
  have h := jm_jb_alg (2 * n + 1) (2 * n + 1 + 1) (tm (mq 1) (2 * n)) (tm (mq 1) (2 * n + 1 + 1)) (jM (2 * n))
    (jM (2 * n + 1 + 1)) (jm_tm_rec (2 * n))
  show R.Eqv (R.ofQ (mq 2) * jP n + -(R.ofQ (invSucc 7) * jP (n + 1))) _
  rw [jm_jP_succ]
  exact R.eqv_trans h (R.mul_respects (R.eqv_refl _) (R.eqv_symm (jm_re_alg _ _ _ _ _)))

/-- `e^{2k} ≤ 8ᵏ`. -/
theorem jm_exp2k : ∀ k, R.Le (R.exp (R.ofQ (mq (2 * k)))) (R.ofQ (mq (8 ^ k)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (R.ofQ_eqv (by decide))) (R.eqv_trans R.exp_zero
      (R.ofQ_eqv (by decide))))
  | k + 1 => by
    have e : R.Eqv (R.exp (R.ofQ (mq (2 * (k + 1))))) (R.exp (R.ofQ (mq (2 * k))) * R.exp (R.ofQ (mq 2))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const (mq (2 * (k + 1))))
        (e2 := .add (.const (mq (2 * k))) (.const (mq 2))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)) (R.exp_add _ _)
    refine R.le_trans (R.le_of_eqv e) (R.le_trans (rmul_le2 (jm_exp2k k) jm_e2_le8 (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (8 ^ k))) (.const (mq 8)))
        (e2 := .const (mq (8 ^ (k + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Nat.pow_succ]; push_cast; iring)))

theorem jm_inv_alg (M : Nat) (x : R) : R.Eqv (R.ofQ (invSucc M) * (x * R.ofQ (mq (M + 1)))) x :=
  RE.eqv [x] (e1 := .mul (.const (invSucc M)) (.mul (.var 0) (.const (mq (M + 1))))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den]; push_cast; iring

/-- **`e^{−32} ≥ 1/8¹⁶`.** -/
theorem jm_δ_ge : R.Le (R.ofQ (invSucc (8 ^ 16 - 1))) jmδ := by
  have h := R.le_trans (jm_exp2k 16) (R.le_of_eqv (R.ofQ_eqv (by decide : Q.Eqv (mq (8 ^ 16)) (mq (8 ^ 16 - 1 + 1)))))
  have e : R.Eqv (jmδ * R.exp (R.ofQ (mq (2 * 16)))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv []
      (e1 := .add (.neg (.const (mq 32))) (.const (mq (2 * 16)))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; decide)) R.exp_zero)
  have hδ : R.Le (R.ofQ 0) jmδ := R.exp_nonneg _
  have h2 : R.Le (R.ofQ 1) (jmδ * R.ofQ (mq (8 ^ 16 - 1 + 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.mul_le_mul_left' hδ h)
  have h3 := R.mul_le_mul_ofQ (invSucc_nonneg (8 ^ 16 - 1)) h2
  exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (8 ^ 16 - 1)))
    (e2 := .mul (.const (invSucc (8 ^ 16 - 1))) (.const 1)) fun v => by qr2)) h3) (R.le_of_eqv (jm_inv_alg _ _))

theorem jm_tm_num : ∀ k, 0 < (tm (mq 1) k).num
  | 0 => by decide
  | k + 1 => by
    show 0 < (tm (mq 1) k * mq 1 * invSucc k).num
    simp only [mul_num]; exact Int.mul_pos (Int.mul_pos (jm_tm_num k) (by decide)) (by show (0 : Int) < 1; decide)

theorem jm_pq_num : ∀ k, 0 < (liPq (invSucc 3) k).num
  | 0 => by decide
  | k + 1 => by
    show 0 < (liPq (invSucc 3) k * invSucc 3).num
    simp only [mul_num]; exact Int.mul_pos (jm_pq_num k) (by decide)

/-- The rational lower bound of `γ(n+1)`. -/
abbrev jmLow (n : Nat) : Q :=
  mq (8 * fact (n + 1)) * liPq (invSucc 3) (n + 1) * (mq 4 * tm (mq 1) (2 * n + 1 + 1) * invSucc (8 ^ 16 - 1))

theorem jm_low_pos (n : Nat) : Q.Lt 0 (jmLow n) := by
  have hf : 0 < (mq (8 * fact (n + 1))).num := by
    show (0 : Int) < ((8 * fact (n + 1) : Nat) : Int)
    exact Int.ofNat_lt.2 (Nat.mul_pos (by decide) (fact_pos _))
  have h : 0 < (jmLow n).num := by
    simp only [jmLow, mul_num]
    exact Int.mul_pos (Int.mul_pos hf (jm_pq_num _)) (Int.mul_pos (Int.mul_pos (by decide) (jm_tm_num _)) (by decide))
  exact qpos_of_num h

/-- **`γ(n+1) ≥ jmLow n > 0`.** -/
theorem jg_gam_low (n : Nat) : R.Le (R.ofQ (jmLow n)) (jgam (n + 1)) := by
  have hD := R.le_trans jm_δ_ge (jm_Dtot_ge (2 * n))
  have hq0 : Q.Le 0 (mq 4 * tm (mq 1) (2 * n + 1 + 1)) := Q.mul_nonneg (ofInt_nonneg 4) (tm_nonneg _ _)
  have hb : R.Le (R.ofQ (mq 4 * tm (mq 1) (2 * n + 1 + 1) * invSucc (8 ^ 16 - 1))) (jb (n + 1)) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_ofQ hq0 hD) (R.le_of_eqv (R.eqv_symm (jm_jb_eqv n))))
  have hp0 : Q.Le 0 (mq (8 * fact (n + 1)) * liPq (invSucc 3) (n + 1)) :=
    Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg 3) _)
  exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_ofQ hp0 hb)

/-- **P1: `γ(n+1)` is bounded below by a positive rational.** -/
theorem jg_gam_pos (n : Nat) : ∃ e, R.Le (R.ofQ (invSucc e)) (jgam (n + 1)) :=
  ⟨(jmLow n).den, R.le_trans (qposB (jm_low_pos n)) (jg_gam_low n)⟩

/-- **`γ(n) ≥ 0`.** -/
theorem jg_gam_nonneg : ∀ n, R.Le (R.ofQ 0) (jgam n)
  | 0 => R.le_trans (R.ofQ_le (invSucc_nonneg 0)) jg_gam0
  | n + 1 => R.le_trans (R.ofQ_le (Q.le_of_lt (jm_low_pos n))) (jg_gam_low n)

theorem jg_gam_all : ∀ d, ∃ e, R.Le (R.ofQ (invSucc e)) (jgam d)
  | 0 => ⟨0, jg_gam0⟩
  | n + 1 => jg_gam_pos n

/-- **Pólya's criterion, one direction: if every Jensen polynomial `J^{d,0}` of `Ξ` is hyperbolic, RH holds.**
  (A reformulation of RH; RH is open.) -/
theorem jensen_rh (hJ : ∀ d, 1 ≤ d → JHyp d 0) : RiemannHypothesis :=
  jensen_rh_of0 jg_gam_nonneg jg_gam_all hJ

end Cx

end TDLean.Constructive
