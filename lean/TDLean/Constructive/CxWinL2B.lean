/-
  TDLean.Constructive.CxWinL2B -- **W1271: the Laplace transform `E(s) = ∫₀^∞ (C·e^{δu} − qSh u)e^{−su} du` and its
  Taylor expansion at `3` under a mean-square hypothesis** (move 20 axis C, the L² form of P_½; step 1 of the converse;
  a copy of W1164–W1165 with positivity replaced by a majorant; **RH stays open**).

  In the Landau chain of move 18 (`Cx.QsHd`, CxWinThetaE/X) the function `F(u) = Ce^{δu} − qSh u` is `≥ 0`, and its
  Laplace integrals are controlled by the Landau sum. Here `F` has no sign; instead:
  * **`Cx.wlA σ u = (1 + Q(u)²)·e^{−σu}`** (the majorant, `Cx.wlA_re`), with `|F(u)| ≤ 1 + qSh(u)²` when `C = 0`
    (`Cx.wl_F_abs`, from `|q| ≤ 1 + q²`);
  * **`Cx.QsL`**: the data of `QsHd` with the one-sided bound replaced by `C ≤ 0` (so `C = 0`) and
    `hL : (σ − δ)·∫₀^{N+1} A(u)e^{−σu} du ≤ C + M` for rational `σ ∈ [δ, 3]` — the shape of `Cx.twl_landau`, so that
    every downstream constant `(C + M)(j+1)` is unchanged;
  * `Cx.wlE H j s hs` (the transform, as the sum of its unit pieces), **`Cx.wlE_holo`** (holomorphic on
    `Re s ≥ δ + 1/(j+1)`), **`Cx.wlx_taylor`**: `‖E(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C + M)(j_d + 1)` for
    `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))` (the pieces are dominated by the majorant instead of by `F` itself).
  The hypothesis `hL` is derived from `∫₀^{N+1} qSh² ≤ C₂e^{ε(N+1)}` in a later module (δ = ε).

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinL2A
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The majorant -/

/-- **`A(u)·e^{−σu}`, `A(u) = 1 + Q(u)²`**, written `e^{−σu} + Q(u)²·e^{−σu}`. -/
abbrev wlA (σ : Q) (u : R) : Cx := qmF (ofR (R.ofQ σ)) 0 u + q2W u * qmF (ofR (R.ofQ σ)) 0 u

theorem wl_q2W_bd {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (q2W u)) (R.ofQ (mq (16 * K * spEB A * (16 * K * spEB A)))) :=
  bd_mul (qm_Q_bd hG A u hu) (qm_Q_bd hG A u hu)

def wlA_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (σ : Q) : (ω : Nat → Nat → Nat) ×' LocUC (wlA σ) ω :=
  ⟨_, locuc_add (qj_locuc (-(ofR (R.ofQ σ))) (R.ofQ 0) 0)
    (li_locuc_mul (B1 := fun A => 16 * K * spEB A * (16 * K * spEB A))
      (B2 := fun A => A ^ 0 * cxB (eMF (-(ofR (R.ofQ σ))) (-(ofR (R.ofQ 0))) A))
      (q2W_loc hG).2 (qj_locuc (-(ofR (R.ofQ σ))) (R.ofQ 0) 0) (fun A u hu => wl_q2W_bd hG A u hu)
      (fun A u hu => qo_F_bd (ofR (R.ofQ σ)) A u hu))⟩

theorem q2W_eqv (u : R) : Eqv (q2W u) (ofR (qSh u * qSh u)) :=
  eqv_trans (mul_respects (qsQ_real u) (qsQ_real u)) (eqv_symm (ofR_mul' _ _))

theorem wlA_eqv (σ : Q) (u : R) :
    Eqv (wlA σ u) (ofR ((R.ofQ 1 + qSh u * qSh u) * (R.pw u 0 * R.exp (-(R.ofQ σ * u))))) := by
  have hm := qo_mF_real (R.ofQ σ) 0 u
  refine eqv_trans (add_respects hm (mul_respects (q2W_eqv u) hm)) ?_
  generalize R.pw u 0 * R.exp (-(R.ofQ σ * u)) = E
  generalize qSh u * qSh u = X
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _))) (eqv_trans (eqv_symm (ofR_add' _ _)) ?_)
  exact ofR_respects' (RE.eqv [E, X] (e1 := .add (.var 0) (.mul (.var 1) (.var 0)))
    (e2 := .mul (.add (.const 1) (.var 1)) (.var 0)) fun v => by qrc)

theorem wlA_re (σ : Q) (u : R) :
    R.Eqv (wlA σ u).re ((R.ofQ 1 + qSh u * qSh u) * (R.pw u 0 * R.exp (-(R.ofQ σ * u)))) := (wlA_eqv σ u).1

theorem wl_A_nonneg (u : R) : R.Le (R.ofQ 0) (R.ofQ 1 + qSh u * qSh u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide)) (R.mul_self_nonneg _))

theorem wlA_re_nonneg (σ : Q) {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (wlA σ u).re :=
  R.le_trans (R.mul_nonneg (wl_A_nonneg u) (R.mul_nonneg (R.pw_nonneg hu 0) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (wlA_re σ u)))

/-! ## The hypotheses -/

/-- **The hypotheses of the mean-square converse**: `C = 0` (`0 ≤ C ≤ 0`) and the majorant bound `hL` in the shape of
  the Landau sum, with the data of T3. -/
structure QsL where
  K : Nat
  hG : TDecay (gedgeF S0.adm) K
  M : Nat
  hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))
  δ : Q
  hδ0 : Q.Le 0 δ
  hδ1 : Q.Le δ 1
  C : R
  hC0 : R.Le (R.ofQ 0) C
  hCz : R.Le C (R.ofQ 0)
  hL : ∀ σ : Q, Q.Le δ σ → Q.Le σ (mq 3) → ∀ N : Nat,
    R.Le (R.ofQ (σ + -δ) * (intI (wlA σ) ((wlA_loc hG σ).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re)
      (C + R.ofQ (mq M))

/-- **`|Ce^{δu} − qSh u| ≤ 1 + qSh(u)²`** (`C = 0`). -/
theorem wl_F_abs (H : QsL) (u : R) : R.Le (R.abs (H.C * R.exp (R.ofQ H.δ * u) + -qSh u)) (R.ofQ 1 + qSh u * qSh u) := by
  have he := R.exp_nonneg (R.ofQ H.δ * u)
  have h1 : R.Le (H.C * R.exp (R.ofQ H.δ * u)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_nonneg H.hCz he) (R.le_of_eqv (RE.eqv [R.exp (R.ofQ H.δ * u)] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qrc))
  have h0 : R.Le (R.ofQ 0) (H.C * R.exp (R.ofQ H.δ * u)) := R.mul_nonneg H.hC0 he
  have hq := abs_le_sq (qSh u)
  generalize H.C * R.exp (R.ofQ H.δ * u) = c at h1 h0
  generalize qSh u = q at hq ⊢
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [q] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qrc)) (R.le_trans (R.neg_le_abs q) hq))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [c, q] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0))
      (R.le_trans (R.le_of_eqv (RE.eqv [q] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))
        (R.le_trans (R.le_abs_self' q) hq)))

/-- `‖F(u)·uᵏ‖ ≤ (1 + qSh(u)²)·uᵏ` for `u ≥ 0`. -/
theorem wl_nF (H : QsL) (k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (ofR ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u k))) ((R.ofQ 1 + qSh u * qSh u) * R.pw u k) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.pw_nonneg hu k))))))
    (R.mul_le_mul_nonneg (wl_F_abs H u) (R.pw_nonneg hu k))

/-- `‖uᵏF(u)e^{−cu}‖ ≤ ((1 + q²)uᵏ)·2e^{−Re c·u}`. -/
theorem wle_norm (H : QsL) (c : Cx) (k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (qeFkd H.δ H.C c k u)) ((R.ofQ 1 + qSh u * qSh u) * R.pw u k * (R.ofQ (mq 2) * R.exp (-(c.re * u)))) := by
  have hP : R.Le (R.ofQ 0) ((R.ofQ 1 + qSh u * qSh u) * R.pw u k) := R.mul_nonneg (wl_A_nonneg u) (R.pw_nonneg hu k)
  refine R.le_trans (R.le_of_eqv (norm_respects (qed_fac H.δ H.C c k u))) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (wl_nF H k hu) (R.le_trans (norm_exp_le2 _)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (qe_re_lin c u)))))
      hP (norm_nonneg _)))

/-- `φ(u) = (1 + Q(u)²)e^{−(δ+σ/2)u}`, `σ/2 = 1/(2j+2)` (the majorant). -/
abbrev wlePhi (H : QsL) (j : Nat) (u : R) : Cx := wlA (H.δ + invSucc (2 * j + 1)) u

/-- The bound `L = (C + M)(2j+2)` of its unit pieces. -/
abbrev wleL (H : QsL) (j : Nat) : R := (H.C + R.ofQ (mq H.M)) * R.ofQ (mq (2 * j + 2))

theorem wle_phi_re (H : QsL) (j : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (wlePhi H j u).re :=
  wlA_re_nonneg _ hu

/-- **`Re ∫_n^{n+1} F e^{−σu/2} ≤ (C + M)(2j+2)`**, from the hypothesis `hL`. -/
theorem wle_phiL (H : QsL) (j n : Nat) :
    R.Le (hpiece (wlePhi H j) (wlA_loc H.hG (H.δ + invSucc (2 * j + 1))).2 n).re (wleL H j) := by
  have hpos := qt_piece_nonneg (wlA_loc H.hG (H.δ + invSucc (2 * j + 1))).2
    (fun u hu => wle_phi_re H j hu)
  have h1 := qe_le_dsum hpos n
  have h2 := (hpiece_dsum (wlA_loc H.hG (H.δ + invSucc (2 * j + 1))).2 n).1
  have h3 := H.hL (H.δ + invSucc (2 * j + 1)) (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _)))
    (Q.le_trans (Q.add_le_add H.hδ1 (invSucc_le_one _)) (by unfold Q.Le mq ofInt; decide)) n
  generalize (intI (wlA (H.δ + invSucc (2 * j + 1)))
    ((wlA_loc H.hG (H.δ + invSucc (2 * j + 1))).2 (n + 1)) (zero_abs_le (n + 1)) (mq_abs_le (n + 1))).re = X
    at h2 h3
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (2 * j + 2))) (.mul (.const ((H.δ + invSucc (2 * j + 1)) + -H.δ)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; generalize H.δ = d; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv ?_))))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (2 * j + 2))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (2 * j + 2)))) fun v => by qrc

/-- **Domination of a unit integral by `φ`**: `‖∫₀¹ g‖ ≤ c·L` from `‖g(τ)‖ ≤ c·Re φ(n + τ)`. -/
theorem wle_int_dom (H : QsL) (j n : Nat) {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (hpt : ∀ y, R.Le (norm (g y)) (c * (wlePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re)) :
    R.Le (norm (intI g hg q_abs0 q_abs1)) (c * wleL H j) := by
  have hU := (wlA_loc H.hG (H.δ + invSucc (2 * j + 1))).2
  have hp := pc_uc hU (argR_abs n)
  have hq := uci_cmul (ofR c) hp
  have d := intI_dom hg hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
    R.le_trans (hpt y) (R.le_of_eqv (R.eqv_symm (qe_re_cmul c _))))
  refine R.le_trans d (R.le_trans (R.le_of_eqv (intI_re_cmul c hp hq q_abs0 q_abs1))
    (R.mul_le_mul_left' hc (wle_phiL H j n)))


/-- **The pointwise comparison with `φ`.** -/
theorem wle_dom (H : QsL) (j n k : Nat) {x u η : R} (hx : R.Le (R.ofQ (H.δ + invSucc j)) x)
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) (hη0 : R.Le (R.ofQ 0) η)
    (hη : R.Le η (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le ((R.ofQ 1 + qSh u * qSh u) * R.pw u k * (R.ofQ (mq 2) * (R.exp (-(x * u)) * R.exp (η * u))))
      ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (wlePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := wl_A_nonneg u
  have hP := R.pw_mono hu0 hu1 k
  have hc := qd_exp_core H.δ j n hx hn hη0 hη
  have hPn := R.pw_nonneg (R.le_trans hu0 hu1) k
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (rmul_le2 (R.mul_le_mul_left' hF hP) (R.mul_le_mul_left' h2 hc) (R.mul_nonneg hF hPn)
    (R.mul_nonneg h2 (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (wlA_re _ u)))
  exact RE.eqv [R.ofQ 1 + qSh u * qSh u, R.pw (R.ofQ (mq (n + 1))) k, qe4 j n, R.exp (-(R.ofQ (H.δ + invSucc (2 * j + 1)) * u))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.const 1) (.var 3))))
    fun v => by qrc

/-- Values and derivatives: `‖uᵏF(u)e^{−su}‖ ≤ 2(n+1)ᵏe^{−σn/4}·Re φ(u)`. -/
theorem wle_domF (H : QsL) (j n k : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeFkd H.δ H.C s k u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (wlePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_trans (wle_norm H s k hu0) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (qe_exp0 s.re u)))) (wle_dom H j n k hs hn hu1 (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg _))))

theorem wle_domD (H : QsL) (j n : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeDd H.δ H.C s u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 1 * qe4 j n) * (wlePhi H j u).re) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (qe_negm _)) (norm_neg _))) (wle_domF H j n 1 hs hn hu1)


/-- **The pointwise remainder**: `‖F e^{−(s+h)u} − F e^{−su} + hu F e^{−su}‖ ≤ ‖h‖²·2(n+1)²e^{−σn/4}·Re φ(u)`. -/
theorem wle_domR (H : QsL) (j n : Nat) {s h : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re)
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (twoF H.δ H.C (s + h) u + -twoF H.δ H.C s u + -(qeDd H.δ H.C s u * h)))
      ((norm h * norm h) * ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n) * (wlePhi H j u).re)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := wl_A_nonneg u
  have e1 := qed_fac H.δ H.C (s + h) 0 u
  have e2 := qed_fac H.δ H.C s 0 u
  have e3 := qed_fac H.δ H.C s 1 u
  have e : Eqv (twoF H.δ H.C (s + h) u + -twoF H.δ H.C s u + -(qeDd H.δ H.C s u * h))
      ((ofR ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u 0) * exp (-(s * ofR u))) *
        (exp (-(h * ofR u)) + -(ofR (R.ofQ 1) + -(h * ofR u)))) := by
    refine eqv_trans (add_respects (add_respects (eqv_trans e1 (mul_respects (eqv_refl _) (qe_shift_exp s h u)))
      (neg_respects e2)) (neg_respects (mul_respects (mul_respects (eqv_refl _) (eqv_trans e3
        (mul_respects (qe_pw1 _ _) (eqv_refl _)))) (eqv_refl _)))) ?_
    exact qe_rem_alg _ _ _ _ _
  have hw : R.Le (norm (-(h * ofR u))) (norm h * u) :=
    R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _)
      (R.le_of_eqv (R.eqv_trans (norm_ofR u) (R.abs_of_nonneg hu0)))))
  have hw0 := norm_nonneg (-(h * ofR u))
  have hr : R.Le (norm (exp (-(h * ofR u)) + -(ofR (R.ofQ 1) + -(h * ofR u))))
      (norm h * u * (norm h * u) * R.exp (norm h * u)) :=
    R.le_trans (exp_rem_sharp _) (rmul_le2 (rmul_le2 hw hw (R.le_trans hw0 hw) hw0)
      (R.exp_mono hw) (R.mul_nonneg (R.le_trans hw0 hw) (R.le_trans hw0 hw)) (R.exp_nonneg _))
  have hA := wle_norm H s 0 hu0
  have hA' : R.Le (norm (ofR ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u 0) * exp (-(s * ofR u))))
      ((R.ofQ 1 + qSh u * qSh u) * R.pw u 0 * (R.ofQ (mq 2) * R.exp (-(s.re * u)))) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e2))) hA
  have hd := wle_dom H j n 2 hs hn hu1 (norm_nonneg h) hh
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 hA' hr (R.mul_nonneg (R.mul_nonneg hF (R.pw_nonneg hu0 0)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _))) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
        (R.mul_le_mul_left' (R.mul_self_nonneg _) hd))))
  exact RE.eqv [R.ofQ 1 + qSh u * qSh u, norm h, u, R.exp (-(s.re * u)), R.exp (norm h * u)]
    (e1 := .mul (.mul (.mul (.var 0) (.const 1)) (.mul (.const (mq 2)) (.var 3)))
      (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 4)))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.mul (.mul (.const 1) (.var 2)) (.var 2)))
      (.mul (.const (mq 2)) (.mul (.var 3) (.var 4))))) fun v => by qrc



/-- The value pieces `∫_n^{n+1} F(u)e^{−su} du`. -/
abbrev wleP (H : QsL) (s : Cx) (n : Nat) : Cx := hpiece (twoF H.δ H.C s) (two_loc H.hG H.δ H.C s).2 n

/-- The derivative pieces `−∫_n^{n+1} uF(u)e^{−su} du`. -/
abbrev wlePD (H : QsL) (s : Cx) (n : Nat) : Cx := hpiece (qeDd H.δ H.C s) (qeDd_loc H.hG H.δ H.C s).2 n

/-- The natural bound of `L`. -/
abbrev wleLn (H : QsL) (j : Nat) : Nat := (R.bound H.C + H.M) * (2 * j + 2)

/-- The constant of the piece bounds. -/
abbrev wleK (H : QsL) (j : Nat) : Nat :=
  2 * wleLn H j * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))

theorem wle_L0 (H : QsL) (j : Nat) : R.Le (R.ofQ 0) (wleL H j) :=
  R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))) (R.ofQ_le (ofInt_nonneg _))

theorem wle_Lle (H : QsL) (j : Nat) : R.Le (wleL H j) (R.ofQ (mq (wleLn H j))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound H.C))
    (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.add (.const (mq (R.bound H.C))) (.const (mq H.M))) (.const (mq (2 * j + 2))))
    (e2 := .const (mq ((R.bound H.C + H.M) * (2 * j + 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- `(2(n+1)ᵏe^{−σn/4})·L ≤ K (n+1)^{−2}` for `k ≤ 2`. -/
theorem wle_cn (H : QsL) (j n k : Nat) (hk : k ≤ 2) :
    R.Le ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * wleL H j)
      (R.ofQ (mq (wleK H j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hp := qe_pwn n k hk
  have hP := qe_poly_exp j n
  have h4 := R.exp_nonneg (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n)))
  have hL0 := wle_L0 H j
  have hL := wle_Lle H j
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have hA : R.Le (R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n)
      (R.ofQ (mq 2) * (R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' h2 hp) h4) (R.le_of_eqv (RE.eqv
      [R.ofQ (mq ((n + 1) * (n + 1))), qe4 j n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc))
  refine R.le_trans (rmul_le2 hA hL (R.mul_nonneg h2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) h4)) hL0)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (wleLn H j))))
      (e2 := .mul (.const (mq (2 * wleLn H j))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; generalize wleLn H j = L; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hP) (R.le_of_eqv ?_)))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .mul (.const (mq (2 * wleLn H j)))
      (.mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))) (.var 0)))
    (e2 := .mul (.const (mq (wleK H j))) (.var 0)) fun v => by
    simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt wleK; generalize wleLn H j = L
    simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The value pieces decay.** -/
theorem wle_bound (H : QsL) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) :
    DBound (wleP H s) (wleK H j) 0 := fun n =>
  R.le_trans (wle_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 0)) (R.exp_nonneg _))
    (fun y => wle_domF H j n 0 hs (argR_ge n y) (qe_argn n y))) (wle_cn H j n 0 (by omega))

/-- **The derivative pieces decay.** -/
theorem wle_boundD (H : QsL) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) :
    DBound (wlePD H s) (wleK H j) 0 := fun n =>
  R.le_trans (wle_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 1)) (R.exp_nonneg _))
    (fun y => wle_domD H j n hs (argR_ge n y) (qe_argn n y))) (wle_cn H j n 1 (by omega))

/-- **The remainders of the pieces.** -/
theorem wle_remP (H : QsL) (j : Nat) : ∀ n s h, R.Le (R.ofQ (H.δ + invSucc j)) s.re →
    R.Le (R.ofQ (H.δ + invSucc j)) (s + h).re → R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) →
    R.Le (norm (wleP H (s + h) n + -wleP H s n + -(wlePD H s n * h)))
      ((norm h * norm h * R.ofQ (mq (wleK H j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  intro n s h hs _ hh
  have u1 := pc_uc (two_loc H.hG H.δ H.C (s + h)).2 (argR_abs n)
  have u2 := pc_uc (two_loc H.hG H.δ H.C s).2 (argR_abs n)
  have u3 := pc_uc (qeDd_loc H.hG H.δ H.C s).2 (argR_abs n)
  have n2 := uci_neg u2
  have c3 := uci_cmul h u3
  have n3 := uci_neg c3
  have A12 := uci_add u1 n2
  have T := uci_add A12 n3
  have e1 := intI_add A12 n3 T q_abs0 q_abs1
  have e2 := intI_add u1 n2 A12 q_abs0 q_abs1
  have e3 := intI_neg u2 n2 q_abs0 q_abs1
  have e4 := intI_neg c3 n3 q_abs0 q_abs1
  have e5 := intI_cmul h u3 c3 q_abs0 q_abs1
  have hc0 : R.Le (R.ofQ 0) (norm h * norm h * (R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n)) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 2)) (R.exp_nonneg _))
  have hb := wle_int_dom H j n T hc0 (fun y => R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3_alg _ _ _ _)))
    (R.le_trans (wle_domR H j n hs hh (argR_ge n y) (qe_argn n y)) (R.le_of_eqv (RE.eqv
      [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n, (wlePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) fun v => by qrc))))
  refine R.le_of_eqv_of_le (norm_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  refine R.le_trans hb (R.le_trans (R.le_of_eqv (RE.eqv [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n,
    wleL H j] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (wle_cn H j n 2 (by omega))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (wleK H j))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (wleK H j)))) (.var 1)) fun v => by qrc

/-- **`E(s) = ∫₀^∞ (C − qSh u)e^{−su} du`** as the sum of its unit pieces. -/
def wlE (H : QsL) (j : Nat) (s : Cx) (hs : tweDom H.δ j s) : Cx := dLim (wleP H s) (wle_bound H j hs)

/-- **`E′(s) = −∫₀^∞ u(C − qSh u)e^{−su} du`.** -/
def wlED (H : QsL) (j : Nat) (s : Cx) (hs : tweDom H.δ j s) : Cx := dLim (wlePD H s) (wle_boundD H j hs)

theorem wlE_hasDeriv (H : QsL) (j : Nat) :
    HasDerivOnD (tweDom H.δ j) (fun s hs => wlE H j s hs) (fun s hs => wlED H j s hs)
      (fun k => wleK H j * (0 + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (D := tweDom H.δ j) (fun n s => wleP H s n) (fun n s => wlePD H s n)
    (fun s hs => wle_bound H j hs) (fun s hs => wle_boundD H j hs) (wle_remP H j)

/-- **`E` is holomorphic on `Re s ≥ 1/(j+1)`.** -/
theorem wlE_holo (H : QsL) (j : Nat) : HoloOn (tweDom H.δ j) (fun s hs => wlE H j s hs) :=
  ⟨_, _, _, _, wlE_hasDeriv H j, fun _ _ => dLim_bd _, fun _ _ => dLim_bd _⟩


/-- **The remainder bound**: `‖rem(u)‖ ≤ 2θ^{n+1}·Re φ_b(u)`, `φ_b = (1 + q²)e^{−u/(j_b+1)}` (the majorant). -/
theorem wlx_rem_bd (H : QsL) {s : Cx} {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {jb : Nat}
    (hs : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (twxRem H.δ H.C s n u))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * (wlA (invSucc jb) u).re) := by
  have hF := wl_A_nonneg u
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (qxb jb)) := R.ofQ_le (by
    unfold Q.Le qxb mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hP : R.Le (R.ofQ 0) ((R.ofQ 1 + qSh u * qSh u) * R.pw u 0) := R.mul_nonneg hF (R.pw_nonneg hu 0)
  have hw : R.Le (norm (qxr s * ofR u)) (R.ofQ θ * (R.ofQ (qxb jb) * u)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hs (norm_nonneg _)) (R.le_trans
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (norm_ofR u) (R.abs_of_nonneg hu))))
      (R.le_of_eqv (RE.eqv [R.ofQ θ, R.ofQ (qxb jb), u] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc))))
  have ht := qx_exp_tail _ hθ0 hθ1 (R.mul_nonneg hb0 hu) hw n
  have hE : R.Le (norm (exp (-(ofR (R.ofQ 3) * ofR u)))) (R.ofQ (mq 2) * R.exp (-(R.ofQ 3 * u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv (R.exp_respects (qe_re_lin _ u))))
  have hp := R.pw_nonneg (R.ofQ_le hθ0) (n + 1)
  refine R.le_trans (R.le_of_eqv (norm_respects (twx_rem_pt H.δ H.C s n u))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (norm_mul_le _ _)) (R.le_trans
      (rmul_le2 (wl_nF H 0 hu)
        (rmul_le2 hE ht (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))
        hP (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) (R.le_of_eqv ?_))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (wlA_re (invSucc jb) u)))
  exact qx_alg _ _ _ _ _ _ (qx_ee jb u)

/-- The combined moment pieces `Σ_{k≤n} c_k ∫_m^{m+1} F uᵏe^{−3u}`. -/
abbrev wlxComb (H : QsL) (s : Cx) (n m : Nat) : Cx :=
  dsum (fun k => qxc s k * hpiece (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 m) n

def wlx_cb (H : QsL) (s : Cx) : ∀ n, (K : Nat) ×' DBound (fun m => wlxComb H s n m) K 0
  | 0 => ⟨_, DBound_cmul (qxc s 0) (hpiece_bound (twt_loc H.hG H.δ H.C 0).2 (twt_dec H.hG H.hδ1 H.C 0))⟩
  | n + 1 => ⟨_, DBound_add (wlx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (twt_loc H.hG H.δ H.C (n + 1)).2 (twt_dec H.hG H.hδ1 H.C (n + 1))))⟩

/-- **`Σ_{k≤n} c_k m̃_k` is the sum of the combined pieces.** -/
theorem wlx_dlim_comb (H : QsL) (s : Cx) : ∀ n,
    Eqv (dLim (fun m => wlxComb H s n m) (wlx_cb H s n).2)
      (dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n)
  | 0 => dLim_cmul (qxc s 0) _ _
  | n + 1 => eqv_trans (dLim_add (wlx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (twt_loc H.hG H.δ H.C (n + 1)).2 (twt_dec H.hG H.hδ1 H.C (n + 1)))) _)
      (add_respects (wlx_dlim_comb H s n) (dLim_cmul (qxc s (n + 1)) _ _))

/-- One piece of the remainder. -/
theorem wlx_piece (H : QsL) (s : Cx) (n m : Nat) :
    ∃ (ω : Nat → Nat) (T : UCI (fun τ => twxRem H.δ H.C s n (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 ω),
      Eqv (wleP H s m + ofR (R.ofQ (-1)) * wlxComb H s n m) (intI _ T q_abs0 q_abs1) := by
  have u1 := pc_uc (two_loc H.hG H.δ H.C s).2 (argR_abs m)
  have hk : ∀ k, UCI (fun τ => qxc s k * twtF H.δ H.C k (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 _ := fun k =>
    uci_cmul (qxc s k) (pc_uc (twt_loc H.hG H.δ H.C k).2 (argR_abs m))
  have uD := uci_dsum hk n
  have uN := uci_cmul (ofR (R.ofQ (-1))) uD
  have T := uci_add u1 uN
  refine ⟨_, T, eqv_symm ?_⟩
  refine eqv_trans (intI_add u1 uN T q_abs0 q_abs1) (add_respects (eqv_refl _) (eqv_trans
    (intI_cmul _ uD uN q_abs0 q_abs1) (mul_respects (eqv_refl _) (eqv_trans (intI_dsum hk q_abs0 q_abs1 n)
      (dsum_respects (fun k => intI_cmul (qxc s k) _ _ q_abs0 q_abs1) n)))))

theorem wlx_phi_re (H : QsL) (σ : Q) {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (wlA σ u).re :=
  wlA_re_nonneg σ hu

/-- **The majorant at `1/(j_b+1)` is dominated by `φ`** (`n ≤ u ≤ n+1`, `δ + 1/(j_d+1) ≤ 1/(j_b+1)`). -/
theorem wle_domA (H : QsL) (jd n : Nat) {jb : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (wlA (invSucc jb) u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 0 * qe4 jd n) * (wlePhi H jd u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hd := wle_dom H jd n 0 (x := R.ofQ (invSucc jb)) (η := R.ofQ 0) (R.ofQ_le hq) hn hu1 (R.le_refl _)
    (R.ofQ_le (invSucc_nonneg _))
  have hA := wl_A_nonneg u
  have hP := R.pw_nonneg hu0 0
  have e0 := qe_exp0 (R.ofQ (invSucc jb)) u
  have hX : R.Le (R.ofQ 0) ((R.ofQ 1 + qSh u * qSh u) * (R.pw u 0 * R.exp (-(R.ofQ (invSucc jb) * u)))) :=
    R.mul_nonneg hA (R.mul_nonneg hP (R.exp_nonneg _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (wlA_eqv (invSucc jb) u)) (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg hX)))) (R.le_trans ?_ hd)
  generalize R.ofQ 1 + qSh u * qSh u = a at hA hX ⊢
  generalize R.pw u 0 = p at hP hX ⊢
  generalize R.exp (R.ofQ 0 * u) = f at e0 ⊢
  generalize R.exp (-(R.ofQ (invSucc jb) * u)) = e at e0 hX ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [a, p, e] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) hX) (R.le_trans (R.le_of_eqv (R.add_respects
      (R.mul_respects (R.eqv_refl a) (R.mul_respects (R.eqv_refl p) e0))
      (R.mul_respects (R.eqv_refl a) (R.mul_respects (R.eqv_refl p) e0)))) (R.le_of_eqv ?_)))
  exact RE.eqv [a, p, e, f] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.mul (.var 2) (.var 3)))) fun v => by qrc

/-- **The pieces of the majorant at `1/(j_b+1)` decay.** -/
theorem wle_boundA (H : QsL) {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) :
    DBound (hpiece (wlA (invSucc jb)) (wlA_loc H.hG (invSucc jb)).2) (wleK H jd) 0 := fun n =>
  R.le_trans (wle_int_dom H jd n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 0)) (R.exp_nonneg _))
    (fun y => wle_domA H jd n hq (argR_ge n y) (qe_argn n y))) (wle_cn H jd n 0 (by omega))

/-- `Re ∫₀^∞ A e^{−u/(j_b+1)} ≤ (C + M)(j_d+1)` as a sum of pieces, where `δ + 1/(j_d+1) ≤ 1/(j_b+1)` (from `hL`). -/
theorem wlx_phiB (H : QsL) {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) :
    R.Le (dLim (hpiece (wlA (invSucc jb)) (wlA_loc H.hG (invSucc jb)).2) (wle_boundA H hq)).re
      ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1))) := by
  refine qx_dlim_le _ fun N => ?_
  have h2 := (hpiece_dsum (wlA_loc H.hG (invSucc jb)).2 N).1
  have hσδ : Q.Le H.δ (invSucc jb) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  have h3 := H.hL (invSucc jb) hσδ (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)) N
  have hpos := qt_piece_nonneg (wlA_loc H.hG (invSucc jb)).2 (fun u hu => wlx_phi_re H _ hu)
  have h0 := qe_dsum_nonneg hpos N
  have hd : R.Le (R.ofQ (invSucc jd)) (R.ofQ (invSucc jb + -H.δ)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc jd)) (e2 := .add (.const (H.δ + invSucc jd)) (.neg (.const H.δ)))
      fun v => by simp only [RE.ev]; generalize H.δ = d; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]
                  push_cast; iring)) (R.le_trans (R.add_le_add (R.ofQ_le hq) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (tw_sub_eq _ _))))
  generalize (intI (wlA (invSucc jb))
    ((wlA_loc H.hG (invSucc jb)).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re = X
    at h2 h3
  have hX0 : R.Le (R.ofQ 0) X := R.le_trans h0 (R.le_of_eqv h2)
  refine R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (jd + 1))) (.mul (.const (invSucc jd)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.mul_le_mul_nonneg hd hX0) h3)) (R.le_of_eqv ?_)))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (jd + 1))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (jd + 1)))) fun v => by qrc

/-- **The complex Taylor expansion of `E` at `3`**:
  `‖E(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C + M)(j_b+1)` for `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))`. -/
theorem wlx_taylor (H : QsL) {j : Nat} {s : Cx} (hs : tweDom H.δ j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) :
    R.Le (norm (wlE H j s hs + ofR (R.ofQ (-1)) *
        dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1)))) := by
  have hc := DBound_cmul (ofR (R.ofQ (-1))) (wlx_cb H s n).2
  have hfg := DBound_add (wle_bound H j hs) hc
  have e1 := dLim_add (wle_bound H j hs) hc hfg
  have e2 := dLim_cmul (ofR (R.ofQ (-1))) (wlx_cb H s n).2 hc
  have e3 := wlx_dlim_comb H s n
  have hφ := wle_boundA H hq
  have hG := DBound_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ
  have hp0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg (R.ofQ_le hθ0) _)
  have hd := dLim_dom hfg hG (dsum_dom fun m => by
    obtain ⟨ω, T, eT⟩ := wlx_piece H s n m
    refine R.le_trans (R.le_of_eqv (norm_respects eT)) ?_
    have hU := (wlA_loc H.hG (invSucc jb)).2
    have hp := pc_uc hU (argR_abs m)
    have hq := uci_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hp
    have d := intI_dom T hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
      R.le_trans (wlx_rem_bd H hθ0 hθ1 hr n (R.le_trans (R.ofQ_le (ofInt_nonneg _)) (argR_ge m y)))
        (R.le_of_eqv (R.eqv_symm (qe_re_cmul _ _))))
    refine R.le_trans d (R.le_of_eqv ?_)
    exact R.eqv_trans (intI_re_cmul _ hp hq q_abs0 q_abs1) (R.eqv_symm (qe_re_cmul _ _)))
  have eG := dLim_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ hG
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _)
    (eqv_trans e2 (mul_respects (eqv_refl _) e3))))))) (R.le_trans hd (R.le_trans (R.le_of_eqv
      (R.eqv_trans eG.1 (qe_re_cmul _ _))) (R.mul_le_mul_left' hp0 (wlx_phiB H hq))))

end Cx

end TDLean.Constructive
