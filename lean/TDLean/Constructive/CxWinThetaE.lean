/-
  TDLean.Constructive.CxWinThetaE -- **W1164: `E_δ(s) = ∫₀^∞ (C·e^{δu} − qSh u)e^{−su} du` is holomorphic on
  `Re s ≥ δ + 1/(j+1)`** (move 18 / Θ link, step 2; exponent-shifted T5 of move 16, CxQShiftE).

  * **`Cx.QsHd`**: the hypotheses (`qSh u ≤ C·e^{δu}` for `u ≥ 0`, `0 ≤ C`, `0 ≤ δ ≤ 1`, `‖a_k‖ ≤ M·k!/3^{k+1}`);
  * `Cx.qeFkd δ C c k u = uᵏ(Ce^{δu} − Q(u))e^{−cu}` (written with `uᵏe^{−(c−δ)u}`), `Cx.qed_fac`, `Cx.two_re`;
  * `Cx.qd_exp_core`: `e^{−xu}e^{ηu} ≤ e^{−σn/4}e^{−(δ+σ/2)u}` for `x ≥ δ + σ`, `σ = 1/(j+1)`;
  * the comparison function `φ = F(u)e^{−(δ+σ/2)u}` with unit pieces `≤ (C+M)(2j+2)` (**`Cx.twe_phiL`**, from
    `Cx.twl_landau`), pointwise domination, piece bounds;
  * **`Cx.twE H j s hs`** `= Σ_n ∫_n^{n+1} (Ce^{δu} − qSh u)e^{−su} du` and **`Cx.twE_holo`**:
    `HoloOn {Re s ≥ δ + 1/(j+1)} (twE H j)`.

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaA
import TDLean.Constructive.CxQShiftE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The hypotheses**: `qSh u ≤ C·e^{δu}` on `[0, ∞)`, with the data of T3. -/
structure QsHd where
  K : Nat
  hG : TDecay (gedgeF S0.adm) K
  M : Nat
  hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))
  δ : Q
  hδ0 : Q.Le 0 δ
  hδ1 : Q.Le δ 1
  C : R
  hC0 : R.Le (R.ofQ 0) C
  hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ δ * u))

/-! ## The integrands -/

/-- `uᵏ(Ce^{δu} − Q(u))e^{−cu}`, written `C·uᵏe^{−(c−δ)u} + (−1)·Q(u)uᵏe^{−cu}`. -/
abbrev qeFkd (δ : Q) (C : R) (c : Cx) (k : Nat) (u : R) : Cx :=
  ofR C * qmF (c + -ofR (R.ofQ δ)) k u + ofR (R.ofQ (-1)) * (gWArith (qAdm u) * qmF c k u)

def qeFkd_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (δ : Q) (C : R) (c : Cx) (k : Nat) :
    (ω : Nat → Nat → Nat) ×' LocUC (qeFkd δ C c k) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-(c + -ofR (R.ofQ δ))) (R.ofQ 0) k)) (locuc_cmul (ofR (R.ofQ (-1)))
    (li_locuc_mul (B1 := fun A => 16 * K * spEB A) (B2 := fun A => A ^ k * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A))
      (qsQ_locuc' hG) (qj_locuc (-c) (R.ofQ 0) k) (fun A u hu => qm_Q_bd hG A u hu)
      (fun A u hu => qe_mF_bd c k A u hu)))⟩

/-- The derivative integrand `−u(Ce^{δu} − Q(u))e^{−cu}`. -/
abbrev qeDd (δ : Q) (C : R) (c : Cx) (u : R) : Cx := ofR (R.ofQ (-1)) * qeFkd δ C c 1 u

def qeDd_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (δ : Q) (C : R) (c : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (qeDd δ C c) ω :=
  ⟨_, locuc_cmul (ofR (R.ofQ (-1))) (qeFkd_loc hG δ C c 1).2⟩

theorem qeFkd_pt (δ : Q) (C : R) (c : Cx) (k : Nat) (u : R) :
    Eqv (qeFkd δ C c k u) (qeFk (C * R.exp (R.ofQ δ * u)) c k u) :=
  add_respects (eqv_trans (mul_respects (eqv_refl _) (tw_shift c δ k u)) (tw_cmulR _ _ _)) (eqv_refl _)

/-- **`qeFkd δ C c k u = ((Ce^{δu} − qSh u)·uᵏ)·e^{−cu}`.** -/
theorem qed_fac (δ : Q) (C : R) (c : Cx) (k : Nat) (u : R) :
    Eqv (qeFkd δ C c k u) (ofR ((C * R.exp (R.ofQ δ * u) + -qSh u) * R.pw u k) * exp (-(c * ofR u))) :=
  eqv_trans (qeFkd_pt δ C c k u) (qe_fac _ c k u)

theorem two_re (δ : Q) (C : R) (σ : Q) (u : R) :
    R.Eqv (twoF δ C (ofR (R.ofQ σ)) u).re
      ((C * R.exp (R.ofQ δ * u) + -qSh u) * (R.pw u 0 * R.exp (-(R.ofQ σ * u)))) :=
  R.eqv_trans (two_pt δ C _ u).1 (qo_re_oF _ σ u)

/-- `e^{−xu}e^{ηu} ≤ e^{−σn/4}·e^{−(δ+σ/2)u}` for `δ + σ ≤ x`, `σ = 1/(j+1)`, `n ≤ u`, `0 ≤ η ≤ σ/4`. -/
theorem qd_exp_core (δ : Q) (j n : Nat) {x u η : R} (hx : R.Le (R.ofQ (δ + invSucc j)) x) (hn : R.Le (R.ofQ (mq n)) u)
    (hη0 : R.Le (R.ofQ 0) η) (hη : R.Le η (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (R.exp (-(x * u)) * R.exp (η * u))
      (R.exp (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))) * R.exp (-(R.ofQ (δ + invSucc (2 * j + 1)) * u))) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono ?_)
    (R.le_of_eqv (R.exp_add _ _)))
  have h1 : R.Le (-(x * u)) (-(R.ofQ (δ + invSucc j) * u)) := R.neg_le_neg (R.mul_le_mul_nonneg hx hu0)
  have h2 : R.Le (η * u) (R.ofQ (invSucc (4 * j + 3)) * u) := R.mul_le_mul_nonneg hη hu0
  have h3 : R.Le (-(R.ofQ (invSucc (4 * j + 3)) * u)) (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hn)
  refine R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (RE.eqv [u]
    (e1 := .add (.neg (.mul (.const (δ + invSucc j)) (.var 0))) (.mul (.const (invSucc (4 * j + 3))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (invSucc (4 * j + 3))) (.var 0))) (.neg (.mul (.const (δ + invSucc (2 * j + 1))) (.var 0))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; generalize δ = d; unfold Q.Eqv invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))
    (R.add_le_add h3 (R.le_refl _)))

/-- `‖uᵏF(u)e^{−cu}‖ ≤ (F(u)uᵏ)·2e^{−Re c·u}` where `F(u) ≥ 0`. -/
theorem twe_norm (H : QsHd) (c : Cx) (k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (qeFkd H.δ H.C c k u)) ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u k * (R.ofQ (mq 2) * R.exp (-(c.re * u)))) := by
  have hP : R.Le (R.ofQ 0) ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u k) := R.mul_nonneg (twl_F_nonneg H.hC hu) (R.pw_nonneg hu k)
  refine R.le_trans (R.le_of_eqv (norm_respects (qed_fac H.δ H.C c k u))) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hP))) (R.le_trans (norm_exp_le2 _)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (qe_re_lin c u)))))
      hP (norm_nonneg _)))

/-! ## The real estimates -/

/-- `φ(u) = (C − Q(u))e^{−σu/2}`, `σ/2 = 1/(2j+2)`. -/
abbrev twePhi (H : QsHd) (j : Nat) (u : R) : Cx := twoF H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1)))) u

/-- The bound `L = (C + M)(2j+2)` of its unit pieces. -/
abbrev tweL (H : QsHd) (j : Nat) : R := (H.C + R.ofQ (mq H.M)) * R.ofQ (mq (2 * j + 2))

theorem twe_phi_re (H : QsHd) (j : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (twePhi H j u).re :=
  R.le_trans (R.mul_nonneg (twl_F_nonneg H.hC hu) (R.mul_nonneg (R.pw_nonneg hu 0) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (two_re H.δ H.C _ u)))

/-- **`Re ∫_n^{n+1} F e^{−σu/2} ≤ (C + M)(2j+2)`**, from the Landau sum. -/
theorem twe_phiL (H : QsHd) (j n : Nat) :
    R.Le (hpiece (twePhi H j) (two_loc H.hG H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1))))).2 n).re (tweL H j) := by
  have hpos := qt_piece_nonneg (two_loc H.hG H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1))))).2
    (fun u hu => twe_phi_re H j hu)
  have h1 := qe_le_dsum hpos n
  have h2 := (hpiece_dsum (two_loc H.hG H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1))))).2 n).1
  have h3 := twl_landau H.hG H.hM H.hδ0 H.hδ1 H.hC0 H.hC (σ := H.δ + invSucc (2 * j + 1)) (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _)))
    (Q.le_trans (Q.add_le_add H.hδ1 (invSucc_le_one _)) (by unfold Q.Le mq ofInt; decide)) n
  generalize (intI (twoF H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1)))))
    ((two_loc H.hG H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1))))).2 (n + 1)) (zero_abs_le (n + 1)) (mq_abs_le (n + 1))).re = X
    at h2 h3
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (2 * j + 2))) (.mul (.const ((H.δ + invSucc (2 * j + 1)) + -H.δ)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; generalize H.δ = d; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv ?_))))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (2 * j + 2))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (2 * j + 2)))) fun v => by qrc

/-- **Domination of a unit integral by `φ`**: `‖∫₀¹ g‖ ≤ c·L` from `‖g(τ)‖ ≤ c·Re φ(n + τ)`. -/
theorem twe_int_dom (H : QsHd) (j n : Nat) {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (hpt : ∀ y, R.Le (norm (g y)) (c * (twePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re)) :
    R.Le (norm (intI g hg q_abs0 q_abs1)) (c * tweL H j) := by
  have hU := (two_loc H.hG H.δ H.C (ofR (R.ofQ (H.δ + invSucc (2 * j + 1))))).2
  have hp := pc_uc hU (argR_abs n)
  have hq := uci_cmul (ofR c) hp
  have d := intI_dom hg hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
    R.le_trans (hpt y) (R.le_of_eqv (R.eqv_symm (qe_re_cmul c _))))
  refine R.le_trans d (R.le_trans (R.le_of_eqv (intI_re_cmul c hp hq q_abs0 q_abs1))
    (R.mul_le_mul_left' hc (twe_phiL H j n)))

/-! ## Pointwise domination -/

/-- **The pointwise comparison with `φ`.** -/
theorem twe_dom (H : QsHd) (j n k : Nat) {x u η : R} (hx : R.Le (R.ofQ (H.δ + invSucc j)) x)
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) (hη0 : R.Le (R.ofQ 0) η)
    (hη : R.Le η (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u k * (R.ofQ (mq 2) * (R.exp (-(x * u)) * R.exp (η * u))))
      ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (twePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := twl_F_nonneg H.hC hu0
  have hP := R.pw_mono hu0 hu1 k
  have hc := qd_exp_core H.δ j n hx hn hη0 hη
  have hPn := R.pw_nonneg (R.le_trans hu0 hu1) k
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (rmul_le2 (R.mul_le_mul_left' hF hP) (R.mul_le_mul_left' h2 hc) (R.mul_nonneg hF hPn)
    (R.mul_nonneg h2 (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (two_re H.δ H.C _ u)))
  exact RE.eqv [H.C * R.exp (R.ofQ H.δ * u) + -qSh u, R.pw (R.ofQ (mq (n + 1))) k, qe4 j n, R.exp (-(R.ofQ (H.δ + invSucc (2 * j + 1)) * u))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.const 1) (.var 3))))
    fun v => by qrc

/-- Values and derivatives: `‖uᵏF(u)e^{−su}‖ ≤ 2(n+1)ᵏe^{−σn/4}·Re φ(u)`. -/
theorem twe_domF (H : QsHd) (j n k : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeFkd H.δ H.C s k u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (twePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_trans (twe_norm H s k hu0) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (qe_exp0 s.re u)))) (twe_dom H j n k hs hn hu1 (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg _))))

theorem twe_domD (H : QsHd) (j n : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeDd H.δ H.C s u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 1 * qe4 j n) * (twePhi H j u).re) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (qe_negm _)) (norm_neg _))) (twe_domF H j n 1 hs hn hu1)

/-! ## The second-order remainder -/

/-- **The pointwise remainder**: `‖F e^{−(s+h)u} − F e^{−su} + hu F e^{−su}‖ ≤ ‖h‖²·2(n+1)²e^{−σn/4}·Re φ(u)`. -/
theorem twe_domR (H : QsHd) (j n : Nat) {s h : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re)
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (twoF H.δ H.C (s + h) u + -twoF H.δ H.C s u + -(qeDd H.δ H.C s u * h)))
      ((norm h * norm h) * ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n) * (twePhi H j u).re)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := twl_F_nonneg H.hC hu0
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
  have hA := twe_norm H s 0 hu0
  have hA' : R.Le (norm (ofR ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u 0) * exp (-(s * ofR u))))
      ((H.C * R.exp (R.ofQ H.δ * u) + -qSh u) * R.pw u 0 * (R.ofQ (mq 2) * R.exp (-(s.re * u)))) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e2))) hA
  have hd := twe_dom H j n 2 hs hn hu1 (norm_nonneg h) hh
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 hA' hr (R.mul_nonneg (R.mul_nonneg hF (R.pw_nonneg hu0 0)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _))) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
        (R.mul_le_mul_left' (R.mul_self_nonneg _) hd))))
  exact RE.eqv [H.C * R.exp (R.ofQ H.δ * u) + -qSh u, norm h, u, R.exp (-(s.re * u)), R.exp (norm h * u)]
    (e1 := .mul (.mul (.mul (.var 0) (.const 1)) (.mul (.const (mq 2)) (.var 3)))
      (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 4)))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.mul (.mul (.const 1) (.var 2)) (.var 2)))
      (.mul (.const (mq 2)) (.mul (.var 3) (.var 4))))) fun v => by qrc

/-! ## The pieces -/

/-- The value pieces `∫_n^{n+1} F(u)e^{−su} du`. -/
abbrev tweP (H : QsHd) (s : Cx) (n : Nat) : Cx := hpiece (twoF H.δ H.C s) (two_loc H.hG H.δ H.C s).2 n

/-- The derivative pieces `−∫_n^{n+1} uF(u)e^{−su} du`. -/
abbrev twePD (H : QsHd) (s : Cx) (n : Nat) : Cx := hpiece (qeDd H.δ H.C s) (qeDd_loc H.hG H.δ H.C s).2 n

/-- The natural bound of `L`. -/
abbrev tweLn (H : QsHd) (j : Nat) : Nat := (R.bound H.C + H.M) * (2 * j + 2)

/-- The constant of the piece bounds. -/
abbrev tweK (H : QsHd) (j : Nat) : Nat :=
  2 * tweLn H j * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))

theorem twe_L0 (H : QsHd) (j : Nat) : R.Le (R.ofQ 0) (tweL H j) :=
  R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))) (R.ofQ_le (ofInt_nonneg _))

theorem twe_Lle (H : QsHd) (j : Nat) : R.Le (tweL H j) (R.ofQ (mq (tweLn H j))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound H.C))
    (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.add (.const (mq (R.bound H.C))) (.const (mq H.M))) (.const (mq (2 * j + 2))))
    (e2 := .const (mq ((R.bound H.C + H.M) * (2 * j + 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- `(2(n+1)ᵏe^{−σn/4})·L ≤ K (n+1)^{−2}` for `k ≤ 2`. -/
theorem twe_cn (H : QsHd) (j n k : Nat) (hk : k ≤ 2) :
    R.Le ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * tweL H j)
      (R.ofQ (mq (tweK H j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hp := qe_pwn n k hk
  have hP := qe_poly_exp j n
  have h4 := R.exp_nonneg (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n)))
  have hL0 := twe_L0 H j
  have hL := twe_Lle H j
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have hA : R.Le (R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n)
      (R.ofQ (mq 2) * (R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' h2 hp) h4) (R.le_of_eqv (RE.eqv
      [R.ofQ (mq ((n + 1) * (n + 1))), qe4 j n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc))
  refine R.le_trans (rmul_le2 hA hL (R.mul_nonneg h2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) h4)) hL0)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (tweLn H j))))
      (e2 := .mul (.const (mq (2 * tweLn H j))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; generalize tweLn H j = L; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hP) (R.le_of_eqv ?_)))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .mul (.const (mq (2 * tweLn H j)))
      (.mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))) (.var 0)))
    (e2 := .mul (.const (mq (tweK H j))) (.var 0)) fun v => by
    simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt tweK; generalize tweLn H j = L
    simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The value pieces decay.** -/
theorem twe_bound (H : QsHd) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) :
    DBound (tweP H s) (tweK H j) 0 := fun n =>
  R.le_trans (twe_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 0)) (R.exp_nonneg _))
    (fun y => twe_domF H j n 0 hs (argR_ge n y) (qe_argn n y))) (twe_cn H j n 0 (by omega))

/-- **The derivative pieces decay.** -/
theorem twe_boundD (H : QsHd) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (H.δ + invSucc j)) s.re) :
    DBound (twePD H s) (tweK H j) 0 := fun n =>
  R.le_trans (twe_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 1)) (R.exp_nonneg _))
    (fun y => twe_domD H j n hs (argR_ge n y) (qe_argn n y))) (twe_cn H j n 1 (by omega))

/-- **The remainders of the pieces.** -/
theorem twe_remP (H : QsHd) (j : Nat) : ∀ n s h, R.Le (R.ofQ (H.δ + invSucc j)) s.re →
    R.Le (R.ofQ (H.δ + invSucc j)) (s + h).re → R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) →
    R.Le (norm (tweP H (s + h) n + -tweP H s n + -(twePD H s n * h)))
      ((norm h * norm h * R.ofQ (mq (tweK H j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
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
  have hb := twe_int_dom H j n T hc0 (fun y => R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3_alg _ _ _ _)))
    (R.le_trans (twe_domR H j n hs hh (argR_ge n y) (qe_argn n y)) (R.le_of_eqv (RE.eqv
      [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n, (twePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) fun v => by qrc))))
  refine R.le_of_eqv_of_le (norm_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  refine R.le_trans hb (R.le_trans (R.le_of_eqv (RE.eqv [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n,
    tweL H j] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (twe_cn H j n 2 (by omega))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (tweK H j))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (tweK H j)))) (.var 1)) fun v => by qrc

/-! ## `E(s)` -/

/-- The domain `Re s ≥ 1/(j+1)`. -/
abbrev tweDom (δ : Q) (j : Nat) (s : Cx) : Prop := R.Le (R.ofQ (δ + invSucc j)) s.re

/-- **`E(s) = ∫₀^∞ (C − qSh u)e^{−su} du`** as the sum of its unit pieces. -/
def twE (H : QsHd) (j : Nat) (s : Cx) (hs : tweDom H.δ j s) : Cx := dLim (tweP H s) (twe_bound H j hs)

/-- **`E′(s) = −∫₀^∞ u(C − qSh u)e^{−su} du`.** -/
def twED (H : QsHd) (j : Nat) (s : Cx) (hs : tweDom H.δ j s) : Cx := dLim (twePD H s) (twe_boundD H j hs)

theorem twE_hasDeriv (H : QsHd) (j : Nat) :
    HasDerivOnD (tweDom H.δ j) (fun s hs => twE H j s hs) (fun s hs => twED H j s hs)
      (fun k => tweK H j * (0 + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (D := tweDom H.δ j) (fun n s => tweP H s n) (fun n s => twePD H s n)
    (fun s hs => twe_bound H j hs) (fun s hs => twe_boundD H j hs) (twe_remP H j)

/-- **`E` is holomorphic on `Re s ≥ 1/(j+1)`.** -/
theorem twE_holo (H : QsHd) (j : Nat) : HoloOn (tweDom H.δ j) (fun s hs => twE H j s hs) :=
  ⟨_, _, _, _, twE_hasDeriv H j, fun _ _ => dLim_bd _, fun _ _ => dLim_bd _⟩

end Cx

end TDLean.Constructive
