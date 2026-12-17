/-
  TDLean.Constructive.CxQShiftO -- **W1111: the Landau sum, `σ·∫₀^{N+1}(C − qSh u)e^{−σu} du ≤ C + M`**
  (move 16, option B, step 2, T4 of route T, part 2).

  Hypotheses: `qSh u ≤ C` for `u ≥ 0` (`0 ≤ C`), and `‖a_k‖ ≤ M·k!/3^{k+1}` (`Cx.qa_bd`). For rational `0 ≤ σ ≤ 3`
  and every `N` (**`Cx.qo_landau`**):

      σ · Re ∫₀^{N+1} (C − Q(u)) e^{−σu} du ≤ C + M.

  The proof is Landau's Taylor expansion at `σ₁ = 3`, made finite: the pointwise bound of W1110 (`Cx.qo_pt`) is
  integrated over `[0, N+1]` (`Cx.intI_re_nonneg`); each term `tm a k · ∫₀^{N+1} F uᵏe^{−3u}` is at most
  `tm a k · m_k` with `m_k = Re ∫₀^∞ F uᵏe^{−3u} = C·μ_k(3) − Re a_k ≤ (C + M)μ_k(3)` (`Cx.qt_hint_ge`, `Cx.qt_mom`,
  `Cx.qo_mu3`); the weights `g_k = tm(3 − σ, k)·μ_k(3)` satisfy `σ·Σ_{k≤n} g_k + 3g_{n+1} = 1` (`Cx.qo_geo`); the
  Taylor remainder is below `1/(j+1)` for `n` from `Cx.tm_small`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftN
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `μ_k(3)` and the geometric weights -/

theorem qo_tm_nonneg {a : Q} (ha : Q.Le 0 a) : ∀ k, Q.Le 0 (tm a k)
  | 0 => show Q.Le 0 (1 : Q) by decide
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (qo_tm_nonneg ha k) ha) (invSucc_nonneg k)

theorem qo_p3 : ∀ n, Eqv (qmpw (ofR (R.ofQ 3)) n * ofR (R.ofQ (qz3 n))) (ofR (R.ofQ 1))
  | 0 => ⟨RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩
  | n + 1 => by
    show Eqv ((qmpw (ofR (R.ofQ 3)) n * ofR (R.ofQ 3)) * ofR (R.ofQ (qz3 n * invSucc 2))) (ofR (R.ofQ 1))
    refine eqv_trans (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_symm (ofQ_mulE _ _)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (ofR_mul' _ _)) ?_
    refine eqv_trans (CE.eqv [qmpw (ofR (R.ofQ 3)) n, ofR (R.ofQ 3), ofR (R.ofQ (qz3 n)), ofR (R.ofQ (invSucc 2))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (mul_respects (qo_p3 n) (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects'
      (RE.eqv [] (e1 := .mul (.const 3) (.const (invSucc 2))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))) ?_
    exact ⟨RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩

/-- **`μ_k(3) = k!/3^{k+1}`.** -/
theorem qo_mu3 (k : Nat) : Eqv (qmu (ofR (R.ofQ 3)) qm_three k) (ofR (R.ofQ (qzB k))) := by
  refine eqv_trans (CE.eqv [qmu (ofR (R.ofQ 3)) qm_three k] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (qo_p3 (k + 1)))) ?_)
  refine eqv_trans (CE.eqv [qmu (ofR (R.ofQ 3)) qm_three k, qmpw (ofR (R.ofQ 3)) (k + 1), ofR (R.ofQ (qz3 (k + 1)))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (qm_closed qm_three k) (eqv_refl _)) ?_)
  exact eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (ofQ_mulE _ _))

/-- `Σ_{k≤n} tm a k · μ_k(3)`. -/
def qoS (a : Q) : Nat → Q
  | 0 => tm a 0 * qzB 0
  | n + 1 => qoS a n + tm a (n + 1) * qzB (n + 1)

theorem qo_grec (a : Q) (k : Nat) : Q.Eqv (tm a (k + 1) * qzB (k + 1)) ((tm a k * qzB k) * (a * invSucc 2)) := by
  show Q.Eqv ((tm a k * a * invSucc k) * (mq ((k + 1) * fact k) * (qz3 (k + 1) * invSucc 2)))
    ((tm a k * (mq (fact k) * qz3 (k + 1))) * (a * invSucc 2))
  generalize tm a k = T; generalize qz3 (k + 1) = z; generalize fact k = F
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **`σ·Σ_{k≤n} g_k + 3g_{n+1} = 1`** for `g_k = tm(3 − σ, k)·μ_k(3)`. -/
theorem qo_geo (σ : Q) : ∀ n, R.Eqv (R.ofQ σ * R.ofQ (qoS (mq 3 + -σ) n) +
    R.ofQ (mq 3 * (tm (mq 3 + -σ) (n + 1) * qzB (n + 1)))) (R.ofQ 1)
  | 0 => RE.eqv [] (e1 := .add (.mul (.const σ) (.const (qoS (mq 3 + -σ) 0)))
      (.const (mq 3 * (tm (mq 3 + -σ) (0 + 1) * qzB (0 + 1))))) (e2 := .const 1) fun v => by
      simp only [RE.ev, qoS, qzB, tm, qz3, fact]; generalize σ = s; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  | n + 1 => by
    have ih := qo_geo σ n
    have hg := R.ofQ_eqv (qo_grec (mq 3 + -σ) (n + 1))
    show R.Eqv (R.ofQ σ * R.ofQ (qoS (mq 3 + -σ) n + tm (mq 3 + -σ) (n + 1) * qzB (n + 1)) +
      R.ofQ (mq 3 * (tm (mq 3 + -σ) (n + 1 + 1) * qzB (n + 1 + 1)))) (R.ofQ 1)
    refine R.eqv_trans ?_ ih
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (ofQ_mulE _ _))
      (R.mul_respects (R.eqv_refl _) hg))) ?_
    exact RE.eqv [] (e1 := .add (.mul (.const σ) (.const (qoS (mq 3 + -σ) n + tm (mq 3 + -σ) (n + 1) * qzB (n + 1))))
        (.mul (.const (mq 3)) (.const ((tm (mq 3 + -σ) (n + 1) * qzB (n + 1)) * ((mq 3 + -σ) * invSucc 2)))))
      (e2 := .add (.mul (.const σ) (.const (qoS (mq 3 + -σ) n)))
        (.const (mq 3 * (tm (mq 3 + -σ) (n + 1) * qzB (n + 1))))) fun v => by
      simp only [RE.ev]; generalize qoS (mq 3 + -σ) n = S; generalize tm (mq 3 + -σ) (n + 1) * qzB (n + 1) = g
      generalize σ = s; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; push_cast; iring

theorem qoS_le {σ : Q} (hσ3 : Q.Le σ (mq 3)) (n : Nat) : R.Le (R.ofQ σ * R.ofQ (qoS (mq 3 + -σ) n)) (R.ofQ 1) := by
  have ha : Q.Le 0 (mq 3 + -σ) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  have hg : R.Le (R.ofQ 0) (R.ofQ (mq 3 * (tm (mq 3 + -σ) (n + 1) * qzB (n + 1)))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (qo_tm_nonneg ha _) (qzB_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ σ * R.ofQ (qoS (mq 3 + -σ) n)] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) hg)
      (R.le_of_eqv (qo_geo σ n)))

/-! ## One term -/

theorem qo_F_nonneg {C : R} (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (C + -qSh u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.add_le_add (hC u hu) (R.le_refl _))

theorem qo_tF_pos {C : R} (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C) (k : Nat) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (qtF C k u).re :=
  R.le_trans (R.mul_nonneg (qo_F_nonneg hC hu) (R.mul_nonneg (R.pw_nonneg hu k) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (qo_re_tF C k u)))

theorem qo_re_cmul (t : Q) (X : Cx) : R.Eqv (ofR (R.ofQ t) * X).re (R.ofQ t * X.re) :=
  RE.eqv [X.re, X.im] (e1 := .add (.mul (.const t) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const t) (.var 0)) fun v => by qrc

/-- **`Re ∫₀^{N+1} tm_k·(C − Q)uᵏe^{−3u} ≤ (C + M)·tm_k·μ_k(3)`.** -/
theorem qo_term_int {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {C : R}
    (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C) {t : Q} (ht : Q.Le 0 t) (k N : Nat) :
    R.Le (intI (fun u => ofR (R.ofQ t) * qtF C k u) ((locuc_cmul (ofR (R.ofQ t)) (qt_loc hG C k).2) (N + 1))
      (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re ((C + R.ofQ (mq M)) * R.ofQ (t * qzB k)) := by
  have ic := intI_cmul (ofR (R.ofQ t)) ((qt_loc hG C k).2 (N + 1)) ((locuc_cmul (ofR (R.ofQ t)) (qt_loc hG C k).2) (N + 1))
    (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hh := qt_hint_ge (qt_loc hG C k).2 (qt_dec hG C k) (qo_tF_pos hC k) N
  have hm := qt_mom hG C k
  have e3 := qo_mu3 k
  -- `Re HInt = C·μ_k(3) − Re a_k`
  have hre : R.Eqv (HInt (qtF C k) (qt_loc hG C k).2 (qt_dec hG C k)).re
      (C * R.ofQ (qzB k) + -(qak hG k).re) := by
    refine R.eqv_trans hm.1 ?_
    show R.Eqv (C * (qmu (ofR (R.ofQ 3)) qm_three k).re + -(R.ofQ 0 * (qmu (ofR (R.ofQ 3)) qm_three k).im) +
      (R.ofQ (-1) * (qak hG k).re + -(R.ofQ 0 * (qak hG k).im))) _
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e3.1) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) e3.2))) (R.eqv_refl _)) ?_
    exact RE.eqv [C, (qak hG k).re, (qak hG k).im]
      (e1 := .add (.add (.mul (.var 0) (.const (qzB k))) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.const (-1)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .add (.mul (.var 0) (.const (qzB k))) (.neg (.var 1))) fun v => by qrc
  have hak : R.Le (-(qak hG k).re) (R.ofQ (mq M * qzB k)) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le _) (hM k))
  have hH : R.Le (HInt (qtF C k) (qt_loc hG C k).2 (qt_dec hG C k)).re ((C + R.ofQ (mq M)) * R.ofQ (qzB k)) :=
    R.le_trans (R.le_of_eqv hre) (R.le_trans (R.add_le_add (R.le_refl _) hak) (R.le_of_eqv
      (RE.eqv [C] (e1 := .add (.mul (.var 0) (.const (qzB k))) (.const (mq M * qzB k)))
        (e2 := .mul (.add (.var 0) (.const (mq M))) (.const (qzB k))) fun v => by qrc)))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans ic.1 (qo_re_cmul t _))) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le ht) (R.le_trans hh hH)) (R.le_of_eqv ?_))
  exact RE.eqv [C + R.ofQ (mq M)] (e1 := .mul (.const t) (.mul (.var 0) (.const (qzB k))))
    (e2 := .mul (.var 0) (.const (t * qzB k))) fun v => by qrc

/-- The sum of the terms. -/
theorem qo_sum_int {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {C : R}
    (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C) {a : Q} (ha : Q.Le 0 a) (N : Nat) : ∀ n,
    R.Le (dsum (fun k => intI (fun u => ofR (R.ofQ (tm a k)) * qtF C k u)
      ((locuc_cmul (ofR (R.ofQ (tm a k))) (qt_loc hG C k).2) (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re
      ((C + R.ofQ (mq M)) * R.ofQ (qoS a n))
  | 0 => qo_term_int hG hM hC (qo_tm_nonneg ha 0) 0 N
  | n + 1 => R.le_trans (R.add_le_add (qo_sum_int hG hM hC ha N n) (qo_term_int hG hM hC (qo_tm_nonneg ha (n + 1)) (n + 1) N))
      (R.le_of_eqv (RE.eqv [C + R.ofQ (mq M)] (e1 := .add (.mul (.var 0) (.const (qoS a n)))
        (.mul (.var 0) (.const (tm a (n + 1) * qzB (n + 1)))))
        (e2 := .mul (.var 0) (.const (qoS a n + tm a (n + 1) * qzB (n + 1)))) fun v => by
          simp only [RE.ev]; generalize qoS a n = S; generalize tm a (n + 1) * qzB (n + 1) = g; generalize v 0 = x
          unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; push_cast; iring))

/-! ## The Landau sum -/

theorem qo_F_le {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) {U : Nat} {u : R} (hu0 : R.Le (R.ofQ 0) u)
    (huU : R.Le u (R.ofQ (mq U))) : R.Le (C + -qSh u) (R.ofQ (mq (R.bound C + 16 * K * spEB U))) := by
  have hau : R.Le (R.abs u) (R.ofQ (mq U)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hu0)) huU
  have hq : R.Le (-qSh u) (R.ofQ (mq (16 * K * spEB U))) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le _) (qm_Q_bd hG U u hau))
  exact R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound C)) hq) (R.le_of_eqv (R.eqv_trans
    R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))

theorem qo_small {P j : Nat} {t : Q} (ht : Q.Le t (invSucc (P * (j + 1)))) :
    R.Le (R.ofQ (mq P) * R.ofQ t) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc j)) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le ht)) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
    (R.ofQ_le (Q.le_trans (qf_q P j) (by unfold Q.Le ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))))

/-- **The Landau sum**: `σ · Re ∫₀^{N+1} (C − Q(u))e^{−σu} du ≤ C + M`. -/
theorem qo_landau {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {M : Nat}
    (hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))) {C : R} (hC0 : R.Le (R.ofQ 0) C)
    (hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C) {σ : Q} (hσ0 : Q.Le 0 σ) (hσ3 : Q.Le σ (mq 3)) (N : Nat) :
    R.Le (R.ofQ σ * (intI (qoF C (ofR (R.ofQ σ))) ((qo_loc hG C (ofR (R.ofQ σ))).2 (N + 1))
      (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re) (C + R.ofQ (mq M)) := by
  have ha : Q.Le 0 (mq 3 + -σ) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  refine R.le_of_le_add_small (c := 1) fun j => ?_
  -- the constants
  have hU1 : 1 ≤ 3 * (N + 1) := by omega
  have hBN : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (N + 1))) →
      R.Le (C + -qSh u) (R.ofQ (mq (R.bound C + 16 * K * spEB (N + 1)))) := fun u h0 h1 => qo_F_le hG C h0 h1
  generalize R.bound C + 16 * K * spEB (N + 1) = BN at hBN
  generalize hCb : Cbd (3 * (N + 1) + 2) = Cb
  have hP : ∃ P, P = 3 * (N + 1) * BN * Cb := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hP
  have htm : Q.Le (tm (mq (3 * (N + 1))) (2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1))
      (invSucc (P * (j + 1))) := by
    have h := tm_small (M := 3 * (N + 1)) (j := P * (j + 1)) (d := Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1)
      (Nat.le_succ _)
    rwa [show 2 * (3 * (N + 1)) + (Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1) =
      2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) + 1 by omega] at h
  generalize 2 * (3 * (N + 1)) + Abd (3 * (N + 1)) * (P * (j + 1) + 1) = n at htm
  generalize hT : tm (mq (3 * (N + 1))) (n + 1) = T at htm
  have hT0 : Q.Le 0 T := hT ▸ tm_nonneg _ _
  -- the pointwise bound, integrated
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (mq BN) * (R.ofQ (ofInt (Cb : Int)) * R.ofQ T)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hT0))
  generalize hE : R.ofQ (mq BN) * (R.ofQ (ofInt (Cb : Int)) * R.ofQ T) = E at hE0
  have hFk : ∀ k, UCI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k u) (N + 1) _ :=
    fun k => (locuc_cmul (ofR (R.ofQ (tm (mq 3 + -σ) k))) (qt_loc hG C k).2) (N + 1)
  have hS := uci_dsum hFk n
  have hc := uciC (ofR E) (N + 1)
  have hq := (qo_loc hG C (ofR (R.ofQ σ))).2 (N + 1)
  have h1 := uci_add hS hc
  have h2 := uci_neg hq
  have h12 := uci_add h1 h2
  have hpos := intI_re_nonneg h12 (by omega) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) (ofInt_nonneg _)
    (fun y hy0 hyU => by
      have p := qo_pt C hσ0 hσ3 hy0 hyU (qo_F_nonneg hC hy0) (hBN y hy0 hyU) hU1 n
      rw [hCb, hT, hE] at p
      show R.Le (R.ofQ 0) ((dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k y) n).re + E +
        -(qoF C (ofR (R.ofQ σ)) y).re)
      refine R.le_trans (R.le_of_eqv (RE.eqv [(qoF C (ofR (R.ofQ σ)) y).re] (e1 := .const 0)
        (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p (R.le_refl _))
          (R.le_of_eqv (RE.eqv [(dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k y) n).re, E,
            (qoF C (ofR (R.ofQ σ)) y).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
            (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qrc))))
  have eI := intI_add h1 h2 h12 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eA := intI_add hS hc h1 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eN := intI_neg hq h2 (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have eD := intI_dsum hFk (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) n
  have eC := intI_const (ofR E) (show 1 ≤ N + 1 by omega) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hsum := qo_sum_int hG hM hC ha N n
  have hS1 := qoS_le hσ3 n
  -- the real parts
  have hI : R.Le (intI (qoF C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      ((C + R.ofQ (mq M)) * R.ofQ (qoS (mq 3 + -σ) n) + E * R.ofQ (mq (N + 1))) := by
    have e := (eqv_trans eI (add_respects (eqv_trans eA (add_respects eD eC)) eN)).1
    have hp := R.le_trans hpos (R.le_of_eqv e)
    have hc' : R.Eqv (ofR E * ofR (R.ofQ (mq (N + 1)) + -R.ofQ 0)).re (E * R.ofQ (mq (N + 1))) :=
      RE.eqv [E] (e1 := .add (.mul (.var 0) (.add (.const (mq (N + 1))) (.neg (.const 0)))) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .mul (.var 0) (.const (mq (N + 1)))) fun v => by qrc
    have hp' : R.Le (R.ofQ 0) ((dsum (fun k => intI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k u) (hFk k)
        (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re + E * R.ofQ (mq (N + 1)) +
        -(intI (qoF C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re) :=
      R.le_trans hp (R.le_of_eqv (R.add_respects (R.add_respects (R.eqv_refl _) hc') (R.eqv_refl _)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [(intI (qoF C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) hp')
        (R.le_trans (R.le_of_eqv (RE.eqv [(intI (qoF C (ofR (R.ofQ σ))) hq (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re,
          (dsum (fun k => intI (fun u => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k u) (hFk k)
            (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) n).re, E * R.ofQ (mq (N + 1))]
          (e1 := .add (.var 0) (.add (.add (.var 1) (.var 2)) (.neg (.var 0)))) (e2 := .add (.var 1) (.var 2))
          fun v => by qrc)) (R.add_le_add hsum (R.le_refl _))))
  -- multiply by `σ`
  have hσR : R.Le (R.ofQ 0) (R.ofQ σ) := R.ofQ_le hσ0
  have hCM : R.Le (R.ofQ 0) (C + R.ofQ (mq M)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add hC0 (R.ofQ_le (ofInt_nonneg _)))
  have hEU : R.Le (R.ofQ σ * (E * R.ofQ (mq (N + 1)))) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc j)) := by
    rw [← hE]
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hσ3) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hT0))) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans
      (R.le_of_eqv ?_) (qo_small (P := P) htm))
    rw [hP]
    exact RE.eqv [] (e1 := .mul (.const (mq 3)) (.mul (.mul (.const (mq BN)) (.mul (.const (ofInt (Cb : Int))) (.const T)))
        (.const (mq (N + 1))))) (e2 := .mul (.const (mq (3 * (N + 1) * BN * Cb))) (.const T)) fun v => by
      simp only [RE.ev]; generalize T = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine R.le_trans (R.mul_le_mul_left' hσR hI) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ σ, C + R.ofQ (mq M),
    R.ofQ (qoS (mq 3 + -σ) n), E * R.ofQ (mq (N + 1))]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.var 3))) fun v => by qrc))
    (R.add_le_add (R.le_trans (R.mul_le_mul_left' hCM hS1) (R.le_of_eqv (RE.eqv [C + R.ofQ (mq M)]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))) hEU))

end Cx

end TDLean.Constructive
