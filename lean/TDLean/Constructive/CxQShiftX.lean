/-
  TDLean.Constructive.CxQShiftX -- **W1113: the complex Taylor expansion of `E` at `3`** (move 16, option B,
  step 2, T6 of route T, part 1).

  * **`Cx.qx_exp_tail`** (sharp exponential tail): `‖e^w − Σ_{k≤n} wᵏ/k!‖ ≤ θ^{n+1}e^b` when `‖w‖ ≤ θb`,
    `0 ≤ θ ≤ 1` (termwise `‖w‖ᵏ/k! ≤ θ^{n+1}bᵏ/k!` for `k > n`). The crude remainder `‖w‖^{n+1}e^{‖w‖}/(n+1)!`
    would only reach `|3 − s| < 3/2`.
  * Pointwise, with `c_k = (3 − s)ᵏ/k!` (`Cx.qxc`) and `w_u = (3 − s)u`:
    `F(u)e^{−su} − Σ_{k≤n} c_k·F(u)uᵏe^{−3u} = F(u)e^{−3u}(e^{w_u} − Σ_{k≤n} w_uᵏ/k!)` (`Cx.qx_rem_pt`), of norm
    `≤ 2θ^{n+1}·F(u)e^{−σ_b u}` for `‖3 − s‖ ≤ θ(3 − σ_b)`, `σ_b = 1/(j_b+1)` (`Cx.qx_rem_bd`).
  * **`Cx.qx_taylor`**: `‖E(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C + M)(j_b + 1)`, `m̃_k = ∫₀^∞ F(u)uᵏe^{−3u} du`
    (the pieces, `Cx.qx_dlim_comb`, `dLim_dom`, and the Landau sum at `σ_b`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The sharp exponential tail -/

theorem qx_pw_le {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) (n : Nat) :
    ∀ e, R.Le (R.pw (R.ofQ θ) (n + 1 + e)) (R.pw (R.ofQ θ) (n + 1))
  | 0 => R.le_refl _
  | e + 1 => by
    show R.Le (R.pw (R.ofQ θ) (n + 1 + e) * R.ofQ θ) _
    exact R.le_trans (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.ofQ_le hθ0) _) (R.ofQ_le hθ1))
      (R.le_of_eqv (RE.eqv [R.pw (R.ofQ θ) (n + 1 + e)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qrc))) (qx_pw_le hθ0 hθ1 n e)

theorem qx_term {w : Cx} {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {b : R} (hb0 : R.Le (R.ofQ 0) b)
    (hw : R.Le (norm w) (R.ofQ θ * b)) (n e : Nat) :
    R.Le (norm (ecoef (n + 1 + e) * pow w (n + 1 + e)))
      (R.pw (R.ofQ θ) (n + 1) * (R.ofQ (tm (mq 1) (n + 1 + e)) * R.pw b (n + 1 + e))) := by
  have ht := tm_nonneg 1 (n + 1 + e)
  have h1 : R.Le (R.pw (norm w) (n + 1 + e)) (R.pw (R.ofQ θ) (n + 1) * R.pw b (n + 1 + e)) :=
    R.le_trans (R.pw_mono (norm_nonneg w) hw _) (R.le_trans (R.le_of_eqv (R.pw_mul _ _ _))
      (R.mul_le_mul_nonneg (qx_pw_le hθ0 hθ1 n e) (R.pw_nonneg hb0 _)))
  refine R.le_trans (norm_eterm_le w _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le ht) h1) (R.le_of_eqv ?_))
  exact RE.eqv [R.pw (R.ofQ θ) (n + 1), R.pw b (n + 1 + e)]
    (e1 := .mul (.const (tm (mq 1) (n + 1 + e))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.var 0) (.mul (.const (tm (mq 1) (n + 1 + e))) (.var 1))) fun v => by qrc

theorem qx_esum_nonneg {b : R} (hb0 : R.Le (R.ofQ 0) b) : ∀ N, R.Le (R.ofQ 0) (R.esum b N)
  | 0 => R.eterm_nonneg hb0 0
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (qx_esum_nonneg hb0 N) (R.eterm_nonneg hb0 (N + 1)))

theorem qx_part {w : Cx} {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {b : R} (hb0 : R.Le (R.ofQ 0) b)
    (hw : R.Le (norm w) (R.ofQ θ * b)) (n : Nat) : ∀ e,
    R.Le (norm (psumN ecoef w (n + 1 + e) + -psumN ecoef w n)) (R.pw (R.ofQ θ) (n + 1) * R.esum b (n + 1 + e))
  | 0 => by
    have hp := R.pw_nonneg (R.ofQ_le hθ0) (n + 1)
    refine R.le_of_eqv_of_le (norm_respects (sub_top_alg _ _)) (R.le_trans (qx_term hθ0 hθ1 hb0 hw n 0)
      (R.mul_le_mul_left' hp ?_))
    show R.Le _ (R.esum b n + R.ofQ (tm (mq 1) (n + 1)) * R.pw b (n + 1))
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (tm (mq 1) (n + 1)) * R.pw b (n + 1)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qrc)) (R.add_le_add (qx_esum_nonneg hb0 n) (R.le_refl _))
  | e + 1 => by
    have ih := qx_part hθ0 hθ1 hb0 hw n e
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (qx_term hθ0 hθ1 hb0 hw n (e + 1))) (R.le_of_eqv ?_)))
    show R.Eqv _ (R.pw (R.ofQ θ) (n + 1) * (R.esum b (n + 1 + e) + R.ofQ (tm (mq 1) (n + 1 + e + 1)) * R.pw b (n + 1 + e + 1)))
    exact RE.eqv [R.pw (R.ofQ θ) (n + 1), R.esum b (n + 1 + e), R.ofQ (tm (mq 1) (n + 1 + e + 1)) * R.pw b (n + 1 + e + 1)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      fun v => by qrc

/-- **The sharp exponential tail**: `‖e^w − Σ_{k≤n} wᵏ/k!‖ ≤ θ^{n+1}e^b` for `‖w‖ ≤ θb`. -/
theorem qx_exp_tail (w : Cx) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {b : R} (hb0 : R.Le (R.ofQ 0) b)
    (hw : R.Le (norm w) (R.ofQ θ * b)) (n : Nat) :
    R.Le (norm (exp w + -psumN ecoef w n)) (R.pw (R.ofQ θ) (n + 1) * R.exp b) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (n + 1 + psumμ 1 (cxM w) k) (Nat.le_add_left _ _)
  have hr := qx_part hθ0 hθ1 hb0 hw n (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp hb0 (n + 1 + psumμ 1 (cxM w) k)
  have hp := R.pw_nonneg (R.ofQ_le hθ0) (n + 1)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (n + 1 + psumμ 1 (cxM w) k) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hE (eqv_refl _))
    (er3_lim_alg E S _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_trans hr (R.mul_le_mul_left' hp hle))) ?_))
  exact R.le_of_eqv (RE.eqv [R.pw (R.ofQ θ) (n + 1) * R.exp b]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; push_cast; iring)

/-! ## The pointwise expansion -/

/-- `3 − s`. -/
abbrev qxr (s : Cx) : Cx := ofR (R.ofQ 3) + -s

/-- **The Taylor weights `c_k = (3 − s)ᵏ/k!`.** -/
abbrev qxc (s : Cx) (k : Nat) : Cx := ecoef k * pow (qxr s) k

theorem qx_powR (u : R) : ∀ k, Eqv (pow (ofR u) k) (ofR (R.pw u k))
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (mul_respects (qx_powR u k) (eqv_refl _)) (eqv_symm (ofR_mul' _ _))

theorem qx_pow_mul (a b : Cx) : ∀ k, Eqv (pow (a * b) k) (pow a k * pow b k)
  | 0 => eqv_symm (mul_one_eqv _)
  | k + 1 => eqv_trans (mul_respects (qx_pow_mul a b k) (eqv_refl _)) (CE.eqv [pow a k, pow b k, a, b]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))

theorem qx_term_pt (C : R) (s : Cx) (k : Nat) (u : R) :
    Eqv (qxc s k * qtF C k u) (ofR ((C + -qSh u) * R.pw u 0) * (exp (-(ofR (R.ofQ 3) * ofR u)) *
      (ecoef k * pow (qxr s * ofR u) k))) := by
  have e1 := qe_fac C (ofR (R.ofQ 3)) k u
  have e2 : Eqv (ofR ((C + -qSh u) * R.pw u k)) (ofR ((C + -qSh u) * R.pw u 0) * pow (ofR u) k) :=
    eqv_trans (ofR_respects' (RE.eqv [C + -qSh u, R.pw u k] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) fun v => by qrc))
      (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (eqv_symm (qx_powR u k))))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans e1 (mul_respects e2 (eqv_refl _)))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_symm (qx_pow_mul _ _ k)))))
  exact CE.eqv [ecoef k, pow (qxr s) k, ofR ((C + -qSh u) * R.pw u 0), pow (ofR u) k, exp (-(ofR (R.ofQ 3) * ofR u))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 4)))
    (e2 := .mul (.var 2) (.mul (.var 4) (.mul (.var 0) (.mul (.var 1) (.var 3))))) (fun v => by cering)
    (fun v => by cering)

theorem qx_sum_pt (C : R) (s : Cx) (u : R) : ∀ n,
    Eqv (dsum (fun k => qxc s k * qtF C k u) n)
      (ofR ((C + -qSh u) * R.pw u 0) * (exp (-(ofR (R.ofQ 3) * ofR u)) * psumN ecoef (qxr s * ofR u) n))
  | 0 => qx_term_pt C s 0 u
  | n + 1 => eqv_trans (add_respects (qx_sum_pt C s u n) (qx_term_pt C s (n + 1) u))
      (CE.eqv [ofR ((C + -qSh u) * R.pw u 0), exp (-(ofR (R.ofQ 3) * ofR u)), psumN ecoef (qxr s * ofR u) n,
        ecoef (n + 1) * pow (qxr s * ofR u) (n + 1)]
        (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3))))
        (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering))

/-- The remainder of the expansion, as a function of `u`. -/
abbrev qxRem (C : R) (s : Cx) (n : Nat) (u : R) : Cx :=
  qoF C s u + ofR (R.ofQ (-1)) * dsum (fun k => qxc s k * qtF C k u) n

/-- **`F(u)e^{−su} − Σ c_k F(u)uᵏe^{−3u} = F(u)e^{−3u}(e^{w_u} − Σ_{k≤n} w_uᵏ/k!)`.** -/
theorem qx_rem_pt (C : R) (s : Cx) (n : Nat) (u : R) :
    Eqv (qxRem C s n u) (ofR ((C + -qSh u) * R.pw u 0) * (exp (-(ofR (R.ofQ 3) * ofR u)) *
      (exp (qxr s * ofR u) + -psumN ecoef (qxr s * ofR u) n))) := by
  have e1 : Eqv (qoF C s u) (ofR ((C + -qSh u) * R.pw u 0) * (exp (-(ofR (R.ofQ 3) * ofR u)) * exp (qxr s * ofR u))) :=
    eqv_trans (qe_fac C s 0 u) (mul_respects (eqv_refl _) (eqv_trans (exp_respects (CE.eqv [s, ofR u]
      (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .add (.neg (.mul (.const 3) (.var 1))) (.mul (.add (.const 3) (.neg (.var 0))) (.var 1)))
      (fun v => by cering) (fun v => by cering))) (exp_add _ _)))
  refine eqv_trans (add_respects e1 (mul_respects (eqv_refl _) (qx_sum_pt C s u n))) ?_
  exact CE.eqv [ofR ((C + -qSh u) * R.pw u 0), exp (-(ofR (R.ofQ 3) * ofR u)), exp (qxr s * ofR u),
      psumN ecoef (qxr s * ofR u) n]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.const (-1)) (.mul (.var 0) (.mul (.var 1) (.var 3)))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (fun v => by cering) (fun v => by cering)

/-- `b = 3 − 1/(j_b+1)`. -/
abbrev qxb (jb : Nat) : Q := mq 3 + -invSucc jb

theorem qx_ee (jb : Nat) (u : R) :
    R.Eqv (R.exp (-(R.ofQ 3 * u)) * R.exp (R.ofQ (qxb jb) * u)) (R.exp (-(R.ofQ (invSucc jb) * u))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [u]
    (e1 := .add (.neg (.mul (.const 3) (.var 0))) (.mul (.const (qxb jb)) (.var 0)))
    (e2 := .neg (.mul (.const (invSucc jb)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv qxb mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (3 : Q).num = 3 from rfl,
        show (3 : Q).den = 1 from rfl]; push_cast; iring))

theorem qx_alg (F P e3 p eb eσ : R) (ee : R.Eqv (e3 * eb) eσ) :
    R.Eqv ((F * P) * ((R.ofQ (mq 2) * e3) * (p * eb))) ((R.ofQ (mq 2) * p) * (F * (P * eσ))) :=
  R.eqv_trans (RE.eqv [F, P, e3, p, eb] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.const (mq 2)) (.var 2))
      (.mul (.var 3) (.var 4)))) (e2 := .mul (.mul (.const (mq 2)) (.var 3)) (.mul (.var 0) (.mul (.var 1)
      (.mul (.var 2) (.var 4))))) fun v => by qrc)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ee)))

/-- **The remainder bound**: `‖rem(u)‖ ≤ 2θ^{n+1}·Re φ_b(u)`, `φ_b = F(u)e^{−u/(j_b+1)}`. -/
theorem qx_rem_bd (H : QsH) {s : Cx} {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1) {jb : Nat}
    (hs : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (qxRem H.C s n u))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * (qoF H.C (ofR (R.ofQ (invSucc jb))) u).re) := by
  have hF := qo_F_nonneg H.hC hu
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (qxb jb)) := R.ofQ_le (by
    unfold Q.Le qxb mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hP : R.Le (R.ofQ 0) ((H.C + -qSh u) * R.pw u 0) := R.mul_nonneg hF (R.pw_nonneg hu 0)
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
  refine R.le_trans (R.le_of_eqv (norm_respects (qx_rem_pt H.C s n u))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (norm_mul_le _ _)) (R.le_trans
      (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hP)))
        (rmul_le2 hE ht (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))
        hP (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) (R.le_of_eqv ?_))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (qo_re_oF H.C (invSucc jb) u)))
  exact qx_alg _ _ _ _ _ _ (qx_ee jb u)

/-! ## The pieces -/

/-- The combined moment pieces `Σ_{k≤n} c_k ∫_m^{m+1} F uᵏe^{−3u}`. -/
abbrev qxComb (H : QsH) (s : Cx) (n m : Nat) : Cx :=
  dsum (fun k => qxc s k * hpiece (qtF H.C k) (qt_loc H.hG H.C k).2 m) n

def qx_cb (H : QsH) (s : Cx) : ∀ n, (K : Nat) ×' DBound (fun m => qxComb H s n m) K 0
  | 0 => ⟨_, DBound_cmul (qxc s 0) (hpiece_bound (qt_loc H.hG H.C 0).2 (qt_dec H.hG H.C 0))⟩
  | n + 1 => ⟨_, DBound_add (qx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (qt_loc H.hG H.C (n + 1)).2 (qt_dec H.hG H.C (n + 1))))⟩

/-- **`Σ_{k≤n} c_k m̃_k` is the sum of the combined pieces.** -/
theorem qx_dlim_comb (H : QsH) (s : Cx) : ∀ n,
    Eqv (dLim (fun m => qxComb H s n m) (qx_cb H s n).2)
      (dsum (fun k => qxc s k * HInt (qtF H.C k) (qt_loc H.hG H.C k).2 (qt_dec H.hG H.C k)) n)
  | 0 => dLim_cmul (qxc s 0) _ _
  | n + 1 => eqv_trans (dLim_add (qx_cb H s n).2 (DBound_cmul (qxc s (n + 1))
      (hpiece_bound (qt_loc H.hG H.C (n + 1)).2 (qt_dec H.hG H.C (n + 1)))) _)
      (add_respects (qx_dlim_comb H s n) (dLim_cmul (qxc s (n + 1)) _ _))

/-- One piece of the remainder. -/
theorem qx_piece (H : QsH) (s : Cx) (n m : Nat) :
    ∃ (ω : Nat → Nat) (T : UCI (fun τ => qxRem H.C s n (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 ω),
      Eqv (qeP H s m + ofR (R.ofQ (-1)) * qxComb H s n m) (intI _ T q_abs0 q_abs1) := by
  have u1 := pc_uc (qo_loc H.hG H.C s).2 (argR_abs m)
  have hk : ∀ k, UCI (fun τ => qxc s k * qtF H.C k (R.ofQ (mq m) + R.clampQ 0 1 τ)) 1 _ := fun k =>
    uci_cmul (qxc s k) (pc_uc (qt_loc H.hG H.C k).2 (argR_abs m))
  have uD := uci_dsum hk n
  have uN := uci_cmul (ofR (R.ofQ (-1))) uD
  have T := uci_add u1 uN
  refine ⟨_, T, eqv_symm ?_⟩
  refine eqv_trans (intI_add u1 uN T q_abs0 q_abs1) (add_respects (eqv_refl _) (eqv_trans
    (intI_cmul _ uD uN q_abs0 q_abs1) (mul_respects (eqv_refl _) (eqv_trans (intI_dsum hk q_abs0 q_abs1 n)
      (dsum_respects (fun k => intI_cmul (qxc s k) _ _ q_abs0 q_abs1) n)))))

/-- `Re Σ ≤ B` for every partial sum gives `Re (lim) ≤ B`. -/
theorem qx_dlim_le {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {B : R}
    (h : ∀ N, R.Le (dsum f N).re B) : R.Le (dLim f hf).re B := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have h1 : R.Le (dLim f hf).re ((dsum f (dμ K j k)).re + R.abs ((dsum f (dμ K j k)) + -dLim f hf).re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(dsum f (dμ K j k)).re, (dLim f hf).re] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_abs _) (R.le_refl _)))
  refine R.le_trans h1 (R.add_le_add (h _) (R.le_trans (abs_re_le _) (R.le_trans e (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k + invSucc k)) (e2 := .const (ofInt ((2 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      push_cast; iring)))))

/-- `Re ∫₀^∞ F e^{−u/(j_b+1)} ≤ (C + M)(j_b+1)` as a sum of pieces. -/
theorem qx_phiB (H : QsH) (jb : Nat) :
    R.Le (dLim (qeP H (ofR (R.ofQ (invSucc jb)))) (qe_bound H jb (R.le_refl _))).re
      ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jb + 1))) := by
  refine qx_dlim_le _ fun N => ?_
  have h2 := (hpiece_dsum (qo_loc H.hG H.C (ofR (R.ofQ (invSucc jb)))).2 N).1
  have h3 := qo_landau H.hG H.hM H.hC0 H.hC (σ := invSucc jb) (invSucc_nonneg _)
    (by unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega) N
  generalize (intI (qoF H.C (ofR (R.ofQ (invSucc jb))))
    ((qo_loc H.hG H.C (ofR (R.ofQ (invSucc jb)))).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re = X
    at h2 h3
  refine R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (jb + 1))) (.mul (.const (invSucc jb)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv ?_)))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (jb + 1))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (jb + 1)))) fun v => by qrc

/-- **The complex Taylor expansion of `E` at `3`**:
  `‖E(s) − Σ_{k≤n} c_k m̃_k‖ ≤ 2θ^{n+1}(C + M)(j_b+1)` for `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))`. -/
theorem qx_taylor (H : QsH) {j : Nat} {s : Cx} (hs : qeDom j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb : Nat} (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) :
    R.Le (norm (qE H j s hs + ofR (R.ofQ (-1)) *
        dsum (fun k => qxc s k * HInt (qtF H.C k) (qt_loc H.hG H.C k).2 (qt_dec H.hG H.C k)) n))
      ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jb + 1)))) := by
  have hc := DBound_cmul (ofR (R.ofQ (-1))) (qx_cb H s n).2
  have hfg := DBound_add (qe_bound H j hs) hc
  have e1 := dLim_add (qe_bound H j hs) hc hfg
  have e2 := dLim_cmul (ofR (R.ofQ (-1))) (qx_cb H s n).2 hc
  have e3 := qx_dlim_comb H s n
  have hφ := qe_bound H jb (s := ofR (R.ofQ (invSucc jb))) (R.le_refl _)
  have hG := DBound_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ
  have hp0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg (R.ofQ_le hθ0) _)
  have hd := dLim_dom hfg hG (dsum_dom fun m => by
    obtain ⟨ω, T, eT⟩ := qx_piece H s n m
    refine R.le_trans (R.le_of_eqv (norm_respects eT)) ?_
    have hU := (qo_loc H.hG H.C (ofR (R.ofQ (invSucc jb)))).2
    have hp := pc_uc hU (argR_abs m)
    have hq := uci_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hp
    have d := intI_dom T hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
      R.le_trans (qx_rem_bd H hθ0 hθ1 hr n (R.le_trans (R.ofQ_le (ofInt_nonneg _)) (argR_ge m y)))
        (R.le_of_eqv (R.eqv_symm (qe_re_cmul _ _))))
    refine R.le_trans d (R.le_of_eqv ?_)
    exact R.eqv_trans (intI_re_cmul _ hp hq q_abs0 q_abs1) (R.eqv_symm (qe_re_cmul _ _)))
  have eG := dLim_cmul (ofR (R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1))) hφ hG
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _)
    (eqv_trans e2 (mul_respects (eqv_refl _) e3))))))) (R.le_trans hd (R.le_trans (R.le_of_eqv
      (R.eqv_trans eG.1 (qe_re_cmul _ _))) (R.mul_le_mul_left' hp0 (qx_phiB H jb))))

end Cx

end TDLean.Constructive
