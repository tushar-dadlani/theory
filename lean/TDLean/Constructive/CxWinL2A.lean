/-
  TDLean.Constructive.CxWinL2A -- **W1270: RH ⇔ the one-parameter Weil function grows subexponentially (P_½, one-sided),
  and RH ⇒ the mean-square bound** (move 20, axis C; a reformulation; **RH stays open**).

  `qSh u = Re gWArith(cos(u·)ĝ)` (W1100) is π·q(u); in window form (W1161, `Cx.qSh_window`)
  `qSh u = poleW u + archW u − 2·winW u`, the error of the prime-power window sum against the pole.
  * **`Cx.rh_iff_window_subexp`**: `RH ↔ ∀ ε > 0 (rational), ∃ C, ∀ u ≥ 0, qSh u ≤ C·e^{εu}` — the isolating
    statement P_½ of move 20 (one-sided). `⇒` from `Cx.rh_qshift_le` (`C = |qSh 0|`); `⇐` from
    `Cx.qgrowth_iff_nozero` at `θ = 1/2` (W1187) and `Cx.rh_of_nozero`.
  * **`Cx.rh_iff_window_subexp'`** (window form): `RH ↔ ∀ ε > 0, ∃ C, WinGrowth (1/2 + ε) C`, i.e. the window sums
    cancel half the pole up to `C·e^{εu}`, uniformly as the window slides.
  * **`Cx.rh_qshift_ge`**: under RH, `−qSh 0 ≤ qSh u` (the weight `(1 + cos(ut))ĝ(t) ≥ 0`, `Cx.qsP_linePos`,
    and `Cx.grh_weil_nonneg`), hence **`Cx.rh_qsq_le`**: `qSh(u)² ≤ qSh(0)²`.
  * The mean square: `Cx.q2W u = Q(u)·Q(u)` (`Q(u) = gWArith (qAdm u) = qSh u`, `Cx.q2W_re`),
    `Cx.L2Int N = Re ∫₀^{N+1} q2W`, `Cx.L2Growth ε : ∃ C, ∀ N, L2Int N ≤ C·e^{ε(N+1)}`;
    **`Cx.rh_L2growth`**: `RH → ∀ ε > 0, L2Growth ε`.

  Nothing here is progress on RH: every statement is a consequence of RH or an equivalence between unproved statements.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvF
import TDLean.Constructive.CxKwbd
import TDLean.Constructive.CxRootSep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The exponent -/

theorem wl_exp_ge_one {ε : Q} (hε : Q.Le 0 ε) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ ε * u)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ ε * u) := R.mul_nonneg (R.ofQ_le hε) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add (R.le_refl _) h0) (R.one_add_le_exp h0))

theorem wl_half_eqv (ε : Q) : Q.Eqv ((invSucc 1 + ε) + -invSucc 1) ε := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem wl_exp_eqv (ε : Q) (u : R) :
    R.Eqv (R.exp (R.ofQ ((invSucc 1 + ε) + -invSucc 1) * u)) (R.exp (R.ofQ ε * u)) :=
  R.exp_respects (R.mul_respects (R.ofQ_eqv (wl_half_eqv ε)) (R.eqv_refl u))

/-- `c ≤ |c|·e^{εu}` for `u ≥ 0`. -/
theorem wl_le_abs_exp (c : R) {ε : Q} (hε : Q.Le 0 ε) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le c (R.abs c * R.exp (R.ofQ ε * u)) := by
  refine R.le_trans (R.le_abs_self' c) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs c] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) fun v => by qrc)) (R.mul_le_mul_left' (R.abs_nonneg c) (wl_exp_ge_one hε hu)))

/-! ## P_½ one-sided -/

/-- The one-sided subexponential bound `qSh u ≤ C·e^{εu}` on `u ≥ 0`. -/
def QSubexp (ε : Q) : Prop := ∃ C : R, ∀ u : R, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ ε * u))

theorem qsubexp_qgrowth {ε : Q} (h : QSubexp ε) : QGrowth (invSucc 1 + ε) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun u hu => R.le_trans (hC u hu) (R.le_of_eqv (R.mul_respects (R.eqv_refl C) (R.eqv_symm (wl_exp_eqv ε u))))⟩

/-- **Under RH, `qSh u ≤ |qSh 0|·e^{εu}`** (RH assumed, not proved). -/
theorem rh_qsubexp (hRH : RiemannHypothesis) {ε : Q} (hε : Q.Le 0 ε) : QSubexp ε :=
  ⟨R.abs (qSh (R.ofQ 0)), fun u hu => R.le_trans (rh_qshift_le hRH u) (wl_le_abs_exp _ hε hu)⟩

/-- **Subexponential growth for every `ε > 0` gives RH** (the hypothesis is not proved; RH stays open). -/
theorem qsubexp_rh (h : ∀ ε : Q, Q.Lt 0 ε → QSubexp ε) : RiemannHypothesis :=
  rh_of_nozero ((qgrowth_iff_nozero (Q.le_refl (invSucc 1)) (j := 3) (by decide)).1
    (fun ε hε => qsubexp_qgrowth (h ε hε)))

/-- **RH ⇔ P_½ (one-sided)**: `RH ↔ ∀ ε > 0, ∃ C, ∀ u ≥ 0, qSh u ≤ C·e^{εu}`. A reformulation; RH stays open. -/
theorem rh_iff_window_subexp : RiemannHypothesis ↔
    ∀ ε : Q, Q.Lt 0 ε → ∃ C : R, ∀ u : R, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ ε * u)) :=
  ⟨fun hRH _ hε => rh_qsubexp hRH (Q.le_of_lt hε), qsubexp_rh⟩

/-- **Window form of P_½**: `RH ↔ ∀ ε > 0, ∃ C, WinGrowth (1/2 + ε) C` — the window sums over `e^{u−2} < n < e^{u+2}`
  cancel half the pole up to the archimedean term and a one-sided error `C·e^{εu}` (`e^{(θ−1/2)u}` with
  `θ = 1/2 + ε`). A reformulation; RH stays open. -/
theorem rh_iff_window_subexp' : RiemannHypothesis ↔ ∀ ε : Q, Q.Lt 0 ε → ∃ C : R, WinGrowth (invSucc 1 + ε) C := by
  refine ⟨fun hRH ε hε => ?_, fun h => qsubexp_rh fun ε hε => ?_⟩
  · refine ⟨R.abs (R.ofQ (invSucc 1) * qSh (R.ofQ 0)), fun u hu a b hlo hhi => ?_⟩
    have hw := rh_window hRH u hu a b hlo hhi
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ?_)) hw
    refine R.le_trans (wl_le_abs_exp _ (Q.le_of_lt hε) hu) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (wl_exp_eqv ε u))))
  · obtain ⟨C, hC⟩ := h ε hε
    obtain ⟨C', hC'⟩ := window_growth hC
    exact ⟨C', fun u hu => R.le_trans (hC' u hu) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (wl_exp_eqv ε u)))⟩

/-! ## The lower bound under RH -/

/-- **`(1 + cos(u z))·ĝ(z)`**: `qAdm 0 + qAdm u`. -/
abbrev qsP (u : R) : AdmW := AdmW.lin2 (ofR (R.ofQ 1)) (ofR (R.ofQ 1)) (qAdm (R.ofQ 0)) (qAdm u)

/-- `Re e^{w} ≥ −1` when `Re w = 0`. -/
theorem wl_exp_re_ge {w : Cx} (h : R.Eqv w.re (R.ofQ 0)) : R.Le (R.ofQ (-1)) (exp w).re := by
  show R.Le _ (R.exp w.re * R.cos w.im)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.mul_respects (R.eqv_trans (R.exp_respects h) R.exp_zero) (R.eqv_refl _))))
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.cos w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc))
  refine R.le_trans ?_ (R.le_trans (R.neg_le_neg (R.abs_cos_le_one w.im)) (R.neg_abs_le_self' _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-1)) (e2 := .neg (.const 1)) fun v => by qrc)

/-- **`Re cos(u t) ≥ −1`** for real `t`. -/
theorem qsCos_line_ge (u t : R) : R.Le (R.ofQ (-1)) (qsCos u (ofR t)).re := by
  have h1 := R.le_of_le_of_eqv (wl_exp_re_ge (qs_line_re u t)) (paE_eqv (cIm u) (ofR t)).1
  have h2 := R.le_of_le_of_eqv (wl_exp_re_ge (qs_line_re' u t)) (paE_eqv (-cIm u) (ofR t)).1
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (qs_half_re _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add h1 h2))
  exact RE.eqv [] (e1 := .const (-1)) (e2 := .mul (.const (invSucc 1)) (.add (.const (-1)) (.const (-1)))) fun v => by
    simp only [RE.ev]; decide

theorem qsP_re_alg (a b h : Cx) :
    R.Eqv (ofR (R.ofQ 1) * (a * h) + ofR (R.ofQ 1) * (b * h)).re
      ((a.re + b.re) * h.re + -((a.im + b.im) * h.im)) :=
  RE.eqv [a.re, a.im, b.re, b.im, h.re, h.im]
    (e1 := .add (.add (.mul (.const 1) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (.add (.mul (.const 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := .add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.var 5))))
    fun v => by qrc

/-- **The sum weight is nonnegative on the real line**: `(1 + cos(u t))·ĝ(t) ≥ 0`. -/
theorem qsP_linePos (u : R) : GLinePos (qsP u) := fun t => by
  have hH : Eqv (spH S0.L (ofR t)) (tfH (ofR t)) := spH_S0_eq _
  have hreal : IsReal (ofR t) := R.eqv_refl _
  have hre : R.Le (R.ofQ 0) (spH S0.L (ofR t)).re := R.le_of_le_of_eqv (tfH_nonneg hreal) (R.eqv_symm hH.1)
  have him : R.Eqv (spH S0.L (ofR t)).im (R.ofQ 0) := R.eqv_trans hH.2 (tfH_real hreal)
  have hc : R.Le (R.ofQ 0) ((qsCos (R.ofQ 0) (ofR t)).re + (qsCos u (ofR t)).re) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_of_eqv (R.eqv_symm (qsCos_line_zero t))) (qsCos_line_ge u t))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.const (-1))) fun v => by
      simp only [RE.ev]; decide)
  show R.Le (R.ofQ 0) (ofR (R.ofQ 1) * (qsCos (R.ofQ 0) (ofR t) * spH S0.L (ofR t)) +
    ofR (R.ofQ 1) * (qsCos u (ofR t) * spH S0.L (ofR t))).re
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (qsP_re_alg _ _ _)))
  have h2 : R.Eqv (-(((qsCos (R.ofQ 0) (ofR t)).im + (qsCos u (ofR t)).im) * (spH S0.L (ofR t)).im)) (R.ofQ 0) :=
    R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) him))
      (RE.eqv [(qsCos (R.ofQ 0) (ofR t)).im + (qsCos u (ofR t)).im]
      (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by qrc)
  refine R.le_trans ?_ (R.add_le_add (R.mul_nonneg hc hre) (R.le_of_eqv (R.eqv_symm h2)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)

theorem qsP_lin_re (X Y : Cx) : R.Eqv (ofR (R.ofQ 1) * X + ofR (R.ofQ 1) * Y).re (X.re + Y.re) :=
  RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
    (e2 := .add (.var 0) (.var 2)) fun v => by qrc

/-- `Re gWArith (qsP u) = qSh 0 + qSh u`. -/
theorem qsP_val (u : R) : R.Eqv (gWArith (qsP u)).re (qSh (R.ofQ 0) + qSh u) :=
  R.eqv_trans (gWArith_lin _ _ _ _).1 (qsP_lin_re _ _)

/-- **Under RH, `−qSh 0 ≤ qSh u`** for every real `u` (RH assumed, not proved). -/
theorem rh_qshift_ge (hRH : RiemannHypothesis) (u : R) : R.Le (-qSh (R.ofQ 0)) (qSh u) := by
  have h : R.Le (R.ofQ 0) (qSh (R.ofQ 0) + qSh u) :=
    R.le_trans (grh_weil_nonneg (qsP u) (qsP_linePos u) hRH) (R.le_of_eqv (qsP_val u))
  generalize qSh (R.ofQ 0) = a at h ⊢
  generalize qSh u = b at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .neg (.var 0)) (e2 := .add (.neg (.var 0)) (.const 0))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [b, a] (e1 := .add (.neg (.var 1)) (.add (.var 1) (.var 0))) (e2 := .var 0)
    fun v => by qrc

/-- **Under RH, `qSh(u)² ≤ qSh(0)²`** (RH assumed, not proved). -/
theorem rh_qsq_le (hRH : RiemannHypothesis) (u : R) : R.Le (qSh u * qSh u) (qSh (R.ofQ 0) * qSh (R.ofQ 0)) := by
  have h1 := rh_qshift_le hRH u
  have h2 := rh_qshift_ge hRH u
  have a : R.Le (R.ofQ 0) (qSh (R.ofQ 0) + -qSh u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
      (R.add_le_add h1 (R.le_refl _))
  have b : R.Le (R.ofQ 0) (qSh (R.ofQ 0) + qSh u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [qSh (R.ofQ 0)] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
      (R.add_le_add (R.le_refl _) h2)
  have hm := R.mul_nonneg a b
  refine R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .mul (.var 0) (.var 0))
    (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) hm) (R.le_of_eqv ?_))
  exact RE.eqv [qSh u, qSh (R.ofQ 0)] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))))
    (e2 := .mul (.var 1) (.var 1)) fun v => by qrc

/-! ## The mean square -/

/-- `Q(u)² = gWArith(qAdm u)²` (`= qSh(u)²`, `Cx.q2W_re`). -/
abbrev q2W (u : R) : Cx := gWArith (qAdm u) * gWArith (qAdm u)

def q2W_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : (ω : Nat → Nat → Nat) ×' LocUC q2W ω :=
  ⟨_, li_locuc_mul (qsQ_locuc' hG) (qsQ_locuc' hG) (fun A u hu => qm_Q_bd hG A u hu) (fun A u hu => qm_Q_bd hG A u hu)⟩

/-- The canonical data (decay of the edge function of `S0`). -/
def q2WLoc : (ω : Nat → Nat → Nat) ×' LocUC q2W ω := q2W_loc (gedgeF_dec S0.adm).2

theorem q2W_re (u : R) : R.Eqv (q2W u).re (qSh u * qSh u) :=
  R.eqv_trans (mul_respects (qsQ_real u) (qsQ_real u)).1 (RE.eqv [qSh u]
    (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 0)) fun v => by qrc)

/-- **`∫₀^{N+1} qSh(u)² du`.** -/
def L2Int (N : Nat) : R := (intI q2W (q2WLoc.2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re

/-- **The mean-square P_½ at exponent `ε`**: `∫₀^{N+1} qSh² ≤ C·e^{ε(N+1)}` for every `N`. -/
def L2Growth (ε : Q) : Prop := ∃ C : R, ∀ N : Nat, R.Le (L2Int N) (C * R.exp (R.ofQ ε * R.ofQ (mq (N + 1))))

theorem wl_absN (N : Nat) : R.Eqv (R.ofQ (Q.abs (mq (N + 1) - 0))) (R.ofQ (mq (N + 1))) :=
  R.ofQ_eqv (by
    show Q.Eqv (Q.abs (mq (N + 1) + -0)) _
    unfold Q.Eqv Q.abs
    simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    rw [Int.natAbs_of_nonneg (by omega)]; push_cast; omega)

/-- `N + 1 ≤ (den ε + 1)·e^{ε(N+1)}`. -/
theorem wl_lin_exp {ε : Q} (hε : Q.Lt 0 ε) (N : Nat) :
    R.Le (R.ofQ (mq (N + 1))) (R.ofQ (mq (ε.den + 1)) * R.exp (R.ofQ ε * R.ofQ (mq (N + 1)))) := by
  have hεn : 0 < ε.num := by
    unfold Q.Lt at hε; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hε; omega
  have hE := q_inv_den_le ε hεn
  have hx0 : R.Le (R.ofQ 0) (R.ofQ ε * R.ofQ (mq (N + 1))) := R.mul_nonneg (R.ofQ_le (Q.le_of_lt hε)) (R.ofQ_le (ofInt_nonneg _))
  have h1 : R.Le (R.ofQ ε * R.ofQ (mq (N + 1))) (R.exp (R.ofQ ε * R.ofQ (mq (N + 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ ε * R.ofQ (mq (N + 1))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
      fun v => by qrc)) (R.le_trans (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _)) (R.one_add_le_exp hx0))
  have h2 : R.Le (R.ofQ (mq (N + 1))) (R.ofQ (mq (ε.den + 1)) * (R.ofQ ε * R.ofQ (mq (N + 1)))) := by
    have hq : Q.Le (mq (N + 1)) (mq (ε.den + 1) * (ε * mq (N + 1))) := by
      unfold Q.Le invSucc at hE; unfold Q.Le mq ofInt; simp only [mul_num, mul_den] at hE ⊢; push_cast at hE ⊢
      have hN : (0 : Int) ≤ (N : Int) + 1 := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right hE hN
      have e1 : ((N : Int) + 1) * (1 * ((ε.den : Int) * 1)) = 1 * (ε.den : Int) * ((N : Int) + 1) := by iring
      have e2 : ((ε.den : Int) + 1) * (ε.num * ((N : Int) + 1)) * 1 = ε.num * ((ε.den : Int) + 1) * ((N : Int) + 1) := by iring
      rw [e1, e2]; exact h3
    refine R.le_trans (R.ofQ_le hq) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const (mq (ε.den + 1) * (ε * mq (N + 1))))
      (e2 := .mul (.const (mq (ε.den + 1))) (.mul (.const ε) (.const (mq (N + 1))))) fun v => Q.eqv_refl _
  exact R.le_trans h2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1)

/-- **RH ⇒ the mean-square bound**: `∫₀^{N+1} qSh² ≤ qSh(0)²·(den ε + 1)·e^{ε(N+1)}` (RH assumed, not proved). -/
theorem rh_L2growth (hRH : RiemannHypothesis) {ε : Q} (hε : Q.Lt 0 ε) : L2Growth ε := by
  refine ⟨qSh (R.ofQ 0) * qSh (R.ofQ 0) * R.ofQ (mq (ε.den + 1)), fun N => ?_⟩
  have h := intI_re_le_c (q2WLoc.2 (N + 1)) (by omega) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) (ofInt_nonneg _)
    (C := qSh (R.ofQ 0) * qSh (R.ofQ 0))
    (fun y _ _ => R.le_trans (R.mul_self_nonneg _) (R.le_of_eqv (R.eqv_symm (q2W_re y))))
    (fun y _ _ => R.le_trans (R.le_of_eqv (q2W_re y)) (rh_qsq_le hRH y))
  refine R.le_trans h (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (wl_absN N)))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (wl_lin_exp hε N)) (R.le_of_eqv ?_)))
  exact RE.eqv [qSh (R.ofQ 0), R.exp (R.ofQ ε * R.ofQ (mq (N + 1)))]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (ε.den + 1))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (ε.den + 1)))) (.var 1)) fun v => by qrc

end Cx

end TDLean.Constructive
