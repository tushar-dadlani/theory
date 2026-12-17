/-
  TDLean.Constructive.CxQShiftE -- **W1112: the Laplace transform `E(s) = ∫₀^∞ (C − qSh u)e^{−su} du` is
  holomorphic on `Re s ≥ 1/(j+1)`** (move 16, option B, step 2, T5 of route T).

  Under the hypotheses of the converse (`Cx.QsH`: `qSh u ≤ C` for `u ≥ 0`, `0 ≤ C`, `‖a_k‖ ≤ M·k!/3^{k+1}`), the
  function `F(u) = C − qSh u` is `≥ 0` on `[0, ∞)` but has no pointwise decay. The unit pieces
  `∫_n^{n+1} F(u)e^{−su} du` decay nevertheless, by the Landau sum of W1111 (`Cx.qo_landau`) at `σ/2`:
  for `Re s ≥ σ = 1/(j+1)`, `n ≤ u ≤ n+1` and `‖h‖ ≤ σ/4`,

      ‖uᵏ F(u) e^{−su}‖, ‖F(u)e^{−su}(e^{−hu} − 1 + hu)‖/‖h‖²  ≤  2(n+1)² e^{−σn/4} · F(u)e^{−σu/2},

  and `∫_n^{n+1} F e^{−σu/2} ≤ ∫₀^{n+1} F e^{−σu/2} ≤ 2(j+1)(C + M)` (`Cx.qe_phiL`). So values, derivatives and
  second-order remainders of the pieces are `≤ K (n+1)^{−2}` (`Cx.qe_poly_exp`), and term-by-term differentiation
  (`Cx.series_hasDeriv`) gives

  * **`Cx.qE H j s hs`** `= Σ_n ∫_n^{n+1} F(u)e^{−su} du` and **`Cx.qE_holo`**: `HoloOn {Re s ≥ 1/(j+1)} (qE H j)`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftO
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The hypotheses of the converse** (`qSh` bounded above on `[0, ∞)`, with the data of T3). -/
structure QsH where
  K : Nat
  hG : TDecay (gedgeF S0.adm) K
  M : Nat
  hM : ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k))
  C : R
  hC0 : R.Le (R.ofQ 0) C
  hC : ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) C

/-! ## The integrands -/

/-- `uᵏ(C − Q(u))e^{−cu}`. -/
abbrev qeFk (C : R) (c : Cx) (k : Nat) (u : R) : Cx :=
  ofR C * qmF c k u + ofR (R.ofQ (-1)) * (gWArith (qAdm u) * qmF c k u)

theorem qe_mF_bd (c : Cx) (k A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (qmF c k u)) (R.ofQ (mq (A ^ k * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (li_pw_bd k u hu) (qj_eE_bd (-c) (R.ofQ 0) hu)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (A ^ k))) (.const (mq (cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))))
      (e2 := .const (mq (A ^ k * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- Continuity data of `qeFk C c k`. -/
def qe_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (c : Cx) (k : Nat) :
    (ω : Nat → Nat → Nat) ×' LocUC (qeFk C c k) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-c) (R.ofQ 0) k)) (locuc_cmul (ofR (R.ofQ (-1)))
    (li_locuc_mul (B1 := fun A => 16 * K * spEB A) (B2 := fun A => A ^ k * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A))
      (qsQ_locuc' hG) (qj_locuc (-c) (R.ofQ 0) k) (fun A u hu => qm_Q_bd hG A u hu)
      (fun A u hu => qe_mF_bd c k A u hu)))⟩

/-- The derivative integrand `−u(C − Q(u))e^{−cu}`. -/
abbrev qeD (C : R) (c : Cx) (u : R) : Cx := ofR (R.ofQ (-1)) * qeFk C c 1 u

def qeD_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (c : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (qeD C c) ω :=
  ⟨_, locuc_cmul (ofR (R.ofQ (-1))) (qe_loc hG C c 1).2⟩

/-! ## The factorisation `uᵏ F(u) e^{−cu}` -/

theorem qe_ofR_sub (a b : R) : Eqv (ofR (a + -b)) (ofR a + -ofR b) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by
    simp only [RE.ev]; decide⟩

theorem qe_mF (c : Cx) (k : Nat) (u : R) : Eqv (qmF c k u) (ofR (R.pw u k) * exp (-(c * ofR u))) := by
  show Eqv (ofR (R.pw u k) * exp ((-c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))) _
  exact mul_respects (eqv_refl _) (exp_respects (CE.eqv [c, ofR u, exp (ofR u)]
    (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.const 0)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)))

/-- **`qeFk C c k u = ((C − qSh u)·uᵏ)·e^{−cu}`.** -/
theorem qe_fac (C : R) (c : Cx) (k : Nat) (u : R) :
    Eqv (qeFk C c k u) (ofR ((C + -qSh u) * R.pw u k) * exp (-(c * ofR u))) := by
  have hm := qe_mF c k u
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) hm) (mul_respects (eqv_refl _)
    (mul_respects (qsQ_real u) hm))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_symm (eqv_trans (ofR_mul' _ _)
    (mul_respects (qe_ofR_sub _ _) (eqv_refl _)))) (eqv_refl _))
  exact CE.eqv [ofR C, ofR (qSh u), ofR (R.pw u k), exp (-(c * ofR u))]
    (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.const (-1)) (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem qe_re_lin (c : Cx) (u : R) : R.Eqv (-(c * ofR u)).re (-(c.re * u)) :=
  RE.eqv [c.re, c.im, u] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc

/-- `‖uᵏF(u)e^{−cu}‖ ≤ (F(u)uᵏ)·2e^{−Re c·u}` where `F(u) ≥ 0`. -/
theorem qe_norm (H : QsH) (c : Cx) (k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (qeFk H.C c k u)) ((H.C + -qSh u) * R.pw u k * (R.ofQ (mq 2) * R.exp (-(c.re * u)))) := by
  have hP : R.Le (R.ofQ 0) ((H.C + -qSh u) * R.pw u k) := R.mul_nonneg (qo_F_nonneg H.hC hu) (R.pw_nonneg hu k)
  refine R.le_trans (R.le_of_eqv (norm_respects (qe_fac H.C c k u))) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hP))) (R.le_trans (norm_exp_le2 _)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (qe_re_lin c u)))))
      hP (norm_nonneg _)))

/-! ## The real estimates -/

/-- `e^{−Re s·u}e^{ηu} ≤ e^{−σn/4}·e^{−σu/2}` for `σ = 1/(j+1) ≤ Re s`, `n ≤ u`, `0 ≤ η ≤ σ/4`. -/
theorem qe_exp_core (j n : Nat) {x u η : R} (hx : R.Le (R.ofQ (invSucc j)) x) (hn : R.Le (R.ofQ (mq n)) u)
    (hη0 : R.Le (R.ofQ 0) η) (hη : R.Le η (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (R.exp (-(x * u)) * R.exp (η * u))
      (R.exp (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))) * R.exp (-(R.ofQ (invSucc (2 * j + 1)) * u))) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono ?_)
    (R.le_of_eqv (R.exp_add _ _)))
  have h1 : R.Le (-(x * u)) (-(R.ofQ (invSucc j) * u)) := R.neg_le_neg (R.mul_le_mul_nonneg hx hu0)
  have h2 : R.Le (η * u) (R.ofQ (invSucc (4 * j + 3)) * u) := R.mul_le_mul_nonneg hη hu0
  have h3 : R.Le (-(R.ofQ (invSucc (4 * j + 3)) * u)) (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hn)
  refine R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (RE.eqv [u]
    (e1 := .add (.neg (.mul (.const (invSucc j)) (.var 0))) (.mul (.const (invSucc (4 * j + 3))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (invSucc (4 * j + 3))) (.var 0))) (.neg (.mul (.const (invSucc (2 * j + 1))) (.var 0))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))
    (R.add_le_add h3 (R.le_refl _)))

/-- `(n+1)²e^{−σn/4} ≤ 36(8j+8)⁴(n+1)^{−2}`. -/
theorem qe_poly_exp (j n : Nat) :
    R.Le (R.ofQ (mq ((n + 1) * (n + 1))) * R.exp (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))))
      (R.ofQ (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have e1 : R.Eqv (R.exp (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n))))
      (R.exp (-R.ofQ (invSucc (8 * j + 7) * mq n)) * R.exp (-R.ofQ (invSucc (8 * j + 7) * mq n))) :=
    R.eqv_trans (R.exp_respects (RE.eqv []
      (e1 := .neg (.mul (.const (invSucc (4 * j + 3))) (.const (mq n))))
      (e2 := .add (.neg (.const (invSucc (8 * j + 7) * mq n))) (.neg (.const (invSucc (8 * j + 7) * mq n))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring)) (R.exp_add _ _)
  have hb := exp_neg_lin_le (8 * j + 7) n
  have hb0 := R.exp_nonneg (-R.ofQ (invSucc (8 * j + 7) * mq n))
  generalize R.exp (-R.ofQ (invSucc (8 * j + 7) * mq n)) = X at e1 hb hb0
  have hr := inv_sq_rpow n
  have hP : R.Le (R.ofQ (mq ((n + 1) * (n + 1))) * X) (R.ofQ (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hr))) ?_
    exact RE.eqv [] (e1 := .mul (.const (mq ((n + 1) * (n + 1)))) (.mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))
        (.const (invSucc n * invSucc n)))) (e2 := .const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) e1)) (R.le_trans (R.le_of_eqv (RE.eqv [X]
    (e1 := .mul (.const (mq ((n + 1) * (n + 1)))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.const (mq ((n + 1) * (n + 1)))) (.var 0)) (.var 0)) fun v => by qrc))
    (R.le_trans (rmul_le2 hP hb (R.ofQ_le (ofInt_nonneg _)) hb0) (R.le_of_eqv ?_)))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))
      (.mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
      push_cast; iring

/-! ## The comparison function `φ = F(u)e^{−σu/2}` and its pieces -/

/-- `φ(u) = (C − Q(u))e^{−σu/2}`, `σ/2 = 1/(2j+2)`. -/
abbrev qePhi (H : QsH) (j : Nat) (u : R) : Cx := qoF H.C (ofR (R.ofQ (invSucc (2 * j + 1)))) u

/-- The bound `L = (C + M)(2j+2)` of its unit pieces. -/
abbrev qeL (H : QsH) (j : Nat) : R := (H.C + R.ofQ (mq H.M)) * R.ofQ (mq (2 * j + 2))

theorem qe_phi_re (H : QsH) (j : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (qePhi H j u).re :=
  R.le_trans (R.mul_nonneg (qo_F_nonneg H.hC hu) (R.mul_nonneg (R.pw_nonneg hu 0) (R.exp_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (qo_re_oF H.C _ u)))

theorem qe_dsum_nonneg {f : Nat → Cx} (hpos : ∀ n, R.Le (R.ofQ 0) (f n).re) : ∀ n, R.Le (R.ofQ 0) (dsum f n).re
  | 0 => hpos 0
  | n + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (qe_dsum_nonneg hpos n) (hpos (n + 1)))

theorem qe_le_dsum {f : Nat → Cx} (hpos : ∀ n, R.Le (R.ofQ 0) (f n).re) : ∀ n, R.Le (f n).re (dsum f n).re
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.le_of_eqv (RE.eqv [(f (n + 1)).re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
      fun v => by qrc)) (R.add_le_add (qe_dsum_nonneg hpos n) (R.le_refl _))

/-- **`Re ∫_n^{n+1} F e^{−σu/2} ≤ (C + M)(2j+2)`**, from the Landau sum. -/
theorem qe_phiL (H : QsH) (j n : Nat) :
    R.Le (hpiece (qePhi H j) (qo_loc H.hG H.C (ofR (R.ofQ (invSucc (2 * j + 1))))).2 n).re (qeL H j) := by
  have hpos := qt_piece_nonneg (qo_loc H.hG H.C (ofR (R.ofQ (invSucc (2 * j + 1))))).2
    (fun u hu => qe_phi_re H j hu)
  have h1 := qe_le_dsum hpos n
  have h2 := (hpiece_dsum (qo_loc H.hG H.C (ofR (R.ofQ (invSucc (2 * j + 1))))).2 n).1
  have h3 := qo_landau H.hG H.hM H.hC0 H.hC (σ := invSucc (2 * j + 1)) (invSucc_nonneg _)
    (by unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega) n
  generalize (intI (qoF H.C (ofR (R.ofQ (invSucc (2 * j + 1)))))
    ((qo_loc H.hG H.C (ofR (R.ofQ (invSucc (2 * j + 1))))).2 (n + 1)) (zero_abs_le (n + 1)) (mq_abs_le (n + 1))).re = X
    at h2 h3
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv h2) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (2 * j + 2))) (.mul (.const (invSucc (2 * j + 1))) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv ?_))))
  exact RE.eqv [H.C] (e1 := .mul (.const (mq (2 * j + 2))) (.add (.var 0) (.const (mq H.M))))
    (e2 := .mul (.add (.var 0) (.const (mq H.M))) (.const (mq (2 * j + 2)))) fun v => by qrc

theorem qe_re_cmul (c : R) (X : Cx) : R.Eqv (ofR c * X).re (c * X.re) :=
  RE.eqv [c, X.re, X.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

/-- **Domination of a unit integral by `φ`**: `‖∫₀¹ g‖ ≤ c·L` from `‖g(τ)‖ ≤ c·Re φ(n + τ)`. -/
theorem qe_int_dom (H : QsH) (j n : Nat) {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (hpt : ∀ y, R.Le (norm (g y)) (c * (qePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re)) :
    R.Le (norm (intI g hg q_abs0 q_abs1)) (c * qeL H j) := by
  have hU := (qo_loc H.hG H.C (ofR (R.ofQ (invSucc (2 * j + 1))))).2
  have hp := pc_uc hU (argR_abs n)
  have hq := uci_cmul (ofR c) hp
  have d := intI_dom hg hq q_abs0 q_abs1 (by unfold Q.Le; decide) (fun y _ =>
    R.le_trans (hpt y) (R.le_of_eqv (R.eqv_symm (qe_re_cmul c _))))
  refine R.le_trans d (R.le_trans (R.le_of_eqv (intI_re_cmul c hp hq q_abs0 q_abs1))
    (R.mul_le_mul_left' hc (qe_phiL H j n)))

/-! ## Pointwise domination -/

/-- `e^{−σn/4}`. -/
abbrev qe4 (j n : Nat) : R := R.exp (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n)))

theorem qe_q_le {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only; push_cast; omega

theorem qe_pwn (n : Nat) : ∀ k, k ≤ 2 → R.Le (R.pw (R.ofQ (mq (n + 1))) k) (R.ofQ (mq ((n + 1) * (n + 1))))
  | 0, _ => by
    have h := Nat.le_mul_self (n + 1)
    show R.Le (R.ofQ 1) _
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (R.ofQ_le (qe_q_le (by omega)))
  | 1, _ => by
    have h := Nat.le_mul_self (n + 1)
    show R.Le (R.ofQ 1 * R.ofQ (mq (n + 1))) _
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (n + 1))))
      (e2 := .const (mq (n + 1))) fun v => by qrc)) (R.ofQ_le (qe_q_le h))
  | 2, _ => by
    show R.Le (R.ofQ 1 * R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) _
    exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const 1) (.const (mq (n + 1)))) (.const (mq (n + 1))))
      (e2 := .const (mq ((n + 1) * (n + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring)
  | k + 3, h => absurd h (by omega)

/-- **The pointwise comparison with `φ`.** -/
theorem qe_dom (H : QsH) (j n k : Nat) {x u η : R} (hx : R.Le (R.ofQ (invSucc j)) x)
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) (hη0 : R.Le (R.ofQ 0) η)
    (hη : R.Le η (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le ((H.C + -qSh u) * R.pw u k * (R.ofQ (mq 2) * (R.exp (-(x * u)) * R.exp (η * u))))
      ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (qePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := qo_F_nonneg H.hC hu0
  have hP := R.pw_mono hu0 hu1 k
  have hc := qe_exp_core j n hx hn hη0 hη
  have hPn := R.pw_nonneg (R.le_trans hu0 hu1) k
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (rmul_le2 (R.mul_le_mul_left' hF hP) (R.mul_le_mul_left' h2 hc) (R.mul_nonneg hF hPn)
    (R.mul_nonneg h2 (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (qo_re_oF H.C _ u)))
  exact RE.eqv [H.C + -qSh u, R.pw (R.ofQ (mq (n + 1))) k, qe4 j n, R.exp (-(R.ofQ (invSucc (2 * j + 1)) * u))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.const 1) (.var 3))))
    fun v => by qrc

theorem qe_exp0 (x u : R) : R.Eqv (R.exp (-(x * u))) (R.exp (-(x * u)) * R.exp (R.ofQ 0 * u)) :=
  R.eqv_trans (RE.eqv [R.exp (-(x * u))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [u]
      (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qrc)) R.exp_zero)))

/-- Values and derivatives: `‖uᵏF(u)e^{−su}‖ ≤ 2(n+1)ᵏe^{−σn/4}·Re φ(u)`. -/
theorem qe_domF (H : QsH) (j n k : Nat) {s : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeFk H.C s k u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * (qePhi H j u).re) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_trans (qe_norm H s k hu0) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (qe_exp0 s.re u)))) (qe_dom H j n k hs hn hu1 (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg _))))

theorem qe_negm (X : Cx) : Eqv (ofR (R.ofQ (-1)) * X) (-X) :=
  CE.eqv [X] (e1 := .mul (.const (-1)) (.var 0)) (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)

theorem qe_domD (H : QsH) (j n : Nat) {s : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qeD H.C s u)) ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 1 * qe4 j n) * (qePhi H j u).re) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (qe_negm _)) (norm_neg _))) (qe_domF H j n 1 hs hn hu1)

/-! ## The second-order remainder -/

theorem qe_rem_alg (A E X h U : Cx) :
    Eqv (A * (E * X) + -(A * E) + -((ofR (R.ofQ (-1)) * ((A * U) * E)) * h))
      ((A * E) * (X + -(ofR (R.ofQ 1) + -(h * U)))) :=
  CE.eqv [A, E, X, h, U]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.var 1))))
      (.neg (.mul (.mul (.const (-1)) (.mul (.mul (.var 0) (.var 4)) (.var 1))) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.add (.const 1) (.neg (.mul (.var 3) (.var 4)))))))
    (fun v => by cering) (fun v => by cering)

theorem qe_pw1 (F u : R) : Eqv (ofR (F * R.pw u 1)) (ofR (F * R.pw u 0) * ofR u) :=
  eqv_trans (ofR_respects' (RE.eqv [F, u] (e1 := .mul (.var 0) (.mul (.const 1) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) fun v => by qrc)) (ofR_mul' _ _)

theorem qe_shift_exp (s h : Cx) (u : R) :
    Eqv (exp (-((s + h) * ofR u))) (exp (-(s * ofR u)) * exp (-(h * ofR u))) :=
  eqv_trans (exp_respects (CE.eqv [s, h, ofR u] (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
    (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering)
    (fun v => by cering))) (exp_add _ _)

/-- **The pointwise remainder**: `‖F e^{−(s+h)u} − F e^{−su} + hu F e^{−su}‖ ≤ ‖h‖²·2(n+1)²e^{−σn/4}·Re φ(u)`. -/
theorem qe_domR (H : QsH) (j n : Nat) {s h : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re)
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) {u : R}
    (hn : R.Le (R.ofQ (mq n)) u) (hu1 : R.Le u (R.ofQ (mq (n + 1)))) :
    R.Le (norm (qoF H.C (s + h) u + -qoF H.C s u + -(qeD H.C s u * h)))
      ((norm h * norm h) * ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n) * (qePhi H j u).re)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hn
  have hF := qo_F_nonneg H.hC hu0
  have e1 := qe_fac H.C (s + h) 0 u
  have e2 := qe_fac H.C s 0 u
  have e3 := qe_fac H.C s 1 u
  have e : Eqv (qoF H.C (s + h) u + -qoF H.C s u + -(qeD H.C s u * h))
      ((ofR ((H.C + -qSh u) * R.pw u 0) * exp (-(s * ofR u))) *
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
  have hA := qe_norm H s 0 hu0
  have hA' : R.Le (norm (ofR ((H.C + -qSh u) * R.pw u 0) * exp (-(s * ofR u))))
      ((H.C + -qSh u) * R.pw u 0 * (R.ofQ (mq 2) * R.exp (-(s.re * u)))) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e2))) hA
  have hd := qe_dom H j n 2 hs hn hu1 (norm_nonneg h) hh
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 hA' hr (R.mul_nonneg (R.mul_nonneg hF (R.pw_nonneg hu0 0)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _))) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
        (R.mul_le_mul_left' (R.mul_self_nonneg _) hd))))
  exact RE.eqv [H.C + -qSh u, norm h, u, R.exp (-(s.re * u)), R.exp (norm h * u)]
    (e1 := .mul (.mul (.mul (.var 0) (.const 1)) (.mul (.const (mq 2)) (.var 3)))
      (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 4)))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.mul (.mul (.const 1) (.var 2)) (.var 2)))
      (.mul (.const (mq 2)) (.mul (.var 3) (.var 4))))) fun v => by qrc

/-! ## The pieces -/

/-- The value pieces `∫_n^{n+1} F(u)e^{−su} du`. -/
abbrev qeP (H : QsH) (s : Cx) (n : Nat) : Cx := hpiece (qoF H.C s) (qo_loc H.hG H.C s).2 n

/-- The derivative pieces `−∫_n^{n+1} uF(u)e^{−su} du`. -/
abbrev qePD (H : QsH) (s : Cx) (n : Nat) : Cx := hpiece (qeD H.C s) (qeD_loc H.hG H.C s).2 n

/-- The natural bound of `L`. -/
abbrev qeLn (H : QsH) (j : Nat) : Nat := (R.bound H.C + H.M) * (2 * j + 2)

/-- The constant of the piece bounds. -/
abbrev qeK (H : QsH) (j : Nat) : Nat :=
  2 * qeLn H j * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1)))

theorem qe_L0 (H : QsH) (j : Nat) : R.Le (R.ofQ 0) (qeL H j) :=
  R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))) (R.ofQ_le (ofInt_nonneg _))

theorem qe_Lle (H : QsH) (j : Nat) : R.Le (qeL H j) (R.ofQ (mq (qeLn H j))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound H.C))
    (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.add (.const (mq (R.bound H.C))) (.const (mq H.M))) (.const (mq (2 * j + 2))))
    (e2 := .const (mq ((R.bound H.C + H.M) * (2 * j + 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- `(2(n+1)ᵏe^{−σn/4})·L ≤ K (n+1)^{−2}` for `k ≤ 2`. -/
theorem qe_cn (H : QsH) (j n k : Nat) (hk : k ≤ 2) :
    R.Le ((R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n) * qeL H j)
      (R.ofQ (mq (qeK H j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hp := qe_pwn n k hk
  have hP := qe_poly_exp j n
  have h4 := R.exp_nonneg (-(R.ofQ (invSucc (4 * j + 3)) * R.ofQ (mq n)))
  have hL0 := qe_L0 H j
  have hL := qe_Lle H j
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have hA : R.Le (R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) k * qe4 j n)
      (R.ofQ (mq 2) * (R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' h2 hp) h4) (R.le_of_eqv (RE.eqv
      [R.ofQ (mq ((n + 1) * (n + 1))), qe4 j n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc))
  refine R.le_trans (rmul_le2 hA hL (R.mul_nonneg h2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) h4)) hL0)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq ((n + 1) * (n + 1))) * qe4 j n]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (qeLn H j))))
      (e2 := .mul (.const (mq (2 * qeLn H j))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; generalize qeLn H j = L; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hP) (R.le_of_eqv ?_)))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .mul (.const (mq (2 * qeLn H j)))
      (.mul (.const (mq (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1) * (6 * (8 * j + 7 + 1) * (8 * j + 7 + 1))))) (.var 0)))
    (e2 := .mul (.const (mq (qeK H j))) (.var 0)) fun v => by
    simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt qeK; generalize qeLn H j = L
    simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem qe_argn (n : Nat) (y : R) : R.Le (R.ofQ (mq n) + R.clampQ 0 1 y) (R.ofQ (mq (n + 1))) :=
  R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi y)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq n)) (.const 1)) (e2 := .const (mq (n + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))

/-- **The value pieces decay.** -/
theorem qe_bound (H : QsH) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re) :
    DBound (qeP H s) (qeK H j) 0 := fun n =>
  R.le_trans (qe_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 0)) (R.exp_nonneg _))
    (fun y => qe_domF H j n 0 hs (argR_ge n y) (qe_argn n y))) (qe_cn H j n 0 (by omega))

/-- **The derivative pieces decay.** -/
theorem qe_boundD (H : QsH) (j : Nat) {s : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re) :
    DBound (qePD H s) (qeK H j) 0 := fun n =>
  R.le_trans (qe_int_dom H j n _ (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg (R.ofQ_le (ofInt_nonneg _)) 1)) (R.exp_nonneg _))
    (fun y => qe_domD H j n hs (argR_ge n y) (qe_argn n y))) (qe_cn H j n 1 (by omega))

/-- **The remainders of the pieces.** -/
theorem qe_remP (H : QsH) (j : Nat) : ∀ n s h, R.Le (R.ofQ (invSucc j)) s.re →
    R.Le (R.ofQ (invSucc j)) (s + h).re → R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) →
    R.Le (norm (qeP H (s + h) n + -qeP H s n + -(qePD H s n * h)))
      ((norm h * norm h * R.ofQ (mq (qeK H j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  intro n s h hs _ hh
  have u1 := pc_uc (qo_loc H.hG H.C (s + h)).2 (argR_abs n)
  have u2 := pc_uc (qo_loc H.hG H.C s).2 (argR_abs n)
  have u3 := pc_uc (qeD_loc H.hG H.C s).2 (argR_abs n)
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
  have hb := qe_int_dom H j n T hc0 (fun y => R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3_alg _ _ _ _)))
    (R.le_trans (qe_domR H j n hs hh (argR_ge n y) (qe_argn n y)) (R.le_of_eqv (RE.eqv
      [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n, (qePhi H j (R.ofQ (mq n) + R.clampQ 0 1 y)).re]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2)) fun v => by qrc))))
  refine R.le_of_eqv_of_le (norm_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  refine R.le_trans hb (R.le_trans (R.le_of_eqv (RE.eqv [norm h, R.ofQ (mq 2) * R.pw (R.ofQ (mq (n + 1))) 2 * qe4 j n,
    qeL H j] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) (qe_cn H j n 2 (by omega))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (qeK H j))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (qeK H j)))) (.var 1)) fun v => by qrc

/-! ## `E(s)` -/

/-- The domain `Re s ≥ 1/(j+1)`. -/
abbrev qeDom (j : Nat) (s : Cx) : Prop := R.Le (R.ofQ (invSucc j)) s.re

/-- **`E(s) = ∫₀^∞ (C − qSh u)e^{−su} du`** as the sum of its unit pieces. -/
def qE (H : QsH) (j : Nat) (s : Cx) (hs : qeDom j s) : Cx := dLim (qeP H s) (qe_bound H j hs)

/-- **`E′(s) = −∫₀^∞ u(C − qSh u)e^{−su} du`.** -/
def qED (H : QsH) (j : Nat) (s : Cx) (hs : qeDom j s) : Cx := dLim (qePD H s) (qe_boundD H j hs)

theorem qE_hasDeriv (H : QsH) (j : Nat) :
    HasDerivOnD (qeDom j) (fun s hs => qE H j s hs) (fun s hs => qED H j s hs)
      (fun k => qeK H j * (0 + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (D := qeDom j) (fun n s => qeP H s n) (fun n s => qePD H s n)
    (fun s hs => qe_bound H j hs) (fun s hs => qe_boundD H j hs) (qe_remP H j)

/-- **`E` is holomorphic on `Re s ≥ 1/(j+1)`.** -/
theorem qE_holo (H : QsH) (j : Nat) : HoloOn (qeDom j) (fun s hs => qE H j s hs) :=
  ⟨_, _, _, _, qE_hasDeriv H j, fun _ _ => dLim_bd _, fun _ _ => dLim_bd _⟩

end Cx

end TDLean.Constructive
