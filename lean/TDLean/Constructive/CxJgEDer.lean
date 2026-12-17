/-
  TDLean.Constructive.CxJgEDer -- **W1086: real derivatives of the truncated CNV kernel and a Taylor lower bound** (move 15, P4).

  The polynomial lists of W1085 (`Cx.jeS`, `Cx.jeD`, `Cx.jdP`, `Cx.jeG`) are given their analytic meaning:
  * **`Cx.je_S_der`**: `jeS A p 0` has derivative `jeS A (jeD p) 0` along `[−M, M]` (for every degree: `Cx.jx_S_der`);
  * **`Cx.jdP_der`**, **`Cx.jdP_resp`**, **`Cx.jdP_bd`**: `P_M^{(k)}` has derivative `P_M^{(k+1)}`, respects equality and is
    bounded on every `[−K, K]`;
  * **`Cx.je_S_val`**, **`Cx.jdP_hat`**: `P_M^{(k)}(t) = e^{t/4} P̂_M^{(k)}(t)`;
  * **`Cx.jP0_eqv`**, **`Cx.jP1_eqv`**: the lists agree with the kernels `jP0`, `jP1` of W1080;
  * **`Cx.jeG_der`**, **`Cx.jeG_resp`**, **`Cx.jeG_hat`**, **`Cx.jeE_eqv`**: quadratic forms, their formal derivative,
    `jeG = e^{t/2} jeGh`, and `E_M = P P′ + t(P′² − P P″)`;
  * **`Cx.je_taylor`**: a generic Taylor lower bound — if `G_{r+1} ≥ −L` on `[x, y]` then
    `G₀(t) ≥ Σ_{j≤r} G_j(x)(t−x)^j/j! − L (t−x)^{r+1}/(r+1)!` there (`L` of any sign).

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEDef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `cering`, robust to goals closed early. -/
macro "jxce" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; all_goals (try unfold Q.Eqv); all_goals (try simp only [add_num, add_den,
    neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]); all_goals (try push_cast); all_goals iring))

namespace Cx

/-! ## A generic Taylor lower bound -/

/-- `1/j!`. -/
def jeIF (j : Nat) : Q := ⟨1, fact j, fact_pos j⟩

/-- **`Σ_{j≤r} G_j(x)·(t − x)^j/j!`.** -/
def jeTay (G : Nat → R → R) (x t : R) : Nat → R
  | 0 => G 0 x * (R.pw (t + -x) 0 * R.ofQ (jeIF 0))
  | r + 1 => jeTay G x t r + G (r + 1) x * (R.pw (t + -x) (r + 1) * R.ofQ (jeIF (r + 1)))

theorem jx_tq (u : R) : ∀ k, R.Eqv (R.tq k u) (R.pw u k * R.ofQ (jeIF k))
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const (jeIF 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv jeIF; decide
  | k + 1 => by
    refine R.eqv_trans (R.mul_respects (jx_tq u k) (R.eqv_refl _)) ?_
    exact RE.eqv [R.pw u k, u] (e1 := .mul (.mul (.var 0) (.const (jeIF k))) (.mul (.var 1) (.const (invSucc k))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.const (jeIF (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv jeIF invSucc; simp only [mul_num, mul_den, fact, Int.natCast_mul]
        push_cast; iring

theorem jx_tay_eqv (G : Nat → R → R) (x t : R) : ∀ r, R.Eqv (R.tsum G x r t) (jeTay G x t r)
  | 0 => R.mul_respects (R.eqv_refl _) (jx_tq (t + -x) 0)
  | r + 1 => R.add_respects (jx_tay_eqv G x t r) (R.mul_respects (R.eqv_refl _) (jx_tq (t + -x) (r + 1)))

/-- `F′ ≥ 0` on `[x, y]` gives `F x ≤ F y` (a copy of `R.far_mono_of_deriv`). -/
theorem jx_mono {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y)
    (hpos : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.ofQ 0) (F' t)) :
    R.Le (F x) (F y) := by
  have h : R.Le (-F y) (-F x) :=
    Cx.R.anti_of_deriv_nonpos2 (R.HasDerivOnR.neg hF) (fun e => R.neg_respects (hFr e)) hM hx hy hxy
      (fun t ht hxt hty => R.le_of_le_of_eqv (R.neg_le_neg (hpos t ht hxt hty))
        (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  exact R.le_of_eqv_of_le (R.eqv_symm (R.neg_neg_eqv _)) (R.le_of_le_of_eqv (R.neg_le_neg h) (R.neg_neg_eqv _))

theorem jx_F0 (a b L : R) (ha : R.Eqv a (R.ofQ 0)) (hb : R.Eqv b (R.ofQ 0)) : R.Eqv (a + L * b) (R.ofQ 0) :=
  R.eqv_trans (R.add_respects ha (R.mul_respects (R.eqv_refl L) hb))
    (RE.eqv [L] (e1 := .add (.const 0) (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by qrc)

theorem jx_base_pos (g L : R) (h : R.Le (-L) g) : R.Le (R.ofQ 0) (g + L * R.ofQ 1) :=
  R.le_of_eqv_of_le (RE.eqv [L] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.mul (.var 0) (.const 1)))
    fun v => by qrc) (R.add_le_add h (R.le_refl _))

/-- The Taylor lower bound in the form of `R.trem`/`R.tp`. -/
theorem jx_taylor_aux {K : Nat} (hK : 1 ≤ K) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq K)))
    (hy : R.Le (R.abs y) (R.ofQ (mq K))) (r : Nat) : ∀ (G : Nat → R → R),
    (∀ j, ∃ ω, R.HasDerivOnR (G j) (G (j + 1)) K ω) →
    (∀ j {u v : R}, R.Eqv u v → R.Eqv (G j u) (G j v)) → ∀ {L : R},
    (∀ t, R.Le x t → R.Le t y → R.Le (-L) (G (r + 1) t)) →
    ∀ t, R.Le x t → R.Le t y → R.Le (R.ofQ 0) (R.trem G x r t + L * R.tp x (r + 1) t) := by
  induction r with
  | zero =>
    intro G hd hr L hL t hxt hty
    obtain ⟨ω0, h0⟩ := hd 0
    obtain ⟨ω1, hF⟩ := R.trem0_hasDeriv (x := x) h0
    obtain ⟨ω2, hP⟩ := R.tp_hasDeriv hx 0
    have hS := R.HasDerivOnR.add hF (R.HasDerivOnR.const_mul L hP)
    have m := jx_mono hS (fun e => R.add_respects (R.trem_respects hr x 0 e)
        (R.mul_respects (R.eqv_refl L) (R.tp_respects x 1 e))) hK hx
      (R.abs_le_of_between hx hy hxt hty) hxt
      (fun s _ hxs hst => jx_base_pos (G 1 s) L (hL s hxs (R.le_trans hst hty)))
    exact R.le_of_eqv_of_le (R.eqv_symm (jx_F0 _ _ L (R.trem_self G x 0) (R.tp_self x 0))) m
  | succ r ih =>
    intro G hd hr L hL t hxt hty
    obtain ⟨ω0, h0⟩ := hd 0
    obtain ⟨ω1, hF⟩ := R.trem_hasDeriv hx h0 r
    obtain ⟨ω2, hP⟩ := R.tp_hasDeriv hx (r + 1)
    have hS := R.HasDerivOnR.add hF (R.HasDerivOnR.const_mul L hP)
    have hI := ih (fun k => G (k + 1)) (fun j => hd (j + 1)) (fun j _ _ e => hr (j + 1) e) (L := L) hL
    have m := jx_mono hS (fun e => R.add_respects (R.trem_respects hr x (r + 1) e)
        (R.mul_respects (R.eqv_refl L) (R.tp_respects x (r + 1 + 1) e))) hK hx
      (R.abs_le_of_between hx hy hxt hty) hxt
      (fun s _ hxs hst => hI s hxs (R.le_trans hst hty))
    exact R.le_of_eqv_of_le (R.eqv_symm (jx_F0 _ _ L (R.trem_self G x (r + 1)) (R.tp_self x (r + 1)))) m

theorem jx_le_alg {g S T P P' L : R} (hS : R.Eqv S T) (hP : R.Eqv P P') (h : R.Le (R.ofQ 0) (g + -S + L * P)) :
    R.Le (T + -(L * P')) g := by
  have h2 := R.add_le_add h (R.le_refl (S + -(L * P)))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.add_respects (R.eqv_symm hS) (R.neg_respects (R.mul_respects
    (R.eqv_refl L) (R.eqv_symm hP)))) ?_) (R.le_of_le_of_eqv h2 ?_)
  · exact RE.eqv [S, L * P] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.const 0) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc
  · exact RE.eqv [g, S, L, P] (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.var 3)))
      (.add (.var 1) (.neg (.mul (.var 2) (.var 3))))) (e2 := .var 0) fun v => by qrc

/-- **Taylor lower bound**: `G_{r+1} ≥ −L` on `[x, y]` gives
  `G₀(t) ≥ Σ_{j≤r} G_j(x)(t−x)^j/j! − L(t−x)^{r+1}/(r+1)!` on `[x, y]`. -/
theorem je_taylor {G : Nat → R → R} {K : Nat} (hK : 1 ≤ K)
    (hd : ∀ j, ∃ ω, R.HasDerivOnR (G j) (G (j + 1)) K ω)
    (hr : ∀ j {x y : R}, R.Eqv x y → R.Eqv (G j x) (G j y))
    (r : Nat) {x y L : R} (hx : R.Le (R.abs x) (R.ofQ (mq K))) (hy : R.Le (R.abs y) (R.ofQ (mq K)))
    (hxy : R.Le x y)
    (hL : ∀ t, R.Le x t → R.Le t y → R.Le (-L) (G (r + 1) t)) :
    ∀ t, R.Le x t → R.Le t y →
      R.Le (jeTay G x t r + -(L * (R.pw (t + -x) (r + 1) * R.ofQ (jeIF (r + 1))))) (G 0 t) := by
  intro t hxt hty
  have _ := hxy
  exact jx_le_alg (jx_tay_eqv G x t r) (jx_tq (t + -x) (r + 1))
    (jx_taylor_aux hK hx hy r G hd hr hL t hxt hty)

/-! ## One term and the derivative of a list -/

theorem jx_eEc {c c' : Cx} (h : Eqv c c') (a : Cx) (x : R) : Eqv (eE c a x) (eE c' a x) :=
  exp_respects (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))

theorem jx_Cd (d : Nat) : Eqv (jeC d + ofR (R.ofQ 1)) (jeC (d + 1)) :=
  CE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (mq d))) (.const 1))
    (e2 := .add (.const (invSucc 3)) (.const (mq (d + 1)))) (fun v => by jxce) (fun v => by jxce)

theorem jx_Ck (d : Nat) : Eqv (jeC d) (ofR (R.ofQ (invSucc 3 + mq d))) :=
  CE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (mq d)))
    (e2 := .const (invSucc 3 + mq d)) (fun v => by jxce) (fun v => by jxce)

/-- The derivative of one term: `(d + 1/4)·T_d − T_{d+1}`. -/
abbrev jx_dT (A : R) (d : Nat) (x : R) : Cx :=
  ofR (R.ofQ (invSucc 3 + mq d)) * jeT A d x + -(jeT A (d + 1) x)

theorem jx_T_alg (P a c K E X E1 : Cx) (hc : Eqv c K) (hE : Eqv (E * X) E1) :
    Eqv (P * (E * (c * ofR (R.ofQ 1) + (-a) * X))) (K * (P * E) + -((P * a) * E1)) := by
  refine eqv_trans (mul_respects (eqv_refl P) (mul_respects (eqv_refl E) (add_respects
    (mul_respects hc (eqv_refl _)) (eqv_refl _)))) ?_
  refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hE)))
  exact CE.eqv [P, a, K, E, X]
    (e1 := .mul (.var 0) (.mul (.var 3) (.add (.mul (.var 2) (.const 1)) (.mul (.neg (.var 1)) (.var 4)))))
    (e2 := .add (.mul (.var 2) (.mul (.var 0) (.var 3))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 4)))))
    (fun v => by jxce) (fun v => by jxce)

theorem jx_T_der (A : R) (d M : Nat) : ∃ ω, HasDerivRM (jeT A d) (jx_dT A d) M ω := by
  have h := hasDerivRM_cmul (ofR (R.pw A d)) (eE_hasDerivRM' (jeC d) (-(ofR A)) M)
  refine ⟨_, hasDerivRM_congr h fun x => ?_⟩
  refine eqv_trans (jx_T_alg _ _ _ _ _ _ _ (jx_Ck d)
    (eqv_trans (eE_mul_exp1 (jeC d) (ofR A) x) (jx_eEc (jx_Cd d) _ x))) ?_
  exact add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)))

theorem jx_derRM_const (c : Cx) (M : Nat) :
    HasDerivRM (fun _ => c) (fun _ => ofR (R.ofQ 0)) M (fun k => k) := by
  intro k x h _ _ _
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects ?_) (norm_ofR _))) (R.rem_zero_le (R.eqv_refl _) k)
  exact CE.eqv [c, ofR h] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .const 0) (fun v => by jxce) (fun v => by jxce)

theorem jx_S_prev (A : R) (prev : Q) (d : Nat) (t : R) : ∀ q : List Q,
    Eqv (jeS A (jeD' prev d q) d t) (jeS A (jeD' 0 d q) d t + ofR (R.ofQ (-prev)) * jeT A d t)
  | [] => CE.eqv [jeT A d t] (e1 := .add (.mul (.const (-prev)) (.var 0)) (.const 0))
      (e2 := .add (.add (.mul (.const (-0)) (.var 0)) (.const 0)) (.mul (.const (-prev)) (.var 0)))
      (fun v => by jxce) (fun v => by jxce)
  | c :: q => CE.eqv [jeT A d t, jeS A (jeD' c (d + 1) q) (d + 1) t]
      (e1 := .add (.mul (.const ((invSucc 3 + mq d) * c + -prev)) (.var 0)) (.var 1))
      (e2 := .add (.add (.mul (.const ((invSucc 3 + mq d) * c + -0)) (.var 0)) (.var 1)) (.mul (.const (-prev)) (.var 0)))
      (fun v => by jxce) (fun v => by jxce)

/-- **The derivative of a list from any degree.** -/
theorem jx_S_der (A : R) (M : Nat) : ∀ (p : List Q) (d : Nat),
    ∃ ω, HasDerivRM (jeS A p d) (jeS A (jeD' 0 d p) d) M ω
  | [], d => ⟨_, hasDerivRM_congr (jx_derRM_const (ofR (R.ofQ 0)) M) fun t =>
      CE.eqv [jeT A d t] (e1 := .const 0) (e2 := .add (.mul (.const (-0)) (.var 0)) (.const 0))
        (fun v => by jxce) (fun v => by jxce)⟩
  | c :: q, d => by
    obtain ⟨ω1, h1⟩ := jx_T_der A d M
    obtain ⟨ω2, h2⟩ := jx_S_der A M q (d + 1)
    have h := hasDerivRM_add (hasDerivRM_cmul (ofR (R.ofQ c)) h1) h2
    refine ⟨_, hasDerivRM_congr h fun t => ?_⟩
    refine eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm (jx_S_prev A c (d + 1) t q)))
    exact CE.eqv [jeT A d t, jeT A (d + 1) t, jeS A (jeD' 0 (d + 1) q) (d + 1) t]
      (e1 := .add (.mul (.const c) (.add (.mul (.const (invSucc 3 + mq d)) (.var 0)) (.neg (.var 1)))) (.var 2))
      (e2 := .add (.mul (.const ((invSucc 3 + mq d) * c + -0)) (.var 0))
        (.add (.var 2) (.mul (.const (-c)) (.var 1))))
      (fun v => by jxce) (fun v => by jxce)

/-- **`(jeS A p)′ = jeS A (jeD p)`** along `[−M, M]`. -/
theorem je_S_der (A : R) (p : List Q) (M : Nat) : ∃ ω, HasDerivRM (jeS A p 0) (jeS A (jeD p) 0) M ω :=
  jx_S_der A M p 0

theorem jx_S_resp (A : R) : ∀ (p : List Q) (d : Nat) {x y : R}, R.Eqv x y → Eqv (jeS A p d x) (jeS A p d y)
  | [], _, _, _, _ => eqv_refl _
  | _ :: q, d, x, y, e => add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_resp _ _ x y e)))
      (jx_S_resp A q (d + 1) e)

/-! ## The kernel derivatives `P_M^{(k)}` -/

theorem jx_derRM_re {G g : R → Cx} {M : Nat} {ω : Nat → Nat} (hG : HasDerivRM G g M ω) :
    R.HasDerivOnR (fun x => (G x).re) (fun x => (g x).re) M ω := by
  intro k x h hx hh hs
  refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_re_le _)) (hG k x h hx hh hs)
  exact RE.eqv [(G (x + h)).re, (G x).re, (g x).re, (g x).im, h]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 4))
      (.neg (.mul (.var 3) (.const 0)))))) fun v => by qringc

theorem jx_dsum_der (p : List Q) (K : Nat) : ∀ M, ∃ ω, HasDerivRM (fun t => dsum (fun m => jeS (jmA m) p 0 t) M)
    (fun t => dsum (fun m => jeS (jmA m) (jeD p) 0 t) M) K ω
  | 0 => je_S_der (jmA 0) p K
  | M + 1 => by
    obtain ⟨ω1, h1⟩ := jx_dsum_der p K M
    obtain ⟨ω2, h2⟩ := je_S_der (jmA (M + 1)) p K
    exact ⟨_, hasDerivRM_add h1 h2⟩

/-- **`(P_M^{(k)})′ = P_M^{(k+1)}`** on `[−K, K]`. -/
theorem jdP_der (k M K : Nat) : ∃ ω, R.HasDerivOnR (jdP k M) (jdP (k + 1) M) K ω := by
  obtain ⟨ω, h⟩ := jx_dsum_der (jePk k) K M
  exact ⟨ω, jx_derRM_re h⟩

theorem jdP_resp (k M : Nat) {x y : R} (e : R.Eqv x y) : R.Eqv (jdP k M x) (jdP k M y) :=
  (dsum_respects (fun m => jx_S_resp (jmA m) (jePk k) 0 e) M).1

/-! ## Values: `P_M^{(k)} = e^{t/4} P̂_M^{(k)}` -/

theorem jx_exp_pw (t : R) : ∀ d, R.Eqv (R.exp (R.ofQ (mq d) * t)) (R.pw (R.exp t) d)
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [t] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0)
      fun v => by qrc)) R.exp_zero
  | d + 1 => R.eqv_trans (R.exp_respects (RE.eqv [t] (e1 := .mul (.const (mq (d + 1))) (.var 0))
      (e2 := .add (.mul (.const (mq d)) (.var 0)) (.var 0)) fun v => by qrc))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (jx_exp_pw t d) (R.eqv_refl _)))

theorem jx_pw_mul (a b : R) : ∀ d, R.Eqv (R.pw a d * R.pw b d) (R.pw (a * b) d)
  | 0 => RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by qr2
  | d + 1 => R.eqv_trans (RE.eqv [R.pw a d, a, R.pw b d, b] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qrc)
      (R.mul_respects (jx_pw_mul a b d) (R.eqv_refl _))

theorem jx_T_real (pA ea eX pE : R) :
    R.Eqv (pA * ((ea * eX) * pE)) (ea * (eX * (pA * pE))) :=
  RE.eqv [pA, ea, eX, pE] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qrc

theorem jx_exp_split (a : Q) (d : Nat) (t Y : R) :
    R.Eqv (R.exp (R.ofQ (a + mq d) * t + -Y)) ((R.exp (R.ofQ a * t) * R.exp (-Y)) * R.pw (R.exp t) d) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (a + mq d)) (.var 0)) (.neg (.var 1)))
    (e2 := .add (.add (.mul (.const a) (.var 0)) (.neg (.var 1))) (.mul (.const (mq d)) (.var 0))) fun v => by qrc)) ?_
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (jx_exp_pw t d))

/-- **`A^d e^{(d+1/4)t − Aeᵗ} = e^{t/4}·e^{−X}·X^d`**, `X = Aeᵗ`. -/
theorem jx_T_val (A : R) (d : Nat) (t : R) :
    Eqv (jeT A d t) (ofR (R.exp (R.ofQ (invSucc 3) * t) * (R.exp (-(A * R.exp t)) * R.pw (A * R.exp t) d))) := by
  have hE : Eqv (eE (jeC d) (-(ofR A)) t) (ofR (R.exp (R.ofQ (invSucc 3 + mq d) * t + -(A * R.exp t)))) :=
    eqv_trans (exp_respects (jm_kf_alg (jeC d) (R.ofQ (invSucc 3 + mq d)) A t _ (jx_Ck d) (exp_ofR t))) (exp_ofR _)
  refine eqv_trans (mul_respects (eqv_refl _) hE) (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (jx_exp_split (invSucc 3) d t (A * R.exp t))) ?_
  refine R.eqv_trans (jx_T_real _ _ _ _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ?_))
  exact jx_pw_mul A (R.exp t) d

theorem jx_S_cons_real (c : Q) (ea eX pX X J : R) :
    R.Eqv (R.ofQ c * (ea * (eX * pX)) + ea * (eX * ((pX * X) * J))) (ea * (eX * (pX * (R.ofQ c + X * J)))) :=
  RE.eqv [ea, eX, pX, X, J]
    (e1 := .add (.mul (.const c) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.var 4)))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.add (.const c) (.mul (.var 3) (.var 4)))))) fun v => by qrc

/-- The value of a list from any degree, as a complex number. -/
theorem jx_S_val (A t : R) : ∀ (p : List Q) (d : Nat),
    Eqv (jeS A p d t) (ofR (R.exp (R.ofQ (invSucc 3) * t) * (R.exp (-(A * R.exp t)) *
      (R.pw (A * R.exp t) d * jePv p (A * R.exp t)))))
  | [], d => ofR_respects' (RE.eqv [R.exp (R.ofQ (invSucc 3) * t), R.exp (-(A * R.exp t)), R.pw (A * R.exp t) d]
      (e1 := .const 0) (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.const 0)))) fun v => by qrc)
  | c :: q, d => by
    refine eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) (jx_T_val A d t)) (eqv_symm (ofR_mul' _ _)))
      (jx_S_val A t q (d + 1))) (eqv_trans (eqv_symm (ofR_add' _ _)) (ofR_respects' ?_))
    exact jx_S_cons_real c _ _ _ _ _

theorem jx_one_mul (ea eX J : R) : R.Eqv (ea * (eX * (R.ofQ 1 * J))) (ea * (eX * J)) :=
  RE.eqv [ea, eX, J] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const 1) (.var 2))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc

/-- **`Re jeS A p 0 t = e^{t/4}·e^{−X}·p(X)`**, `X = Aeᵗ`. -/
theorem je_S_val (A : R) (p : List Q) (t : R) :
    R.Eqv (jeS A p 0 t).re (R.exp (R.ofQ (invSucc 3) * t) * (R.exp (-(A * R.exp t)) * jePv p (A * R.exp t))) :=
  R.eqv_trans (jx_S_val A t p 0).1 (jx_one_mul _ _ _)

theorem je_S_im (A : R) (p : List Q) (t : R) : R.Eqv (jeS A p 0 t).im (R.ofQ 0) :=
  (jx_S_val A t p 0).2

theorem jx_distrib (a b c : R) : R.Eqv (a * b + a * c) (a * (b + c)) :=
  RE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qrc

/-- **`P_M^{(k)}(t) = e^{t/4}·P̂_M^{(k)}(t)`.** -/
theorem jdP_hat (k M : Nat) (t : R) : R.Eqv (jdP k M t) (R.exp (R.ofQ (invSucc 3) * t) * jeQh k t M) := by
  induction M with
  | zero => exact je_S_val (jmA 0) (jePk k) t
  | succ M ih =>
    exact R.eqv_trans (R.add_respects ih (je_S_val (jmA (M + 1)) (jePk k) t)) (jx_distrib _ _ _)

/-! ## Bounds -/

theorem jx_mqmul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem jx_mqadd (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem jx_T_bd (A : R) (d K : Nat) :
    ∃ B, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (norm (jeT A d t)) (R.ofQ (mq B)) :=
  ⟨cxM (ofR (R.pw A d)) * cxB (eMF (jeC d) (-(ofR A)) K), fun _ ht => R.le_trans (norm_mul_le_of (norm_le_cxM _))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (jm_eE_bd (jeC d) A ht)) (R.le_of_eqv (jx_mqmul _ _)))⟩

theorem jx_S_bd (A : R) (K : Nat) : ∀ (p : List Q) (d : Nat),
    ∃ B, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (norm (jeS A p d t)) (R.ofQ (mq B))
  | [], _ => ⟨0, fun _ _ => R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))⟩
  | c :: q, d => by
    obtain ⟨B1, h1⟩ := jx_T_bd A d K
    obtain ⟨B2, h2⟩ := jx_S_bd A K q (d + 1)
    refine ⟨cxM (ofR (R.ofQ c)) * B1 + B2, fun t ht => R.le_trans (norm_add_le _ _) ?_⟩
    refine R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of (norm_le_cxM _))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (h1 t ht))) (h2 t ht)) ?_
    exact R.le_of_eqv (R.eqv_trans (R.add_respects (jx_mqmul _ _) (R.eqv_refl _)) (jx_mqadd _ _))

theorem jx_dS_bd (p : List Q) (K : Nat) : ∀ M,
    ∃ B, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (norm (dsum (fun m => jeS (jmA m) p 0 t) M)) (R.ofQ (mq B))
  | 0 => jx_S_bd (jmA 0) K p 0
  | M + 1 => by
    obtain ⟨B1, h1⟩ := jx_dS_bd p K M
    obtain ⟨B2, h2⟩ := jx_S_bd (jmA (M + 1)) K p 0
    exact ⟨B1 + B2, fun t ht => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h1 t ht) (h2 t ht))
      (R.le_of_eqv (jx_mqadd _ _)))⟩

/-- **`P_M^{(k)}` is bounded on `[−K, K]`.** -/
theorem jdP_bd (k M K : Nat) : ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) →
    R.Le (R.abs (jdP k M t)) (R.ofQ (mq B)) := by
  obtain ⟨B, h⟩ := jx_dS_bd (jePk k) K M
  exact ⟨B, fun t ht => R.le_trans (abs_re_le _) (h t ht)⟩

/-! ## Agreement with `jP0`, `jP1` (W1080) -/

theorem jx_c1 : Eqv jmc1 (jeC 1) :=
  CE.eqv [] (e1 := .add (.const (invSucc 3)) (.const 1)) (e2 := .add (.const (invSucc 3)) (.const (mq 1)))
    (fun v => by jxce) (fun v => by jxce)

theorem jx_c2 : Eqv jmc2 (jeC 2) :=
  CE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const 1)) (.const 1)) (e2 := .add (.const (invSucc 3)) (.const (mq 2)))
    (fun v => by jxce) (fun v => by jxce)

theorem jx_c3 : Eqv jmc3 (jeC 3) :=
  CE.eqv [] (e1 := .add (.add (.add (.const (invSucc 3)) (.const 1)) (.const 1)) (.const 1))
    (e2 := .add (.const (invSucc 3)) (.const (mq 3))) (fun v => by jxce) (fun v => by jxce)

theorem jx_T1 (A u : R) : Eqv (jeT A 1 u) ((ofR (R.ofQ 1) * ofR A) * eE jmc1 (-(ofR A)) u) :=
  mul_respects (ofR_mul' _ _) (jx_eEc (eqv_symm jx_c1) _ u)

theorem jx_T2 (A u : R) : Eqv (jeT A 2 u) (((ofR (R.ofQ 1) * ofR A) * ofR A) * eE jmc2 (-(ofR A)) u) :=
  mul_respects (eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _) (eqv_refl _))) (jx_eEc (eqv_symm jx_c2) _ u)

theorem jx_T3 (A u : R) :
    Eqv (jeT A 3 u) ((((ofR (R.ofQ 1) * ofR A) * ofR A) * ofR A) * eE jmc3 (-(ofR A)) u) :=
  mul_respects (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _)
    (eqv_refl _))) (eqv_refl _))) (jx_eEc (eqv_symm jx_c3) _ u)

theorem jx_H0 (A u : R) : Eqv (jmH A 0 u) (jeS A jeL0 0 u) := by
  show Eqv _ (ofR (R.ofQ 0) * jeT A 0 u + (ofR (R.ofQ (-(1 + invSucc 1))) * jeT A 1 u +
    (ofR (R.ofQ 1) * jeT A 2 u + ofR (R.ofQ 0))))
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eqv_symm (jx_T1 A u)))
    (add_respects (mul_respects (eqv_refl _) (eqv_symm (jx_T2 A u))) (eqv_refl _))))
  exact CE.eqv [ofR A, eE jmc1 (-(ofR A)) u, eE jmc2 (-(ofR A)) u, jeT A 0 u]
    (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.mul (.const 1) (.var 2)))
      (.mul (.neg (.mul (.const (1 + invSucc 1)) (.var 0))) (.mul (.const 1) (.var 1))))
    (e2 := .add (.mul (.const 0) (.var 3)) (.add (.mul (.const (-(1 + invSucc 1))) (.mul (.mul (.const 1) (.var 0)) (.var 1)))
      (.add (.mul (.const 1) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 2))) (.const 0))))
    (fun v => by jxce) (fun v => by jxce)

/-- **`jP0 = P_M`.** -/
theorem jP0_eqv (M : Nat) (u : R) : R.Eqv (jP0 M u) (jdP 0 M u) :=
  (dsum_respects (fun m => jx_H0 (jmA m) u) M).1

theorem jx_P1list : jePk 1 = [(invSucc 3 + mq 0) * 0 + -0, (invSucc 3 + mq 1) * (-(1 + invSucc 1)) + -0,
    (invSucc 3 + mq 2) * 1 + -(-(1 + invSucc 1)), -1] := rfl

theorem jx_Q0 (A u : R) : Eqv (jQf A 0 u) (jeS A (jePk 1) 0 u) := by
  rw [jx_P1list]
  show Eqv _ (ofR (R.ofQ ((invSucc 3 + mq 0) * 0 + -0)) * jeT A 0 u +
    (ofR (R.ofQ ((invSucc 3 + mq 1) * (-(1 + invSucc 1)) + -0)) * jeT A 1 u +
    (ofR (R.ofQ ((invSucc 3 + mq 2) * 1 + -(-(1 + invSucc 1)))) * jeT A 2 u +
    (ofR (R.ofQ (-1)) * jeT A 3 u + ofR (R.ofQ 0)))))
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eqv_symm (jx_T1 A u)))
    (add_respects (mul_respects (eqv_refl _) (eqv_symm (jx_T2 A u)))
      (add_respects (mul_respects (eqv_refl _) (eqv_symm (jx_T3 A u))) (eqv_refl _)))))
  exact CE.eqv [ofR A, eE jmc1 (-(ofR A)) u, eE jmc2 (-(ofR A)) u, eE jmc3 (-(ofR A)) u, jeT A 0 u]
    (e1 := .add (.add (.mul (.neg (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const 1) (.var 3)))
        (.mul (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.var 0))) (.mul (.const 1) (.var 2))))
      (.mul (.neg (.mul (.const (mq 15 * invSucc 7)) (.var 0))) (.mul (.const 1) (.var 1))))
    (e2 := .add (.mul (.const ((invSucc 3 + mq 0) * 0 + -0)) (.var 4))
      (.add (.mul (.const ((invSucc 3 + mq 1) * (-(1 + invSucc 1)) + -0)) (.mul (.mul (.const 1) (.var 0)) (.var 1)))
      (.add (.mul (.const ((invSucc 3 + mq 2) * 1 + -(-(1 + invSucc 1))))
          (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 2)))
      (.add (.mul (.const (-1)) (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 3))) (.const 0)))))
    (fun v => by jxce) (fun v => by jxce)

/-- **`jP1 = P_M′`.** -/
theorem jP1_eqv (M : Nat) (u : R) : R.Eqv (jP1 M u) (jdP 1 M u) :=
  (dsum_respects (fun m => jx_Q0 (jmA m) u) M).1

/-! ## Quadratic forms -/

/-- Bounded on every `[−K, K]`. -/
def jx_Bd (F : R → R) : Prop :=
  ∀ K, ∃ B, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (F t)) (R.ofQ (mq B))

/-- A derivative on every `[−K, K]`. -/
def jx_Dv (F G : R → R) : Prop := ∀ K, ∃ ω, R.HasDerivOnR F G K ω

theorem jx_Dv_mul {F1 G1 F2 G2 : R → R} (h1 : jx_Dv F1 G1) (h2 : jx_Dv F2 G2) (b1 : jx_Bd F1) (b2 : jx_Bd F2)
    (b3 : jx_Bd G1) (b4 : jx_Bd G2) : jx_Dv (fun t => F1 t * F2 t) (fun t => G1 t * F2 t + F1 t * G2 t) := by
  intro K
  obtain ⟨ω1, d1⟩ := h1 K
  obtain ⟨ω2, d2⟩ := h2 K
  obtain ⟨B1, e1⟩ := b1 (2 * K)
  obtain ⟨B2, e2⟩ := b2 K
  obtain ⟨B3, e3⟩ := b3 K
  obtain ⟨B4, e4⟩ := b4 K
  exact ⟨_, R.HasDerivOnR.mul (B := B1 + B2 + B3 + B4) d1 d2
    (fun x h hx hh => R.le_mq_up (e1 _ (li_abs_add2 hx hh)) (by omega))
    (fun x hx => R.le_mq_up (e2 x hx) (by omega)) (fun x hx => R.le_mq_up (e3 x hx) (by omega))
    (fun x hx => R.le_mq_up (e4 x hx) (by omega))⟩

theorem jx_Dv_add {F1 G1 F2 G2 : R → R} (h1 : jx_Dv F1 G1) (h2 : jx_Dv F2 G2) :
    jx_Dv (fun t => F1 t + F2 t) (fun t => G1 t + G2 t) := fun K => by
  obtain ⟨ω1, d1⟩ := h1 K
  obtain ⟨ω2, d2⟩ := h2 K
  exact ⟨_, R.HasDerivOnR.add d1 d2⟩

theorem jx_Dv_cmul (c : R) {F G : R → R} (h : jx_Dv F G) : jx_Dv (fun t => c * F t) (fun t => c * G t) := fun K => by
  obtain ⟨ω, d⟩ := h K
  exact ⟨_, R.HasDerivOnR.const_mul c d⟩

theorem jx_Dv_congr {F G G' : R → R} (h : jx_Dv F G) (e : ∀ t, R.Eqv (G t) (G' t)) : jx_Dv F G' := fun K => by
  obtain ⟨ω, d⟩ := h K
  exact ⟨_, R.HasDerivOnR.congr d e⟩

theorem jx_Bd_mul {F G : R → R} (b1 : jx_Bd F) (b2 : jx_Bd G) : jx_Bd (fun t => F t * G t) := fun K => by
  obtain ⟨B1, e1⟩ := b1 K
  obtain ⟨B2, e2⟩ := b2 K
  exact ⟨B1 * B2, fun t ht => R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (e1 t ht) (e2 t ht)
    (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (jx_mqmul _ _)))⟩

theorem jx_Bd_add {F G : R → R} (b1 : jx_Bd F) (b2 : jx_Bd G) : jx_Bd (fun t => F t + G t) := fun K => by
  obtain ⟨B1, e1⟩ := b1 K
  obtain ⟨B2, e2⟩ := b2 K
  exact ⟨B1 + B2, fun t ht => R.abs_add_mq (e1 t ht) (e2 t ht)⟩

theorem jx_Bd_const (c : R) : jx_Bd (fun _ => c) := fun _ => ⟨R.bound c, fun _ _ => R.abs_le_bound c⟩

theorem jx_Bd_pw (s : Nat) : jx_Bd (fun t => R.pw t s) := fun K => ⟨K ^ s, fun t ht => li_abs_pw_le ht s⟩

theorem jx_Bd_P (k M : Nat) : jx_Bd (jdP k M) := fun K => jdP_bd k M K

theorem jx_Dv_P (k M : Nat) : jx_Dv (jdP k M) (jdP (k + 1) M) := fun K => jdP_der k M K

theorem jx_PP (M i j : Nat) : jx_Dv (fun t => jdP i M t * jdP j M t)
    (fun t => jdP (i + 1) M t * jdP j M t + jdP i M t * jdP (j + 1) M t) :=
  jx_Dv_mul (jx_Dv_P i M) (jx_Dv_P j M) (jx_Bd_P i M) (jx_Bd_P j M) (jx_Bd_P (i + 1) M) (jx_Bd_P (j + 1) M)

theorem jx_Bd_PP (M i j : Nat) : jx_Bd (fun t => jdP i M t * jdP j M t) := jx_Bd_mul (jx_Bd_P i M) (jx_Bd_P j M)

theorem jx_Bd_PP' (M i j : Nat) :
    jx_Bd (fun t => jdP (i + 1) M t * jdP j M t + jdP i M t * jdP (j + 1) M t) :=
  jx_Bd_add (jx_Bd_PP M (i + 1) j) (jx_Bd_PP M i (j + 1))

theorem jx_e0_alg (c : Q) (w a b a1 b1 : R) :
    R.Eqv (R.ofQ c * (R.ofQ 0 * (a * b) + w * (a1 * b + a * b1)))
      (R.ofQ c * (w * (a1 * b)) + (R.ofQ c * (w * (a * b1)) + R.ofQ 0)) :=
  RE.eqv [w, a, b, a1, b1]
    (e1 := .mul (.const c) (.add (.mul (.const 0) (.mul (.var 1) (.var 2)))
      (.mul (.var 0) (.add (.mul (.var 3) (.var 2)) (.mul (.var 1) (.var 4))))))
    (e2 := .add (.mul (.const c) (.mul (.var 0) (.mul (.var 3) (.var 2))))
      (.add (.mul (.const c) (.mul (.var 0) (.mul (.var 1) (.var 4)))) (.const 0))) fun v => by qrc

theorem jx_e1_alg (c : Q) (n : Nat) (ws w a b a1 b1 : R) :
    R.Eqv (R.ofQ c * ((R.ofQ (mq n) * ws) * (a * b) + w * (a1 * b + a * b1)))
      (R.ofQ (c * mq n) * (ws * (a * b)) + (R.ofQ c * (w * (a1 * b)) + (R.ofQ c * (w * (a * b1)) + R.ofQ 0))) :=
  RE.eqv [ws, w, a, b, a1, b1]
    (e1 := .mul (.const c) (.add (.mul (.mul (.const (mq n)) (.var 0)) (.mul (.var 2) (.var 3)))
      (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))))))
    (e2 := .add (.mul (.const (c * mq n)) (.mul (.var 0) (.mul (.var 2) (.var 3))))
      (.add (.mul (.const c) (.mul (.var 1) (.mul (.var 4) (.var 3))))
        (.add (.mul (.const c) (.mul (.var 1) (.mul (.var 2) (.var 5)))) (.const 0)))) fun v => by qrc

/-- The derivative of one entry `c·tˢ·P^{(i)}P^{(j)}`. -/
theorem jx_entry (M : Nat) (c : Q) (s i j : Nat) :
    jx_Dv (fun t => R.ofQ c * (R.pw t s * (jdP i M t * jdP j M t))) (fun t => jeG M t (jeGD1 (c, s, i, j))) := by
  cases s with
  | zero =>
    have h := jx_Dv_cmul (R.ofQ c) (jx_Dv_mul (F1 := fun t => R.pw t 0) (G1 := fun _ => R.ofQ 0)
      (fun K => ⟨_, R.HasDerivOnR.const (R.ofQ 1) K (fun k => k)⟩) (jx_PP M i j) (jx_Bd_pw 0) (jx_Bd_PP M i j)
      (jx_Bd_const _) (jx_Bd_PP' M i j))
    refine jx_Dv_congr h fun t => ?_
    show R.Eqv _ (R.ofQ c * (R.pw t 0 * (jdP (i + 1) M t * jdP j M t)) +
      (R.ofQ c * (R.pw t 0 * (jdP i M t * jdP (j + 1) M t)) + R.ofQ 0))
    exact jx_e0_alg c _ _ _ _ _
  | succ s =>
    have h := jx_Dv_cmul (R.ofQ c) (jx_Dv_mul (fun K => li_pw_der K s) (jx_PP M i j) (jx_Bd_pw (s + 1))
      (jx_Bd_PP M i j) (jx_Bd_mul (jx_Bd_const (R.ofQ (mq (s + 1)))) (jx_Bd_pw s)) (jx_Bd_PP' M i j))
    refine jx_Dv_congr h fun t => ?_
    show R.Eqv _ (R.ofQ (c * mq (s + 1)) * (R.pw t s * (jdP i M t * jdP j M t)) +
      (R.ofQ c * (R.pw t (s + 1) * (jdP (i + 1) M t * jdP j M t)) +
      (R.ofQ c * (R.pw t (s + 1) * (jdP i M t * jdP (j + 1) M t)) + R.ofQ 0)))
    exact jx_e1_alg c (s + 1) _ _ _ _ _ _

theorem jx_zero_add (a : R) : R.Eqv a (R.ofQ 0 + a) :=
  RE.eqv [a] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc

theorem jx_assoc (a b c : R) : R.Eqv (a + (b + c)) ((a + b) + c) :=
  RE.eqv [a, b, c] (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
    fun v => by qrc

theorem jx_G_app (M : Nat) (t : R) : ∀ L1 L2 : JeQ, R.Eqv (jeG M t (L1 ++ L2)) (jeG M t L1 + jeG M t L2)
  | [], L2 => jx_zero_add (jeG M t L2)
  | (c, s, i, j) :: L1, L2 => R.eqv_trans (R.add_respects (R.eqv_refl _) (jx_G_app M t L1 L2)) (jx_assoc _ _ _)

theorem jx_G_dv (M : Nat) : ∀ L : JeQ, jx_Dv (fun t => jeG M t L) (fun t => jeG M t (jeGD L))
  | [] => fun K => ⟨_, R.HasDerivOnR.const (R.ofQ 0) K (fun k => k)⟩
  | (c, s, i, j) :: L => jx_Dv_congr (jx_Dv_add (jx_entry M c s i j) (jx_G_dv M L)) fun t =>
      R.eqv_symm (jx_G_app M t (jeGD1 (c, s, i, j)) (jeGD L))

/-- **`(jeG L)′ = jeG (jeGD L)`** on `[−K, K]`. -/
theorem jeG_der (L : JeQ) (M K : Nat) :
    ∃ ω, R.HasDerivOnR (fun t => jeG M t L) (fun t => jeG M t (jeGD L)) K ω :=
  jx_G_dv M L K

theorem jeG_resp (L : JeQ) (M : Nat) {x y : R} (e : R.Eqv x y) : R.Eqv (jeG M x L) (jeG M y L) := by
  induction L with
  | nil => exact R.eqv_refl _
  | cons a L ih =>
    obtain ⟨c, s, i, j⟩ := a
    exact R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (jm_pw_resp s e)
      (R.mul_respects (jdP_resp i M e) (jdP_resp j M e)))) ih

theorem jx_ee (t : R) :
    R.Eqv (R.exp (R.ofQ (invSucc 3) * t) * R.exp (R.ofQ (invSucc 3) * t)) (R.exp (R.ofQ (invSucc 1) * t)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [t]
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 3)) (.var 0)))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrc))

theorem jx_hat_alg (c : Q) (w ea e2 qi qj Rr : R) (h : R.Eqv (ea * ea) e2) :
    R.Eqv (R.ofQ c * (w * ((ea * qi) * (ea * qj))) + e2 * Rr) (e2 * (R.ofQ c * (w * (qi * qj)) + Rr)) := by
  refine R.eqv_trans (R.add_respects (R.eqv_trans ?_ (R.mul_respects h (R.eqv_refl _))) (R.eqv_refl _))
    (jx_distrib _ _ _)
  exact RE.eqv [w, ea, qi, qj]
    (e1 := .mul (.const c) (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3)))))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.const c) (.mul (.var 0) (.mul (.var 2) (.var 3))))) fun v => by qrc

/-- **`jeG M t L = e^{t/2}·jeGh M t L`.** -/
theorem jeG_hat (L : JeQ) (M : Nat) (t : R) :
    R.Eqv (jeG M t L) (R.exp (R.ofQ (invSucc 1) * t) * jeGh M t L) := by
  induction L with
  | nil =>
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * t)] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qrc
  | cons a L ih =>
    obtain ⟨c, s, i, j⟩ := a
    exact R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (jdP_hat i M t) (jdP_hat j M t)))) ih) (jx_hat_alg c _ _ _ _ _ _ (jx_ee t))

theorem jx_E_alg (t a b c : R) :
    R.Eqv (R.ofQ 1 * (R.ofQ 1 * (a * b)) + (R.ofQ 1 * ((R.ofQ 1 * t) * (b * b)) +
      (R.ofQ (-1) * ((R.ofQ 1 * t) * (a * c)) + R.ofQ 0))) (a * b + t * (b * b + -(a * c))) :=
  RE.eqv [t, a, b, c]
    (e1 := .add (.mul (.const 1) (.mul (.const 1) (.mul (.var 1) (.var 2))))
      (.add (.mul (.const 1) (.mul (.mul (.const 1) (.var 0)) (.mul (.var 2) (.var 2))))
        (.add (.mul (.const (-1)) (.mul (.mul (.const 1) (.var 0)) (.mul (.var 1) (.var 3)))) (.const 0))))
    (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    fun v => by qrc

/-- **`E_M = P_M P_M′ + t(P_M′² − P_M P_M″)`.** -/
theorem jeE_eqv (M : Nat) (t : R) :
    R.Eqv (jeG M t jeE) (jdP 0 M t * jdP 1 M t + t * (jdP 1 M t * jdP 1 M t + -(jdP 0 M t * jdP 2 M t))) :=
  jx_E_alg t _ _ _

end Cx

end TDLean.Constructive
