/-
  TDLean.Constructive.CxPsi1A -- **W299a: each Dirichlet term of `ψ₁` through the Perron kernel**.

  With `X = N+1` and `ℓ_d = log X − log(d+1)` (`Cx.ℓd`), so that `(d+1)^{−s} X^s = e^{sℓ_d}`:
  `‖V(ℓ_d) − 2πi m_d‖ ≤ 128 e^{cℓ_d}/(T+2)` (`Cx.term_bd`), where `m_d = (N − d)/(N+1) = 1 − (d+1)/X`
  for `d ≤ N` and `m_d = 0` otherwise (`Cx.mt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerronD
import TDLean.Constructive.CxLambdaSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `ℓ_d = log(N+1) − log(d+1)`. -/
def ℓd (N d : Nat) : R := R.lnat N + -R.lnat d

/-- The main-term weight `m_d = (N − d)/(N+1)` for `d ≤ N`, else `0`. -/
def mt (N d : Nat) : Q := if d ≤ N then ⟨((N - d : Nat) : Int), N + 1, Nat.succ_pos N⟩ else 0

theorem exp_negℓ (N d : Nat) : R.Eqv (R.exp (-(ℓd N d))) (R.ofQ (mq (d + 1) * invSucc N)) := by
  unfold ℓd
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat N, R.lnat d] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat d) (R.exp_neg_lnat N)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (d + 1))) (.const (invSucc N))) (e2 := .const (mq (d + 1) * invSucc N))
    fun _ => Q.eqv_refl _

theorem pmt_eq {N d : Nat} (h : d ≤ N) : Q.Eqv (1 + -(mq (d + 1) * invSucc N)) (mt N d) := by
  unfold mt; rw [if_pos h]
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  rw [Int.ofNat_sub h]; push_cast; iring

theorem mt_zero {N d : Nat} (h : ¬ d ≤ N) : mt N d = 0 := by unfold mt; rw [if_neg h]

theorem pofR_sub1 (q : Q) : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ q)) (ofR (R.ofQ (1 + -q))) :=
  ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const q))) (e2 := .const (1 + -q)) fun _ => Q.eqv_refl _,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

theorem prVal_eq {N d : Nat} (h : d ≤ N) : Eqv (prVal (ℓd N d)) (c2pi * ofR (R.ofQ (mt N d))) := by
  have e1 : Eqv (exp (ofR (-(ℓd N d)))) (ofR (R.ofQ (mq (d + 1) * invSucc N))) :=
    eqv_trans (exp_ofR (-(ℓd N d))) (show Eqv (ofR (R.exp (-(ℓd N d)))) (ofR (R.ofQ (mq (d + 1) * invSucc N))) from
      ⟨exp_negℓ N d, R.eqv_refl (R.ofQ 0)⟩)
  have e2 : Eqv (ofR (R.ofQ (1 + -(mq (d + 1) * invSucc N)))) (ofR (R.ofQ (mt N d))) :=
    ⟨R.ofQ_eqv (pmt_eq h), R.eqv_refl (R.ofQ 0)⟩
  show Eqv (c2pi * (ofR (R.ofQ 1) + -exp (ofR (-(ℓd N d))))) (c2pi * ofR (R.ofQ (mt N d)))
  exact mul_respects (eqv_refl c2pi) (eqv_trans (add_respects (eqv_refl _) (neg_respects e1))
    (eqv_trans (pofR_sub1 _) e2))

theorem pc2pi_zero : Eqv (c2pi * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c2pi.re, c2pi.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .const 0) fun v => by qr2,
   RE.eqv [c2pi.re, c2pi.im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
      (e2 := .const 0) fun v => by qr2⟩

/-- **One Dirichlet term through the Perron kernel.** -/
theorem term_bd (N d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat)
    {ω : Nat → Nat} (hg : UCI (pI (ℓd N d) c T) (pM T T) ω) :
    R.Le (norm (intI (pI (ℓd N d) c T) hg (pI_ha T) (pI_hb T) + -(c2pi * ofR (R.ofQ (mt N d)))))
      (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓd N d)) := by
  cases Nat.decLe d N with
  | isTrue h =>
    have hℓ : R.Le (R.ofQ 0) (ℓd N d) := by unfold ℓd; exact R.sub_nonneg (R.lnat_le h)
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (prVal_eq h)))))
      (perron_pos (ℓd N d) hc hc2 T hℓ hg)
  | isFalse h =>
    have hℓ : R.Le (ℓd N d) (R.ofQ 0) := by
      unfold ℓd
      exact R.le_trans (R.add_le_add (R.lnat_le (Nat.le_of_lt (Nat.lt_of_not_le h))) (R.le_refl _))
        (R.le_of_eqv (R.sub_self_eqv _))
    rw [mt_zero h]
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (eqv_trans (neg_respects pc2pi_zero)
      neg_zero_eqv)) (eqv_symm (add_zero' _)))) (perron_neg (ℓd N d) hc hc2 T hℓ hg)

/-! ### Uniform continuity -/

theorem puci_cmul (a : Cx) {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) :
    UCI (fun t => a * g t) M (fun k => ω ((cxM a + 1) * (k + 1))) := by
  intro k x y hx hy hxy
  have h := hg _ x y hx hy hxy
  have hq : Q.Le (mq (cxM a) * invSucc ((cxM a + 1) * (k + 1))) (invSucc k) := by
    have h1 : cxM a * (k + 1) ≤ (cxM a + 1) * (k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    have h2 : ((cxM a * (k + 1) : Nat) : Int) ≤ (((cxM a + 1) * (k + 1) : Nat) : Int) := Int.ofNat_le.2 h1
    push_cast at h2; iring_nf; iring_nf at h2; omega
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (pdist_alg a (g x) (g y)))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (norm_le_cxM a) h (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxM a))) (.const (invSucc ((cxM a + 1) * (k + 1)))))
    (e2 := .const (mq (cxM a) * invSucc ((cxM a + 1) * (k + 1)))) fun _ => Q.eqv_refl _)) (R.ofQ_le hq)

theorem pI_uci (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∃ ω, UCI (pI ℓ c T) (pM T T) ω := by
  have hM := rA_bd c hc hc2 T T
  obtain ⟨G, ωd, BE, B', hd, hb, hb'⟩ := holo_ePowA ℓ hc hc2 T T
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T T).In a → (rA c hc T T).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T T) q_abs0 hM
  have k1 := kucs (pM T T) q_absm1 hM
  have kb0 := kb2 (pM T T) q_abs0 hM
  have kb1 := kb2 (pM T T) q_absm1 hM
  have hP : UCS (rA c hc T T).In (fun z => ePow ℓ z * pk z) _ :=
    ucs_mul hE (ucs_mul k0 k1 kb0 kb1) (fun z hz => hb z hz) (fun z hz => bd_mul (kb0 z hz) (kb1 z hz))
  exact ⟨_, vp_uci hP (Q.le_of_lt (rA c hc T T).hx) (Q.le_refl _) (pM T T)⟩

/-! ### The partial sums -/

/-- A real finite sum `f 0 + … + f K`. -/
def rs (f : Nat → R) : Nat → R
  | 0 => f 0
  | K + 1 => rs f K + f (K + 1)

/-- The weight `Λ(d+1)·(N+1)`. -/
abbrev wt (N d : Nat) : R := R.vonM (d + 1) * R.ofQ (mq (N + 1))

theorem pwt_nonneg (N d : Nat) : R.Le (R.ofQ 0) (wt N d) :=
  R.mul_nonneg (R.vonM_nonneg _) (R.ofQ_le (ofInt_nonneg _))

/-- `Σ_{d ≤ K} Λ(d+1)(N+1) V(ℓ_d)`, as an integrand. -/
def JK (N : Nat) (c : Q) (T K : Nat) (t : R) : Cx := dsum (fun d => ofR (wt N d) * pI (ℓd N d) c T t) K

theorem JK_uci (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∀ K, ∃ ω, UCI (JK N c T K) (pM T T) ω
  | 0 => by
    obtain ⟨ω, h⟩ := pI_uci (ℓd N 0) hc hc2 T
    exact ⟨_, puci_cmul (ofR (wt N 0)) h⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := JK_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓd N (K + 1)) hc hc2 T
    exact ⟨_, uci_add h1 (puci_cmul (ofR (wt N (K + 1))) h2)⟩

theorem psplit_alg (A B C : Cx) (u v : R) :
    Eqv ((A + B) + -(C * ofR (u + v))) ((A + -(C * ofR u)) + (B + -(C * ofR v))) := by
  constructor
  · change R.Eqv ((A.re + B.re) + -(C.re * (u + v) + -(C.im * R.ofQ 0)))
      ((A.re + -(C.re * u + -(C.im * R.ofQ 0))) + (B.re + -(C.re * v + -(C.im * R.ofQ 0))))
    exact RE.eqv [A.re, B.re, C.re, C.im, u, v]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.mul (.var 2) (.add (.var 4) (.var 5))) (.neg (.mul (.var 3) (.const 0))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.const 0))))))
        (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.const 0))))))) fun v => by qr2
  · change R.Eqv ((A.im + B.im) + -(C.re * R.ofQ 0 + C.im * (u + v)))
      ((A.im + -(C.re * R.ofQ 0 + C.im * u)) + (B.im + -(C.re * R.ofQ 0 + C.im * v)))
    exact RE.eqv [A.im, B.im, C.re, C.im, u, v]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.add (.var 4) (.var 5))))))
      (e2 := .add (.add (.var 0) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4)))))
        (.add (.var 1) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 5)))))) fun v => by qr2

theorem wsc_alg (I C : Cx) (w m : R) :
    Eqv (ofR w * I + -(C * ofR (w * m))) (ofR w * (I + -(C * ofR m))) := by
  constructor
  · change R.Eqv ((w * I.re + -(R.ofQ 0 * I.im)) + -(C.re * (w * m) + -(C.im * R.ofQ 0)))
      (w * (I.re + -(C.re * m + -(C.im * R.ofQ 0))) + -(R.ofQ 0 * (I.im + -(C.re * R.ofQ 0 + C.im * m))))
    exact RE.eqv [I.re, I.im, C.re, C.im, w, m]
      (e1 := .add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.add (.mul (.var 2) (.mul (.var 4) (.var 5))) (.neg (.mul (.var 3) (.const 0))))))
      (e2 := .add (.mul (.var 4) (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.const 0)))))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 5))))))))
      fun v => by qr2
  · change R.Eqv ((w * I.im + R.ofQ 0 * I.re) + -(C.re * R.ofQ 0 + C.im * (w * m)))
      (w * (I.im + -(C.re * R.ofQ 0 + C.im * m)) + R.ofQ 0 * (I.re + -(C.re * m + -(C.im * R.ofQ 0))))
    exact RE.eqv [I.re, I.im, C.re, C.im, w, m]
      (e1 := .add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.mul (.var 4) (.var 5))))))
      (e2 := .add (.mul (.var 4) (.add (.var 1) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 5))))))
        (.mul (.const 0) (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.const 0))))))))
      fun v => by qr2

/-- The error of one term: `Λ(d+1)(N+1) · 128 e^{cℓ_d}/(T+2)`. -/
abbrev errT (N : Nat) (c : Q) (T d : Nat) : R :=
  wt N d * (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓd N d))

theorem combo_gen {A I C : Cx} {w m B : R} (e : Eqv A (ofR w * I)) (w0 : R.Le (R.ofQ 0) w)
    (b : R.Le (norm (I + -(C * ofR m))) B) : R.Le (norm (A + -(C * ofR (w * m)))) (w * B) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (wsc_alg I C w m)))
    (R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg w0)
      (R.eqv_refl _))) (R.mul_le_mul_left' w0 b)))

theorem step_gen {V U W C : Cx} {u v E1 E2 : R} (e : Eqv V (U + W)) (h1 : R.Le (norm (U + -(C * ofR u))) E1)
    (h2 : R.Le (norm (W + -(C * ofR v))) E2) : R.Le (norm (V + -(C * ofR (u + v)))) (E1 + E2) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (psplit_alg U W C u v)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h2))

theorem one_term (N d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) {ω : Nat → Nat}
    (hg : UCI (fun t => ofR (wt N d) * pI (ℓd N d) c T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => ofR (wt N d) * pI (ℓd N d) c T t) hg (pI_ha T) (pI_hb T) +
      -(c2pi * ofR (wt N d * R.ofQ (mt N d))))) (errT N c T d) := by
  obtain ⟨ω0, h0⟩ := pI_uci (ℓd N d) hc hc2 T
  exact combo_gen (intI_cmul (ofR (wt N d)) h0 hg (pI_ha T) (pI_hb T)) (pwt_nonneg N d) (term_bd N d hc hc2 T h0)

/-- **The partial sums through the Perron kernel.** -/
theorem JK_bd (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∀ K {ω : Nat → Nat} (hg : UCI (JK N c T K) (pM T T) ω),
    R.Le (norm (intI (JK N c T K) hg (pI_ha T) (pI_hb T) + -(c2pi * ofR (rs (fun d => wt N d * R.ofQ (mt N d)) K))))
      (rs (errT N c T) K)
  | 0, _, hg => one_term N 0 hc hc2 T hg
  | K + 1, _, hg => by
    obtain ⟨ω1, h1⟩ := JK_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓd N (K + 1)) hc hc2 T
    have h3 := puci_cmul (ofR (wt N (K + 1))) h2
    have hg' : UCI (fun t => JK N c T K t + ofR (wt N (K + 1)) * pI (ℓd N (K + 1)) c T t) (pM T T) _ := hg
    have e := intI_add h1 h3 hg' (pI_ha T) (pI_hb T)
    exact step_gen e (JK_bd N hc hc2 T K h1) (one_term N (K + 1) hc hc2 T h3)

end Cx

end TDLean.Constructive
