/-
  TDLean.PureReal.CDerivIQ308 -- **H300: derivatives at the rational points of an interval, with no axioms at all** (the parts of `TDLean.Constructive.CxDerivIQ` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave400.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaFarDecay308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

theorem diq_le_of {a b : Nat} (h : a ≤ b) : Q.Le (qn a) (qn b) := Q.ofZ_le (Z.ofNat_le h)

theorem le3a (x y z : Nat) : x ≤ x + y + z := Nat.le_trans (Nat.le_add_right x y) (Nat.le_add_right _ z)
theorem le3b (x y z : Nat) : y ≤ x + y + z := Nat.le_trans (Nat.le_add_left y x) (Nat.le_add_right _ z)
theorem le3c (x y z : Nat) : z ≤ x + y + z := Nat.le_add_left z _

/-- **A derivative on `x ≥ 1/(c+1)`**, with the modulus as data (the pure counterpart of `R.HasDerivOnPos`, W600). -/
def R.HasDerivOnPos (F G : R → R) (c M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.ofQ (invSucc c)) x → R.Le (R.ofQ (invSucc c)) (x + h) →
    R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (R.abs (F (x + h) + -F x + -(G x * h))) (R.ofQ (invSucc k) * R.abs h)

/-- The constants of `log' = 1/x`: `A` bounds `log` on `[1/(c+1), 2M]`, `G` is the inverse Lipschitz constant. -/
def lA (c M : Nat) : Nat := 2 * M + c + 1
def lG (c M : Nat) : Nat := C.eB (lA c M)
def lK (c M k : Nat) : Nat := (c + 1) * lG c M * (k + 1)
def lW (c M : Nat) (k : Nat) : Nat := lG c M * (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1) + 1)

theorem R.abs_le_double {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hh : R.Le (R.abs h) (R.ofQ (qn M))) : R.Le (R.abs (x + h)) (R.ofQ (qn (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hx hh)
    (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn M))) (e2 := .const (qn (2 * M)))
      fun _ => show Q.Eqv (qn M + qn M) (qn (2 * M)) by pring))

theorem R.le_double {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs x) (R.ofQ (qn (2 * M))) :=
  R.le_trans hx (R.ofQ_le (diq_le_of (Nat.two_mul M ▸ Nat.le_add_left M M)))

theorem logC_bd {c M : Nat} {x : R} (hlo : R.Le (R.ofQ (invSucc c)) x) (hx : R.Le (R.abs x) (R.ofQ (qn (2 * M)))) :
    R.Le (R.abs (R.logC c x)) (R.ofQ (qn (lA c M))) := by
  have e := R.clamp_eqv hlo
  exact R.log_bound (R.clampPB c x) (R.le_of_le_of_eqv hlo (R.eqv_symm e)) (R.le_of_eqv_of_le (R.abs_respects e) hx)

theorem log_K_le (c M k : Nat) :
    Q.Le (qn (c + 1) * (invSucc (lK c M k) * qn (lG c M))) (invSucc k) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := (c + 1) * lG c M)
    (p := lK c M k) (m := k) (Nat.le_succ _))
  unfold lK; generalize lG c M = g; pring

theorem lW_le (g a : Nat) : Q.Le (qn g * invSucc (g * (a + 1))) (invSucc a) :=
  Q.ofNat_mul_invSucc_le (Nat.le_succ _)

/-- **`log' = 1/x`** on `x ≥ 1/(c+1)`, `|x| ≤ M`. -/
theorem R.log_hasDeriv (c M : Nat) : R.HasDerivOnPos (R.logC c) (R.invC c) c M (lW c M) := by
  intro k x h hxlo hxhlo hx hh hsm
  have eu : R.Eqv (R.exp (R.logC c x)) x := R.eqv_trans (R.exp_log _ _) (R.clamp_eqv hxlo)
  have ev : R.Eqv (R.exp (R.logC c (x + h))) (x + h) :=
    R.eqv_trans (R.exp_log _ _) (R.clamp_eqv hxhlo)
  have hu := logC_bd hxlo (R.le_double hx)
  have hv := logC_bd hxhlo (R.abs_le_double hx hh)
  have eE : R.Eqv (R.exp (R.logC c (x + h)) + -R.exp (R.logC c x)) h :=
    R.eqv_trans (R.add_respects ev (R.neg_respects eu))
      (RE.eqvQ [x, h] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel))
  have hd : R.Le (R.abs (R.logC c (x + h) + -R.logC c x)) (R.ofQ (qn (lG c M)) * R.abs h) :=
    R.le_of_le_of_eqv (R.exp_inv_lip hu hv) (R.mul_respects (R.eqv_refl _) (R.abs_respects eE))
  have hds : R.Le (R.abs (R.logC c (x + h) + -R.logC c x))
      (R.ofQ (invSucc (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1)))) := by
    refine R.le_trans hd (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hsm) ?_)
    exact R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (lW_le _ _))
  have hdM : R.Le (R.abs (R.logC c (x + h) + -R.logC c x)) (R.ofQ (qn (2 * lA c M))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hv (R.abs_neg_mq hu))
      (RE.eqv [] (e1 := .add (.const (qn (lA c M))) (.const (qn (lA c M))))
        (e2 := .const (qn (2 * lA c M))) fun _ => show Q.Eqv (qn (lA c M) + qn (lA c M)) (qn (2 * lA c M)) by
          generalize lA c M = a; pring))
  have hE := R.exp_hasDerivR (2 * lA c M) (lK c M k) (R.logC c x)
    (R.logC c (x + h) + -R.logC c x) (R.le_double hu) hdM hds
  have ev' : R.Eqv (R.logC c (x + h)) (R.logC c x + (R.logC c (x + h) + -R.logC c x)) :=
    RE.eqvQ [R.logC c x, R.logC c (x + h)] (e1 := .var 1)
      (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (by decide +kernel)
  have eh : R.Eqv h (R.exp (R.logC c x) * (R.logC c (x + h) + -R.logC c x) +
      (R.exp (R.logC c x + (R.logC c (x + h) + -R.logC c x)) + -R.exp (R.logC c x) +
        -(R.exp (R.logC c x) * (R.logC c (x + h) + -R.logC c x)))) :=
    R.eqv_trans (R.eqv_symm eE) (R.eqv_trans
      (R.add_respects (R.exp_respects ev') (R.eqv_refl _))
      (RE.eqvQ [R.exp (R.logC c x + (R.logC c (x + h) + -R.logC c x)), R.exp (R.logC c x),
          R.logC c (x + h) + -R.logC c x]
        (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.mul (.var 1) (.var 2)) (.add (.add (.var 0) (.neg (.var 1)))
          (.neg (.mul (.var 1) (.var 2))))) (by decide +kernel)))
  have eW : R.Eqv (R.invC c x * R.exp (R.logC c x)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) eu) (R.eqv_trans (R.mul_comm _ _) (R.mul_invC hxlo))
  generalize R.logC c (x + h) + -R.logC c x = d at hd hE eh ⊢
  generalize R.exp (R.logC c x + d) + -R.exp (R.logC c x) + -(R.exp (R.logC c x) * d) = Rr at hE eh
  have eT : R.Eqv (d + -(R.invC c x * h)) (-(R.invC c x * Rr)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) eh))) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects
      (RE.eqvQ [R.invC c x, R.exp (R.logC c x), d, Rr]
        (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
        (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (by decide +kernel)))) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects (R.add_respects
      (R.mul_respects eW (R.eqv_refl d)) (R.eqv_refl _)))) ?_
    exact RE.eqvQ [d, R.invC c x * Rr]
      (e1 := .add (.var 0) (.neg (.add (.mul (.const 1) (.var 0)) (.var 1))))
      (e2 := .neg (.var 1)) (by decide +kernel)
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects eT) (R.abs_neg_eqv _)) ?_
  refine R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (R.invC_bound c x)) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans hE
    (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) hd))) ?_
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (log_K_le c M k))
  exact RE.eqv [R.abs h]
    (e1 := .mul (.const (qn (c + 1))) (.mul (.const (invSucc (lK c M k)))
      (.mul (.const (qn (lG c M))) (.var 0))))
    (e2 := .mul (.const (qn (c + 1) * (invSucc (lK c M k) * qn (lG c M)))) (.var 0))
    fun vv => show Q.Eqv (qn (c + 1) * (invSucc (lK c M k) * (qn (lG c M) * vv 0)))
        (qn (c + 1) * (invSucc (lK c M k) * qn (lG c M)) * vv 0) by
      generalize vv 0 = v; generalize qn (c + 1) = a; generalize invSucc (lK c M k) = b; generalize qn (lG c M) = g; pring

/-- **A derivative at the rational points of `[a, b]`.** -/
def R.HasDerivIQ (F f : R → R) (a b : Q) (ω : Nat → Nat) : Prop :=
  ∀ k (t t' : Q), Q.Le a t → Q.Le t t' → Q.Le t' b → Q.Le (t' + -t) (invSucc (ω k)) →
    R.Le (R.abs (F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc k) * R.abs (R.ofQ t' + -R.ofQ t))

theorem q_sub_step (a b : Q) (N i : Nat) : Q.Eqv (R.pt a b N (i + 1) + -R.pt a b N i) (R.step a b N) := by
  refine Q.eqv_trans' (Q.add_respects (Q.eqv_symm' (pt_succ a b N i)) (Q.eqv_refl' _)) ?_
  generalize R.pt a b N i = x
  generalize R.step a b N = s
  pring

theorem R.pt_ge {a b : Q} (hab : Q.Le a b) (N i : Nat) : Q.Le a (R.pt a b N i) :=
  Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg i) (step_nonneg hab N))

theorem R.pt_le {a b : Q} (hab : Q.Le a b) {N i : Nat} (hi : i ≤ N + 1) : Q.Le (R.pt a b N i) b := by
  have hs : Q.Le 0 (R.step a b N) := step_nonneg hab N
  refine Q.le_trans (Q.add_le_add (Q.le_refl a) (Q.mul_le_mul (Q.ofNat_nonneg _) (diq_le_of hi) hs (Q.le_refl _))) ?_
  exact Q.le_of_eqv (pt_top a b N)

/-- **The fundamental theorem of calculus at rational points.** -/
theorem R.ftcI {F f : R → R} {a b : Q} {ω : Nat → Nat} (hab : Q.Le a b) (hF : R.HasDerivIQ F f a b ω)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y)) :
    R.IsIntegralOn f a b (F (R.ofQ b) + -F (R.ofQ a)) ω := by
  intro k N hmesh
  have hD : ∀ i, i ≤ N → R.Le (R.abs (F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
      -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))))
      (R.ofQ (invSucc k * Q.abs (R.step a b N))) := fun i hi => by
    have es := q_sub_step a b N i
    have hle : Q.Le (R.pt a b N i) (R.pt a b N (i + 1)) :=
      Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (step_nonneg hab N)) (pt_succ a b N i)
    have hsm : Q.Le (R.pt a b N (i + 1) + -R.pt a b N i) (invSucc (ω k)) :=
      Q.le_of_eqv_of_le (Q.eqv_symm' es) (Q.le_trans (Q.le_abs_self _) hmesh)
    have d := hF k _ _ (R.pt_ge hab N i) hle (R.pt_le hab (Nat.succ_le_succ hi)) hsm
    have eΔ : R.Eqv (R.ofQ (R.pt a b N (i + 1)) + -R.ofQ (R.pt a b N i)) (R.ofQ (R.step a b N)) :=
      R.eqv_trans (RE.eqv [] (e1 := .add (.const (R.pt a b N (i + 1))) (.neg (.const (R.pt a b N i))))
        (e2 := .const (R.pt a b N (i + 1) + -R.pt a b N i)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv es)
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eΔ))))) (R.le_of_le_of_eqv d ?_)
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects eΔ) (R.abs_ofQ_eqv _)))
      (R.ofQ_mulE _ _)
  have tele := R.sumR_telescope (fun i => F (R.ofQ (R.pt a b N i)))
    (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N
  have eb := hFe _ _ (R.ofQ_eqv (pt_top a b N))
  have ea := hFe _ _ (R.ofQ_eqv (pt_zero a b N))
  have eG : R.Eqv (F (R.ofQ b) + -F (R.ofQ a) + -R.RS f a b N)
      (R.sumR (fun i => F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
        -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) N) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm eb) (R.neg_respects (R.eqv_symm ea)))
      (R.eqv_refl _)) (R.eqv_symm tele)
  refine R.le_of_eqv_of_le (R.abs_respects eG) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le hD) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N)
      (R.ofQ_eqv (total_eqv N k a b))))))

/-- `∫ₐᵇ f = F(b) − F(a)` for `F' = f` at the rational points of `[a, b]`. -/
theorem R.integral_eq_of_derivI {f F : R → R} {M : Nat} {ω ωF : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (hab : Q.Le a b) (hF : R.HasDerivIQ F f a b ωF) (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y))
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.Eqv (R.integral hf ha hb) (F (R.ofQ b) + -F (R.ofQ a)) :=
  R.integral_unique (R.integral_spec hf ha hb) (R.ftcI hab hF hFe)

/-! ## Against a linear factor -/

theorem lin_mul_alg (t t' c U1 U0 u : R) :
    R.Eqv ((t' + -c) * U1 + -((t + -c) * U0) + -((U0 + (t + -c) * u) * (t' + -t)))
      ((t + -c) * (U1 + -U0 + -(u * (t' + -t))) + (t' + -t) * (U1 + -U0)) :=
  RE.eqvQ [t, t', c, U1, U0, u]
    (e1 := .add (.add (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)) (.neg (.mul (.add (.var 0) (.neg (.var 2))) (.var 4))))
      (.neg (.mul (.add (.var 4) (.mul (.add (.var 0) (.neg (.var 2))) (.var 5))) (.add (.var 1) (.neg (.var 0))))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 3) (.neg (.var 4)))
        (.neg (.mul (.var 5) (.add (.var 1) (.neg (.var 0)))))))
      (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 3) (.neg (.var 4))))) (by decide +kernel)

theorem q_lin_le (Bc Bu k : Nat) :
    Q.Le (qn Bc * invSucc (Bc * (2 * k + 1 + 1)) + invSucc ((Bu + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn Bu))
      (invSucc k) := by
  have h1 : Q.Le (qn Bc * invSucc (Bc * (2 * k + 1 + 1))) (invSucc (2 * k + 1)) :=
    Q.ofNat_mul_invSucc_le (S := Bc) (Nat.le_succ _)
  have h2 : Q.Le (invSucc ((Bu + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn Bu)) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := Bu + 1) (Nat.le_succ _))
    generalize (2 * k + 1 + 1) = m; pring
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (Q.invSucc_double k))

/-- **`((x − c) U)' = U + (x − c) U'`** at the rational points. -/
theorem R.HasDerivIQ.lin_mul {U u : R → R} {a b c : Q} {ω : Nat → Nat} {Bc Bu : Nat} (hU : R.HasDerivIQ U u a b ω)
    (hc : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t + -R.ofQ c)) (R.ofQ (qn Bc)))
    (hu : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (u (R.ofQ t))) (R.ofQ (qn Bu))) :
    R.HasDerivIQ (fun x => (x + -R.ofQ c) * U x) (fun x => U x + (x + -R.ofQ c) * u x) a b
      (fun k => ω (Bc * (2 * k + 1 + 1)) + ω 0 + (Bu + 1) * (2 * k + 1 + 1)) := by
  intro k t t' ha htt hb hsm
  have hs1 : Q.Le (t' + -t) (invSucc (ω (Bc * (2 * k + 1 + 1)))) := Q.le_trans hsm (Q.invSucc_anti (le3a _ _ _))
  have hs0 : Q.Le (t' + -t) (invSucc (ω 0)) := Q.le_trans hsm (Q.invSucc_anti (le3b _ _ _))
  have hs2 : Q.Le (t' + -t) (invSucc ((Bu + 1) * (2 * k + 1 + 1))) := Q.le_trans hsm (Q.invSucc_anti (le3c _ _ _))
  have E1 := hU _ t t' ha htt hb hs1
  have E0 := hU 0 t t' ha htt hb hs0
  have ht : Q.Le t b := Q.le_trans htt hb
  have hΔ0 : R.Le (R.ofQ 0) (R.ofQ t' + -R.ofQ t) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' htt)) (RE.eqv [] (e1 := .const (t' - t))
      (e2 := .add (.const t') (.neg (.const t))) fun _ => Q.eqv_refl' _)
  have hΔ : R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (invSucc ((Bu + 1) * (2 * k + 1 + 1)))) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg' hΔ0) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const t') (.neg (.const t)))
      (e2 := .const (t' + -t)) fun _ => Q.eqv_refl' _) (R.ofQ_le hs2))
  generalize hD : R.ofQ t' + -R.ofQ t = Δ at E1 E0 hΔ ⊢
  -- `|U' − U| ≤ (1 + Bu)|Δ|`
  have hdU : R.Le (R.abs (U (R.ofQ t') + -U (R.ofQ t))) (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (qn Bu) * R.abs Δ) := by
    have e : R.Eqv (U (R.ofQ t') + -U (R.ofQ t)) ((U (R.ofQ t') + -U (R.ofQ t) + -(u (R.ofQ t) * Δ)) + u (R.ofQ t) * Δ) :=
      RE.eqvQ [U (R.ofQ t'), U (R.ofQ t), u (R.ofQ t), Δ] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))
        (by decide +kernel)
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add E0 (R.abs_mul_le_of (Q.ofNat_nonneg _) (hu t ha ht))))
  have P1 := R.abs_mul_le_of (v := U (R.ofQ t') + -U (R.ofQ t) + -(u (R.ofQ t) * Δ)) (Q.ofNat_nonneg _) (hc t ha ht)
  have P2 := R.abs_mul_le_of (v := U (R.ofQ t') + -U (R.ofQ t)) (Q.invSucc_nonneg _) hΔ
  have eid := lin_mul_alg (R.ofQ t) (R.ofQ t') (R.ofQ c) (U (R.ofQ t')) (U (R.ofQ t)) (u (R.ofQ t))
  rw [hD] at eid
  refine R.le_of_eqv_of_le (R.abs_respects eid) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans P1 (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) E1)) (R.le_trans P2 (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) hdU))) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
    (e1 := .add (.mul (.const (qn Bc)) (.mul (.const (invSucc (Bc * (2 * k + 1 + 1)))) (.var 0)))
      (.mul (.const (invSucc ((Bu + 1) * (2 * k + 1 + 1)))) (.add (.mul (.const (invSucc 0)) (.var 0))
        (.mul (.const (qn Bu)) (.var 0)))))
    (e2 := .mul (.const (qn Bc * invSucc (Bc * (2 * k + 1 + 1)) + invSucc ((Bu + 1) * (2 * k + 1 + 1)) *
      (invSucc 0 + qn Bu))) (.var 0)) fun vv => by show Q.Eqv (((qn Bc) * ((invSucc (Bc * (2 * k + 1 + 1))) * (vv 0))) + ((invSucc ((Bu + 1) * (2 * k + 1 + 1))) * (((invSucc 0) * (vv 0)) + ((qn Bu) * (vv 0))))) ((qn Bc * invSucc (Bc * (2 * k + 1 + 1)) + invSucc ((Bu + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn Bu)) * (vv 0)); generalize vv 0 = v0; pring)) ?_
  exact R.mul_le_mul_right_r (R.ofQ_le (q_lin_le Bc Bu k)) (R.abs_nonneg _)


/-- `0 ≤ t' − t ≤ 1/(w+1)` as a real bound on `|t' − t|`. -/
theorem absΔ_le {t t' : Q} {w : Nat} (htt : Q.Le t t') (h : Q.Le (t' + -t) (invSucc w)) :
    R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (invSucc w)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg' (R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' htt)) (RE.eqv [] (e1 := .const (t' - t))
      (e2 := .add (.const t') (.neg (.const t))) fun _ => Q.eqv_refl' _)))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const t') (.neg (.const t))) (e2 := .const (t' + -t)) fun _ => Q.eqv_refl' _)
      (R.ofQ_le h))

/-! ## The chain rule through a function on the positives -/

/-- **The chain rule at one pair of points**: the algebra of `R.HasDerivOnPos.comp_pos`, for `y₀ = K(x)`, `y₁ = K(x')`. -/
theorem cderiv_re1 (v0 : Q) (B k : Nat) :
    Q.Eqv (((invSucc (B * (2 * k + 1 + 1))) * (Q.abs (v0))) + ((qn B) * (Q.abs (v0)))) ((invSucc (B * (2 * k + 1 + 1)) + qn B) * (Q.abs (v0))) := by pring

theorem cderiv_re2 (v0 : Q) (B k : Nat) :
    Q.Eqv (((invSucc ((B + 1) * (2 * k + 1 + 1))) * (((invSucc (B * (2 * k + 1 + 1))) * (Q.abs (v0))) + ((qn B) * (Q.abs (v0))))) + ((qn B) * ((invSucc (B * (2 * k + 1 + 1))) * (Q.abs (v0))))) ((invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))) * (Q.abs (v0))) := by pring

theorem R.comp_core {F G : R → R} {c MF B : Nat} {ωF : Nat → Nat} (hF : R.HasDerivOnPos F G c MF ωF)
    (hFe : ∀ a b, R.Eqv a b → R.Eqv (F a) (F b))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (qn MF)) → R.Le (R.abs (G y)) (R.ofQ (qn B))) (hMF : 1 ≤ MF)
    {k : Nat} {y0 y1 g Δ : R}
    (DK : R.Le (R.abs (y1 + -y0 + -(g * Δ))) (R.ofQ (invSucc (B * (2 * k + 1 + 1))) * R.abs Δ))
    (hg : R.Le (R.abs g) (R.ofQ (qn B)))
    (hw : R.Le (R.abs Δ) (R.ofQ (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
    (hlo0 : R.Le (R.ofQ (invSucc c)) y0) (hlo1 : R.Le (R.ofQ (invSucc c)) y1) (hy : R.Le (R.abs y0) (R.ofQ (qn MF))) :
    R.Le (R.abs (F y1 + -F y0 + -((G y0 * g) * Δ))) (R.ofQ (invSucc k) * R.abs Δ) := by
  have hB := Q.ofNat_nonneg B
  have dK : R.Eqv (y1 + -y0) ((y1 + -y0 + -(g * Δ)) + g * Δ) :=
    RE.eqvQ [y1, y0, g, Δ] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3))) (by decide +kernel)
  have hη1 := R.le_of_eqv_of_le (R.abs_respects dK) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add DK (R.abs_mul_le_of hB hg)))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + qn B) := Q.add_nonneg (Q.invSucc_nonneg _) hB
  have hη2 : R.Le (R.abs (y1 + -y0))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ cnn hw) ?_)
    · exact RE.eqv [Δ] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (qn B)) (.abs (.var 0))))
        (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + qn B)) (.abs (.var 0))) fun v => cderiv_re1 (v 0) B k
    · exact RE.eqv [] (e1 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + qn B))
          (.const (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
        (e2 := .const ((invSucc (B * (2 * k + 1 + 1)) + qn B) *
          invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl' _
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (Q.invSucc_le_one _) (Q.le_refl _)) (Q.invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    generalize ωF ((B + 1) * (2 * k + 1 + 1)) = w; pring
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.le_trans (by decide : Q.Le 1 (qn 1)) (diq_le_of hMF))))
  have hlo2 : R.Le (R.ofQ (invSucc c)) (y0 + (y1 + -y0)) :=
    R.le_of_le_of_eqv hlo1 (RE.eqvQ [y1, y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel))
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) y0 (y1 + -y0) hlo0 hlo2 hy hηM hηs
  have eK : R.Eqv y1 (y0 + (y1 + -y0)) :=
    RE.eqvQ [y1, y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)
  have e1 := R.add_respects (R.add_respects (hFe _ _ eK) (R.eqv_refl (-F y0))) (R.eqv_refl (-((G y0 * g) * Δ)))
  have e2 : R.Eqv (F (y0 + (y1 + -y0)) + -F y0 + -((G y0 * g) * Δ))
      ((F (y0 + (y1 + -y0)) + -F y0 + -(G y0 * (y1 + -y0))) + G y0 * (y1 + -y0 + -(g * Δ))) :=
    RE.eqvQ [F (y0 + (y1 + -y0)), F y0, G y0, y1, y0, g, Δ]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
        (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6)))))) (by decide +kernel)
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) hη1)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hGb _ hy)) (R.mul_le_mul_ofQ hB DK)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans e1 e2))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le Δ (C.comp_K_le B k))
  exact RE.eqv [Δ]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (qn B)) (.abs (.var 0)))))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) +
      qn B) + qn B * invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0))) fun v => cderiv_re2 (v 0) B k

/-- **The chain rule at the rational points of `[a, b]`.** -/
theorem R.HasDerivIQ.comp_pos {F G K GK : R → R} {c MF B : Nat} {a b : Q} {ωF ωK : Nat → Nat}
    (hF : R.HasDerivOnPos F G c MF ωF) (hK : R.HasDerivIQ K GK a b ωK)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y))
    (hKlo : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ (invSucc c)) (K (R.ofQ t)))
    (hKb : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (K (R.ofQ t))) (R.ofQ (qn MF)))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (qn MF)) → R.Le (R.abs (G y)) (R.ofQ (qn B)))
    (hGK : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (GK (R.ofQ t))) (R.ofQ (qn B))) (hMF : 1 ≤ MF) :
    R.HasDerivIQ (fun x => F (K x)) (fun x => G (K x) * GK x) a b
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k t t' ha htt hb hsm
  have ht : Q.Le t b := Q.le_trans htt hb
  have DK := hK (B * (2 * k + 1 + 1)) t t' ha htt hb (Q.le_trans hsm (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hw := absΔ_le htt (Q.le_trans hsm (Q.invSucc_anti (Nat.le_add_left _ _)))
  exact R.comp_core hF hFe hGb hMF DK (hGK t ha ht) hw (hKlo t ha ht) (hKlo t' (Q.le_trans ha htt) hb) (hKb t ha ht)


namespace C

theorem nsq_step_alg (ur ui ar ai gr gi d : R) :
    R.Eqv (ur * ur + ui * ui + -(ar * ar + ai * ai) + -(R.ofQ 2 * (ar * gr + ai * gi) * d))
      (R.ofQ 2 * (ar * (ur + -ar + -(gr * d + -(gi * R.ofQ 0))) + ai * (ui + -ai + -(gr * R.ofQ 0 + gi * d))) +
        ((ur + -ar) * (ur + -ar) + (ui + -ai) * (ui + -ai))) :=
  RE.eqvQ [ur, ui, ar, ai, gr, gi, d]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
      (.neg (.mul (.mul (.const 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.var 6))))
    (e2 := .add (.mul (.const 2) (.add
        (.mul (.var 2) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.const 0)))))))
        (.mul (.var 3) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 6))))))))
      (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2))))
        (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))))) (by decide +kernel)

theorem nsq_step (U A g : C) (Δ : R) :
    R.Eqv (normSq U + -normSq A + -(R.ofQ 2 * (A.re * g.re + A.im * g.im) * Δ))
      (R.ofQ 2 * (A.re * (U + -A + -(g * ofR Δ)).re + A.im * (U + -A + -(g * ofR Δ)).im) + normSq (U + -A)) :=
  nsq_step_alg U.re U.im A.re A.im g.re g.im Δ

/-- `|⟨a, e⟩| ≤ B ‖e‖` for `‖a‖ ≤ B`. -/
theorem cderiv_re3 (v0 v1 : Q) (B : Nat) :
    Q.Eqv (((qn B) * (v0)) + ((qn B) * (v1))) ((qn B) * ((v0) + (v1))) := by pring

theorem dot_le_B {a e : C} {B : Nat} (ha : R.Le (n1 a) (R.ofQ (qn B))) :
    R.Le (R.abs (a.re * e.re + a.im * e.im)) (R.ofQ (qn B) * n1 e) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.abs_mul_le_of (Q.ofNat_nonneg B) (R.le_trans (abs_re_le a) ha))
    (R.abs_mul_le_of (Q.ofNat_nonneg B) (R.le_trans (abs_im_le a) ha)))
    (R.le_of_eqv (RE.eqv [R.abs e.re, R.abs e.im] (e1 := .add (.mul (.const (qn B)) (.var 0)) (.mul (.const (qn B)) (.var 1)))
      (e2 := .mul (.const (qn B)) (.add (.var 0) (.var 1))) fun v => cderiv_re3 (v 0) (v 1) B)))

theorem q_nsq_le (B B' k : Nat) :
    Q.Le (qn 2 * (qn B * invSucc (2 * B * (2 * k + 1 + 1))) +
        (invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn B')) (invSucc k) := by
  have h1 : Q.Le (qn 2 * (qn B * invSucc (2 * B * (2 * k + 1 + 1)))) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := 2 * B) (Nat.le_succ _))
    generalize (2 * k + 1 + 1) = m; pring
  have h2 : Q.Le ((invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn B'))
      (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := (B' + 1) * (B' + 1)) (Nat.le_succ _))
    generalize (2 * k + 1 + 1) = m; pring
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (Q.invSucc_double k))

/-- **`|γ|²` has the derivative `2 Re(γ̄ γ')` at the rational points.** -/
theorem cderiv_re4 (v0 : Q) (B' : Nat) :
    Q.Eqv (((invSucc 0) * (v0)) + ((qn B') * (v0))) ((invSucc 0 + qn B') * (v0)) := by pring

theorem normSq_derivIQ {γ γ' : R → C} {a b : Q} {ω : Nat → Nat} {B B' : Nat} (hd : HasDerivI γ γ' a b ω)
    (hB : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (n1 (γ (R.ofQ t))) (R.ofQ (qn B)))
    (hB' : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (n1 (γ' (R.ofQ t))) (R.ofQ (qn B'))) :
    R.HasDerivIQ (fun x => normSq (γ x)) (fun x => R.ofQ 2 * ((γ x).re * (γ' x).re + (γ x).im * (γ' x).im)) a b
      (fun k => ω (2 * B * (2 * k + 1 + 1)) + ω 0 + (B' + 1) * (B' + 1) * (2 * k + 1 + 1)) := by
  intro k t t' ha htt hb hsm
  dsimp only at hsm ⊢
  have ht : Q.Le t b := Q.le_trans htt hb
  have E1 := hd _ t t' ha htt hb (Q.le_trans hsm (Q.invSucc_anti (le3a _ _ _)))
  have E0 := hd 0 t t' ha htt hb (Q.le_trans hsm (Q.invSucc_anti (le3b _ _ _)))
  have hΔ := absΔ_le htt (Q.le_trans hsm (Q.invSucc_anti (le3c _ _ _)))
  have hAB := hB t ha ht
  have hgB := hB' t ha ht
  generalize γ (R.ofQ t') = U at E1 E0 ⊢
  generalize γ (R.ofQ t) = A at E1 E0 hAB ⊢
  generalize γ' (R.ofQ t) = g at E1 E0 hgB ⊢
  generalize R.ofQ t' + -R.ofQ t = Δ at E1 E0 hΔ ⊢
  -- `‖U − A‖ ≤ (1 + B') |Δ|`
  have hD : R.Le (n1 (U + -A)) (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (qn B') * R.abs Δ) := by
    have e : Eqv (U + -A) ((U + -A + -(g * ofR Δ)) + g * ofR Δ) :=
      CE.eqvQ [U, A, g, ofR Δ] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))
        (by decide +kernel) (by decide +kernel)
    refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (n1_add_le _ _) (R.add_le_add E0 ?_))
    exact R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hgB (n1_nonneg _))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR Δ))))
  have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
  have hc1 : Q.Le 0 (invSucc 0 + qn B') := Q.add_nonneg (Q.invSucc_nonneg 0) (Q.ofNat_nonneg B')
  have hY1 : R.Le (n1 (U + -A)) (R.ofQ ((invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)))) := by
    refine R.le_trans hD (R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
      (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (qn B')) (.var 0)))
      (e2 := .mul (.const (invSucc 0 + qn B')) (.var 0)) fun v => cderiv_re4 (v 0) B'))
      (R.le_trans (R.mul_le_mul_ofQ hc1 hΔ) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  have P1 : R.Le (R.abs (R.ofQ 2 * (A.re * (U + -A + -(g * ofR Δ)).re + A.im * (U + -A + -(g * ofR Δ)).im)))
      (R.ofQ 2 * (R.ofQ (qn B) * (R.ofQ (invSucc (2 * B * (2 * k + 1 + 1))) * R.abs Δ))) :=
    R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le h02))))
      (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B hAB) (R.mul_le_mul_ofQ (Q.ofNat_nonneg B) E1)))
  have P2 : R.Le (R.abs (normSq (U + -A)))
      (R.ofQ ((invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1))) *
        (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (qn B') * R.abs Δ)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg' (normSq_nn _))) (R.le_trans (normSq_le_norm_sq _)
      (rmul_le2 hY1 hD (R.ofQ_le (Q.mul_nonneg hc1 (Q.invSucc_nonneg _))) (n1_nonneg _)))
  refine R.le_of_eqv_of_le (R.abs_respects (nsq_step U A g Δ))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
    (e1 := .add (.mul (.const 2) (.mul (.const (qn B)) (.mul (.const (invSucc (2 * B * (2 * k + 1 + 1)))) (.var 0))))
      (.mul (.const ((invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (qn B')) (.var 0)))))
    (e2 := .mul (.const (qn 2 * (qn B * invSucc (2 * B * (2 * k + 1 + 1))) +
      (invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn B'))) (.var 0)) fun vv => by show Q.Eqv (((2) * ((qn B) * ((invSucc (2 * B * (2 * k + 1 + 1))) * (vv 0)))) + (((invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1))) * (((invSucc 0) * (vv 0)) + ((qn B') * (vv 0))))) ((qn 2 * (qn B * invSucc (2 * B * (2 * k + 1 + 1))) + (invSucc 0 + qn B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + qn B')) * (vv 0)); generalize vv 0 = v0; pring)) ?_
  exact R.mul_le_mul_right_r (R.ofQ_le (q_nsq_le B B' k)) (R.abs_nonneg _)

end C

end TDLean.PureReal
