/-
  TDLean.PureReal.CFdPoint -- **H102: finding a point where a sampled function is large, with no axioms at all** (the
  parts of `TDLean.Constructive.CxFdPoint`, `CxExpRemK`, `CxLogPoly`, `CxRootsUnity`, `CxPigeon`, `CxAvgReal` the RH
  chain uses): `Δⁿ` of `G(k) ≈ Σ aₘ(kη)ᵐ` isolates `n! aₙηⁿ` up to a geometric tail (`C.tail_term`, `C.tail_sum`), so
  `|ΔⁿG(0)| ≥ θηⁿ/2` (**`C.fd_main`**), and then a decidable search finds `k ≤ n` with `|G(k)| ≥ 1/(4Λ+4)`
  (**`C.fd_search`**, `C.fdIdx`); with the remainder of the exponential series
  `‖eʷ − Σ_{k≤K} wᵏ/k!‖ ≤ ‖w‖^{K+1}/(K+1)!·e^{‖w‖}` (**`C.exp_remKs`**) and small facts.
  Changed from the original: `1 ≤ 2ⁿ` and the cancellation of `2ⁿ` go through `C.one_le_pow'`, `C.qn_inv_pred`
  (`C.pow2_inv`, `C.cancel_pow2`); `C.inv_contra3` is a strict inequality between fractions; `C.fact_pos` is proved
  here.

  Guards: `TDLean/Audit/PureRealWave142.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiData

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Small facts -/

theorem lq_mul_eqv (a b : Nat) : R.Eqv (R.ofQ (qn a) * R.ofQ (qn b)) (R.ofQ (qn (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (qn a)) (.const (qn b))) (e2 := .const (qn (a * b))) fun _ =>
    show Q.Eqv (qn a * qn b) (qn (a * b)) by pring

theorem mq_le_of {a b : Nat} (h : a ≤ b) : Q.Le (qn a) (qn b) := Q.ofZ_le (Z.ofNat_le h)

theorem mq_cast_le {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (qn a)) (R.ofQ (qn b)) := R.ofQ_le (mq_le_of h)

theorem ru_conjmul (A z : C) : Eqv (conj (A * z)) (conj A * conj z) := conj_mul A z

theorem esum_zero_of {f : Nat → C} {M : Nat} (h : ∀ j, j < M → Eqv (f j) (ofR (R.ofQ 0))) :
    Eqv (esum f M) (ofR (R.ofQ 0)) :=
  eqv_trans (esum_respects' h) (esum_zero (fun _ _ => eqv_refl _) M (Nat.le_refl _))

theorem abs_seq_le (x : R) (N : Nat) : R.Le (R.abs (R.ofQ (x.seq N) + -x)) (R.ofQ (invSucc N)) :=
  R.le_of_eqv_of_le (R.abs_sub_comm' x (R.ofQ (x.seq N))) (R.abs_sub_seq x N)

theorem fact_pos : ∀ n, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (Nat.le_add_left 1 n) (fact_pos n)

/-! ## The remainder of the exponential series (`CxExpRemK`) -/

def sub_top_algL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))

theorem sub_top_alg (S t : C) : Eqv ((S + t) + -S) t := by
  have e : Eqv (sub_top_algL.toC [S, t]) ((CE.var 1).toC [S, t]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `1/(a+b)! ≤ 1/(a! b!)`. -/
theorem tm_add_le (a : Nat) : ∀ b, Q.Le (tm (qn 1) (a + b)) (tm (qn 1) a * tm (qn 1) b)
  | 0 => Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (tm (qn 1) a) (tm (qn 1) a * 1) by generalize tm (qn 1) a = T; pring)
  | b + 1 => by
    have ih := tm_add_le a b
    have h0 := tm_nonneg 1 (a + b)
    have hm : Q.Le 0 (qn 1) := Q.ofNat_nonneg _
    show Q.Le (tm (qn 1) (a + b) * qn 1 * invSucc (a + b)) (tm (qn 1) a * (tm (qn 1) b * qn 1 * invSucc b))
    refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg h0 hm) (Q.mul_le_mul h0 ih hm (Q.le_refl _)) (Q.invSucc_nonneg _)
      (Q.invSucc_anti (Nat.le_add_left b a))) (Q.le_of_le_of_eqv (Q.le_refl _) ?_)
    show Q.Eqv (tm (qn 1) a * tm (qn 1) b * qn 1 * invSucc b) (tm (qn 1) a * (tm (qn 1) b * qn 1 * invSucc b))
    generalize tm (qn 1) a = A; generalize tm (qn 1) b = B; pring

theorem rem_alg0 (T u : Q) : Q.Eqv (T * u) (T * (u * (1 * 1))) := by pring

theorem rem_alg1 (A B x y z : Q) : Q.Eqv (A * (x * y) + A * B * (x * z)) (A * (x * (y + B * z))) := by pring

/-- `‖S_{N+K+1}(w) − S_K(w)‖ ≤ ‖w‖^{K+1}/(K+1)! · Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_remKs (w : C) (K : Nat) : ∀ N,
    R.Le (n1 (psumN ecoef w (N + (K + 1)) + -psumN ecoef w K))
      (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (n1 w) (K + 1) * R.esum (n1 w) N))
  | 0 => by
    rw [Nat.zero_add]
    refine R.le_of_eqv_of_le (n1_respects (sub_top_alg _ _)) (R.le_trans (n1_eterm_le w (K + 1)) (R.le_of_eqv ?_))
    show R.Eqv _ (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (n1 w) (K + 1) * (R.ofQ (tm (qn 1) 0) * R.ofQ 1)))
    exact RE.eqv [R.pw (n1 w) (K + 1)] (e1 := .mul (.const (tm (qn 1) (K + 1))) (.var 0))
      (e2 := .mul (.const (tm (qn 1) (K + 1))) (.mul (.var 0) (.mul (.const (tm (qn 1) 0)) (.const 1)))) fun v =>
        rem_alg0 (tm (qn 1) (K + 1)) (v 0)
  | N + 1 => by
    have hx := n1_nonneg w
    have ih := psumN_remKs w K N
    rw [show N + 1 + (K + 1) = N + (K + 1) + 1 by nring]
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add ih (n1_eterm_le w (N + (K + 1) + 1))) ?_))
    have hpa := R.pw_add (n1 w) (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 by nring] at hpa
    have htm := tm_add_le (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 by nring] at htm
    show R.Le _ (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (n1 w) (K + 1) *
      (R.esum (n1 w) N + R.ofQ (tm (qn 1) (N + 1)) * R.pw (n1 w) (N + 1))))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le htm)
      (R.pw_nonneg hx _)) (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (tm_nonneg 1 _) (tm_nonneg 1 _))) (R.le_of_eqv hpa))))
      (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (n1 w) (K + 1), R.esum (n1 w) N, R.pw (n1 w) (N + 1)]
      (e1 := .add (.mul (.const (tm (qn 1) (K + 1))) (.mul (.var 0) (.var 1)))
        (.mul (.const (tm (qn 1) (K + 1) * tm (qn 1) (N + 1))) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.const (tm (qn 1) (K + 1))) (.mul (.var 0) (.add (.var 1) (.mul (.const (tm (qn 1) (N + 1))) (.var 2)))))
      fun v => rem_alg1 _ _ (v 0) (v 1) (v 2)

theorem rem_alg2 (k : Nat) (u : Q) : Q.Eqv (invSucc k + invSucc k + u) (u + qn 2 * invSucc k) := by pring

/-- **`‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1}/(K+1)! · e^{‖w‖}`.** -/
theorem exp_remKs (w : C) (K : Nat) :
    R.Le (n1 (cexp w + -psumN ecoef w K)) (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (n1 w) (K + 1) * R.exp (n1 w))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + (K + 1)) (Nat.le_add_right _ _)
  have hr := psumN_remKs w K (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (n1_nonneg w) (psumμ 1 (cxM w) k)
  have hp := R.mul_nonneg (R.ofQ_le (tm_nonneg 1 (K + 1))) (R.pw_nonneg (n1_nonneg w) (K + 1))
  have hE : Eqv (cexp w) (psum ecoef 1 ecoef_exp w) := exp_eqv_expS w
  generalize R.ofQ (tm (qn 1) (K + 1)) = T at hr hp ⊢
  generalize R.pw (n1 w) (K + 1) = P at hr hp ⊢
  generalize R.esum (n1 w) (psumμ 1 (cxM w) k) = Es at hr hle
  generalize R.exp (n1 w) = X at hle ⊢
  generalize psumN ecoef w (psumμ 1 (cxM w) k + (K + 1)) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  generalize psumN ecoef w K = S0 at hr ⊢
  have assoc : ∀ a b c : R, R.Eqv (a * (b * c)) (a * b * c) := fun a b c =>
    RE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2)) (v 0 * v 1 * v 2)
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
  have h2 : R.Le (n1 (S + -S0)) (T * (P * X)) :=
    R.le_trans hr (R.le_trans (R.le_of_eqv (assoc T P Es)) (R.le_trans (R.mul_le_mul_left hp hle)
      (R.le_of_eqv (R.eqv_symm (assoc T P X)))))
  have h1 : R.Le (n1 (-(S + -E))) (R.ofQ (invSucc k + invSucc k)) := R.le_of_eqv_of_le (n1_neg _) e
  have h3 : R.Le (n1 (cexp w + -S0)) (R.ofQ (invSucc k + invSucc k) + T * (P * X)) :=
    R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects hE (eqv_refl _)) (er3_lim_alg E S S0)))
      (R.le_trans (n1_add_le _ _) (R.add_le_add h1 h2))
  exact R.le_trans h3 (R.le_of_eqv (RE.eqv [T * (P * X)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (qn 2 * invSucc k))) fun v => rem_alg2 k (v 0)))

/-! ## A geometric tail (`CxFdPoint`) -/

theorem two_mul_half {y x : Q} (hy : Q.Le 0 y) (hx : Q.Le x (invSucc 1)) : Q.Le (qn 2 * (y * x)) y :=
  Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg 2) (Q.mul_le_mul_left' hy hx))
    (Q.le_of_eqv (show Q.Eqv (qn 2 * (y * invSucc 1)) y by pring))

theorem pow_kη_alg (k : Nat) (η a : C) (m : Nat) :
    Eqv (pow (kN k * η) m * a) ((a * pow η m) * pwk m k) :=
  eqv_trans (mul_respects (pow_mul _ _ m) (eqv_refl _)) (eqv_trans (mul_comm' _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) (eqv_symm (mul_assoc _ _ _))))

theorem norm_kN_le {k n : Nat} (h : k ≤ n) : R.Le (n1 (kN k)) (R.ofQ (qn n)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))
    (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h)))

theorem le_of_zero_add {k n : Nat} (h : k ≤ 0 + n) : k ≤ n := by rw [Nat.zero_add] at h; exact h

theorem tail_alg (A P n2 : Q) (p q : Q) : Q.Eqv (A * p * (n2 * q)) (A * n2 * (q * p)) := by pring

/-- A tail term: `|aₘ ηᵐ Δⁿ(kᵐ)(0)| ≤ A 2ⁿ (n|η|)ᵐ`. -/
theorem tail_term {a : Nat → C} {η : C} {A : Nat} {ηn : Q} (hη0 : Q.Le 0 ηn)
    (ha : ∀ m, R.Le (n1 (a m)) (R.ofQ (qn A))) (hη : R.Le (n1 η) (R.ofQ ηn)) (n m : Nat) :
    R.Le (n1 ((a m * pow η m) * fdn n (pwk m) 0)) (R.ofQ (qn A * qn (2 ^ n) * qpw (qn n * ηn) m)) := by
  have h1 : R.Le (n1 (a m * pow η m)) (R.ofQ (qn A) * R.ofQ (qpw ηn m)) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (ha m) (n1_nonneg _))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (pow_le_qpw hη0 hη m)))
  have h2 : R.Le (n1 (fdn n (pwk m) 0)) (R.ofQ (qn (2 ^ n)) * R.ofQ (qpw (qn n) m)) :=
    fdn_bd (pwk m) n 0 fun k _ hk => pow_le_qpw (Q.ofNat_nonneg _) (norm_kN_le (le_of_zero_add hk)) m
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r h1 (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (qpw_nonneg' hη0 m))) h2)
      (R.le_of_eqv ?_)))
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.mul (.const (qn A)) (.const (qpw ηn m)))
    (.mul (.const (qn (2 ^ n))) (.const (qpw (qn n) m))))
    (e2 := .const (qn A * qn (2 ^ n) * (qpw (qn n) m * qpw ηn m))) fun _ =>
      tail_alg (qn A) 0 (qn (2 ^ n)) (qpw ηn m) (qpw (qn n) m)) (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl' _)
        (Q.eqv_symm' (qpw_mul _ _ m))))

theorem tlsum_alg (C' y z : Q) : Q.Eqv (z + C' * y + C' * y) (z + C' * (qn 2 * y)) := by pring

/-- A geometric tail of complex terms: `|Σ_{t<r} g(t)| + 2C xᶜ⁺ʳ ≤ 2C xᶜ` when `|g(t)| ≤ C x^{c+t}`. -/
theorem tail_sum {g : Nat → C} {C' x : Q} (hC : Q.Le 0 C') (h0 : Q.Le 0 x) (h1 : Q.Le x (invSucc 1)) (c : Nat)
    (hg : ∀ t, R.Le (n1 (g t)) (R.ofQ (C' * qpw x (c + t)))) : ∀ r,
    R.Le (n1 (esum g r) + R.ofQ (C' * (qn 2 * qpw x (c + r)))) (R.ofQ (C' * (qn 2 * qpw x c)))
  | 0 => R.le_trans (R.add_le_add n1_zero_le' (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const (C' * (qn 2 * qpw x c)))) (e2 := .const (C' * (qn 2 * qpw x c))) fun _ =>
        show Q.Eqv (0 + C' * (qn 2 * qpw x c)) (C' * (qn 2 * qpw x c)) by generalize qpw x c = y; pring))
  | r + 1 => by
    have ih := tail_sum hC h0 h1 c hg r
    have hy := qpw_nonneg' h0 (c + r)
    have hs : Q.Le (C' * (qn 2 * (qpw x (c + r) * x))) (C' * qpw x (c + r)) := Q.mul_le_mul_left' hC (two_mul_half hy h1)
    refine R.le_trans ?_ ih
    refine R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (hg r))) (R.ofQ_le hs))
      (R.le_of_eqv ?_)
    exact RE.eqv [n1 (esum g r)] (e1 := .add (.add (.var 0) (.const (C' * qpw x (c + r)))) (.const (C' * qpw x (c + r))))
      (e2 := .add (.var 0) (.const (C' * (qn 2 * qpw x (c + r))))) fun v => tlsum_alg C' (qpw x (c + r)) (v 0)

def split4_algL : CE := .add (.var 1) (.neg (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)))
def split4_algR : CE := .neg (.add (.add (.var 0) (.var 2)) (.var 3))

theorem split4_alg (E0 fn T Er : C) : Eqv (fn + -(((E0 + fn) + T) + Er)) (-((E0 + T) + Er)) := by
  have e : Eqv (split4_algL.toC [E0, fn, T, Er]) (split4_algR.toC [E0, fn, T, Er]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def split_rep_algR : CE := .add (.var 1) (.add (.var 0) (.neg (.var 1)))

theorem split_rep_alg (G P : C) : Eqv G (P + (G + -P)) := by
  have e : Eqv ((CE.var 0).toC [G, P]) (split_rep_algR.toC [G, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem fd_alg1 (M : Q) : Q.Eqv M (1 * M) := by pring

theorem fd_alg2 (M3 : Q) : Q.Eqv (0 + M3 + M3) (M3 + M3) := by pring

theorem fd_alg3 (M : Q) : Q.Eqv (M * invSucc 1) (M + -(M * invSucc 3 + M * invSucc 3)) := by pring

/-- **`Δⁿ` isolates the `n`-th coefficient**: `|ΔⁿG(0)| ≥ θ ηⁿ/2` under explicit smallness of the
tail and of the approximation error. -/
theorem fd_main {G : Nat → C} {a : Nat → C} {η : C} {n r A Θ : Nat} {ηn ε : Q} (hη0 : Q.Le 0 ηn)
    (ha : ∀ m, R.Le (n1 (a m)) (R.ofQ (qn A))) (han : R.Le (R.ofQ (invSucc Θ)) (n1 (a n)))
    (hη : R.Le (n1 η) (R.ofQ ηn)) (hηlo : R.Le (n1 (a n) * R.ofQ (qpw ηn n)) (n1 (a n * pow η n)))
    (hrep : ∀ k, k ≤ n → R.Le (n1 (G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))) (R.ofQ ε))
    (hx : Q.Le (qn n * ηn) (invSucc 1))
    (hT : Q.Le (qn A * qn (2 ^ n) * (qn 2 * qpw (qn n * ηn) (n + 1))) (invSucc Θ * qpw ηn n * invSucc 3))
    (hE : Q.Le (qn (2 ^ n) * ε) (invSucc Θ * qpw ηn n * invSucc 3)) :
    R.Le (R.ofQ (invSucc Θ * qpw ηn n * invSucc 1)) (n1 (fdn n G 0)) := by
  -- the pieces
  have e1 := fdn_congr n (fun k => split_rep_alg (G k) (esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))) 0
  have e2 := fdn_add n (fun k => esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))
    (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0
  have e3 : Eqv (fdn n (fun k => esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0)
      (esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) (n + 1 + r)) :=
    eqv_trans (fdn_congr n (fun k => esum_respects' (fun m _ => pow_kη_alg k η (a m) m)) 0)
      (eqv_trans (fdn_esum n (fun m k => (a m * pow η m) * pwk m k) 0 (n + 1 + r))
        (esum_respects' fun m _ => fdn_cmul n _ _ 0))
  have e4 := esum_add (fun m => (a m * pow η m) * fdn n (pwk m) 0) (n + 1) r
  have e5 : Eqv (esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) n) (ofR (R.ofQ 0)) :=
    esum_zero_of fun j hj => eqv_trans (mul_respects (eqv_refl _) (fdn_pow_low hj 0)) (mul_zero_eqv _)
  -- the main term
  have hfn : R.Le (R.ofQ (invSucc Θ * qpw ηn n)) (n1 ((a n * pow η n) * fdn n (pwk n) 0)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (n1_respects (eqv_trans (mul_respects (eqv_refl (a n * pow η n))
      (fdn_pow_top n 0)) (mul_comm' _ _)))))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (n1_ofR_mul_eqv _ _)))
    have hfact : R.Le (R.ofQ 1) (R.abs (R.ofQ (qn (fact n)))) :=
      R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (fact_pos n)))) (R.le_abs_self' _)
    have hlo := R.le_trans (R.mul_le_mul_right_r han (R.ofQ_le (qpw_nonneg' hη0 n))) hηlo
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc Θ * qpw ηn n))
      (e2 := .mul (.const 1) (.mul (.const (invSucc Θ)) (.const (qpw ηn n)))) fun _ => fd_alg1 _))
      (R.le_trans (R.mul_le_mul_right_r hfact (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.ofQ_le (qpw_nonneg' hη0 n))))
        (R.mul_le_mul_left (R.abs_nonneg _) hlo))
  -- the tail
  have hx0 : Q.Le 0 (qn n * ηn) := Q.mul_nonneg (Q.ofNat_nonneg _) hη0
  have hT' := tail_sum (g := fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0)
    (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)) hx0 hx (n + 1)
    (fun t => tail_term hη0 ha hη n (n + 1 + t)) r
  have hTail : R.Le (n1 (esum (fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0) r))
      (R.ofQ (qn A * qn (2 ^ n) * (qn 2 * qpw (qn n * ηn) (n + 1)))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (add_zero_sid _))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))
        (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hx0 _)))))) hT'
  -- the approximation error
  have hEr : R.Le (n1 (fdn n (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0))
      (R.ofQ (qn (2 ^ n)) * R.ofQ ε) := fdn_bd _ n 0 fun k _ hk => hrep k (le_of_zero_add hk)
  -- assemble
  have hS : Eqv (fdn n G 0) (((esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) n +
      (a n * pow η n) * fdn n (pwk n) 0) +
      esum (fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0) r) +
      fdn n (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0) :=
    eqv_trans e1 (eqv_trans e2 (add_respects (eqv_trans e3 e4) (eqv_refl _)))
  have hsplit := norm_split_le ((a n * pow η n) * fdn n (pwk n) 0) (fdn n G 0)
  have hdiff := R.le_of_eqv (n1_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects hS))
    (split4_alg _ _ _ _)))
  have hE0 := R.le_of_eqv_of_le (n1_respects e5) n1_zero_le'
  have hrest := R.le_trans hdiff (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_add_le _ _)
    (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add hE0 hTail)) hEr)))
  have key := R.le_trans hfn (R.le_trans hsplit (R.add_le_add (R.le_refl _) hrest))
  have hc : R.Le (R.ofQ 0 + R.ofQ (qn A * qn (2 ^ n) * (qn 2 * qpw (qn n * ηn) (n + 1))) + R.ofQ (qn (2 ^ n)) * R.ofQ ε)
      (R.ofQ (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3)) :=
    R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le hT)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn (2 ^ n))) (.const ε)) (e2 := .const (qn (2 ^ n) * ε)) fun _ => Q.eqv_refl' _))
      (R.ofQ_le hE))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const 0) (.const (invSucc Θ * qpw ηn n * invSucc 3))) (.const (invSucc Θ * qpw ηn n * invSucc 3)))
        (e2 := .const (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3)) fun _ => fd_alg2 _))
  have key2 := le_sub_of (R.le_trans key (R.add_le_add (R.le_refl _) hc))
  refine R.le_trans (R.le_of_eqv ?_) key2
  exact RE.eqv [] (e1 := .const (invSucc Θ * qpw ηn n * invSucc 1))
    (e2 := .add (.const (invSucc Θ * qpw ηn n)) (.neg (.const (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3))))
    fun _ => fd_alg3 _

/-! ## Finding the point -/

/-- The index found: the first `k ≤ n` whose approximate `|G(k)|` is at least `2e`, `e = 1/(4Λ+4)`. -/
def fdIdx (G : Nat → C) (n Λ : Nat) : Nat :=
  firstIdx (fun k => decide (Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((n1 (G k)).seq (4 * Λ + 3)))) n

theorem inv3_lt (Λ : Nat) : Q.Lt (Q.frac 3 (4 * Λ + 3)) (invSucc Λ) := by
  show Z.Lt (3 * Z.ofNat (Λ + 1)) (1 * Z.ofNat (4 * Λ + 3 + 1))
  exact Z.lt_of_sum (A := 0) (B := Z.ofNat (Λ + 1)) (Z.ofNat_succ_pos Λ) (by pring)

theorem inv_contra3 (Λ : Nat) : ¬ Q.Le (invSucc Λ) (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) :=
  fun h => Q.not_lt_of_le (Q.le_trans h (Q.le_of_eqv (show Q.Eqv (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) +
    invSucc (4 * Λ + 3)) (Q.frac 3 (4 * Λ + 3)) by pring))) (inv3_lt Λ)

theorem pow2_inv (n : Nat) : Q.Eqv (invSucc (2 ^ n - 1) * qn (2 ^ n)) 1 :=
  qn_inv_pred (one_le_pow' (Nat.le_add_left 1 1) n)

/-- Cancel `2ⁿ` on both sides. -/
theorem cancel_pow2 {a b : Q} (n : Nat) (h : Q.Le (qn (2 ^ n) * a) (qn (2 ^ n) * b)) : Q.Le a b := by
  have h1 := Q.mul_le_mul_left' (Q.invSucc_nonneg (2 ^ n - 1)) h
  have e : ∀ c : Q, Q.Eqv (invSucc (2 ^ n - 1) * (qn (2 ^ n) * c)) c := fun c =>
    Q.eqv_trans' (Q.eqv_symm' (Q.mul_assoc _ _ _)) (Q.eqv_trans' (Q.mul_respects (pow2_inv n) (Q.eqv_refl' c)) (Q.one_mul c))
  exact Q.le_of_eqv_of_le (e a) (Q.le_of_le_of_eqv h1 (e b))

theorem fd_alg4 (x : Q) : Q.Eqv x (x + x + -x) := by pring

/-- **`|ΔⁿG(0)| ≥ 2ⁿ/(Λ+1)` ⇒ the search finds `k ≤ n` with `|G(k)| ≥ 1/(4Λ+4)`.** -/
theorem fd_search {G : Nat → C} {n Λ : Nat}
    (hS : R.Le (R.ofQ (qn (2 ^ n)) * R.ofQ (invSucc Λ)) (n1 (fdn n G 0))) :
    fdIdx G n Λ ≤ n ∧ R.Le (R.ofQ (invSucc (4 * Λ + 3))) (n1 (G (fdIdx G n Λ))) := by
  refine ⟨firstIdx_le _ n, ?_⟩
  have hsp := firstIdx_spec (fun k => decide (Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))
    ((n1 (G k)).seq (4 * Λ + 3)))) n (ex_of_not_all _ n fun hall => ?_)
  · have hq : Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((n1 (G (fdIdx G n Λ))).seq (4 * Λ + 3)) :=
      of_decide_eq_true hsp
    refine R.le_trans ?_ (hi_of_abs (R.abs_sub_seq (n1 (G (fdIdx G n Λ))) (4 * Λ + 3)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * Λ + 3)))
      (e2 := .add (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))) (.neg (.const (invSucc (4 * Λ + 3)))))
      fun _ => fd_alg4 _)) (R.add_le_add (R.ofQ_le hq) (R.le_refl _))
  · have hsmall : ∀ k, 0 ≤ k → k ≤ 0 + n → R.Le (n1 (G k))
        (R.ofQ (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))) := fun k _ hk => by
      have hnq : ¬ Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((n1 (G k)).seq (4 * Λ + 3)) :=
        of_decide_eq_false (hall k (le_of_zero_add hk))
      exact R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq (n1 (G k)) (4 * Λ + 3))))
        (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le hnq))) (R.le_refl _))
          (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)))
            (.const (invSucc (4 * Λ + 3)))) (e2 := .const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)))
            fun _ => Q.eqv_refl' _)))
    have hb := R.le_trans hS (fdn_bd G n 0 hsmall)
    refine inv_contra3 Λ (cancel_pow2 n (R.le_of_ofQ_le ?_))
    exact R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE _ _)) (R.le_of_le_of_eqv hb (R.ofQ_mulE _ _))

end C

end TDLean.PureReal
