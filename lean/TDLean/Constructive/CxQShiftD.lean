/-
  TDLean.Constructive.CxQShiftD -- **W1115: the line part of the a-side, `Σ c_k a_k − Φ(s) = ∫ G·D_n`**
  (move 16, option B, step 2, T6 of route T, part 3).

  With `r = 3 − s`, `A = 3 − iz_t`, `B = 3 + iz_t`, `I = A − r = s − iz_t`, `J = B − r = s + iz_t`:
  * powers: **`Cx.qv_norm_pow`**: `normSq x ≤ θ²` ⇒ `‖xⁿ‖ ≤ 2θⁿ` (real power `R.pw`), `Cx.qv_ratio`
    (`‖r‖ ≤ 41/16`, `normSq a ≤ 1/9` ⇒ `normSq (r a) ≤ (41/44)²`);
  * the geometric identity **`Cx.qv_geo`**: `(A − r)·Σ_{k≤n} rᵏ A^{−k−1} + (r/A)^{n+1} = 1`;
  * the kernel `K_s(z_t) = ½(1/I + 1/J)` (`Cx.qvK`, by `kern` with `|Re I| ≥ 1/4` for `Re s ≤ 3/4`) and the closed
    remainder `D_n = −½(I^{−1}(r/A)^{n+1} + J^{−1}(r/B)^{n+1})` (`Cx.qvD`): **`Cx.qv_pt`**:
    `Σ_{k≤n} c_k P_k(z_t) − K_s(z_t) = D_n(t)`;
  * line integrals: `Φ(s) = ∫ G K_s` (`Cx.qvPhi`), **`Cx.qv_sum_lint`**: `∫ G·Σ c_k P_k = Σ c_k a_k`, and
    **`Cx.qv_line`**: `‖Σ_{k≤n} c_k a_k − Φ(s) − ∫_{−2}^{2} G D_n‖ ≤ 4·2·16K·θ^{n+1}` (tails `|t| ≥ 2`, where
    `|A|, |B| ≥ 3`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftG
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Powers -/

/-- `θ = 41/44`. -/
abbrev qvθ : Q := mq 41 * invSucc 43

theorem qvθ_nonneg : Q.Le 0 qvθ := by decide

theorem qvθ_le1 : Q.Le qvθ 1 := by decide

/-- `normSq x ≤ θ²` ⇒ `normSq (xⁿ) ≤ (θⁿ)²`. -/
theorem qv_nsq_pow {x : Cx} {θ : Q} (hθ : Q.Le 0 θ) (h : R.Le (normSq x) (R.ofQ θ * R.ofQ θ)) :
    ∀ n, R.Le (normSq (qmpw x n)) (R.pw (R.ofQ θ) n * R.pw (R.ofQ θ) n)
  | 0 => by
    show R.Le (normSq (ofR (R.ofQ 1))) (R.ofQ 1 * R.ofQ 1)
    exact R.le_of_eqv (R.eqv_trans qz_nsq_one (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun v => by simp only [RE.ev]; decide))
  | n + 1 => by
    show R.Le (normSq (qmpw x n * x)) ((R.pw (R.ofQ θ) n * R.ofQ θ) * (R.pw (R.ofQ θ) n * R.ofQ θ))
    have hP := R.pw_nonneg (R.ofQ_le hθ) n
    refine R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (rmul_le2 (qv_nsq_pow hθ h n) h
      (R.mul_nonneg hP hP) (normSq_nn x)) (R.le_of_eqv ?_))
    generalize R.pw (R.ofQ θ) n = P
    exact RE.eqv [P, R.ofQ θ] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qrc

/-- **`normSq x ≤ θ²` ⇒ `‖xⁿ‖ ≤ 2θⁿ`.** -/
theorem qv_norm_pow {x : Cx} {θ : Q} (hθ : Q.Le 0 θ) (h : R.Le (normSq x) (R.ofQ θ * R.ofQ θ)) (n : Nat) :
    R.Le (norm (qmpw x n)) (R.ofQ (mq 2) * R.pw (R.ofQ θ) n) := by
  have hP := R.pw_nonneg (R.ofQ_le hθ) n
  refine le_of_sq_le_nn (R.mul_nonneg (R.ofQ_le (by decide)) hP) (norm_nonneg _) ?_
  refine R.le_trans (norm_sq_le_two _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide))
    (qv_nsq_pow hθ h n)) ?_)
  generalize R.pw (R.ofQ θ) n = P at hP ⊢
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq 2) (mq 4) by decide)) (R.mul_nonneg hP hP))
    (R.le_of_eqv ?_)
  exact RE.eqv [P] (e1 := .mul (.const (mq 4)) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
      push_cast; iring

/-- `‖r‖ ≤ 41/16`, `normSq a ≤ 1/9` ⇒ `normSq (r a) ≤ (41/44)²`. -/
theorem qv_ratio {r a : Cx} (hr : R.Le (norm r) (R.ofQ (mq 41 * invSucc 15)))
    (ha : R.Le (normSq a) (R.ofQ (invSucc 8))) : R.Le (normSq (r * a)) (R.ofQ qvθ * R.ofQ qvθ) := by
  refine R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (rmul_le2 (normSq_le_of_norm hr) ha
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide))) (normSq_nn a)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq 41 * invSucc 15)) (.const (mq 41 * invSucc 15)))
    (.const (invSucc 8))) (e2 := .const ((mq 41 * invSucc 15) * (mq 41 * invSucc 15) * invSucc 8))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (qvθ * qvθ)) (e2 := .mul (.const qvθ) (.const qvθ)) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _)))

/-- `‖x^{n}‖ ≤ 2θⁿ` for `x = r·kern(A)`, `normSq A ≥ 9`, `‖A‖ ≥ 1`. -/
theorem qv_pw_bd {r A : Cx} (hr : R.Le (norm r) (R.ofQ (mq 41 * invSucc 15)))
    (lA : R.Le (R.ofQ (invSucc 0)) (norm A)) (h9 : R.Le (R.ofQ (mq 9)) (normSq A)) (n : Nat) :
    R.Le (norm (qmpw (r * kern 0 0 (3 + 1) A) n)) (R.ofQ (mq 2) * R.pw (R.ofQ qvθ) n) :=
  qv_norm_pow qvθ_nonneg (qv_ratio hr (qz_nsq9 (qz_kinv lA) h9)) n

/-! ## The geometric identity -/

theorem qv_pow_eq (z : Cx) : ∀ k, Eqv (pow z k) (qmpw z k)
  | 0 => eqv_refl _
  | k + 1 => mul_respects (qv_pow_eq z k) (eqv_refl _)

/-- **`(A − r)·Σ_{k≤n} rᵏ A^{−k−1} + (r/A)^{n+1} = 1`** (`A·iA = 1`). -/
theorem qv_geo (A iA r : Cx) (hA : Eqv (A * iA) (ofR (R.ofQ 1))) : ∀ n,
    Eqv ((A + -r) * dsum (fun k => pow r k * qmpw iA (k + 1)) n + qmpw (r * iA) (n + 1)) (ofR (R.ofQ 1))
  | 0 => by
    show Eqv ((A + -r) * (ofR (R.ofQ 1) * (ofR (R.ofQ 1) * iA)) + ofR (R.ofQ 1) * (r * iA)) _
    refine eqv_trans (CE.eqv [A, iA, r]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.mul (.const 1) (.mul (.const 1) (.var 1))))
        (.mul (.const 1) (.mul (.var 2) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)) hA
  | n + 1 => by
    have ih := qv_geo A iA r hA n
    have e : Eqv (pow r (n + 1) * qmpw iA (n + 1)) (qmpw (r * iA) (n + 1)) :=
      eqv_trans (mul_respects (qv_pow_eq r (n + 1)) (eqv_refl _)) (qz_pw_mul r iA (n + 1))
    show Eqv ((A + -r) * (dsum (fun k => pow r k * qmpw iA (k + 1)) n + pow r (n + 1) * (qmpw iA (n + 1) * iA)) +
      qmpw (r * iA) (n + 1) * (r * iA)) _
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_symm e) (eqv_refl _))) ?_
    refine eqv_trans (CE.eqv [A, iA, r, dsum (fun k => pow r k * qmpw iA (k + 1)) n, pow r (n + 1), qmpw iA (n + 1)]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 3) (.mul (.var 4) (.mul (.var 5) (.var 1)))))
        (.mul (.mul (.var 4) (.var 5)) (.mul (.var 2) (.var 1))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 3)) (.mul (.mul (.var 4) (.var 5)) (.mul (.var 0) (.var 1))))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects e hA) (mul_one_eqv _))) ih

/-- `I·iI = 1`, `I·S + P = 1` ⇒ `S = iI − iI·P`. -/
theorem qv_solve {I iI S P : Cx} (h1 : Eqv (I * iI) (ofR (R.ofQ 1))) (g : Eqv (I * S + P) (ofR (R.ofQ 1))) :
    Eqv S (iI + -(iI * P)) := by
  refine eqv_trans (eqv_symm (mul_one_eqv S)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h1)) ?_)
  refine eqv_trans (CE.eqv [I, iI, S, P] (e1 := .mul (.var 2) (.mul (.var 0) (.var 1)))
    (e2 := .add (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.var 3))) (.neg (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact add_respects (eqv_trans (mul_respects (eqv_refl _) g) (mul_one_eqv _)) (eqv_refl _)

theorem qv_alg (SA SB iI iJ PA PB : Cx) (hA : Eqv SA (iI + -(iI * PA))) (hB : Eqv SB (iJ + -(iJ * PB))) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (SA + SB) + -(ofR (R.ofQ (invSucc 1)) * (iI + iJ)))
      (ofR (R.ofQ (-invSucc 1)) * (iI * PA + iJ * PB)) := by
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects hA hB)) (eqv_refl _)) ?_
  exact CE.eqv [iI, iJ, PA, PB]
    (e1 := .add (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.var 0) (.var 2))))
      (.add (.var 1) (.neg (.mul (.var 1) (.var 3)))))) (.neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))))
    (e2 := .mul (.const (-invSucc 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

/-! ## The kernel on the line and the closed remainder -/

/-- `I = s − iz_t = (3 − iz_t) − (3 − s)`. -/
abbrev qvI (s : Cx) (t : R) : Cx := qmA (qsZ t) + -qxr s

/-- `J = s + iz_t = (3 + iz_t) − (3 − s)`. -/
abbrev qvJ (s : Cx) (t : R) : Cx := qmB (qsZ t) + -qxr s

/-- **`K_s(z_t) = ½(1/(s − iz_t) + 1/(s + iz_t))`.** -/
abbrev qvK (s : Cx) (t : R) : Cx :=
  ofR (R.ofQ (invSucc 1)) * (kern 0 0 (15 + 1) (qvI s t) + kern 0 0 (15 + 1) (qvJ s t))

/-- **`D_n(t) = −½(I^{−1}(r/A)^{n+1} + J^{−1}(r/B)^{n+1})`.** -/
abbrev qvD (s : Cx) (n : Nat) (t : R) : Cx :=
  ofR (R.ofQ (-invSucc 1)) * (kern 0 0 (15 + 1) (qvI s t) * qmpw (qxr s * kern 0 0 (3 + 1) (qmA (qsZ t))) (n + 1) +
    kern 0 0 (15 + 1) (qvJ s t) * qmpw (qxr s * kern 0 0 (3 + 1) (qmB (qsZ t))) (n + 1))

theorem qv_zim (t : R) : R.Eqv (qsZ t).im (R.ofQ (-1)) :=
  RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
    (.const (invSucc 1))) (e2 := .const (-1)) fun v => by qrc

theorem qv_reI (s : Cx) (t : R) : R.Eqv (qvI s t).re (s.re + R.ofQ (-1)) :=
  R.eqv_trans (RE.eqv [(qsZ t).re, (qsZ t).im, s.re]
    (e1 := .add (.add (.const 3) (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))))
      (.neg (.add (.const 3) (.neg (.var 2)))))
    (e2 := .add (.var 2) (.var 1)) fun v => by qrc) (R.add_respects (R.eqv_refl _) (qv_zim t))

theorem qv_reJ (s : Cx) (t : R) : R.Eqv (qvJ s t).re (s.re + R.ofQ 1) :=
  R.eqv_trans (RE.eqv [(qsZ t).re, (qsZ t).im, s.re]
    (e1 := .add (.add (.const 3) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))
      (.neg (.add (.const 3) (.neg (.var 2)))))
    (e2 := .add (.var 2) (.neg (.var 1))) fun v => by qrc)
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (qv_zim t)))
      (RE.eqv [s.re] (e1 := .add (.var 0) (.neg (.const (-1)))) (e2 := .add (.var 0) (.const 1)) fun v => by qrc))

/-- `‖s − iz_t‖ ≥ 1/4` for `Re s ≤ 3/4`. -/
theorem qv_lowI {s : Cx} (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (t : R) :
    R.Le (R.ofQ (invSucc 3)) (norm (qvI s t)) := by
  refine R.le_trans ?_ (R.le_trans (R.neg_le_abs _) (Cx.abs_re_le _))
  refine R.le_trans ?_ (R.le_of_eqv (R.neg_respects (R.eqv_symm (qv_reI s t))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .neg (.add (.const (mq 3 * invSucc 3)) (.const (-1)))) fun v => by simp only [RE.ev]; decide))
    (R.neg_le_neg (R.add_le_add hs1 (R.le_refl _)))

/-- `‖s + iz_t‖ ≥ 1/4` for `Re s ≥ 0`. -/
theorem qv_lowJ {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (t : R) : R.Le (R.ofQ (invSucc 3)) (norm (qvJ s t)) := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (qv_reJ s t)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (-(mq 3 * invSucc 3))) (.const 1))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_trans (R.ofQ_le (by decide)) hs0) (R.le_refl _))

/-- `c_k·k! = 1`. -/
theorem qv_ck (s : Cx) (k : Nat) (X : Cx) :
    Eqv (qxc s k * (ofR (R.ofQ (mq (fact k))) * X)) (pow (qxr s) k * X) := by
  have e : Eqv (ecoef k * ofR (R.ofQ (mq (fact k)))) (ofR (R.ofQ 1)) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
    refine R.eqv_trans (RE.eqv [] (e1 := .mul (.const (tm (mq 1) k)) (.const (mq (fact k))))
      (e2 := .const (mq (fact k) * tm (mq 1) k)) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) k = t; generalize fact k = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) (R.ofQ_eqv (tm_fact k))
  refine eqv_trans (CE.eqv [ecoef k, pow (qxr s) k, ofR (R.ofQ (mq (fact k))), X]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) e) (mul_one_eqv _)

theorem qv_kA (t : R) : Eqv (qmA (qsZ t) * kern 0 0 (3 + 1) (qmA (qsZ t))) (ofR (R.ofQ 1)) :=
  qz_kinv (qz_ap (qmA_re (qc_zim t)))

theorem qv_kB (t : R) : Eqv (qmB (qsZ t) * kern 0 0 (3 + 1) (qmB (qsZ t))) (ofR (R.ofQ 1)) :=
  qz_kinv (qz_ap (qmB_re (qc_zim t)))

/-- One term: `c_k P_k(z_t) = ½(rᵏ·iA^{k+1} + rᵏ·iB^{k+1})`. -/
theorem qv_term (s : Cx) (t : R) (k : Nat) :
    Eqv (qxc s k * qmP (qc_zim t) k)
      (ofR (R.ofQ (invSucc 1)) * (pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (k + 1) +
        pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (k + 1))) := by
  have hy := qc_zim t
  have aA := qz_ap (qmA_re hy)
  have aB := qz_ap (qmB_re hy)
  have mA : Eqv (qmu (qmA (qsZ t)) (qmA_re hy) k)
      (ofR (R.ofQ (mq (fact k))) * qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (k + 1)) :=
    eqv_trans (qz_mu (qmA_re hy) ⟨0, aA⟩ k) (mul_respects (eqv_refl _)
      (qmpw_resp (eqv_symm (kern0_inv (c := 0) (E' := 3) (by decide) aA)) _))
  have mB : Eqv (qmu (qmB (qsZ t)) (qmB_re hy) k)
      (ofR (R.ofQ (mq (fact k))) * qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (k + 1)) :=
    eqv_trans (qz_mu (qmB_re hy) ⟨0, aB⟩ k) (mul_respects (eqv_refl _)
      (qmpw_resp (eqv_symm (kern0_inv (c := 0) (E' := 3) (by decide) aB)) _))
  show Eqv (qxc s k * (ofR (R.ofQ (invSucc 1)) * (qmu (qmA (qsZ t)) (qmA_re hy) k + qmu (qmB (qsZ t)) (qmB_re hy) k))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects mA mB))) ?_
  refine eqv_trans (CE.eqv [qxc s k, ofR (R.ofQ (mq (fact k))), qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (k + 1),
      qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (k + 1)]
    (e1 := .mul (.var 0) (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3)))))
    (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3)))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (add_respects (qv_ck s k _) (qv_ck s k _))

theorem qv_sum (s : Cx) (t : R) : ∀ n,
    Eqv (dsum (fun k => qxc s k * qmP (qc_zim t) k) n)
      (ofR (R.ofQ (invSucc 1)) * (dsum (fun k => pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (k + 1)) n +
        dsum (fun k => pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (k + 1)) n))
  | 0 => qv_term s t 0
  | n + 1 => eqv_trans (add_respects (qv_sum s t n) (qv_term s t (n + 1)))
      (CE.eqv [dsum (fun k => pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (k + 1)) n,
        dsum (fun k => pow (qxr s) k * qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (k + 1)) n,
        pow (qxr s) (n + 1) * qmpw (kern 0 0 (3 + 1) (qmA (qsZ t))) (n + 1 + 1),
        pow (qxr s) (n + 1) * qmpw (kern 0 0 (3 + 1) (qmB (qsZ t))) (n + 1 + 1)]
        (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.add (.var 2) (.var 3))))
        (e2 := .mul (.const (invSucc 1)) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))))
        (fun v => by cering) (fun v => by cering))

theorem qv_kI {s : Cx} (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (t : R) :
    Eqv (qvI s t * kern 0 0 (15 + 1) (qvI s t)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (kern0_inv (c := 3) (E' := 15) (by decide) (qv_lowI hs1 t))) (mul_inv _ _)

theorem qv_kJ {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (t : R) :
    Eqv (qvJ s t * kern 0 0 (15 + 1) (qvJ s t)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (kern0_inv (c := 3) (E' := 15) (by decide) (qv_lowJ hs0 t))) (mul_inv _ _)

/-- **`Σ_{k≤n} c_k P_k(z_t) − K_s(z_t) = D_n(t)`** for `0 ≤ Re s ≤ 3/4`. -/
theorem qv_pt {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (t : R) (n : Nat) :
    Eqv (dsum (fun k => qxc s k * qmP (qc_zim t) k) n + -qvK s t) (qvD s n t) := by
  have gA := qv_geo _ _ (qxr s) (qv_kA t) n
  have gB := qv_geo _ _ (qxr s) (qv_kB t) n
  have sA := qv_solve (qv_kI hs1 t) gA
  have sB := qv_solve (qv_kJ hs0 t) gB
  exact eqv_trans (add_respects (qv_sum s t n) (eqv_refl _)) (qv_alg _ _ _ _ _ _ sA sB)

/-! ## Data of the line functions -/

theorem qv_Idiff (s : Cx) (x y : R) : R.Le (norm (qvI s x + -qvI s y)) (R.ofQ (mq 2) * R.abs (x + -y)) := by
  have e : Eqv (qvI s x + -qvI s y) (-(cI * (qsZ x + -qsZ y))) :=
    CE.eqv [qsZ x, qsZ y, qxr s, ofR (R.ofQ 3)]
      (e1 := .add (.add (.add (.var 3) (.neg (.mul .ci (.var 0)))) (.neg (.var 2)))
        (.neg (.add (.add (.var 3) (.neg (.mul .ci (.var 1)))) (.neg (.var 2)))))
      (e2 := .neg (.mul .ci (.add (.var 0) (.neg (.var 1))))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv [norm (qsZ x + -qsZ y)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) (qf_zdiff x y)))))

theorem qv_Jdiff (s : Cx) (x y : R) : R.Le (norm (qvJ s x + -qvJ s y)) (R.ofQ (mq 2) * R.abs (x + -y)) := by
  have e : Eqv (qvJ s x + -qvJ s y) (cI * (qsZ x + -qsZ y)) :=
    CE.eqv [qsZ x, qsZ y, qxr s, ofR (R.ofQ 3)]
      (e1 := .add (.add (.add (.var 3) (.mul .ci (.var 0))) (.neg (.var 2)))
        (.neg (.add (.add (.var 3) (.mul .ci (.var 1))) (.neg (.var 2)))))
      (e2 := .mul .ci (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv [norm (qsZ x + -qsZ y)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) (qf_zdiff x y))))

theorem qv_three : R.Le (norm (ofR (R.ofQ 3))) (R.ofQ (mq 3)) := R.le_trans (spq_bd 3) (R.ofQ_le (by decide))

theorem qv_rbd {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) : R.Le (norm (qxr s)) (R.ofQ (mq (3 + S))) :=
  bd_add qv_three (R.le_of_eqv_of_le (norm_neg _) hS)

theorem qv_cz {t : R} {A : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (norm (cI * qsZ t)) (R.ofQ (mq (2 * (A + 1) + 1))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _)) (R.le_trans
    (R.le_of_eqv (RE.eqv [norm (qsZ t)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))
    (qc_znorm (R.le_trans ht (R.ofQ_le (by unfold Q.Le mq ofInt; simp only; omega))))))

/-- The bound of `I`, `J` on `[−A, A]`. -/
abbrev qvB (S A : Nat) : Nat := 3 + (2 * (A + 1) + 1) + (3 + S)

theorem qv_Ibd {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (A : Nat) (t : R)
    (ht : R.Le (R.abs t) (R.ofQ (mq A))) : R.Le (norm (qvI s t)) (R.ofQ (mq (qvB S A))) :=
  bd_add (bd_add qv_three (R.le_of_eqv_of_le (norm_neg _) (qv_cz ht))) (R.le_of_eqv_of_le (norm_neg _) (qv_rbd hS))

theorem qv_Jbd {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (A : Nat) (t : R)
    (ht : R.Le (R.abs t) (R.ofQ (mq A))) : R.Le (norm (qvJ s t)) (R.ofQ (mq (qvB S A))) :=
  bd_add (bd_add qv_three (qv_cz ht)) (R.le_of_eqv_of_le (norm_neg _) (qv_rbd hS))

theorem qv_two_inv (N : Nat) {d : R} (h : R.Le d (R.ofQ (invSucc (2 * N + 1)))) :
    R.Le (R.ofQ (mq 2) * d) (R.ofQ (invSucc N)) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) h) (R.le_of_eqv (R.eqv_trans (RE.eqv []
    (e1 := .mul (.const (mq 2)) (.const (invSucc (2 * N + 1))))
    (e2 := .const (invSucc (2 * N + 1) + invSucc (2 * N + 1))) fun v => by
      simp only [RE.ev]; generalize invSucc (2 * N + 1) = q; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring) (R.ofQ_eqv (invSucc_double N))))

/-- **`t ↦ kern(f(t))` is locally uniformly continuous** for `f` 2-Lipschitz and bounded on `[−A, A]`. -/
theorem qv_kern_loc {f : R → Cx} {B : Nat → Nat} (hd : ∀ x y, R.Le (norm (f x + -f y)) (R.ofQ (mq 2) * R.abs (x + -y)))
    (hb : ∀ A t, R.Le (R.abs t) (R.ofQ (mq A)) → R.Le (norm (f t)) (R.ofQ (mq (B A)))) (m : Nat) :
    LocUC (fun t => kern 0 0 m (f t)) (fun A k => 2 * (kL m (B A) * (k + 1)) + 1) := fun A k x y hx hy hxy =>
  kern_ucs 0 0 m (B A) k _ _ (pbox_of_norm (hb A x hx)) (pbox_of_norm (hb A y hy))
    (R.le_trans (hd x y) (qv_two_inv _ hxy))

/-- Continuity data of `K_s(z_t)`. -/
def qv_Kloc (s : Cx) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) : (ω : Nat → Nat → Nat) ×' LocUC (qvK s) ω :=
  ⟨_, locuc_cmul _ (locuc_add (qv_kern_loc (qv_Idiff s) (qv_Ibd hS) (15 + 1))
    (qv_kern_loc (qv_Jdiff s) (qv_Jbd hS) (15 + 1)))⟩

/-- `‖K_s(z_t)‖ ≤ 8`. -/
theorem qv_Kbd {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (t : R) :
    R.Le (norm (qvK s t)) (R.ofQ (mq 8)) :=
  qz_half_bd (qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowI hs1 t)) (qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowJ hs0 t))

theorem qv_G0 {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (u : R) : R.Le (norm (gedgeF S0.adm u)) (R.ofQ (mq K)) :=
  R.le_trans (hG 0 u (R.le_trans (R.ofQ_le (by decide)) (R.abs_nonneg u))) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (r2_le_one 0)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq K)) (.const 1)) (e2 := .const (mq K)) fun v => by qrc)))

/-- Continuity data of `G(t)K_s(z_t)`. -/
def qv_GKloc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => gedgeF S0.adm t * qvK s t) ω :=
  ⟨_, li_locuc_mul (B1 := fun _ => K) (B2 := fun _ => 8) (gedgeF_loc S0.adm).2 (qv_Kloc s hS).2
    (fun _ u _ => qv_G0 hG u) (fun _ u _ => qv_Kbd hs0 hs1 u)⟩

theorem qv_GKdec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) : TDecay (fun t => gedgeF S0.adm t * qvK s t) (K * 8) := fun n u hu =>
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hG n u hu) (qv_Kbd hs0 hs1 u)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg n)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [r2 n]
      (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq 8))) (e2 := .mul (.const (mq (K * 8))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
        push_cast; iring)))

/-- **`Φ(s) = ∫_ℝ G(t)K_s(z_t) dt`** (line `Re w = 3/4`), for `0 ≤ Re s ≤ 3/4`. -/
def qvPhi {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  LInt (fun t => gedgeF S0.adm t * qvK s t) (qv_GKloc hG hs0 hs1 hS).2 (qv_GKdec hG hs0 hs1)

/-! ## `∫ G·Σ c_k P_k = Σ c_k a_k` -/

/-- Continuity data of `Σ_{k≤n} c_k G P_k`. -/
def qv_Floc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) : (n : Nat) →
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => dsum (fun k => qxc s k * (gedgeF S0.adm t * qmP (qc_zim t) k)) n) ω
  | 0 => ⟨_, locuc_cmul (qxc s 0) (qa_loc hG 0).2⟩
  | n + 1 => ⟨_, locuc_add (qv_Floc hG s n).2 (locuc_cmul (qxc s (n + 1)) (qa_loc hG (n + 1)).2)⟩

def qv_Fdec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) : (n : Nat) →
    (K' : Nat) ×' TDecay (fun t => dsum (fun k => qxc s k * (gedgeF S0.adm t * qmP (qc_zim t) k)) n) K'
  | 0 => ⟨_, decay_cmul (qxc s 0) (qa_dec hG 0)⟩
  | n + 1 => ⟨_, tdecay_add' (qv_Fdec hG s n).2 (decay_cmul (qxc s (n + 1)) (qa_dec hG (n + 1)))⟩

/-- **`∫ Σ_{k≤n} c_k G P_k = Σ_{k≤n} c_k a_k`.** -/
theorem qv_sum_lint {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) : ∀ n,
    Eqv (LInt _ (qv_Floc hG s n).2 (qv_Fdec hG s n).2) (dsum (fun k => qxc s k * qak hG k) n)
  | 0 => LInt_cmul (qxc s 0) (qa_loc hG 0).2 (qa_dec hG 0) _ _
  | n + 1 => eqv_trans (LInt_add' (qv_Floc hG s n).2 (qv_Fdec hG s n).2
      (locuc_cmul (qxc s (n + 1)) (qa_loc hG (n + 1)).2) (decay_cmul (qxc s (n + 1)) (qa_dec hG (n + 1))) _ _)
      (add_respects (qv_sum_lint hG s n) (LInt_cmul (qxc s (n + 1)) (qa_loc hG (n + 1)).2 (qa_dec hG (n + 1)) _ _))

theorem qv_factor (c P : Nat → Cx) (g : Cx) : ∀ n,
    Eqv (dsum (fun k => c k * (g * P k)) n) (g * dsum (fun k => c k * P k) n)
  | 0 => CE.eqv [c 0, g, P 0] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)
  | n + 1 => eqv_trans (add_respects (qv_factor c P g n) (eqv_refl _))
      (CE.eqv [dsum (fun k => c k * P k) n, c (n + 1), g, P (n + 1)]
        (e1 := .add (.mul (.var 2) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.var 2) (.add (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering))

/-- The combined function `Σ c_k G P_k − G K_s`. -/
abbrev qvC (s : Cx) (n : Nat) (t : R) : Cx :=
  dsum (fun k => qxc s k * (gedgeF S0.adm t * qmP (qc_zim t) k)) n + ofR (R.ofQ (-1)) * (gedgeF S0.adm t * qvK s t)

theorem qv_C_pt {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (n : Nat) (t : R) :
    Eqv (qvC s n t) (gedgeF S0.adm t * qvD s n t) := by
  refine eqv_trans (add_respects (qv_factor (qxc s) (fun k => qmP (qc_zim t) k) (gedgeF S0.adm t) n) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [gedgeF S0.adm t, dsum (fun k => qxc s k * qmP (qc_zim t) k) n, qvK s t]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (qv_pt hs0 hs1 t n)

/-- Continuity data of `G·D_n`. -/
def qv_Dloc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => gedgeF S0.adm t * qvD s n t) ω :=
  ⟨_, locuc_congr (qv_C_pt hs0 hs1 n) (locuc_add (qv_Floc hG s n).2
    (locuc_cmul (ofR (R.ofQ (-1))) (qv_GKloc hG hs0 hs1 hS).2))⟩

theorem qv_Ddec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (n : Nat) :
    TDecay (fun t => gedgeF S0.adm t * qvD s n t) ((qv_Fdec hG s n).1 + cxM (ofR (R.ofQ (-1))) * (K * 8)) :=
  decay_congr (qv_C_pt hs0 hs1 n) (tdecay_add' (qv_Fdec hG s n).2 (decay_cmul _ (qv_GKdec hG hs0 hs1)))

/-- **`∫ G·D_n = Σ_{k≤n} c_k a_k − Φ(s)`.** -/
theorem qv_lint {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    Eqv (LInt _ (qv_Dloc hG hs0 hs1 hS n).2 (qv_Ddec hG hs0 hs1 n))
      (dsum (fun k => qxc s k * qak hG k) n + ofR (R.ofQ (-1)) * qvPhi hG hs0 hs1 hS) := by
  have hU2 := locuc_cmul (ofR (R.ofQ (-1))) (qv_GKloc hG hs0 hs1 hS).2
  have hD2 := decay_cmul (ofR (R.ofQ (-1))) (qv_GKdec hG hs0 hs1)
  have hU3 := locuc_add (qv_Floc hG s n).2 hU2
  have hD3 := tdecay_add' (qv_Fdec hG s n).2 hD2
  refine eqv_trans (LInt_congr _ _ hU3 hD3 fun t => eqv_symm (qv_C_pt hs0 hs1 n t)) ?_
  refine eqv_trans (LInt_add' (qv_Floc hG s n).2 (qv_Fdec hG s n).2 hU2 hD2 hU3 hD3) ?_
  exact add_respects (qv_sum_lint hG s n) (LInt_cmul _ (qv_GKloc hG hs0 hs1 hS).2 (qv_GKdec hG hs0 hs1) hU2 hD2)

/-! ## The tails -/

theorem qv_half_neg : R.Le (norm (ofR (R.ofQ (-invSucc 1)))) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const (-invSucc 1)))
    (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide))

/-- **`‖D_n(t)‖ ≤ 16θ^{n+1}`** where `normSq(3 ∓ iz_t) ≥ 9`. -/
theorem qv_D_bd {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re) (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3)))
    (hr : R.Le (norm (qxr s)) (R.ofQ (mq 41 * invSucc 15))) {t : R}
    (hA : R.Le (R.ofQ (mq 9)) (normSq (qmA (qsZ t)))) (hB : R.Le (R.ofQ (mq 9)) (normSq (qmB (qsZ t)))) (n : Nat) :
    R.Le (norm (qvD s n t)) (R.ofQ (mq 16) * R.pw (R.ofQ qvθ) (n + 1)) := by
  have kI := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowI hs1 t)
  have kJ := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowJ hs0 t)
  have pA := qv_pw_bd hr (qz_ap (qmA_re (qc_zim t))) hA (n + 1)
  have pB := qv_pw_bd hr (qz_ap (qmB_re (qc_zim t))) hB (n + 1)
  have hP := R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 2) by decide)) (R.pw_nonneg (R.ofQ_le qvθ_nonneg) (n + 1))
  have h1 := R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (rmul_le2 kI pA (R.ofQ_le (by decide)) (norm_nonneg _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 kJ pB (R.ofQ_le (by decide)) (norm_nonneg _))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qv_half_neg h1 (R.ofQ_le (invSucc_nonneg 1))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  generalize R.pw (R.ofQ qvθ) (n + 1) = P
  exact RE.eqv [P] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq (2 * (3 + 1)))) (.mul (.const (mq 2)) (.var 0)))
      (.mul (.const (mq (2 * (3 + 1)))) (.mul (.const (mq 2)) (.var 0)))))
    (e2 := .mul (.const (mq 16)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

theorem qv_tail_pt {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) (hr : R.Le (norm (qxr s)) (R.ofQ (mq 41 * invSucc 15))) (n i : Nat)
    (u : R) (hu : R.Le (R.ofQ (mq (1 + 1 + i))) (R.abs u)) :
    R.Le (norm (gedgeF S0.adm u * qvD s n u)) ((R.ofQ (mq (16 * K)) * R.pw (R.ofQ qvθ) (n + 1)) * r2 i) := by
  have hu2 : R.Le (R.ofQ (mq 2)) (R.abs u) := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only; omega)) hu
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (hG _ u hu)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (r2_anti (Nat.le_add_left i (1 + 1)))))
    (qv_D_bd hs0 hs1 hr (qw_A9 hu2) (qw_B9 hu2) n) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  generalize R.pw (R.ofQ qvθ) (n + 1) = P
  exact RE.eqv [r2 i, P] (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq 16)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (16 * K))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The line part**: `‖Σ_{k≤n} c_k a_k − Φ(s) − ∫_{−2}^{2} G·D_n‖ ≤ 8·(2·16K θ^{n+1})`. -/
theorem qv_line {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hr : R.Le (norm (qxr s)) (R.ofQ (mq 41 * invSucc 15))) (n : Nat) :
    R.Le (norm (dsum (fun k => qxc s k * qak hG k) n + ofR (R.ofQ (-1)) * qvPhi hG hs0 hs1 hS +
      -intI (fun t => gedgeF S0.adm t * qvD s n t) ((qv_Dloc hG hs0 hs1 hS n).2 (1 + 1))
        (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1))))
      ((R.ofQ (mq 2) * (R.ofQ (mq (16 * K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2)) +
        (R.ofQ (mq 2) * (R.ofQ (mq (16 * K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2))) := by
  have t := LInt_tail (qv_Dloc hG hs0 hs1 hS n).2 (qv_Ddec hG hs0 hs1 n) 1
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg (R.ofQ_le qvθ_nonneg) _)) (qv_tail_pt hG hs0 hs1 hr n)
  exact R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_symm (qv_lint hG hs0 hs1 hS n)) (eqv_refl _)))) t

end Cx

end TDLean.Constructive
