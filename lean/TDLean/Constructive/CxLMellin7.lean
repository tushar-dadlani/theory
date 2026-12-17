/-
  TDLean.Constructive.CxLMellin7 -- **W1350: the root number is `+1` when `Ψ(1/N) ≠ 0`; Gauss's sign for
  `N = 5, 8`** (Dirichlet L-function layer, rung L2m).

  UNCONDITIONAL. Data as in `Cx.LamChi_fe`.
  * **`Cx.eps_fix`**: the theta transformation at the fixed point `u = 0` reads `Ψ(1/N) = ε Ψ(1/N)`;
  * **`Cx.eps_eq_one`**: hence `ε = 1` (`τ = +√N`) as soon as `Ψ(1/N) = Σ_{m≥1} v(m) e^{−πm²/N}` is apart from
    `0`, and then `Λ(1 − s, χ) = Λ(s, χ)` (`Cx.LamChi_fe_one`);
  * `Cx.qtN_bd`: `e^{−π(m+2)²/N} ≤ e^{−π/N} (1/4)(m+1)^{−2}` once `e^{3(m+1)(m+3)/N} ≥ 4(m+1)²`, checked by
    exact Taylor enclosures for small `m` and by `x² ≤ 2e^x` beyond;
  * instances: `Ψ(1/5)` and `Ψ(1/8)` are apart from `0`, so **`τ(χ₅) = +√5`, `τ(χ₈) = +√8`**
    (`Cx.eps_one_chi5'`, `Cx.eps_one_chi8a'`) and `Λ(1 − s, χ) = Λ(s, χ)` for both.
  The general sign theorem (`Ψ(1/N) ≠ 0` need not hold for every character) is not proved here.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin6
import TDLean.Constructive.CxExpFix
import TDLean.Constructive.CxPiCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The fixed point of the theta transformation -/

theorem fix_alg (a b : R) (T X : Cx) (h : R.Eqv a b) : Eqv (ofR a * (T * X)) ((T * ofR b) * X) :=
  eqv_trans (lmc_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (ofR_respects' h)
    (eqv_refl _))) (eqv_symm (mul_assoc _ _ _)))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hP : 1 ≤ P) (h1 : v 1 = 1)

include h0 hz hev hfib hneg in
/-- **`Ψ(1/N) = ε Ψ(1/N)`**: the theta transformation at its fixed point. -/
theorem eps_fix : Eqv (PsiNc P v hb (-R.lnat P)) (epsT P v * PsiNc P v hb (-R.lnat P)) := by
  have T := theta_u_chi P v hb h0 hz hev hfib hneg (R.ofQ 0)
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (-R.ofQ 0 + -R.lnat P))))
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (R.ofQ 0 + -R.lnat P))))
  change Eqv (PsiNc P v hb (-R.ofQ 0 + -R.lnat P))
    (ofR _ * (tauGc P v * PsiNc P v hb (R.ofQ 0 + -R.lnat P))) at T
  have r1 : Eqv (PsiNc P v hb (-R.lnat P)) (PsiNc P v hb (-R.ofQ 0 + -R.lnat P)) :=
    PsiN_respects P v hb (RE.eqv [R.lnat P] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.const 0)) (.neg (.var 0))) fun v => by qrz)
  have r2 : Eqv (PsiNc P v hb (R.ofQ 0 + -R.lnat P)) (PsiNc P v hb (-R.lnat P)) :=
    PsiN_respects P v hb (RE.eqv [R.lnat P] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qrz)
  refine eqv_trans r1 (eqv_trans T (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) r2))
    ?_))
  unfold epsT
  exact fix_alg _ _ _ _ (R.exp_respects (RE.eqv [R.lnat P]
    (e1 := .mul (.const (invSucc 1)) (.add (.const 0) (.neg (.var 0))))
    (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrz))

include h0 hz hev hfib hneg in
/-- **`ε = 1`, i.e. `τ = +√N`**, as soon as `Ψ(1/N) = Σ v(m) e^{−πm²/N}` is apart from `0`. -/
theorem eps_eq_one (a : Apart0 (PsiNc P v hb (-R.lnat P))) : Eqv (epsT P v) (ofR (R.ofQ 1)) := by
  have t := eps_fix P v hb h0 hz hev hfib hneg
  generalize PsiNc P v hb (-R.lnat P) = B at t a
  exact eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv B a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_symm t) (eqv_refl _))
      (mul_inv B a))))

include h0 hz hev hfib hneg in
/-- **`Λ(1 − s, χ) = Λ(s, χ)`** (`s = 2w`) once `Ψ(1/N)` is apart from `0`. -/
theorem LamChi_fe_one (a : Apart0 (PsiNc P v hb (-R.lnat P))) (w : Cx) {S S' : Nat}
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (LamChi P v hb (hf + -w) hS') (LamChi P v hb w hS) := by
  have e := eps_eq_one P v hb h0 hz hev hfib hneg a
  have e2 : Eqv (epsT P v * epsT P v) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects e e) (mul_one_eqv _)
  exact eqv_trans (eqv_trans (eqv_symm (one_mul_eqv' _)) (mul_respects (eqv_symm e) (eqv_refl _)))
    (LamChi_symm P v hb e2 w hS hS')

end Chi

/-! ## The terms of `Ψ(1/N)` -/

/-- `e^{−x} ≤ (1/4)(n+1)^{−2}` once `4(n+1)² ≤ e^x`. -/
theorem expneg_le_of {x : R} (n : Nat) (hB : R.Le (R.ofQ (mq (4 * ((n + 1) * (n + 1))))) (R.exp x)) :
    R.Le (R.exp (-x)) (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hcB : R.Eqv (R.ofQ (invSucc 3 * (invSucc n * invSucc n)) * R.ofQ (mq (4 * ((n + 1) * (n + 1)))))
      (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc 3 * (invSucc n * invSucc n))) (.const (mq (4 * ((n + 1) * (n + 1))))))
      (e2 := .const 1) fun v => by qrz
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3 * (invSucc n * invSucc n))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have e1 : R.Le (R.exp (-x)) (R.ofQ (invSucc 3 * (invSucc n * invSucc n))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-x)] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qringc) (R.mul_respects (R.eqv_symm hcB) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hc0 hB) (R.exp_nonneg _)) (R.le_of_eqv ?_))
    exact R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (R.exp_mul_exp_neg _)) (RE.eqv [R.ofQ (invSucc 3 * (invSucc n * invSucc n))]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))
  refine R.le_trans e1 (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const (invSucc 3 * (invSucc n * invSucc n)))
    (e2 := .mul (.const (invSucc 3)) (.const (invSucc n * invSucc n))) fun _ => Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (inv_sq_rpow n))))

theorem three_le_pi : R.Le (R.ofQ (mq 3)) R.pi :=
  R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) pi_ge_cert

/-- The rational lower bound `3(m+1)(m+3)/N` for the exponent. -/
abbrev qNc (P m : Nat) : Q := mq 3 * invSucc P * mq ((m + 1) * (m + 3))

theorem qN_le (P m : Nat) :
    R.Le (R.ofQ (qNc P m)) (R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qNc P m))
    (e2 := .mul (.const (mq 3)) (.mul (.const (invSucc P)) (.const (mq ((m + 1) * (m + 3))))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      Int.natCast_mul, show (invSucc P).num = 1 from rfl,
      show (invSucc P).den = P + 1 from rfl]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_nonneg three_le_pi h0) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))))

/-- `π(m+2)² e^{−ℓ} = π/N + (π/N)(m+1)(m+3)`. -/
theorem qtN_exp (P m : Nat) :
    R.Eqv (R.exp (R.Lm (m + 1)) * R.exp (-R.lnat P))
      (R.pi * R.ofQ (invSucc P) + R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))) :=
  R.eqv_trans (R.mul_respects (R.exp_Lm (m + 1)) (R.exp_neg_lnat P)) (RE.eqv [R.pi]
    (e1 := .mul (.mul (.var 0) (.mul (.const (mq (m + 1 + 1))) (.const (mq (m + 1 + 1)))))
      (.const (invSucc P)))
    (e2 := .add (.mul (.var 0) (.const (invSucc P)))
      (.mul (.mul (.var 0) (.const (invSucc P))) (.const (mq ((m + 1) * (m + 3)))))) fun v => by qrz)

/-- **The tail terms of `Ψ(1/N)`**: `e^{−π(m+2)²/N} ≤ e^{−π/N} (1/4)(m+1)^{−2}` once
  `4(m+1)² ≤ e^{3(m+1)(m+3)/N}`. -/
theorem qtN_bd (P m : Nat) (hB : R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1))))) (R.exp (R.ofQ (qNc P m)))) :
    R.Le (norm (qt (-R.lnat P) (m + 1)))
      (R.exp (-(R.pi * R.ofQ (invSucc P))) * (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m)) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (qtN_exp P m))
    (RE.eqv [R.pi * R.ofQ (invSucc P), R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))]
      (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring))) (R.exp_add _ _))) ?_
  exact R.mul_le_mul_left' (R.exp_nonneg _)
    (expneg_le_of m (R.le_trans hB (R.exp_mono (qN_le P m))))

/-- `A ≤ e^q` from `2A ≤ q²`. -/
theorem exp_ge_of_sq {q : Q} (hq0 : Q.Le 0 q) {A : Nat} (h : Q.Le (mq 2 * mq A) (1 * q * q)) :
    R.Le (R.ofQ (mq A)) (R.exp (R.ofQ q)) := by
  have hp := pw_le_fact_exp (R.ofQ_le hq0) 2
  have h2 : R.Le (R.ofQ (mq 2) * R.ofQ (mq A)) (R.ofQ (mq 2) * R.exp (R.ofQ q)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq A)))
      (e2 := .const (mq 2 * mq A)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (1 * q * q)) (e2 := .mul (.mul (.const 1) (.const q)) (.const q))
        fun _ => Q.eqv_refl _)) hp))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq A))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.const (mq A)))) fun v => by qrz))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) h2) (R.le_of_eqv (RE.eqv [R.exp (R.ofQ q)]
      (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by qrz)))

/-- `4(m+1)² ≤ e^{3(m+1)(m+3)/N}` from `8N² ≤ 9(m+3)²`. -/
theorem qN_sq (P m : Nat) (h : 8 * ((P + 1) * (P + 1)) ≤ 9 * ((m + 3) * (m + 3))) :
    R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1))))) (R.exp (R.ofQ (qNc P m))) := by
  refine exp_ge_of_sq (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (ofInt_nonneg _)) ?_
  have hn : (m + 1) * (m + 1) * (8 * ((P + 1) * (P + 1))) ≤ (m + 1) * (m + 1) * (9 * ((m + 3) * (m + 3))) :=
    Nat.mul_le_mul_left _ h
  have h3 := Int.ofNat_le.2 hn
  push_cast at h3
  unfold Q.Le mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (invSucc P).num = 1 from rfl, show (invSucc P).den = P + 1 from rfl]
  push_cast
  exact le_of_le_of_eq (le_of_eq_of_le (by iring) h3) (by iring)

/-- A rational Taylor certificate: `L ≤ e^q`. -/
theorem exp_ge_cert {q : Q} (hq : Q.Le 0 q) (Pp : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ q) ≤ K) {A : Nat}
    (h : Q.Le (mq A) (tayLo Pp q K + -(tm (mq (R.bound (R.ofQ q))) K))) :
    R.Le (R.ofQ (mq A)) (R.exp (R.ofQ q)) :=
  R.le_trans (R.ofQ_le h) (exp_lo_pos hq Pp hK)

/-! ## `Ψ(1/N)` is apart from `0` for `N = 5, 8` -/

theorem pi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem psiNE_bd (P : Nat) : R.Le (R.ofQ (invSucc (eB 4))) (R.exp (-(R.pi * R.ofQ (invSucc P)))) := by
  refine (exp_two_bounds ?_).1
  refine R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg
    (R.mul_nonneg pi_nn (R.ofQ_le (invSucc_nonneg _)))) ?_)
  refine R.le_trans (R.mul_le_mul_left' pi_nn (R.ofQ_le (invSucc_le_one P))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    fun v => by qrz)) (R.le_trans R.pi_le_four (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

theorem qtN0 (P : Nat) : Eqv (qt (-R.lnat P) 0) (ofR (R.exp (-(R.pi * R.ofQ (invSucc P))))) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.eqv_trans (R.mul_respects (R.exp_Lm 0)
    (R.exp_neg_lnat P)) (RE.eqv [R.pi]
      (e1 := .mul (.mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (.const (invSucc P)))
      (e2 := .mul (.var 0) (.const (invSucc P))) fun v => by qrz))))

/-- The head of `Ψ(1/N)`: `‖v(1) e^{−π/N}‖ = e^{−π/N}` when `v(1) = 1`. -/
theorem psiN_head (P : Nat) (v : Nat → Int) (hv1 : vN P v (0 + 1) = 1) :
    R.Eqv (norm (ofZ (vN P v (0 + 1)) * qt (-R.lnat P) 0)) (R.exp (-(R.pi * R.ofQ (invSucc P)))) := by
  rw [hv1]
  exact R.eqv_trans (norm_respects (eqv_trans (mul_respects ofZ_one (eqv_refl _))
    (eqv_trans (one_mul_eqv' _) (qtN0 P)))) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))

/-- A tail term of `Ψ(1/N)` from the exponential certificate. -/
theorem psiN_tail (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) (m : Nat)
    (hB : R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1))))) (R.exp (R.ofQ (qNc P m)))) :
    R.Le (norm (ofZ (vN P v (m + 1 + 1)) * qt (-R.lnat P) (m + 1)))
      ((R.exp (-(R.pi * R.ofQ (invSucc P))) * R.ofQ (invSucc 3)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) :=
  R.le_trans (norm_mul_le_of (ofZ_le1 (vN_bd' P v hb (m + 1 + 1)).1 (vN_bd' P v hb (m + 1 + 1)).2))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (qtN_bd P m hB)) (R.le_of_eqv (RE.eqv
      [R.exp (-(R.pi * R.ofQ (invSucc P))), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
      (e1 := .mul (.const (mq 1)) (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.const (invSucc 3))) (.var 1)) fun v => by qrz)))

/-- A vanishing tail term. -/
theorem psiN_tail0 (P : Nat) (v : Nat → Int) (m : Nat) (hz : vN P v (m + 1 + 1) = 0) :
    R.Le (norm (ofZ (vN P v (m + 1 + 1)) * qt (-R.lnat P) (m + 1)))
      ((R.exp (-(R.pi * R.ofQ (invSucc P))) * R.ofQ (invSucc 3)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  rw [hz]
  exact R.le_of_eqv_of_le (norm_respects (ofZ_zero_mul _)) (R.le_of_eqv_of_le (norm_ofR _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_refl _)) (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _)
      (R.ofQ_le (invSucc_nonneg _))) (R.rpow_nonneg _ m))))

theorem psiN_hc0 (P : Nat) : R.Le (R.ofQ 0) (R.exp (-(R.pi * R.ofQ (invSucc P))) * R.ofQ (invSucc 3)) :=
  R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _))

theorem cert5_0 : R.Le (R.ofQ (mq (4 * ((0 + 1) * (0 + 1))))) (R.exp (R.ofQ (qNc 4 0))) :=
  exp_ge_cert (by unfold Q.Le; decide) 30 (K := 30) (by decide) (by decide +kernel)

theorem cert5_1 : R.Le (R.ofQ (mq (4 * ((1 + 1) * (1 + 1))))) (R.exp (R.ofQ (qNc 4 1))) :=
  exp_ge_cert (by unfold Q.Le; decide) 30 (K := 30) (by decide) (by decide +kernel)

theorem cert8_1 : R.Le (R.ofQ (mq (4 * ((1 + 1) * (1 + 1))))) (R.exp (R.ofQ (qNc 7 1))) :=
  exp_ge_cert (by unfold Q.Le; decide) 30 (K := 30) (by decide) (by decide +kernel)

theorem cert8_3 : R.Le (R.ofQ (mq (4 * ((3 + 1) * (3 + 1))))) (R.exp (R.ofQ (qNc 7 3))) :=
  exp_ge_cert (by unfold Q.Le; decide) 40 (K := 50) (by decide) (by decide +kernel)

/-- **`Ψ(1/5) = Σ χ₅(m) e^{−πm²/5}` is apart from `0`.** -/
def psi5_apart : Apart0 (PsiNc 4 chi5v chi5_bd (-R.lnat 4)) :=
  apart_of_head _ (psiNE_bd 4) (psiN_head 4 chi5v (by decide))
    (fun m => match m with
      | 0 => psiN_tail 4 chi5v chi5_bd 0 cert5_0
      | 1 => psiN_tail 4 chi5v chi5_bd 1 cert5_1
      | k + 2 => psiN_tail 4 chi5v chi5_bd (k + 2) (qN_sq 4 (k + 2) (Nat.le_trans (by decide :
          8 * ((4 + 1) * (4 + 1)) ≤ 9 * (5 * 5)) (Nat.mul_le_mul_left 9 (Nat.mul_le_mul (by omega) (by omega))))))
    (psiN_hc0 4)

/-- **`Ψ(1/8) = Σ χ₈(m) e^{−πm²/8}` is apart from `0`.** -/
def psi8_apart : Apart0 (PsiNc 7 chi8av chi8a_bd (-R.lnat 7)) :=
  apart_of_head _ (psiNE_bd 7) (psiN_head 7 chi8av (by decide))
    (fun m => match m with
      | 0 => psiN_tail0 7 chi8av 0 (by decide)
      | 1 => psiN_tail 7 chi8av chi8a_bd 1 cert8_1
      | 2 => psiN_tail0 7 chi8av 2 (by decide)
      | 3 => psiN_tail 7 chi8av chi8a_bd 3 cert8_3
      | 4 => psiN_tail0 7 chi8av 4 (by decide)
      | k + 5 => psiN_tail 7 chi8av chi8a_bd (k + 5) (qN_sq 7 (k + 5) (Nat.le_trans (by decide :
          8 * ((7 + 1) * (7 + 1)) ≤ 9 * (8 * 8)) (Nat.mul_le_mul_left 9 (Nat.mul_le_mul (by omega) (by omega))))))
    (psiN_hc0 7)

/-- **Gauss's sign for `χ₅`: `τ(χ₅) = +√5`** (as `ε = 1`). -/
theorem eps_one_chi5' : Eqv (epsT 4 chi5v) (ofR (R.ofQ 1)) :=
  eps_eq_one 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) psi5_apart

/-- **Gauss's sign for `χ₈`: `τ(χ₈) = +√8`** (as `ε = 1`). -/
theorem eps_one_chi8a' : Eqv (epsT 7 chi8av) (ofR (R.ofQ 1)) :=
  eps_eq_one 7 chi8av chi8a_bd (by decide) (by decide) (by decide) chi8a_gauss (by decide) psi8_apart

/-- **`Λ(1 − s, χ₅) = Λ(s, χ₅)`.** -/
theorem LamChi_fe_one_chi5 (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (LamChi 4 chi5v chi5_bd (hf + -w) hS') (LamChi 4 chi5v chi5_bd w hS) :=
  LamChi_fe_one 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) psi5_apart w hS hS'

/-- **`Λ(1 − s, χ₈) = Λ(s, χ₈)`.** -/
theorem LamChi_fe_one_chi8a (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (LamChi 7 chi8av chi8a_bd (hf + -w) hS') (LamChi 7 chi8av chi8a_bd w hS) :=
  LamChi_fe_one 7 chi8av chi8a_bd (by decide) (by decide) (by decide) chi8a_gauss (by decide) psi8_apart
    w hS hS'

end Cx

end TDLean.Constructive
