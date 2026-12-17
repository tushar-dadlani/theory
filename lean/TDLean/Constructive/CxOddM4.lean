/-
  TDLean.Constructive.CxOddM4 -- **W1362: the functional equation of an odd real character, its root number, and
  Gauss's sign for `N = 3, 4`** (Dirichlet L-function layer, odd characters, rung L3l).

  UNCONDITIONAL. Data as in `Cx.fe_mellin_odd`; `ε = −iτ/√N` (`Cx.epsO`), `Ψ₁,N(t) = Σ_{m≥1} v(m) m e^{−πm²e^t}`
  (`Cx.PsiO`), so `Ψ₁,N(u − ℓ) = Ψ₁(e^u/N)`.
  * `Cx.LamO w = I₁(w) + ε I₁(3/2 − w)`, defined for every `w`, equal to `N^w π^{−w} Γ(w) L(2w − 1, v)` on
    `Re w > 1` (`Cx.LamO_eq`), and **`Cx.LamO_symm`**: `ε Λ(3/2 − w) = Λ(w)` whenever `ε² = 1` — with `s = 2w − 1`,
    `Λ(s, χ) = ε Λ(1 − s, χ)` for `Λ(s, χ) = (N/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ)`;
  * **`Cx.epsO_fix`**: the theta transformation at its fixed point `u = 0` reads `Ψ₁(1/N) = ε Ψ₁(1/N)`, so
    **`Cx.epsO_eq_one`**: `ε = 1`, i.e. `τ = i√N`, as soon as `Ψ₁(1/N) = Σ v(m) m e^{−πm²/N}` is apart from `0`;
  * `Ψ₁(1/3)` and `Ψ₁(1/4)` are apart from `0` (the first term `e^{−π/N}` dominates; exact Taylor certificates for
    the first tail terms, `x³ ≤ 6e^x` beyond), so **`τ(χ₃) = i√3`, `τ(χ₄) = 2i`** (`Cx.epsO_one_chi3`,
    `Cx.epsO_one_chi4`) and **`Λ(1 − s, χ) = Λ(s, χ)`** for both (`Cx.LamO_fe_chi3`, `Cx.LamO_fe_chi4`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)

/-- `Ψ₁,N(t) = Σ_{m≥1} v(m) m e^{−πm²e^t}`. -/
def PsiO (t : R) : Cx :=
  dLim (fun m => ofZ (vN P v (m + 1)) * qto t m) (dbound_ofZ_mul (z := fun i => vN P v (i + 1))
    (fun i => vN_bd' P v hb (i + 1)) (qto_dbound (R.abs_le_bound1 t)))

theorem PsiO_respects {t t' : R} (h : R.Eqv t t') : Eqv (PsiO P v hb t) (PsiO P v hb t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofR_respects' (R.exp_respects
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))))

/-- **The completed odd `L(s, χ)`**, `Λ(w) = I₁(w) + ε I₁(3/2 − w)` (`s = 2w − 1`), defined for every `w`. -/
def LamO (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) : Cx :=
  Ivo (vN P v) (vN_bd' P v hb) w hS P + epsO P v * Ivo (vN P v) (vN_bd' P v hb) (hf3 + -w) (norm_hf3w hS) P

include h0 hodd hfib hnegO in
/-- **`Λ` continues `N^w π^{−w} Γ(w) L(2w − 1, v)`** from `Re w > 1`. -/
theorem LamO_eq {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (SigO j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (exp (w * ofR (R.lnat P)) * ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) *
        Lw (vN P v) (vN_bd' P v hb) (zhalf_odd hσ))) (LamO P v hb w hS) :=
  fe_mellin_odd P v hb h0 hodd hfib hnegO hσ hS

theorem hf3_inv (w : Cx) : Eqv (hf3 + -(hf3 + -w)) w :=
  CE.eqv [hf3, w] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)

/-- **The functional equation `ε Λ(3/2 − w) = Λ(w)`** whenever `ε² = 1`. -/
theorem LamO_symm (hε : Eqv (epsO P v * epsO P v) (ofR (R.ofQ 1))) (w : Cx) {S S' : Nat}
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (hf3 + -w)) (R.ofQ (mq S'))) :
    Eqv (epsO P v * LamO P v hb (hf3 + -w) hS') (LamO P v hb w hS) := by
  unfold LamO
  refine eqv_trans (symm_alg _ _ _ hε) (add_respects ?_ (mul_respects (eqv_refl _) ?_))
  · exact Ivo_congr _ _ (hf3_inv w) _ _ P
  · exact Ivo_congr _ _ (eqv_refl _) _ _ P

include h0 hodd hfib hnegO in
/-- **`Ψ₁(1/N) = ε Ψ₁(1/N)`**: the odd theta transformation at its fixed point. -/
theorem epsO_fix : Eqv (PsiO P v hb (-R.lnat P)) (epsO P v * PsiO P v hb (-R.lnat P)) := by
  have T := theta_u_odd P v hb h0 hodd hfib hnegO (R.ofQ 0)
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qto_dbound (R.abs_le_bound1 (-R.ofQ 0 + -R.lnat P))))
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qto_dbound (R.abs_le_bound1 (R.ofQ 0 + -R.lnat P))))
  change Eqv (PsiO P v hb (-R.ofQ 0 + -R.lnat P))
    (ofR _ * (tauN P v * PsiO P v hb (R.ofQ 0 + -R.lnat P))) at T
  have r1 : Eqv (PsiO P v hb (-R.lnat P)) (PsiO P v hb (-R.ofQ 0 + -R.lnat P)) :=
    PsiO_respects P v hb (RE.eqv [R.lnat P] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.const 0)) (.neg (.var 0))) fun v => by qrz)
  have r2 : Eqv (PsiO P v hb (R.ofQ 0 + -R.lnat P)) (PsiO P v hb (-R.lnat P)) :=
    PsiO_respects P v hb (RE.eqv [R.lnat P] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qrz)
  refine eqv_trans r1 (eqv_trans T (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) r2))
    ?_))
  unfold epsO
  exact fix_alg _ _ _ _ (R.exp_respects (RE.eqv [R.lnat P]
    (e1 := .mul (.const (mq 3 * invSucc 1)) (.add (.const 0) (.neg (.var 0))))
    (e2 := .neg (.mul (.const (mq 3 * invSucc 1)) (.var 0))) fun v => by qrz))

include h0 hodd hfib hnegO in
/-- **`ε = 1`, i.e. `τ = i√N`**, as soon as `Ψ₁(1/N) = Σ v(m) m e^{−πm²/N}` is apart from `0`. -/
theorem epsO_eq_one (a : Apart0 (PsiO P v hb (-R.lnat P))) : Eqv (epsO P v) (ofR (R.ofQ 1)) := by
  have t := epsO_fix P v hb h0 hodd hfib hnegO
  generalize PsiO P v hb (-R.lnat P) = B at t a
  exact eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv B a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_symm t) (eqv_refl _))
      (mul_inv B a))))

include h0 hodd hfib hnegO in
/-- **`Λ(1 − s, χ) = Λ(s, χ)`** (`s = 2w − 1`) once `Ψ₁(1/N)` is apart from `0`. -/
theorem LamO_fe_one (a : Apart0 (PsiO P v hb (-R.lnat P))) (w : Cx) {S S' : Nat}
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (hf3 + -w)) (R.ofQ (mq S'))) :
    Eqv (LamO P v hb (hf3 + -w) hS') (LamO P v hb w hS) := by
  have e := epsO_eq_one P v hb h0 hodd hfib hnegO a
  have e2 : Eqv (epsO P v * epsO P v) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects e e) (mul_one_eqv _)
  exact eqv_trans (eqv_trans (eqv_symm (one_mul_eqv' _)) (mul_respects (eqv_symm e) (eqv_refl _)))
    (LamO_symm P v hb e2 w hS hS')

end Odd

/-! ## The terms of `Ψ₁(1/N)` -/

/-- `(n+2) e^{−x} ≤ (1/4)(n+1)^{−2}` once `4(n+1)²(n+2) ≤ e^x`. -/
theorem expneg_le_ofW {x : R} (n : Nat) (hB : R.Le (R.ofQ (mq (4 * ((n + 1) * (n + 1)) * (n + 1 + 1)))) (R.exp x)) :
    R.Le (R.ofQ (mq (n + 1 + 1)) * R.exp (-x)) (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3 * (invSucc n * invSucc n))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have e0 : R.Eqv (R.ofQ (mq (n + 1 + 1)))
      (R.ofQ (invSucc 3 * (invSucc n * invSucc n)) * R.ofQ (mq (4 * ((n + 1) * (n + 1)) * (n + 1 + 1)))) :=
    RE.eqv [] (e1 := .const (mq (n + 1 + 1)))
      (e2 := .mul (.const (invSucc 3 * (invSucc n * invSucc n))) (.const (mq (4 * ((n + 1) * (n + 1)) * (n + 1 + 1)))))
      fun v => by qrz
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv e0) (R.mul_le_mul_left' hc0 hB))
    (R.exp_nonneg _)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.exp_mul_exp_neg _)) (RE.eqv [R.ofQ (invSucc 3 * (invSucc n * invSucc n))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))) ?_
  exact R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const (invSucc 3 * (invSucc n * invSucc n)))
    (e2 := .mul (.const (invSucc 3)) (.const (invSucc n * invSucc n))) fun _ => Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (inv_sq_rpow n)))

/-- **The tail terms of `Ψ₁(1/N)`**: `(m+2) e^{−π(m+2)²/N} ≤ e^{−π/N} (1/4)(m+1)^{−2}` once
  `4(m+1)²(m+2) ≤ e^{3(m+1)(m+3)/N}`. -/
theorem qtoN_bd (P m : Nat)
    (hB : R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1)) * (m + 1 + 1)))) (R.exp (R.ofQ (qNc P m)))) :
    R.Le (norm (qto (-R.lnat P) (m + 1)))
      (R.exp (-(R.pi * R.ofQ (invSucc P))) * (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m)) := by
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1 + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (norm (qto (-R.lnat P) (m + 1)))
      (R.ofQ (mq (m + 1 + 1)) * (R.exp (-(R.pi * R.ofQ (invSucc P))) *
        R.exp (-(R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3))))))) := by
    refine R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hA0) ?_)
    refine R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_of_nonneg (R.exp_nonneg _)) ?_)
    exact R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (qtN_exp P m))
      (RE.eqv [R.pi * R.ofQ (invSucc P), R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))]
        (e1 := .neg (.add (.var 0) (.var 1)))
        (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring))) (R.exp_add _ _)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans e1 (RE.eqv [R.ofQ (mq (m + 1 + 1)),
      R.exp (-(R.pi * R.ofQ (invSucc P))), R.exp (-(R.pi * R.ofQ (invSucc P) * R.ofQ (mq ((m + 1) * (m + 3)))))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    fun v => by qring))) ?_
  exact R.mul_le_mul_left' (R.exp_nonneg _)
    (expneg_le_ofW m (R.le_trans hB (R.exp_mono (qN_le P m))))

/-- `A ≤ e^q` from `6A ≤ q³`. -/
theorem exp_ge_of_cube {q : Q} (hq0 : Q.Le 0 q) {A : Nat} (h : Q.Le (mq 6 * mq A) (1 * q * q * q)) :
    R.Le (R.ofQ (mq A)) (R.exp (R.ofQ q)) := by
  have hp := pw_le_fact_exp (R.ofQ_le hq0) 3
  have h2 : R.Le (R.ofQ (mq 6) * R.ofQ (mq A)) (R.ofQ (mq 6) * R.exp (R.ofQ q)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 6)) (.const (mq A)))
      (e2 := .const (mq 6 * mq A)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (1 * q * q * q)) (e2 := .mul (.mul (.mul (.const 1) (.const q)) (.const q)) (.const q))
        fun _ => Q.eqv_refl _)) hp))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq A))
    (e2 := .mul (.const (invSucc 5)) (.mul (.const (mq 6)) (.const (mq A)))) fun v => by qrz))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 5) h2) (R.le_of_eqv (RE.eqv [R.exp (R.ofQ q)]
      (e1 := .mul (.const (invSucc 5)) (.mul (.const (mq 6)) (.var 0))) (e2 := .var 0) fun v => by qrz)))

/-- `4(m+1)²(m+2) ≤ e^{3(m+1)(m+3)/N}` from `24N³(m+2) ≤ 27(m+1)(m+3)³`. -/
theorem qN_cube (P m : Nat)
    (h : 24 * ((P + 1) * (P + 1) * (P + 1)) * (m + 2) ≤ 27 * (m + 1) * ((m + 3) * (m + 3) * (m + 3))) :
    R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1)) * (m + 1 + 1)))) (R.exp (R.ofQ (qNc P m))) := by
  refine exp_ge_of_cube (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (ofInt_nonneg _)) ?_
  have hn := Nat.mul_le_mul_left ((m + 1) * (m + 1)) h
  have h3 := Int.ofNat_le.2 hn
  push_cast at h3
  unfold Q.Le mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (invSucc P).num = 1 from rfl, show (invSucc P).den = P + 1 from rfl]
  push_cast
  exact le_of_le_of_eq (le_of_eq_of_le (by iring) h3) (by iring)

/-- The head of `Ψ₁(1/N)`: `‖v(1) · 1 · e^{−π/N}‖ = e^{−π/N}` when `v(1) = 1`. -/
theorem psiO_head (P : Nat) (v : Nat → Int) (hv1 : vN P v (0 + 1) = 1) :
    R.Eqv (norm (ofZ (vN P v (0 + 1)) * qto (-R.lnat P) 0)) (R.exp (-(R.pi * R.ofQ (invSucc P)))) := by
  rw [hv1]
  have e1 : Eqv (ofR (R.ofQ (mq (0 + 1)))) (ofR (R.ofQ 1)) :=
    ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))
  exact R.eqv_trans (norm_respects (eqv_trans (mul_respects ofZ_one (eqv_refl _))
    (eqv_trans (one_mul_eqv' _) (eqv_trans (mul_respects e1 (eqv_refl _)) (eqv_trans (one_mul_eqv' _)
      (qtN0 P)))))) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))

/-- A tail term of `Ψ₁(1/N)` from the exponential certificate. -/
theorem psiO_tail (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) (m : Nat)
    (hB : R.Le (R.ofQ (mq (4 * ((m + 1) * (m + 1)) * (m + 1 + 1)))) (R.exp (R.ofQ (qNc P m)))) :
    R.Le (norm (ofZ (vN P v (m + 1 + 1)) * qto (-R.lnat P) (m + 1)))
      ((R.exp (-(R.pi * R.ofQ (invSucc P))) * R.ofQ (invSucc 3)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) :=
  R.le_trans (norm_mul_le_of (ofZ_le1 (vN_bd' P v hb (m + 1 + 1)).1 (vN_bd' P v hb (m + 1 + 1)).2))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (qtoN_bd P m hB)) (R.le_of_eqv (RE.eqv
      [R.exp (-(R.pi * R.ofQ (invSucc P))), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
      (e1 := .mul (.const (mq 1)) (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.const (invSucc 3))) (.var 1)) fun v => by qrz)))

/-- A vanishing tail term. -/
theorem psiO_tail0 (P : Nat) (v : Nat → Int) (m : Nat) (hz : vN P v (m + 1 + 1) = 0) :
    R.Le (norm (ofZ (vN P v (m + 1 + 1)) * qto (-R.lnat P) (m + 1)))
      ((R.exp (-(R.pi * R.ofQ (invSucc P))) * R.ofQ (invSucc 3)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  rw [hz]
  exact R.le_of_eqv_of_le (norm_respects (ofZ_zero_mul _)) (R.le_of_eqv_of_le (norm_ofR _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_refl _)) (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _)
      (R.ofQ_le (invSucc_nonneg _))) (R.rpow_nonneg _ m))))

theorem cert3o_0 : R.Le (R.ofQ (mq (4 * ((0 + 1) * (0 + 1)) * (0 + 1 + 1)))) (R.exp (R.ofQ (qNc 2 0))) :=
  exp_ge_cert (by unfold Q.Le; decide) 30 (K := 30) (by decide) (by decide +kernel)

theorem cert4o_1 : R.Le (R.ofQ (mq (4 * ((1 + 1) * (1 + 1)) * (1 + 1 + 1)))) (R.exp (R.ofQ (qNc 3 1))) :=
  exp_ge_cert (by unfold Q.Le; decide) 30 (K := 30) (by decide) (by decide +kernel)

theorem cube3_tail (k : Nat) :
    24 * ((2 + 1) * (2 + 1) * (2 + 1)) * (k + 1 + 2) ≤ 27 * (k + 1 + 1) * ((k + 1 + 3) * (k + 1 + 3) * (k + 1 + 3)) := by
  have h1 : 64 ≤ (k + 1 + 3) * (k + 1 + 3) * (k + 1 + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ k + 1 + 3 by omega) (show 4 ≤ k + 1 + 3 by omega))
      (show 4 ≤ k + 1 + 3 by omega)
  have h2 := Nat.mul_le_mul_left (27 * (k + 1 + 1)) h1
  generalize (k + 1 + 3) * (k + 1 + 3) * (k + 1 + 3) = X at h2
  have : 27 * (k + 1 + 1) * 64 = 1728 * k + 3456 := by iring
  omega

theorem cube4_tail (k : Nat) :
    24 * ((3 + 1) * (3 + 1) * (3 + 1)) * (k + 3 + 2) ≤ 27 * (k + 3 + 1) * ((k + 3 + 3) * (k + 3 + 3) * (k + 3 + 3)) := by
  have h1 : 216 ≤ (k + 3 + 3) * (k + 3 + 3) * (k + 3 + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul (show 6 ≤ k + 3 + 3 by omega) (show 6 ≤ k + 3 + 3 by omega))
      (show 6 ≤ k + 3 + 3 by omega)
  have h2 := Nat.mul_le_mul_left (27 * (k + 3 + 1)) h1
  have e1 : 24 * ((3 + 1) * (3 + 1) * (3 + 1)) * (k + 3 + 2) = 1536 * k + 7680 := by iring
  have e2 : 27 * (k + 3 + 1) * 216 = 5832 * k + 23328 := by iring
  rw [e1]
  generalize (k + 3 + 3) * (k + 3 + 3) * (k + 3 + 3) = X at h2 ⊢
  omega

/-! ## `Ψ₁(1/N)` is apart from `0` for `N = 3, 4` -/

/-- **`Ψ₁(1/3) = Σ χ₃(m) m e^{−πm²/3}` is apart from `0`.** -/
def psi3o_apart : Apart0 (PsiO 2 chi3v chi3_bd (-R.lnat 2)) :=
  apart_of_head _ (psiNE_bd 2) (psiO_head 2 chi3v (by decide))
    (fun m => match m with
      | 0 => psiO_tail 2 chi3v chi3_bd 0 cert3o_0
      | k + 1 => psiO_tail 2 chi3v chi3_bd (k + 1) (qN_cube 2 (k + 1) (cube3_tail k)))
    (psiN_hc0 2)

/-- **`Ψ₁(1/4) = Σ χ₄(m) m e^{−πm²/4}` is apart from `0`.** -/
def psi4o_apart : Apart0 (PsiO 3 chi4v chi4_bd (-R.lnat 3)) :=
  apart_of_head _ (psiNE_bd 3) (psiO_head 3 chi4v (by decide))
    (fun m => match m with
      | 0 => psiO_tail0 3 chi4v 0 (by decide)
      | 1 => psiO_tail 3 chi4v chi4_bd 1 cert4o_1
      | 2 => psiO_tail0 3 chi4v 2 (by decide)
      | k + 3 => psiO_tail 3 chi4v chi4_bd (k + 3) (qN_cube 3 (k + 3) (cube4_tail k)))
    (psiN_hc0 3)

/-- **Gauss's sign for `χ₃`: `τ(χ₃) = i√3`** (as `ε = −iτ/√3 = 1`). -/
theorem epsO_one_chi3 : Eqv (epsO 2 chi3v) (ofR (R.ofQ 1)) :=
  epsO_eq_one 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss (by decide) psi3o_apart

/-- **Gauss's sign for `χ₄`: `τ(χ₄) = 2i`** (as `ε = −iτ/2 = 1`). -/
theorem epsO_one_chi4 : Eqv (epsO 3 chi4v) (ofR (R.ofQ 1)) :=
  epsO_eq_one 3 chi4v chi4_bd (by decide) (by decide) chi4_gauss (by decide) psi4o_apart

/-- **`Λ(1 − s, χ₃) = Λ(s, χ₃)`** for the odd character mod 3 (`s = 2w − 1`). -/
theorem LamO_fe_chi3 (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf3 + -w)) (R.ofQ (mq S'))) :
    Eqv (LamO 2 chi3v chi3_bd (hf3 + -w) hS') (LamO 2 chi3v chi3_bd w hS) :=
  LamO_fe_one 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss (by decide) psi3o_apart w hS hS'

/-- **`Λ(1 − s, χ₄) = Λ(s, χ₄)`** for the odd character mod 4 (`s = 2w − 1`). -/
theorem LamO_fe_chi4 (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf3 + -w)) (R.ofQ (mq S'))) :
    Eqv (LamO 3 chi4v chi4_bd (hf3 + -w) hS') (LamO 3 chi4v chi4_bd w hS) :=
  LamO_fe_one 3 chi4v chi4_bd (by decide) (by decide) chi4_gauss (by decide) psi4o_apart w hS hS'

end Cx

end TDLean.Constructive
