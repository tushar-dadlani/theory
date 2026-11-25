/-
  TDLean.Constructive.CxLMellin4 -- **W1347: the functional equation of an even real character, up to the root
  number** (Dirichlet L-function layer, rung L2l).

  UNCONDITIONAL. Data as in `Cx.fe_mellin_chi`; `ε = τ/√N` (`Cx.epsT`), `Ψ_N(t) = Σ_{m≥1} v(m) e^{−πm²e^t}`
  (`Cx.PsiNc`), so `Ψ_N(u − ℓ) = Ψ(e^u/N)`.
  * **`Cx.theta_twice`**: applying the theta transformation at `u` and at `−u`, `ε² Ψ(e^u/N) = Ψ(e^u/N)`;
  * **`Cx.eps_sq`**: hence `ε² = 1` (that is, `τ² = N`) as soon as `Ψ(e^u/N)` is apart from `0` at one `u`;
  * `Cx.LamChi w = I(w) + ε I(1/2 − w)`, defined for every `w`, equal to `N^w π^{−w} Γ(w) L(2w, v)` on
    `Re w > 1/2` (`Cx.LamChi_eq`), and **`Cx.LamChi_symm`**: `ε Λ(1/2 − w) = Λ(w)` whenever `ε² = 1`, i.e.
    `Λ(s, χ) = ε Λ(1 − s, χ)` with `s = 2w`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem eps2_alg (a b c : R) (T X : Cx) (h : R.Eqv (a * b) (c * c)) :
    Eqv (ofR a * (T * (ofR b * (T * X)))) ((T * ofR c) * (T * ofR c) * X) := by
  have s3 : Eqv (ofR a * ofR b) (ofR c * ofR c) :=
    eqv_trans (eqv_symm (ofR_mul' a b)) (eqv_trans (ofR_respects' h) (ofR_mul' c c))
  refine eqv_trans (mul_respects (eqv_refl _) (lmc_alg T (ofR b) (T * X))) (eqv_trans
    (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects s3 (eqv_symm (mul_assoc _ _ _)))
      (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ?_ (eqv_refl _)))))
  exact eqv_trans (comm4f _ _ _ _) (mul_respects (eqv_refl _) (mul_comm _ _))

theorem half_exp_alg (u ℓ : R) :
    R.Eqv (R.exp (R.ofQ (invSucc 1) * (-u + -ℓ)) * R.exp (R.ofQ (invSucc 1) * (u + -ℓ)))
      (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * R.exp (-(R.ofQ (invSucc 1) * ℓ))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [u, ℓ]
    (e1 := .add (.mul (.const (invSucc 1)) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))))
    (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 1))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
    fun v => by qrz)) (R.exp_add _ _))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)

/-- `Ψ_N(t) = Σ_{m≥1} v(m) e^{−πm²e^t}`. -/
def PsiNc (t : R) : Cx :=
  dLim (fun m => ofZ (vN P v (m + 1)) * qt t m) (dbound_ofZ_mul (z := fun i => vN P v (i + 1))
    (fun i => vN_bd' P v hb (i + 1)) (qt_dbound (R.abs_le_bound1 t)))

theorem PsiN_respects {t t' : R} (h : R.Eqv t t') : Eqv (PsiNc P v hb t) (PsiNc P v hb t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (ofR_respects' (R.exp_respects (R.neg_respects
    (R.mul_respects (R.eqv_refl _) (R.exp_respects h)))))

include h0 hz hev hfib hneg in
/-- **The theta transformation applied twice**: `ε² Ψ(e^u/N) = Ψ(e^u/N)`. -/
theorem theta_twice (u : R) :
    Eqv ((epsT P v * epsT P v) * PsiNc P v hb (u + -R.lnat P)) (PsiNc P v hb (u + -R.lnat P)) := by
  have T1 := theta_u_chi P v hb h0 hz hev hfib hneg u
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (-u + -R.lnat P))))
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (u + -R.lnat P))))
  have T2 := theta_u_chi P v hb h0 hz hev hfib hneg (-u)
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (-(-u) + -R.lnat P))))
    (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd' P v hb (i + 1))
      (qt_dbound (R.abs_le_bound1 (-u + -R.lnat P))))
  change Eqv (PsiNc P v hb (-u + -R.lnat P)) _ at T1
  change Eqv (PsiNc P v hb (-(-u) + -R.lnat P)) (ofR _ * (tauGc P v * PsiNc P v hb (-u + -R.lnat P))) at T2
  have r : Eqv (PsiNc P v hb (u + -R.lnat P)) (PsiNc P v hb (-(-u) + -R.lnat P)) :=
    PsiN_respects P v hb (RE.eqv [u, R.lnat P] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.neg (.var 0))) (.neg (.var 1))) fun v => by qring)
  refine eqv_symm (eqv_trans r (eqv_trans T2 (eqv_trans (mul_respects (eqv_refl _) (mul_respects
    (eqv_refl _) T1)) ?_)))
  unfold epsT
  exact eps2_alg _ _ _ _ _ (half_exp_alg u (R.lnat P))

include h0 hz hev hfib hneg in
/-- **`ε² = 1`** (i.e. `τ² = N`) once `Ψ(e^u/N)` is apart from `0` at a single `u`. -/
theorem eps_sq (u : R) (a : Apart0 (PsiNc P v hb (u + -R.lnat P))) :
    Eqv (epsT P v * epsT P v) (ofR (R.ofQ 1)) := by
  have t := theta_twice P v hb h0 hz hev hfib hneg u
  generalize PsiNc P v hb (u + -R.lnat P) = B at t a
  exact eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv B a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects t (eqv_refl _)) (mul_inv B a))))

/-- **The completed `L(s, χ)`**, `Λ(w) = I(w) + ε I(1/2 − w)` (`s = 2w`), defined for every `w`. -/
def LamChi (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) : Cx :=
  Iv (vN P v) (vN_bd' P v hb) w hS P + epsT P v * Iv (vN P v) (vN_bd' P v hb) (hf + -w) (norm_hfw hS) P

include h0 hz hev hfib hneg in
/-- **`Λ` continues `N^w π^{−w} Γ(w) L(2w, v)`** from `Re w > 1/2`. -/
theorem LamChi_eq {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (exp (w * ofR (R.lnat P)) * ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) *
        Lw (vN P v) (vN_bd' P v hb) (zhalf_of hσ))) (LamChi P v hb w hS) :=
  fe_mellin_chi P v hb h0 hz hev hfib hneg hσ hS

theorem symm_alg (e I1 I2 : Cx) (h : Eqv (e * e) (ofR (R.ofQ 1))) :
    Eqv (e * (I1 + e * I2)) (I2 + e * I1) :=
  eqv_trans (mul_add _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects h (eqv_refl _)) (one_mul_eqv' _)))) (add_comm' _ _))

/-- **The functional equation `ε Λ(1/2 − w) = Λ(w)`**, i.e. `Λ(s, χ) = ε Λ(1 − s, χ)`, whenever `ε² = 1`. -/
theorem LamChi_symm (hε : Eqv (epsT P v * epsT P v) (ofR (R.ofQ 1))) (w : Cx) {S S' : Nat}
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (epsT P v * LamChi P v hb (hf + -w) hS') (LamChi P v hb w hS) := by
  unfold LamChi
  refine eqv_trans (symm_alg _ _ _ hε) (add_respects ?_ (mul_respects (eqv_refl _) ?_))
  · exact Iv_congr _ _ (fe_inv_alg w) _ _ P
  · exact Iv_congr _ _ (eqv_refl _) _ _ P

end Chi

end Cx

end TDLean.Constructive
