/-
  TDLean.Constructive.CxLMellin3 -- **W1346: the folded Mellin transform of an even character**
  (Dirichlet L-function layer, rung L2k).

  UNCONDITIONAL. Data as in `Cx.theta_chi_real`: a modulus `N = P + 1` and an even integer table `v` with
  separable Gauss sums (the real even characters mod 5 and mod 8 qualify). With `ℓ = log N`,
  `Ψ(x) = Σ_{m≥1} v(m) e^{−πm²x}`, `τ = Σ_{t<N} v(t) e(t/N)` and `ε = τ/√N = τ e^{−ℓ/2}` (`Cx.epsT`):
  * `Cx.theta_u_chi`: `Ψ(e^{−u}/N) = τ e^{(u−ℓ)/2} Ψ(e^u/N)` for every real `u` (the theta transformation of
    `Cx.theta_chi_real` in the Mellin variable);
  * the fold, for `u ≥ 0`: `e^{−wu}Ψ(e^{−u}/N) = ε e^{(1/2−w)u} Ψ(e^u/N)` (`Cx.fold_neg_chi`);
  * **`Cx.fe_mellin_chi`**: for `Re w ≥ 1/2 + 1/(j+1)`,
    `N^w π^{−w} Γ(w) L(2w, v) = I(w) + ε I(1/2 − w)`, `I(v) = ∫_0^∞ e^{vu} Ψ(e^u/N) du` (`Cx.Iv`),
    whose right side is defined for **every** `w`: the continuation of the completed `L(s, χ)`, `s = 2w`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Splitting the terms -/

theorem thTw_split (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thTw c w m t) (exp (w * ofR t) * (ofZ (c (m + 1)) * qt t m)) :=
  eqv_trans (mul_respects (eqv_refl _) (thT_split w m t)) (lmc_alg _ _ _)

theorem tsumF_split {c : Nat → Int} {w : Cx} {K j : Nat} (hP : TPB (thTw c w) K j) (t : R) {K' j' : Nat}
    (hq : DBound (fun m => ofZ (c (m + 1)) * qt t m) K' j') :
    Eqv (tsumF (thTw c w) hP t) (exp (w * ofR t) * dLim _ hq) := by
  unfold tsumF
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (w * ofR t)) hq) fun m => thTw_split c w m t)
    (dLim_cmul _ hq _)

theorem expsh_alg (v : Cx) (ℓ u : R) : Eqv (v * ofR ℓ + v * ofR (u + -ℓ)) (v * ofR u) :=
  ⟨RE.eqv [v.re, v.im, ℓ, u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 2)))) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))) fun v => by qringc,
   RE.eqv [v.re, v.im, ℓ, u]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
        (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 3) (.neg (.var 2))))))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))) fun v => by qringc⟩

theorem expsh (v : Cx) (ℓ u : R) : Eqv (exp (v * ofR ℓ) * exp (v * ofR (u + -ℓ))) (exp (v * ofR u)) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (expsh_alg v ℓ u))

theorem assoc_exp (E F X : Cx) (G : Cx) (h : Eqv (E * F) G) : Eqv (E * (F * X)) (G * X) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects h (eqv_refl _))

/-- `H_v(u) = e^{vu} Σ c(m) e^{−πm²e^{u−ℓ}}` for `u ≥ 0`. -/
theorem Hv_split {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) {K' j' : Nat}
    (hq : DBound (fun m => ofZ (c (m + 1)) * qt (u + -R.lnat P) m) K' j') :
    Eqv (Hv c hc v hS P u) (exp (v * ofR u) * dLim _ hq) := by
  unfold Hv tsumR
  refine eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) hq) fun m => ?_) (dLim_cmul _ hq _)
  show Eqv (exp (v * ofR (R.lnat P)) * thTw c v m (R.rpos u + -R.lnat P)) _
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
    (thT_respects_u v m (R.add_respects (R.rpos_of_nonneg hu) (R.eqv_refl _)))) (thTw_split c v m _)))
    (assoc_exp _ _ _ _ (expsh v _ u))

/-! ## The right half -/

theorem fold_pos_chi {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) (P : Nat)
    {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (exp (w * ofR (R.lnat P)) * tsumF (thTw c w) (thTw_tpb hc hσ hS) (u + -R.lnat P))
      (Hv c hc w hS P u) := by
  have hq := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1))
    (qt_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  exact eqv_trans (mul_respects (eqv_refl _) (tsumF_split _ _ hq)) (eqv_trans
    (assoc_exp _ _ _ _ (expsh w _ u)) (eqv_symm (Hv_split hc w hS P hu hq)))

/-! ## The theta transformation in the Mellin variable -/

theorem ofR_one_mul (z y : R) (A : Cx) (h : R.Eqv (z * y) (R.ofQ 1)) : Eqv (ofR z * (ofR y * A)) A :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (eqv_symm (ofR_mul' z y))
    (ofR_respects' h)) (eqv_refl _)) (one_mul_eqv' A))

theorem ychi_alg {h u ℓ : R} (hu2 : R.Eqv (h + h) (u + -ℓ)) :
    R.Eqv ((-h + -h) + (-ℓ + -ℓ)) (-u + -ℓ) :=
  R.eqv_trans (RE.eqv [h, ℓ] (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.neg (.var 1))
      (.neg (.var 1)))) (e2 := .add (.neg (.add (.var 0) (.var 0))) (.add (.neg (.var 1)) (.neg (.var 1))))
      fun v => by qring)
    (R.eqv_trans (R.add_respects (R.neg_respects hu2) (R.eqv_refl _)) (RE.eqv [u, ℓ]
      (e1 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.add (.neg (.var 1)) (.neg (.var 1))))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring))

/-- `e^{−h}e^{−h}/N² = e^{−u−ℓ}` and `e^h e^h = e^{u−ℓ}` when `h + h = u − ℓ`, `ℓ = log N`. -/
theorem ychi_sq {h u : R} (P : Nat) (hu2 : R.Eqv (h + h) (u + -R.lnat P)) :
    R.Eqv (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) (R.exp (-u + -R.lnat P)) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (RE.eqv []
    (e1 := .const (invSucc P * invSucc P)) (e2 := .mul (.const (invSucc P)) (.const (invSucc P)))
    fun _ => Q.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_neg_lnat P))
      (R.eqv_symm (R.exp_neg_lnat P))) (R.eqv_symm (R.exp_add _ _)))))
    (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (ychi_alg hu2)))

theorem zchi_sq {h u ℓ : R} (hu2 : R.Eqv (h + h) (u + -ℓ)) : R.Eqv (R.exp h * R.exp h) (R.exp (u + -ℓ)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects hu2)

/-! ## Scalar identities for the fold -/

theorem s0fold_alg (w : Cx) (u ℓ : R) : Eqv (w * ofR ℓ + w * ofR (-u + -ℓ)) (-(w * ofR u)) :=
  ⟨RE.eqv [w.re, w.im, ℓ, u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.mul (.var 0) (.add (.neg (.var 3)) (.neg (.var 2)))) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))) fun v => by qringc,
   RE.eqv [w.re, w.im, ℓ, u]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
        (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.neg (.var 3)) (.neg (.var 2))))))
      (e2 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))) fun v => by qringc⟩

theorem s1fold_alg (w : Cx) (u ℓ : R) :
    Eqv (-(w * ofR u) + ofR (R.ofQ (invSucc 1) * (u + -ℓ)))
      (ofR (-(R.ofQ (invSucc 1) * ℓ)) + (hf + -w) * ofR u) :=
  ⟨RE.eqv [w.re, w.im, u, ℓ]
      (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 3)))
        (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.var 2))
          (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0))))) fun v => by qrz,
   RE.eqv [w.re, w.im, u, ℓ]
      (e1 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.const 0))
      (e2 := .add (.const 0) (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.const 0))
        (.mul (.add (.const 0) (.neg (.var 1))) (.var 2)))) fun v => by qrz⟩

theorem s1fold_exp (w : Cx) (u ℓ : R) :
    Eqv (exp (-(w * ofR u)) * ofR (R.exp (R.ofQ (invSucc 1) * (u + -ℓ))))
      (ofR (R.exp (-(R.ofQ (invSucc 1) * ℓ))) * exp ((hf + -w) * ofR u)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_ofR _))) (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects (s1fold_alg w u ℓ)) (eqv_trans (exp_add _ _)
      (mul_respects (exp_ofR _) (eqv_refl _)))))

theorem comm4f (E Y T B : Cx) : Eqv ((E * Y) * (T * B)) ((T * E) * (Y * B)) :=
  eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (lmc_alg Y T B))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (mul_comm _ _) (eqv_refl _))))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)

include hb h0 hz hev hfib hneg in
/-- **The theta transformation in the Mellin variable**: `Ψ(e^{−u}/N) = τ e^{(u−ℓ)/2} Ψ(e^u/N)`. -/
theorem theta_u_chi (u : R) {K j K' j' : Nat}
    (hA : DBound (fun m => ofZ (vN P v (m + 1)) * qt (-u + -R.lnat P) m) K j)
    (hB : DBound (fun m => ofZ (vN P v (m + 1)) * qt (u + -R.lnat P) m) K' j') :
    Eqv (dLim _ hA) (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat P))) * (tauGc P v * dLim _ hB)) := by
  generalize hhd : R.ofQ (invSucc 1) * (u + -R.lnat P) = h
  have hu2 : R.Eqv (h + h) (u + -R.lnat P) := by rw [← hhd]; exact half_add _
  have hb' := exp_two_bounds (R.abs_le_bound1 (-h))
  have e1 := ychi_sq P hu2
  have e2 := zchi_sq hu2
  have t1 : ∀ m, Eqv (ptw (vN P v) (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      (ofZ (vN P v (m + 1)) * qt (-u + -R.lnat P) m) := fun m =>
    mul_respects (eqv_refl _) (eqv_trans (pt_respects e1 m) (eqv_symm (qt_pt _ m)))
  have t2 : ∀ m, Eqv (ptw (vN P v) (R.exp h * R.exp h) m) (ofZ (vN P v (m + 1)) * qt (u + -R.lnat P) m) :=
    fun m => mul_respects (eqv_refl _) (eqv_trans (pt_respects e2 m) (eqv_symm (qt_pt _ m)))
  have h1 : DBound (ptw (vN P v) (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P))) K j :=
    fun n => R.le_of_eqv_of_le (norm_respects (t1 n)) (hA n)
  have h2 : DBound (ptw (vN P v) (R.exp h * R.exp h)) K' j' :=
    fun n => R.le_of_eqv_of_le (norm_respects (t2 n)) (hB n)
  have th := theta_chi_real P v hb h0 hz hev hfib hneg _ (R.exp_mul_exp_neg h) (R.exp_nonneg _)
    hb'.1 hb'.2 h1 h2
  have c1 := dLim_congr h1 hA t1
  have c2 := dLim_congr h2 hB t2
  have th' : Eqv (ofR (R.exp (-h)) * dLim _ hA) (tauGc P v * dLim _ hB) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm c1)) (eqv_trans th (mul_respects (eqv_refl _) c2))
  exact eqv_trans (eqv_symm (ofR_one_mul _ _ _ (R.exp_mul_exp_neg h))) (mul_respects (eqv_refl _) th')

/-- **`ε = τ/√N = τ e^{−ℓ/2}`**. -/
def epsT : Cx := tauGc P v * ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat P)))

include hb h0 hz hev hfib hneg in
/-- **The fold** (for `u ≥ 0`): `e^{−wu}Ψ(e^{−u}/N) = ε e^{(1/2−w)u} Ψ(e^u/N)`. -/
theorem fold_neg_chi {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (exp (w * ofR (R.lnat P)) * tsumF (thTw (vN P v) w) (thTw_tpb (vN_bd' P v hb) hσ hS)
        (-u + -R.lnat P))
      (epsT P v * Hv (vN P v) (vN_bd' P v hb) (hf + -w) (norm_hfw hS) P u) := by
  have hc := vN_bd' P v hb
  have hA := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => hc (i + 1))
    (qt_dbound (R.abs_le_bound1 (-u + -R.lnat P)))
  have hB := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => hc (i + 1))
    (qt_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  have th := theta_u_chi P v hb h0 hz hev hfib hneg u hA hB
  have s0 : Eqv (exp (w * ofR (R.lnat P)) * exp (w * ofR (-u + -R.lnat P))) (exp (-(w * ofR u))) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (s0fold_alg w u _))
  refine eqv_trans (mul_respects (eqv_refl _) (tsumF_split _ _ hA)) (eqv_trans (assoc_exp _ _ _ _ s0)
    (eqv_trans (mul_respects (eqv_refl _) th) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_respects (s1fold_exp w u _) (eqv_refl _)) (eqv_trans (comm4f _ _ _ _)
        (mul_respects (eqv_refl _) (eqv_symm (Hv_split hc (hf + -w) (norm_hfw hS) P hu hB))))))))

include hb h0 hz hev hfib hneg in
/-- **The completed `L(s, χ)`, folded**: for `Re w ≥ 1/2 + 1/(j+1)` (`s = 2w`),
  `N^w π^{−w} Γ(w) L(2w, v) = I(w) + ε I(1/2 − w)`, `I(v) = ∫_0^∞ e^{vu} Ψ(e^u/N) du`, `ε = τ/√N`. -/
theorem fe_mellin_chi {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (exp (w * ofR (R.lnat P)) * ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) *
        Lw (vN P v) (vN_bd' P v hb) (zhalf_of hσ)))
      (Iv (vN P v) (vN_bd' P v hb) w hS P +
        epsT P v * Iv (vN P v) (vN_bd' P v hb) (hf + -w) (norm_hfw hS) P) := by
  have hc := vN_bd' P v hb
  have M := mellin_psiw_N hc hσ hS P
  refine eqv_trans (eqv_symm M) ?_
  unfold LInt Iv
  have U2 := locuc_cmul (epsT P v) (Hv_locuc (vN P v) hc (hf + -w) (norm_hfw hS) P)
  have D2 := rdecay_cmul' (epsT P v) (Hv_rdecay (vN P v) hc (hf + -w) (norm_hfw hS) P)
  exact add_respects (HInt_congr_nonneg _ _ (Hv_locuc _ hc w hS P) (Hv_rdecay _ hc w hS P)
      fun u hu => fold_pos_chi hc hσ hS P hu)
    (eqv_trans (HInt_congr_nonneg _ _ U2 D2 fun u hu => fold_neg_chi P v hb h0 hz hev hfib hneg hσ hS hu)
      (HInt_cmul _ _ _ U2 D2))

end Chi

end Cx

end TDLean.Constructive
