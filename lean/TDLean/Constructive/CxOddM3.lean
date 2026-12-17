/-
  TDLean.Constructive.CxOddM3 -- **W1361: the folded Mellin transform of an odd character**
  (Dirichlet L-function layer, odd characters, rung L3k).

  UNCONDITIONAL. Data as in `Cx.theta_odd_real`: a modulus `N = P + 1` and an odd integer table `v` with
  separable Gauss sums (the odd characters mod 3 and mod 4 qualify). With `ℓ = log N`,
  `Ψ₁(x) = Σ_{m≥1} v(m) m e^{−πm²x}`, `τ' = −iτ` and `ε = τ'/√N = N τ' e^{−3ℓ/2}` (`Cx.epsO`):
  * `Cx.theta_u_odd`: `Ψ₁(e^{−u}/N) = N τ' e^{3(u−ℓ)/2} Ψ₁(e^u/N)` for every real `u`;
  * the fold, for `u ≥ 0`: `e^{−wu}Ψ₁(e^{−u}/N) = ε e^{(3/2−w)u} Ψ₁(e^u/N)` (`Cx.fold_neg_odd`);
  * **`Cx.fe_mellin_odd`**: for `Re w ≥ 1 + 1/(j+1)`,
    `N^w π^{−w} Γ(w) L(2w − 1, v) = I₁(w) + ε I₁(3/2 − w)`, `I₁(v) = ∫_0^∞ e^{vu} Ψ₁(e^u/N) du` (`Cx.Ivo`),
    whose right side is defined for **every** `w`: with `s = 2w − 1` this is the completed
    `(N/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ)`, continued to all `s`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Splitting the terms -/

/-- `(m+1) e^{−π(m+1)²e^u}`. -/
abbrev qto (u : R) (m : Nat) : Cx := ofR (R.ofQ (mq (m + 1))) * qt u m

theorem qto_dbound {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) : DBound (qto u) (p1K (eB A)) 0 :=
  fun n => R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (qt_pt u n)))
    (pto_dbound (eB A) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .const (gx 0 (eB A))) (e2 := .const (invSucc (eB A))) fun v => by
        simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
        push_cast; iring)) (exp_two_bounds hu).1) n)

theorem thTo_split (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thTo c w m t) (exp (w * ofR t) * (ofZ (c (m + 1)) * qto t m)) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (thT_split w m t)))
    (CE.eqv [ofZ (c (m + 1)), ofR (R.ofQ (mq (m + 1))), exp (w * ofR t), qt t m]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering))

theorem tsumFo_split {c : Nat → Int} {w : Cx} {K j : Nat} (hP : TPB (thTo c w) K j) (t : R) {K' j' : Nat}
    (hq : DBound (fun m => ofZ (c (m + 1)) * qto t m) K' j') :
    Eqv (tsumF (thTo c w) hP t) (exp (w * ofR t) * dLim _ hq) := by
  unfold tsumF
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (w * ofR t)) hq) fun m => thTo_split c w m t)
    (dLim_cmul _ hq _)

/-- `H_v(u) = e^{vu} Σ c(m) m e^{−πm²e^{u−ℓ}}` for `u ≥ 0`. -/
theorem Hvo_split {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) {K' j' : Nat}
    (hq : DBound (fun m => ofZ (c (m + 1)) * qto (u + -R.lnat P) m) K' j') :
    Eqv (Hvo c hc v hS P u) (exp (v * ofR u) * dLim _ hq) := by
  unfold Hvo tsumR
  refine eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) hq) fun m => ?_) (dLim_cmul _ hq _)
  show Eqv (exp (v * ofR (R.lnat P)) * thTo c v m (R.rpos u + -R.lnat P)) _
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (thT_respects_u v m (R.add_respects (R.rpos_of_nonneg hu) (R.eqv_refl _))))) (thTo_split c v m _)))
    (assoc_exp _ _ _ _ (expsh v _ u))

/-! ## The right half -/

theorem fold_pos_odd {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (SigO j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) (P : Nat)
    {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (exp (w * ofR (R.lnat P)) * tsumF (thTo c w) (thTo_tpb hc hσ hS) (u + -R.lnat P))
      (Hvo c hc w hS P u) := by
  have hq := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1))
    (qto_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  exact eqv_trans (mul_respects (eqv_refl _) (tsumFo_split _ _ hq)) (eqv_trans
    (assoc_exp _ _ _ _ (expsh w _ u)) (eqv_symm (Hvo_split hc w hS P hu hq)))

/-! ## Scalar identities for the odd fold -/

/-- `3/2`. -/
abbrev hf3 : Cx := ofR (R.ofQ (mq 3 * invSucc 1))

theorem norm_hf3_le : R.Le (norm hf3) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le
    (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 1)))) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))

theorem norm_hf3w {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (hf3 + -w)) (R.ofQ (mq (2 + S))) :=
  bd_add norm_hf3_le (bd_neg hS)

theorem s3fold_alg (w : Cx) (u ℓ : R) :
    Eqv (-(w * ofR u) + ofR (R.ofQ (mq 3 * invSucc 1) * (u + -ℓ)))
      (ofR (-(R.ofQ (mq 3 * invSucc 1) * ℓ)) + (hf3 + -w) * ofR u) :=
  ⟨RE.eqv [w.re, w.im, u, ℓ]
      (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.mul (.const (mq 3 * invSucc 1)) (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 3)))
        (.add (.mul (.add (.const (mq 3 * invSucc 1)) (.neg (.var 0))) (.var 2))
          (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0))))) fun v => by qrz,
   RE.eqv [w.re, w.im, u, ℓ]
      (e1 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.const 0))
      (e2 := .add (.const 0) (.add (.mul (.add (.const (mq 3 * invSucc 1)) (.neg (.var 0))) (.const 0))
        (.mul (.add (.const 0) (.neg (.var 1))) (.var 2)))) fun v => by qrz⟩

theorem s3fold_exp (w : Cx) (u ℓ : R) :
    Eqv (exp (-(w * ofR u)) * ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -ℓ))))
      (ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * ℓ))) * exp ((hf3 + -w) * ofR u)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_ofR _))) (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects (s3fold_alg w u ℓ)) (eqv_trans (exp_add _ _)
      (mul_respects (exp_ofR _) (eqv_refl _)))))

/-- `e^h (e^h e^h) = e^{3(u−ℓ)/2}` when `h + h = u − ℓ`. -/
theorem zcube {h u ℓ : R} (hu2 : R.Eqv (h + h) (u + -ℓ)) :
    R.Eqv (R.exp h * (R.exp h * R.exp h)) (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -ℓ))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (R.eqv_trans
    (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (R.eqv_trans (RE.eqv [h]
      (e1 := .add (.var 0) (.add (.var 0) (.var 0))) (e2 := .mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.var 0)))
      fun v => by qrv) (R.mul_respects (R.eqv_refl _) hu2))))

theorem cube_one {z y : R} (h : R.Eqv (z * y) (R.ofQ 1)) : R.Eqv (z * (z * z) * (y * (y * y))) (R.ofQ 1) :=
  R.eqv_trans (RE.eqv [z, y] (e1 := .mul (.mul (.var 0) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) fun v => by qring)
    (R.eqv_trans (R.mul_respects h (R.mul_respects h h)) (RE.eqv [] (e1 := .mul (.const 1) (.mul (.const 1) (.const 1)))
      (e2 := .const 1) fun v => by qrv))

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)

/-- `N τ'`. -/
abbrev tauN : Cx := ofR (R.ofQ (mq (P + 1))) * tauO P v

include hb h0 hodd hfib hnegO in
/-- **The odd theta transformation in the Mellin variable**: `Ψ₁(e^{−u}/N) = e^{3(u−ℓ)/2} N τ' Ψ₁(e^u/N)`. -/
theorem theta_u_odd (u : R) {K j K' j' : Nat}
    (hA : DBound (fun m => ofZ (vN P v (m + 1)) * qto (-u + -R.lnat P) m) K j)
    (hB : DBound (fun m => ofZ (vN P v (m + 1)) * qto (u + -R.lnat P) m) K' j') :
    Eqv (dLim _ hA) (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) * (tauN P v * dLim _ hB)) := by
  generalize hhd : R.ofQ (invSucc 1) * (u + -R.lnat P) = h
  have hu2 : R.Eqv (h + h) (u + -R.lnat P) := by rw [← hhd]; exact half_add _
  have hb' := exp_two_bounds (R.abs_le_bound1 (-h))
  have e1 := ychi_sq P hu2
  have e2 := zchi_sq hu2
  have t1 : ∀ m, Eqv (ptw1 (vN P v) (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      (ofZ (vN P v (m + 1)) * qto (-u + -R.lnat P) m) := fun m =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (pt_respects e1 m) (eqv_symm (qt_pt _ m))))
  have t2 : ∀ m, Eqv (ptw1 (vN P v) (R.exp h * R.exp h) m) (ofZ (vN P v (m + 1)) * qto (u + -R.lnat P) m) :=
    fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (pt_respects e2 m) (eqv_symm (qt_pt _ m))))
  have h1 : DBound (ptw1 (vN P v) (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P))) K j :=
    fun n => R.le_of_eqv_of_le (norm_respects (t1 n)) (hA n)
  have h2 : DBound (ptw1 (vN P v) (R.exp h * R.exp h)) K' j' :=
    fun n => R.le_of_eqv_of_le (norm_respects (t2 n)) (hB n)
  have th := theta_odd_real P v hb h0 hodd hfib hnegO _ (R.exp_mul_exp_neg h) (R.exp_nonneg _)
    hb'.1 hb'.2 h1 h2
  have c1 := dLim_congr h1 hA t1
  have c2 := dLim_congr h2 hB t2
  have th' : Eqv (ofR (R.exp (-h) * (R.exp (-h) * R.exp (-h))) * dLim _ hA) (tauN P v * dLim _ hB) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm c1)) (eqv_trans th (mul_respects (eqv_refl _) c2))
  exact eqv_trans (eqv_symm (ofR_one_mul _ _ _ (cube_one (R.exp_mul_exp_neg h))))
    (mul_respects (ofR_respects' (zcube hu2)) th')

/-- **`ε = τ'/√N = N τ' e^{−3ℓ/2}`**, `τ' = −iτ`. -/
def epsO : Cx := tauN P v * ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat P)))

include hb h0 hodd hfib hnegO in
/-- **The odd fold** (for `u ≥ 0`): `e^{−wu}Ψ₁(e^{−u}/N) = ε e^{(3/2−w)u} Ψ₁(e^u/N)`. -/
theorem fold_neg_odd {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (SigO j)) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (exp (w * ofR (R.lnat P)) * tsumF (thTo (vN P v) w) (thTo_tpb (vN_bd' P v hb) hσ hS)
        (-u + -R.lnat P))
      (epsO P v * Hvo (vN P v) (vN_bd' P v hb) (hf3 + -w) (norm_hf3w hS) P u) := by
  have hc := vN_bd' P v hb
  have hA := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => hc (i + 1))
    (qto_dbound (R.abs_le_bound1 (-u + -R.lnat P)))
  have hB := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => hc (i + 1))
    (qto_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  have th := theta_u_odd P v hb h0 hodd hfib hnegO u hA hB
  have s0 : Eqv (exp (w * ofR (R.lnat P)) * exp (w * ofR (-u + -R.lnat P))) (exp (-(w * ofR u))) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (s0fold_alg w u _))
  refine eqv_trans (mul_respects (eqv_refl _) (tsumFo_split _ _ hA)) (eqv_trans (assoc_exp _ _ _ _ s0)
    (eqv_trans (mul_respects (eqv_refl _) th) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_respects (s3fold_exp w u _) (eqv_refl _)) (eqv_trans (comm4f _ _ _ _)
        (mul_respects (eqv_refl _) (eqv_symm (Hvo_split hc (hf3 + -w) (norm_hf3w hS) P hu hB))))))))

include hb h0 hodd hfib hnegO in
/-- **The completed odd `L(s, χ)`, folded**: for `Re w ≥ 1 + 1/(j+1)` (`s = 2w − 1`),
  `N^w π^{−w} Γ(w) L(2w − 1, v) = I₁(w) + ε I₁(3/2 − w)`, `ε = −iτ/√N`. -/
theorem fe_mellin_odd {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (SigO j)) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (exp (w * ofR (R.lnat P)) * ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of (sigO_base hσ)) hS) *
        Lw (vN P v) (vN_bd' P v hb) (zhalf_odd hσ)))
      (Ivo (vN P v) (vN_bd' P v hb) w hS P +
        epsO P v * Ivo (vN P v) (vN_bd' P v hb) (hf3 + -w) (norm_hf3w hS) P) := by
  have hc := vN_bd' P v hb
  have M := mellin_psio_N hc hσ hS P
  refine eqv_trans (eqv_symm M) ?_
  unfold LInt Ivo
  have U2 := locuc_cmul (epsO P v) (Hvo_locuc (vN P v) hc (hf3 + -w) (norm_hf3w hS) P)
  have D2 := rdecay_cmul' (epsO P v) (Hvo_rdecay (vN P v) hc (hf3 + -w) (norm_hf3w hS) P)
  exact add_respects (HInt_congr_nonneg _ _ (Hvo_locuc _ hc w hS P) (Hvo_rdecay _ hc w hS P)
      fun u hu => fold_pos_odd hc hσ hS P hu)
    (eqv_trans (HInt_congr_nonneg _ _ U2 D2 fun u hu => fold_neg_odd P v hb h0 hodd hfib hnegO hσ hS hu)
      (HInt_cmul _ _ _ U2 D2))

end Odd

end Cx

end TDLean.Constructive
