/-
  TDLean.Millennium.BSD41Mellin3 -- **BSD, conductor 53792, root number `+1`: the completed `L`-function is
  entire and even under `s ↦ 2 − s`** (choice-free continuation, part 3).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`), with `Ψ(u) = Φ(u − log 41)
  = Σ_{n≥1} cₙ e^{−2πn eᵘ/√53792}` (`Psi41`, `BSD41Mellin1`) and `I₁₇(v) = ∫_0^∞ e^{vu} Ψ(u) du` (`IvC41`,
  holomorphic on every disk, `BSD41Mellin2`):
  * **`mellin41`**: on `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ e^{wu} Ψ(u) du = e^{w log 41} β^{−w} Γ(w) Σ cₙ n^{−w}`
    (`LInt_shiftNeg` moves `∫_ℝ` by `log 41`, then `mellinB`);
  * **`fold41`**: if `Ψ(−u) = e^{2u} Ψ(u)` (`ThetaFE41`, a hypothesis here: the theta transformation with root
    number `+1`), then `∫_ℝ e^{wu} Ψ(u) du = I₁₇(w) + I₁₇(2 − w)`;
  * **`Lam41 c w = I₁₇(w) + I₁₇(2 − w)`**: **`Lam41_holo`** (entire, no hypothesis), **`Lam41_symm`**
    (`Λ(2 − w) = Λ(w)`, from the definition), and **`Lam41_eq`**: under `ThetaFE41`,
    `Λ(w) = (√53792/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`, where `(√53792/2π)^w = e^{−w(lB − log 41)}`;
  * **`Lam41_continuation`**: the three bundled.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41Mellin2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section L41

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## The Mellin transform of `Ψ` -/

/-- The integrand `e^{wu} Ψ(u)`, as `e^{w log 41} Σ_m c(m+1) e^{w(u − log 41) − β(m+1)e^{u − log 41}}`. -/
abbrev F41 {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) : Cx :=
  exp (w * ofR (R.lnat 40)) * tsumF (thBc c w) (thBc_tpb hc hσ hS) (u + -R.lnat 40)

theorem F41_locuc {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (F41 c hc hσ hS) (fun A k => ωS (thBcω c w) (dμ (2 * B * tbK j S) 0 (3 * (cxM (exp (w * ofR (R.lnat 40)))
      * (k + 1)) + 2)) (A + 2 ^ 40) (3 * (cxM (exp (w * ofR (R.lnat 40))) * (k + 1)) + 2)) := by
  have h := locuc_cmul (exp (w * ofR (R.lnat 40)))
    (locuc_shift (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (lnat_abs_neg 40))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem F41_tdecay {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (F41 c hc hσ hS)
      (cxM (exp (w * ofR (R.lnat 40))) * (2 * B * tbK j S * (0 + 2) * ((2 ^ 40 + 1) * (2 ^ 40 + 1)))) :=
  tdecay_cmul _ (decay_shiftC (tdecay_tsum (thBc_tpb hc hσ hS)) (lnat_abs_neg 40))

/-- **The Mellin transform of `Ψ`**: `∫_ℝ e^{wu} Ψ(u) du = e^{w log 41} β^{−w} Γ(w) Σ cₙ n^{−w}`. -/
theorem mellin41 {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (F41 c hc hσ hS) (F41_locuc c hc hσ hS) (F41_tdecay c hc hσ hS))
      (exp (w * ofR (R.lnat 40)) * ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ)) := by
  have hP := thBc_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thBc_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg 40)
  have hD1 := decay_shiftC hD (lnat_abs_neg 40)
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg 40) (lnat_le_pow 40) hU1 hD1) (mellinB hc hσ hS)))

/-! ## The fold, with root number `+1` -/

/-- **The theta transformation with root number `+1`**, as a hypothesis: `Ψ(−u) = e^{2u} Ψ(u)`. -/
abbrev ThetaFE41 : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -R.lnat 40)) (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -R.lnat 40))

theorem sh41b_alg (w : Cx) (L u : R) : Eqv (w * ofR L + w * ofR (u + -L)) (w * ofR u) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR L, ofR u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      (e2 := .mul (.var 0) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem fold41_alg (w : Cx) (u L : R) :
    Eqv (w * ofR L + w * ofR (-u + -L) + ofR (R.ofQ (mq 2) * u)) ((two + -w) * ofR u) :=
  ⟨RE.eqv [w.re, w.im, u, L]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.mul (.var 0) (.add (.neg (.var 2)) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0)))))
        (.mul (.const (mq 2)) (.var 2)))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.var 2))
        (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0)))) fun v => by qrv,
   RE.eqv [w.re, w.im, u, L]
      (e1 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))
        (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.neg (.var 2)) (.neg (.var 3))))))
        (.const 0))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.const 0))
        (.mul (.add (.const 0) (.neg (.var 1))) (.var 2))) fun v => by qrv⟩

theorem fold41_rearr (a b d P : Cx) : Eqv (a * (b * (d * P))) ((a * b * d) * P) :=
  CE.eqv [a, b, d, P] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The fold**: under `Ψ(−u) = e^{2u}Ψ(u)`, for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ e^{wu} Ψ(u) du = I₁₇(w) + I₁₇(2 − w)`. -/
theorem fold41 (hΨ : ThetaFE41 c hc) {j S S' S'' : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w) (R.ofQ (mq S'))) (hS'' : R.Le (norm (two + -w)) (R.ofQ (mq S''))) :
    Eqv (LInt (F41 c hc hσ hS) (F41_locuc c hc hσ hS) (F41_tdecay c hc hσ hS))
      (Iv41 c hc w hS' + Iv41 c hc (two + -w) hS'') := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (HInt_congr_nonneg _ _ _ _ fun u hu => ?_)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat 40))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (sh41b_alg w (R.lnat 40) u))) (eqv_refl _)) ?_)
    exact eqv_symm (Hv41_split hc w hS' hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat 40))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (fold41_rearr _ _ _ _) ?_
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (fold41_alg w u (R.lnat 40))))) (eqv_refl _)) ?_
    exact eqv_symm (Hv41_split hc (two + -w) hS'' hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I₁₇(w) + I₁₇(2 − w)`**, defined for every `w`. -/
def Lam41 (w : Cx) : Cx := IvC41 c hc w + IvC41 c hc (two + -w)

/-- **`Λ` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem Lam41_holo (S : Nat) : HoloOn (Ball S) (fun w _ => Lam41 c hc w) :=
  holo_congr (holo_add (IvC41_holo c hc S) (IvC41_refl_holo c hc S)) fun _ _ => eqv_refl _

/-- **The functional equation `Λ(2 − w) = Λ(w)`** (root number `+1`). -/
theorem Lam41_symm (w : Cx) : Eqv (Lam41 c hc (two + -w)) (Lam41 c hc w) :=
  eqv_trans (add_respects (eqv_refl _) (IvC41_respects c hc (two_inv w))) (add_comm _ _)

theorem l41_alg (w : Cx) : Eqv (exp (-(w * ofR (lB + -R.lnat 40)))) (exp (w * ofR (R.lnat 40)) * exp (-(w * ofR lB))) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR lB, ofR (R.lnat 40)] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1)))) (fun v => by cering)
      (fun v => by cering)))) (exp_add _ _)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given the theta transformation with root
  number `+1`: `Λ(w) = (√53792/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`, `(√53792/2π)^w = e^{−w(lB − log 41)}`. -/
theorem Lam41_eq (hΨ : ThetaFE41 c hc) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (Lam41 c hc w) ((exp (-(w * ofR (lB + -R.lnat 40))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (fold41 c hc hΨ hσ hS (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (mellin41 c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (l41_alg w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat 40)), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The entire continuation and the functional equation, root number `+1`**: given
  `Ψ(−u) = e^{2u}Ψ(u)` for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√53792}`, `Λ(w) = I₁₇(w) + I₁₇(2 − w)` is holomorphic on every
  disk, `Λ(2 − w) = Λ(w)`, and `Λ(w) = (√53792/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem Lam41_continuation (hΨ : ThetaFE41 c hc) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam41 c hc w)) ∧
    (∀ w : Cx, Eqv (Lam41 c hc (two + -w)) (Lam41 c hc w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam41 c hc w) ((exp (-(w * ofR (lB + -R.lnat 40))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨Lam41_holo c hc, Lam41_symm c hc, fun hσ hS => Lam41_eq c hc hΨ hσ hS⟩

end L41

end TDLean.Millennium.BSD.MCx
