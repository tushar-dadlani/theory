import TDLean.Millennium.BSDQMellin

/-!
# Sextic twists, Mellin side: the entire continuation from a two-table theta transformation at a
general dual scale, choice-free

`BSDQMellin` with the dual scale `2p` replaced by an arbitrary `q ≥ 1` (for the sextic lattice
`u² + 3v²`: primal scale `p = 2M`, dual scale `q = 3M`). Hypothesis `ThetaFE3`:

    Φ_c(−u − log p) = e^{2u} Σ_{k,l<J} κ_{kl} Φ_{cs k l}(u − log q);

**`LamS w = I_c(w) + Σ κ_{kl} I^{(q)}_{kl}(2 − w)`** is entire (`LamS_holo`) and under `ThetaFE3`
equals `e^{−w(lB − log p)} Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)` (`LamS_continuation`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SXT

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx TDLean.Millennium.BSD.QTh

set_option linter.unusedSimpArgs false

section L2

variable (p q : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (J : Nat) (κ : Nat → Nat → Cx)
  (cs : Nat → Nat → Nat → Int) {B' : Nat} (hcs : ∀ k l, CBd (cs k l) B')

/-- **The two-table theta transformation** (a hypothesis here):
`Φ_c(−u − log p) = e^{2u} Σ_{k,l<J} κ_{kl} Φ_{cs k l}(u − log Q)`. -/
abbrev ThetaFE3 : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -R.lnat (p - 1)))
    (exp (ofR (R.ofQ (mq 2) * u)) * esum (fun k => esum (fun l => κ k l *
      Phi (cs k l) (hcs k l) (u + -R.lnat (q - 1))) J) J)

/-- The dual integrand `Σ κ_{kl} e^{vu⁺} Ψ^{(Q)}_{kl}(u⁺)`. -/
abbrev GdualS (v : Cx) (u : R) : Cx :=
  esum (fun k => esum (fun l => κ k l * HvP q (cs k l) (hcs k l) v (norm_le_cxM v) u) J) J

theorem GdualS_int (v : Cx) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (GdualS q J κ cs hcs v) ω)
    (hD : RDecay (GdualS q J κ cs hcs v) K) :
    Eqv (HInt _ hU hD) (esum (fun k => esum (fun l => κ k l * IvCP q (cs k l) (hcs k l) v) J) J) := by
  have tU : ∀ k l, ∃ ω, LocUC (fun u => κ k l * HvP q (cs k l) (hcs k l) v (norm_le_cxM v) u) ω :=
    fun k l => ⟨_, locuc_cmul (κ k l) (HvP_locuc q (cs k l) (hcs k l) v (norm_le_cxM v))⟩
  have tD : ∀ k l, ∃ K, RDecay (fun u => κ k l * HvP q (cs k l) (hcs k l) v (norm_le_cxM v) u) K :=
    fun k l => ⟨_, rdecay_cmul' (κ k l) (HvP_rdecay q (cs k l) (hcs k l) v (norm_le_cxM v))⟩
  refine HInt_esumQ _ _ J (fun k _ => locuc_esumQ _ J fun l _ => tU k l)
    (fun k _ => rdecay_esumQ _ J fun l _ => tD k l) (fun k _ _ _ hU1 hD1 => ?_) hU hD
  exact HInt_esumQ _ _ J (fun l _ => tU k l) (fun l _ => tD k l) (fun l _ _ _ hU2 hD2 =>
    HInt_cmul (κ k l) (HvP_locuc q (cs k l) (hcs k l) v (norm_le_cxM v))
      (HvP_rdecay q (cs k l) (hcs k l) v (norm_le_cxM v)) hU2 hD2) hU1 hD1

theorem fold3_rearr (a b d S : Cx) : Eqv (a * (b * (d * S))) ((a * b * d) * S) :=
  CE.eqv [a, b, d, S] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering)
    (fun v => by cering)

theorem fold3_term (E k X : Cx) : Eqv (E * (k * X)) (k * (E * X)) :=
  CE.eqv [E, k, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **The fold, two-table form**: under `ThetaFE3`, for `Re w ≥ 3 + 1/(j+1)`,
`∫_ℝ e^{wu} Ψ_c(u) du = I_c(w) + Σ κ_{kl} I^{(Q)}_{kl}(2 − w)`. -/
theorem fold3 (hΨ : ThetaFE3 p q c hc J κ cs hcs) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (FP p c hc hσ hS) (FP_locuc p c hc hσ hS) (FP_tdecay p c hc hσ hS))
      (IvCP p c hc w + esum (fun k => esum (fun l => κ k l *
        IvCP q (cs k l) (hcs k l) (MCx.two + -w)) J) J) := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  obtain ⟨ωG, hUG⟩ := locuc_esumQ _ J fun k _ => locuc_esumQ _ J fun l _ =>
    ⟨_, locuc_cmul (κ k l) (HvP_locuc q (cs k l) (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)))⟩
  obtain ⟨KG, hDG⟩ := rdecay_esumQ _ J fun k _ => rdecay_esumQ _ J fun l _ =>
    ⟨_, rdecay_cmul' (κ k l) (HvP_rdecay q (cs k l) (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)))⟩
  refine add_respects (HInt_congr_nonneg _ _ (HvP_locuc p c hc w (norm_le_cxM w))
    (HvP_rdecay p c hc w (norm_le_cxM w)) fun u hu => ?_)
    (eqv_trans (HInt_congr_nonneg _ _ hUG hDG fun u hu => ?_) (GdualS_int q J κ cs hcs (MCx.two + -w) hUG hDG))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (shPb_alg w (R.lnat (p - 1)) u))) (eqv_refl _)) ?_)
    exact eqv_symm (HvP_split p hc w (norm_le_cxM w) hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (fold3_rearr _ _ _ _) ?_
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (foldP_alg w u (R.lnat (p - 1)))))) (eqv_refl _)) ?_
    refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => ?_)
    refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun l _ => ?_)
    refine eqv_trans (fold3_term _ _ _) (mul_respects (eqv_refl _) ?_)
    exact eqv_symm (HvP_split q (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)) hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I_c(w) + Σ_{k,l<J} κ_{kl} I^{(Q)}_{kl}(2 − w)`**, defined for every `w`. -/
def LamS (w : Cx) : Cx :=
  IvCP p c hc w + esum (fun k => esum (fun l => κ k l * IvCP q (cs k l) (hcs k l) (MCx.two + -w)) J) J

/-- **`Λ` is entire**: holomorphic on every disk (no hypothesis). -/
theorem LamS_holo (S : Nat) : HoloOn (Ball S) (fun w _ => LamS p q c hc J κ cs hcs w) :=
  holo_add (IvCP_holo p c hc S) (holo_esumQ (D := Ball S)
    (fun k w _ => esum (fun l => κ k l * IvCP q (cs k l) (hcs k l) (MCx.two + -w)) J) J
    fun k _ => holo_esumQ (D := Ball S)
      (fun l w _ => κ k l * IvCP q (cs k l) (hcs k l) (MCx.two + -w)) J fun l _ =>
    holo_mul (holo_const (κ k l) (norm_le_cxM _)) (IvCP_refl_holo q (cs k l) (hcs k l) S))

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given `ThetaFE3`:
`Λ(w) = (√(3Q²)/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`. -/
theorem LamS_eq (hΨ : ThetaFE3 p q c hc J κ cs hcs) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamS p q c hc J κ cs hcs w)
      ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (fold3 p q c hc J κ cs hcs hΨ hσ hS)) (eqv_trans (mellinP p c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (lP_alg p w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat (p - 1))), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem LamS_respects {z w : Cx} (e : Eqv z w) :
    Eqv (LamS p q c hc J κ cs hcs z) (LamS p q c hc J κ cs hcs w) :=
  add_respects (IvCP_respects p c hc e) (esum_respects' fun k _ => esum_respects' fun l _ =>
    mul_respects (eqv_refl _) (IvCP_respects q (cs k l) (hcs k l)
      (add_respects (eqv_refl _) (neg_respects e))))

/-- **The entire continuation from the two-table theta transformation.** -/
theorem LamS_continuation (hΨ : ThetaFE3 p q c hc J κ cs hcs) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamS p q c hc J κ cs hcs w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamS p q c hc J κ cs hcs w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨LamS_holo p q c hc J κ cs hcs, fun hσ hS => LamS_eq p q c hc J κ cs hcs hΨ hσ hS⟩

end L2

end TDLean.Millennium.BSD.SXT

/-- info: 'TDLean.Millennium.BSD.SXT.fold3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.fold3

/-- info: 'TDLean.Millennium.BSD.SXT.LamS_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.LamS_continuation
