import TDLean.Millennium.BSDpMellin3

/-!
# Quartic twists, Mellin side: the entire continuation from a two-table theta transformation,
choice-free

`BSDpMellin3` folds `∫_ℝ e^{wu} Ψ(u) du` under the one-table transformation `Ψ(−u) = ε e^{2u} Ψ(u)`.
Here the dual side is a finite combination of other theta functions, at the doubled scale:
for an integer table `c` (`CBd c B`), complex constants `κ k l` and integer tables `cs k l`
(`CBd (cs k l) B'`), the hypothesis (`ThetaFE2`, proved for the quartic twists in `BSDQCont`) is

    Φ_c(−u − log p) = e^{2u} Σ_{k,l<J} κ_{kl} Φ_{cs k l}(u − log 2p),

i.e. `Ψ_c(−u) = e^{2u} Σ κ_{kl} Ψ^{(2p)}_{kl}(u)` with `Ψ^{(q)}_d(u) = Φ_d(u − log q)` (`PsiP q d`).

* `HInt_esumQ`, `locuc_esumQ`, `rdecay_esumQ`: `∫_0^∞` of a finite sum (as `CxClassLimit6.HInt_esum`);
* **`fold2`**: on `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ e^{wu} Ψ_c(u) du = I_c(w) + Σ κ_{kl} I^{(2p)}_{kl}(2 − w)`;
* **`LamQ w = I_c(w) + Σ κ_{kl} I^{(2p)}_{kl}(2 − w)`**: `LamQ_holo` (entire, no hypothesis: every
  `I` is entire by `BSDpMellin2`, the sum is finite), and **`LamQ_eq`**: under `ThetaFE2`,
  `LamQ w = (√(32p²)/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`;
* **`LamQ_continuation`**: the two bundled.

No functional equation `Λ(2 − w) = ε Λ(w)` is claimed: it needs the dual combination to be
`ε Ψ_c` itself.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QTh

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx

set_option linter.unusedSimpArgs false

/-! ## Half-line integrals of finite sums -/

theorem rdecay_esumQ (F : Nat → R → Cx) :
    ∀ N, (∀ i, i < N → ∃ K, RDecay (F i) K) → ∃ K, RDecay (fun u => esum (fun i => F i u) N) K
  | 0, _ => ⟨0, fun n _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 0)) (R.rpow_nonneg _ _))⟩
  | N + 1, h => by
    obtain ⟨K1, h1⟩ := rdecay_esumQ F N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨K2, h2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨K1 + K2, rdecay_add h1 h2⟩

theorem locuc_esumQ (F : Nat → R → Cx) :
    ∀ N, (∀ i, i < N → ∃ ω, LocUC (F i) ω) → ∃ ω, LocUC (fun u => esum (fun i => F i u) N) ω
  | 0, _ => ⟨fun _ _ => 0, fun _ k _ _ _ _ _ =>
      R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg k))⟩
  | N + 1, h => by
    obtain ⟨ω1, h1⟩ := locuc_esumQ F N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨ω2, h2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨_, locuc_add h1 h2⟩

theorem HInt_zeroQ {g : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC g ω) (hD : RDecay g K)
    (h : ∀ u, Eqv (g u) (ofR (R.ofQ 0))) : Eqv (HInt g hU hD) (ofR (R.ofQ 0)) :=
  eqv_trans (HInt_congr hU hD (locuc_cmul (ofR (R.ofQ 0)) hU) (rdecay_cmul' (ofR (R.ofQ 0)) hD)
    fun u => eqv_trans (h u) (eqv_symm (zero_mul_eqv (g u))))
    (eqv_trans (HInt_cmul _ hU hD _ _) (zero_mul_eqv _))

/-- **`∫_0^∞ Σ_{i<N} F_i = Σ_{i<N} V_i`** when `∫_0^∞ F_i = V_i` for each `i < N`. -/
theorem HInt_esumQ (F : Nat → R → Cx) (V : Nat → Cx) :
    ∀ N, (∀ i, i < N → ∃ ω, LocUC (F i) ω) → (∀ i, i < N → ∃ K, RDecay (F i) K) →
      (∀ i, i < N → ∀ {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (F i) ω) (hD : RDecay (F i) K),
        Eqv (HInt (F i) hU hD) (V i)) →
      ∀ {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => esum (fun i => F i u) N) ω')
        (hD' : RDecay (fun u => esum (fun i => F i u) N) K'),
        Eqv (HInt _ hU' hD') (esum V N)
  | 0, _, _, _, _, _, hU', hD' => HInt_zeroQ hU' hD' fun _ => eqv_refl _
  | N + 1, hu, hd, hv, _, _, hU', hD' => by
    have hu' : ∀ i, i < N → ∃ ω, LocUC (F i) ω := fun i hi => hu i (Nat.lt_succ_of_lt hi)
    have hd' : ∀ i, i < N → ∃ K, RDecay (F i) K := fun i hi => hd i (Nat.lt_succ_of_lt hi)
    obtain ⟨ω1, h1⟩ := locuc_esumQ F N hu'
    obtain ⟨K1, d1⟩ := rdecay_esumQ F N hd'
    obtain ⟨ω2, h2⟩ := hu N (Nat.lt_succ_self N)
    obtain ⟨K2, d2⟩ := hd N (Nat.lt_succ_self N)
    exact eqv_trans (HInt_add h1 d1 h2 d2 hU' hD') (add_respects
      (HInt_esumQ F V N hu' hd' (fun i hi => hv i (Nat.lt_succ_of_lt hi)) h1 d1)
      (hv N (Nat.lt_succ_self N) h2 d2))

/-! ## Holomorphy of finite sums -/

theorem holo_esumQ {D : Cx → Prop} (F : Nat → (z : Cx) → D z → Cx) :
    ∀ N, (∀ i, i < N → HoloOn D (F i)) → HoloOn D (fun z hz => esum (fun i => F i z hz) N)
  | 0, _ => holo_const (ofR (R.ofQ 0)) (norm_le_cxM _)
  | N + 1, h => holo_congr (holo_add (holo_esumQ F N fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h N (Nat.lt_succ_self N))) fun _ _ => eqv_refl _

section L2

variable (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (J : Nat) (κ : Nat → Nat → Cx)
  (cs : Nat → Nat → Nat → Int) {B' : Nat} (hcs : ∀ k l, CBd (cs k l) B')

/-- **The two-table theta transformation** (a hypothesis here):
`Φ_c(−u − log p) = e^{2u} Σ_{k,l<J} κ_{kl} Φ_{cs k l}(u − log 2p)`. -/
abbrev ThetaFE2 : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -R.lnat (p - 1)))
    (exp (ofR (R.ofQ (mq 2) * u)) * esum (fun k => esum (fun l => κ k l *
      Phi (cs k l) (hcs k l) (u + -R.lnat (2 * p - 1))) J) J)

/-- The dual integrand `Σ κ_{kl} e^{vu⁺} Ψ^{(2p)}_{kl}(u⁺)`. -/
abbrev Gdual (v : Cx) (u : R) : Cx :=
  esum (fun k => esum (fun l => κ k l * HvP (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v) u) J) J

theorem Gdual_int (v : Cx) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (Gdual p J κ cs hcs v) ω)
    (hD : RDecay (Gdual p J κ cs hcs v) K) :
    Eqv (HInt _ hU hD) (esum (fun k => esum (fun l => κ k l * IvCP (2 * p) (cs k l) (hcs k l) v) J) J) := by
  have tU : ∀ k l, ∃ ω, LocUC (fun u => κ k l * HvP (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v) u) ω :=
    fun k l => ⟨_, locuc_cmul (κ k l) (HvP_locuc (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v))⟩
  have tD : ∀ k l, ∃ K, RDecay (fun u => κ k l * HvP (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v) u) K :=
    fun k l => ⟨_, rdecay_cmul' (κ k l) (HvP_rdecay (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v))⟩
  refine HInt_esumQ _ _ J (fun k _ => locuc_esumQ _ J fun l _ => tU k l)
    (fun k _ => rdecay_esumQ _ J fun l _ => tD k l) (fun k _ _ _ hU1 hD1 => ?_) hU hD
  exact HInt_esumQ _ _ J (fun l _ => tU k l) (fun l _ => tD k l) (fun l _ _ _ hU2 hD2 =>
    HInt_cmul (κ k l) (HvP_locuc (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v))
      (HvP_rdecay (2 * p) (cs k l) (hcs k l) v (norm_le_cxM v)) hU2 hD2) hU1 hD1

theorem fold2_rearr (a b d S : Cx) : Eqv (a * (b * (d * S))) ((a * b * d) * S) :=
  CE.eqv [a, b, d, S] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering)
    (fun v => by cering)

theorem fold2_term (E k X : Cx) : Eqv (E * (k * X)) (k * (E * X)) :=
  CE.eqv [E, k, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **The fold, two-table form**: under `ThetaFE2`, for `Re w ≥ 3 + 1/(j+1)`,
`∫_ℝ e^{wu} Ψ_c(u) du = I_c(w) + Σ κ_{kl} I^{(2p)}_{kl}(2 − w)`. -/
theorem fold2 (hΨ : ThetaFE2 p c hc J κ cs hcs) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (FP p c hc hσ hS) (FP_locuc p c hc hσ hS) (FP_tdecay p c hc hσ hS))
      (IvCP p c hc w + esum (fun k => esum (fun l => κ k l *
        IvCP (2 * p) (cs k l) (hcs k l) (MCx.two + -w)) J) J) := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  obtain ⟨ωG, hUG⟩ := locuc_esumQ _ J fun k _ => locuc_esumQ _ J fun l _ =>
    ⟨_, locuc_cmul (κ k l) (HvP_locuc (2 * p) (cs k l) (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)))⟩
  obtain ⟨KG, hDG⟩ := rdecay_esumQ _ J fun k _ => rdecay_esumQ _ J fun l _ =>
    ⟨_, rdecay_cmul' (κ k l) (HvP_rdecay (2 * p) (cs k l) (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)))⟩
  refine add_respects (HInt_congr_nonneg _ _ (HvP_locuc p c hc w (norm_le_cxM w))
    (HvP_rdecay p c hc w (norm_le_cxM w)) fun u hu => ?_)
    (eqv_trans (HInt_congr_nonneg _ _ hUG hDG fun u hu => ?_) (Gdual_int p J κ cs hcs (MCx.two + -w) hUG hDG))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (shPb_alg w (R.lnat (p - 1)) u))) (eqv_refl _)) ?_)
    exact eqv_symm (HvP_split p hc w (norm_le_cxM w) hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (fold2_rearr _ _ _ _) ?_
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (foldP_alg w u (R.lnat (p - 1)))))) (eqv_refl _)) ?_
    refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => ?_)
    refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun l _ => ?_)
    refine eqv_trans (fold2_term _ _ _) (mul_respects (eqv_refl _) ?_)
    exact eqv_symm (HvP_split (2 * p) (hcs k l) (MCx.two + -w) (norm_le_cxM (MCx.two + -w)) hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I_c(w) + Σ_{k,l<J} κ_{kl} I^{(2p)}_{kl}(2 − w)`**, defined for every `w`. -/
def LamQ (w : Cx) : Cx :=
  IvCP p c hc w + esum (fun k => esum (fun l => κ k l * IvCP (2 * p) (cs k l) (hcs k l) (MCx.two + -w)) J) J

/-- **`Λ` is entire**: holomorphic on every disk (no hypothesis). -/
theorem LamQ_holo (S : Nat) : HoloOn (Ball S) (fun w _ => LamQ p c hc J κ cs hcs w) :=
  holo_add (IvCP_holo p c hc S) (holo_esumQ (D := Ball S)
    (fun k w _ => esum (fun l => κ k l * IvCP (2 * p) (cs k l) (hcs k l) (MCx.two + -w)) J) J
    fun k _ => holo_esumQ (D := Ball S)
      (fun l w _ => κ k l * IvCP (2 * p) (cs k l) (hcs k l) (MCx.two + -w)) J fun l _ =>
    holo_mul (holo_const (κ k l) (norm_le_cxM _)) (IvCP_refl_holo (2 * p) (cs k l) (hcs k l) S))

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given `ThetaFE2`:
`Λ(w) = (√(32p²)/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`. -/
theorem LamQ_eq (hΨ : ThetaFE2 p c hc J κ cs hcs) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamQ p c hc J κ cs hcs w)
      ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (fold2 p c hc J κ cs hcs hΨ hσ hS)) (eqv_trans (mellinP p c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (lP_alg p w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat (p - 1))), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem LamQ_respects {z w : Cx} (e : Eqv z w) :
    Eqv (LamQ p c hc J κ cs hcs z) (LamQ p c hc J κ cs hcs w) :=
  add_respects (IvCP_respects p c hc e) (esum_respects' fun k _ => esum_respects' fun l _ =>
    mul_respects (eqv_refl _) (IvCP_respects (2 * p) (cs k l) (hcs k l)
      (add_respects (eqv_refl _) (neg_respects e))))

/-- **The entire continuation from the two-table theta transformation.** -/
theorem LamQ_continuation (hΨ : ThetaFE2 p c hc J κ cs hcs) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamQ p c hc J κ cs hcs w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamQ p c hc J κ cs hcs w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨LamQ_holo p c hc J κ cs hcs, fun hσ hS => LamQ_eq p c hc J κ cs hcs hΨ hσ hS⟩

end L2

end TDLean.Millennium.BSD.QTh

/-- info: 'TDLean.Millennium.BSD.QTh.fold2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.fold2

/-- info: 'TDLean.Millennium.BSD.QTh.LamQ_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.LamQ_continuation
