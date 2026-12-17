/-
  TDLean.Constructive.CxClassLimit6 -- **C2, part 6: continuity and two-sided decay of the class integrand
  `fT = π eᵘ Θ(u)`**, choice-free.

  For a class `(r, s) mod M` (`M = P + 1`, `ℓ = log M`) the integrand `fT P (cgPt r s)` of `CxClassLimit5`
  has two lattice representations:
  * on `u ≥ t₀` (any `t₀` with `e^{t₀} ≥ 1/(L+1)`), **`Cx.fT_rep`**: `fT(u) = Σ_a Σ_b phiC(e^{t₀}) a b (u − t₀)`
    (the summed lattice integrand of `CxClassLimit4`, which is locally uniformly continuous and decays);
  * on `u ≤ 1/2`, **`Cx.fT_repD`**: `fT(u) = (−i/M) Σ_{k,l<M} ẑ(k,l) fT_{k,l}(−u − 2ℓ)` (`Cx.fT_poisson`,
    `Cx.fT_lin`), and `−u − 2ℓ ≥ t₂ = −(log 2 + 2ℓ)`, so each `fT_{k,l}` is in the first representation.
  Gluing the two along the dichotomy `u ≤ 1/8 ∨ 0 ≤ u` (`Cx.R.dichQ`) with `log 2 ≥ 1/2` (`Cx.lnat1_ge`):
  **`Cx.fT_tdecay`**: `∃ K, TDecay (fT P (cgPt r s)) K` and **`Cx.fT_locuc`**: `∃ ω, LocUC (fT P (cgPt r s)) ω`.
  Also the generic finite-sum tools `Cx.tdecay_esum`, `Cx.rdecay_esum`, `Cx.locuc_esum` and **`Cx.HInt_esum`**
  (`∫_0^∞ Σ_{i<N} F_i = Σ_{i<N} ∫_0^∞ F_i`).

  Continued in `CxClassLimit7` (the exact fixed-`t` identity and the class limit).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit5
import TDLean.Constructive.CxLMellin1
import TDLean.Constructive.CxHardyGrid
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite sums of integrands -/

theorem zero_le_r2 (n : Nat) : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0) * r2 n) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 0))
    (R.rpow_nonneg _ _))

theorem tdecay_esum (F : Nat → R → Cx) :
    ∀ N, (∀ i, i < N → ∃ K, TDecay (F i) K) → ∃ K, TDecay (fun u => esum (fun i => F i u) N) K
  | 0, _ => ⟨0, fun n _ _ => zero_le_r2 n⟩
  | N + 1, h => by
    obtain ⟨K1, h1⟩ := tdecay_esum F N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨K2, h2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨K1 + K2, tdecay_add' h1 h2⟩

theorem rdecay_esum (F : Nat → R → Cx) :
    ∀ N, (∀ i, i < N → ∃ K, RDecay (F i) K) → ∃ K, RDecay (fun u => esum (fun i => F i u) N) K
  | 0, _ => ⟨0, fun n _ _ => zero_le_r2 n⟩
  | N + 1, h => by
    obtain ⟨K1, h1⟩ := rdecay_esum F N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨K2, h2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨K1 + K2, rdecay_add h1 h2⟩

theorem zero_sub_small (k : Nat) : R.Le (norm (ofR (R.ofQ 0) + -ofR (R.ofQ 0))) (R.ofQ (invSucc k)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (CE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0)
    (fun v => by clcer) (fun v => by clcer)))) (R.ofQ_le (invSucc_nonneg k))

theorem locuc_esum (F : Nat → R → Cx) :
    ∀ N, (∀ i, i < N → ∃ ω, LocUC (F i) ω) → ∃ ω, LocUC (fun u => esum (fun i => F i u) N) ω
  | 0, _ => ⟨fun _ _ => 0, fun _ k _ _ _ _ _ => zero_sub_small k⟩
  | N + 1, h => by
    obtain ⟨ω1, h1⟩ := locuc_esum F N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨ω2, h2⟩ := h N (Nat.lt_succ_self N)
    exact ⟨_, locuc_add h1 h2⟩

/-- `∫_0^∞` of a function equal to `0` is `0`. -/
theorem HInt_zero' {g : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC g ω) (hD : RDecay g K)
    (h : ∀ u, Eqv (g u) (ofR (R.ofQ 0))) : Eqv (HInt g hU hD) (ofR (R.ofQ 0)) :=
  eqv_trans (HInt_congr hU hD (locuc_cmul (ofR (R.ofQ 0)) hU) (rdecay_cmul' (ofR (R.ofQ 0)) hD)
    fun u => eqv_trans (h u) (eqv_symm (zero_mul_eqv (g u))))
    (eqv_trans (HInt_cmul _ hU hD _ _) (zero_mul_eqv _))

/-- **`∫_0^∞ Σ_{i<N} F_i = Σ_{i<N} V_i`** when `∫_0^∞ F_i = V_i` (for any data) for each `i < N`. -/
theorem HInt_esum (F : Nat → R → Cx) (V : Nat → Cx) :
    ∀ N, (∀ i, i < N → ∃ ω, LocUC (F i) ω) → (∀ i, i < N → ∃ K, RDecay (F i) K) →
      (∀ i, i < N → ∀ {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (F i) ω) (hD : RDecay (F i) K),
        Eqv (HInt (F i) hU hD) (V i)) →
      ∀ {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => esum (fun i => F i u) N) ω')
        (hD' : RDecay (fun u => esum (fun i => F i u) N) K'),
        Eqv (HInt _ hU' hD') (esum V N)
  | 0, _, _, _, _, _, hU', hD' => HInt_zero' hU' hD' fun _ => eqv_refl _
  | N + 1, hu, hd, hv, _, _, hU', hD' => by
    have hu' : ∀ i, i < N → ∃ ω, LocUC (F i) ω := fun i hi => hu i (Nat.lt_succ_of_lt hi)
    have hd' : ∀ i, i < N → ∃ K, RDecay (F i) K := fun i hi => hd i (Nat.lt_succ_of_lt hi)
    obtain ⟨ω1, h1⟩ := locuc_esum F N hu'
    obtain ⟨K1, d1⟩ := rdecay_esum F N hd'
    obtain ⟨ω2, h2⟩ := hu N (Nat.lt_succ_self N)
    obtain ⟨K2, d2⟩ := hd N (Nat.lt_succ_self N)
    exact eqv_trans (HInt_add h1 d1 h2 d2 hU' hD') (add_respects
      (HInt_esum F V N hu' hd' (fun i hi => hv i (Nat.lt_succ_of_lt hi)) h1 d1) (hv N (Nat.lt_succ_self N) h2 d2))

/-! ## Real facts -/

/-- **`log 2 ≥ 1/2`** (from `1 − s ≤ e^{−s}`). -/
theorem lnat1_ge : R.Le (R.ofQ (invSucc 1)) (R.lnat 1) := by
  have h2 := R.le_trans (R.one_sub_le_exp_neg (R.lnat_nonneg 1)) (R.le_of_eqv (R.exp_neg_lnat 1))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg h2))
    (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun _ =>
      (by unfold Q.Eqv invSucc; decide : Q.Eqv (invSucc 1) (1 + -invSucc 1))
  · exact RE.eqv [R.lnat 1] (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) (e2 := .var 0)
      fun v => by qring

theorem near_lo6 {x y : R} {e : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ e)) : R.Le (x + -R.ofQ e) y := by
  have h1 := R.le_trans (R.le_abs_self' (x + -y)) h
  refine R.le_trans (R.add_le_add (R.le_refl x) (R.neg_le_neg h1)) (R.le_of_eqv ?_)
  exact RE.eqv [x, y] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1) fun v => by qring

theorem near_hi6 {x y : R} {e : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ e)) : R.Le y (x + R.ofQ e) := by
  have h1 := R.le_trans (R.neg_le_abs (x + -y)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl x) h1)
  exact RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring

/-- Region of the direct representation: `u ≥ −1/2 ⟹ u ≥ −log 2`. -/
theorem regA {u : R} (h : R.Le (R.ofQ (-invSucc 1)) u) : R.Le (-R.lnat 1) u :=
  R.le_trans (R.le_trans (R.neg_le_neg lnat1_ge) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 1)))
    (e2 := .const (-invSucc 1)) fun v => Q.eqv_refl _))) h

/-- Region of the dual representation: `u ≤ 1/2 ⟹ −u − 2ℓ ≥ −(log 2 + 2ℓ)`. -/
theorem regB (l : R) {u : R} (h : R.Le u (R.ofQ (invSucc 1))) : R.Le (-(R.lnat 1 + (l + l))) (-u + -(l + l)) := by
  have h2 := R.le_trans h lnat1_ge
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.neg_le_neg h2) (R.le_refl (-(l + l))))
  exact RE.eqv [R.lnat 1, l] (e1 := .neg (.add (.var 0) (.add (.var 1) (.var 1))))
    (e2 := .add (.neg (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun v => by qring

/-! ## The two representations -/

/-- The summed lattice integrand at `y = e^{t₀}`. -/
abbrev TRf (P r s : Nat) (t0 : R) {L : Nat} (hy0 : R.Le (R.ofQ (invSucc L)) (R.exp t0)) (x : R) : Cx :=
  tsumF (hbOut (phiC P r s (R.exp t0)) (hb_tpb_in (phiC_dom hy0 P r s))) (hb_tpb_out (phiC_dom hy0 P r s)) x

theorem TRf_tdecay (P r s : Nat) (t0 : R) {L : Nat} (hy0 : R.Le (R.ofQ (invSucc L)) (R.exp t0)) :
    ∃ K, TDecay (TRf P r s t0 hy0) K := ⟨_, tdecay_tsum (hb_tpb_out (phiC_dom hy0 P r s))⟩

theorem TRf_locuc (P r s : Nat) (t0 : R) {L : Nat} (hy0 : R.Le (R.ofQ (invSucc L)) (R.exp t0)) :
    ∃ ω, LocUC (TRf P r s t0 hy0) ω :=
  ⟨_, locuc_tsum (hb_locuc_out (phiC_locuc P r s (R.exp t0)) (phiC_dom hy0 P r s)) (hb_tpb_out (phiC_dom hy0 P r s))⟩

theorem sub_nonneg' {a u : R} (h : R.Le a u) : R.Le (R.ofQ 0) (u + -a) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc))
    (R.add_le_add h (R.le_refl _))

/-- **The direct representation**: for `u ≥ t₀`, `fT(u) = Σ_a Σ_b phiC(e^{t₀}) a b (u − t₀)`. -/
theorem fT_rep (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (t0 : R) {L : Nat}
    (hy0 : R.Le (R.ofQ (invSucc L)) (R.exp t0)) (u : R) (hu : R.Le t0 u) :
    Eqv (fT P (cgPt r s) u) (TRf P r s t0 hy0 (u + -t0)) := by
  refine eqv_symm (eqv_trans (phiC_fT P r s hr hs t0 hy0 (u + -t0)) (fT_resp _ _ ?_))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.abs_of_nonneg (sub_nonneg' hu))) ?_
  exact RE.eqv [t0, u] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring

/-- `e^{−log 2} = 1/2`. -/
theorem hyA : R.Le (R.ofQ (invSucc 1)) (R.exp (-R.lnat 1)) := R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat 1))

/-- `e^{−(log 2 + 2ℓ)} = 1/(2M²)`. -/
theorem hyB (P : Nat) :
    R.Le (R.ofQ (invSucc (2 * P * P + 4 * P + 1))) (R.exp (-(R.lnat 1 + (R.lnat P + R.lnat P)))) := by
  refine R.le_of_eqv (R.eqv_symm ?_)
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1, R.lnat P] (e1 := .neg (.add (.var 0) (.add (.var 1) (.var 1))))
    (e2 := .add (.neg (.var 0)) (.add (.neg (.var 1)) (.neg (.var 1)))) fun v => by qring)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat 1)
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_lnat P) (R.exp_neg_lnat P)))) ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (invSucc P)) (.const (invSucc P))))
    (e2 := .const (invSucc (2 * P * P + 4 * P + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- The dual representation function: `(−i/M) Σ_{k,l<M} ẑ(k,l) TRf_{k,l}(−u − 2ℓ − t₂)`. -/
abbrev HDf (P r s : Nat) (u : R) : Cx :=
  cDM P * esum (fun k => esum (fun l => cgFt P (cgPt r s) k l *
    TRf P k l (-(R.lnat 1 + (R.lnat P + R.lnat P))) (hyB P)
      ((-u + -(R.lnat P + R.lnat P)) + -(-(R.lnat 1 + (R.lnat P + R.lnat P))))) (P + 1)) (P + 1)

/-- **The dual representation**: for `u ≤ 1/2`, `fT(u) = HDf(u)`. -/
theorem fT_repD (P r s : Nat) (u : R) (hu : R.Le u (R.ofQ (invSucc 1))) :
    Eqv (fT P (cgPt r s) u) (HDf P r s u) := by
  refine eqv_trans (fT_poisson P _ u) (mul_respects (eqv_refl _) (eqv_trans (fT_lin P _ _) ?_))
  exact esum_respects' fun k hk => esum_respects' fun l hl => mul_respects (eqv_refl _)
    (fT_rep P k l hk hl _ (hyB P) _ (regB (R.lnat P) hu))

/-! ## Decay -/

theorem shift_tdecay {F : R → Cx} (h : ∃ K, TDecay F K) (c : R) : ∃ K, TDecay (fun u => F (u + c)) K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, decay_shiftC hK (R.abs_le_bound c)⟩

theorem negshift_tdecay {F : R → Cx} (hF : ∃ ω, LocUC F ω) (h : ∃ K, TDecay F K) (c1 c2 : R) :
    ∃ K, TDecay (fun u => F ((-u + c1) + c2)) K := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨ω, hω⟩ := hF
  have d1 := decay_shiftC hK (R.abs_le_bound (c1 + c2))
  have d2 := decay_neg d1
  have e : ∀ u : R, Eqv (F (-u + (c1 + c2))) (F ((-u + c1) + c2)) := fun u => locuc_respects hω
    (RE.eqv [u, c1, c2] (e1 := .add (.neg (.var 0)) (.add (.var 1) (.var 2)))
      (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.var 2)) fun v => by qring)
  exact ⟨_, decay_congr e d2⟩

theorem negshift_locuc {F : R → Cx} (hF : ∃ ω, LocUC F ω) (c1 c2 : R) :
    ∃ ω, LocUC (fun u => F ((-u + c1) + c2)) ω := by
  obtain ⟨ω, hω⟩ := hF
  have hl := locuc_neg (locuc_shift hω (R.abs_le_bound (c1 + c2)))
  have e : ∀ u : R, Eqv (F ((-u + c1) + c2)) (F (-u + (c1 + c2))) := fun u => locuc_respects hω
    (RE.eqv [u, c1, c2] (e1 := .add (.add (.neg (.var 0)) (.var 1)) (.var 2))
      (e2 := .add (.neg (.var 0)) (.add (.var 1) (.var 2))) fun v => by qring)
  exact ⟨_, fun A k x y hx hy h =>
    R.le_of_eqv_of_le (norm_respects (add_respects (e x) (neg_respects (e y)))) (hl A k x y hx hy h)⟩

theorem cmul_tdecay (c : Cx) {F : R → Cx} (h : ∃ K, TDecay F K) : ∃ K, TDecay (fun u => c * F u) K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, tdecay_cmul c hK⟩

theorem cmul_locuc (c : Cx) {F : R → Cx} (h : ∃ ω, LocUC F ω) : ∃ ω, LocUC (fun u => c * F u) ω := by
  obtain ⟨ω, hω⟩ := h
  exact ⟨_, locuc_cmul c hω⟩

theorem HDf_tdecay (P r s : Nat) : ∃ K, TDecay (HDf P r s) K := by
  refine cmul_tdecay _ (tdecay_esum _ (P + 1) (fun k _ => tdecay_esum _ (P + 1) (fun l _ => cmul_tdecay _ ?_)))
  exact negshift_tdecay (TRf_locuc P k l _ (hyB P)) (TRf_tdecay P k l _ (hyB P)) _ _

theorem HDf_locuc (P r s : Nat) : ∃ ω, LocUC (HDf P r s) ω := by
  refine cmul_locuc _ (locuc_esum _ (P + 1) (fun k _ => locuc_esum _ (P + 1) (fun l _ => cmul_locuc _ ?_)))
  exact negshift_locuc (TRf_locuc P k l _ (hyB P)) _ _

theorem le_r2_add (K1 K2 n : Nat) : R.Le (R.ofQ (mq K1) * r2 n) (R.ofQ (mq (K1 + K2)) * r2 n) :=
  R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))) (R.rpow_nonneg _ _)

theorem le_r2_add' (K1 K2 n : Nat) : R.Le (R.ofQ (mq K2) * r2 n) (R.ofQ (mq (K1 + K2)) * r2 n) :=
  R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))) (R.rpow_nonneg _ _)

theorem dich_q : Q.Eqv ((0 : Q) + invSucc 15 + invSucc 15) (invSucc 7) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; decide

/-- **Two-sided decay of the class integrand.** -/
theorem fT_tdecay (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) : ∃ K, TDecay (fT P (cgPt r s)) K := by
  obtain ⟨K1, h1⟩ := shift_tdecay (TRf_tdecay P r s _ hyA) (-(-R.lnat 1))
  obtain ⟨K2, h2⟩ := HDf_tdecay P r s
  refine ⟨K1 + K2, fun n u hu => ?_⟩
  rcases R.dichQ u 0 15 with h | h
  · have hu' : R.Le u (R.ofQ (invSucc 1)) :=
      R.le_trans h (R.le_trans (R.le_of_eqv (R.ofQ_eqv dich_q)) (R.ofQ_le (invSucc_anti (by decide))))
    exact R.le_of_eqv_of_le (norm_respects (fT_repD P r s u hu')) (R.le_trans (h2 n u hu) (le_r2_add' _ _ _))
  · have hu' : R.Le (-R.lnat 1) u := regA (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) h)
    exact R.le_of_eqv_of_le (norm_respects (fT_rep P r s hr hs _ hyA u hu')) (R.le_trans (h1 n u hu) (le_r2_add _ _ _))

/-! ## Continuity -/

theorem near8 {x y : R} {A : Nat} (h : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (A + 7)))) :
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc 7)) :=
  R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))

/-- **Local uniform continuity of the class integrand.** -/
theorem fT_locuc (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) : ∃ ω, LocUC (fT P (cgPt r s)) ω := by
  obtain ⟨ω0, h0⟩ := TRf_locuc P r s _ hyA
  have h1 := locuc_shift h0 (R.abs_le_bound (-(-R.lnat 1)))
  obtain ⟨ω2, h2⟩ := HDf_locuc P r s
  refine ⟨fun A k => (ω0 (A + R.bound (-(-R.lnat 1))) k + ω2 A k) + 7, fun A k x y hx hy hxy => ?_⟩
  have h8 := near8 hxy
  have hxy1 : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω0 (A + R.bound (-(-R.lnat 1))) k))) :=
    R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hxy2 : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω2 A k))) :=
    R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
  rcases R.dichQ x 0 15 with h | h
  · have hx' : R.Le x (R.ofQ (invSucc 1)) :=
      R.le_trans h (R.le_trans (R.le_of_eqv (R.ofQ_eqv dich_q)) (R.ofQ_le (invSucc_anti (by decide))))
    have hy' : R.Le y (R.ofQ (invSucc 1)) := by
      refine R.le_trans (near_hi6 h8) (R.le_trans (R.add_le_add (R.le_trans h (R.le_of_eqv (R.ofQ_eqv dich_q)))
        (R.le_refl _)) ?_)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 7)) (.const (invSucc 7)))
        (e2 := .const (invSucc 7 + invSucc 7)) fun _ => Q.eqv_refl _))
        (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le (invSucc 7 + invSucc 7) (invSucc 1)))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (fT_repD P r s x hx') (neg_respects (fT_repD P r s y hy'))))
      (h2 A k x y hx hy hxy2)
  · have hx' : R.Le (-R.lnat 1) x := regA (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) h)
    have hy' : R.Le (-R.lnat 1) y := by
      refine regA (R.le_trans ?_ (near_lo6 h8))
      refine R.le_trans ?_ (R.add_le_add h (R.le_refl _))
      exact R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le (-invSucc 1) (0 + -invSucc 7)))
        (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + -invSucc 7)) (e2 := .add (.const 0) (.neg (.const (invSucc 7))))
          fun _ => Q.eqv_refl _))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (fT_rep P r s hr hs _ hyA x hx')
      (neg_respects (fT_rep P r s hr hs _ hyA y hy')))) (h1 A k x y hx hy hxy1)

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.HInt_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_esum

/-- info: 'TDLean.Constructive.Cx.fT_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_rep

/-- info: 'TDLean.Constructive.Cx.fT_repD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_repD

/-- info: 'TDLean.Constructive.Cx.fT_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_tdecay

/-- info: 'TDLean.Constructive.Cx.fT_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_locuc

/-- info: 'TDLean.Constructive.Cx.lnat1_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat1_ge
