import TDLean.Millennium.BSDRVZA1

/-!
# Route T, M1 (a1)/(a2): the class split of `Λ(1)` into **whole-line** class integrals, choice-free

`LamPE sc 1 c hc 1 = I_c(1) + I_c(2 − 1) = 2 ∫_0^∞ eᵘ Ψ_c(u) du` (`Ψ_c(u) = Φ_c(u − ℓ)`) is the right object only for a
**self-dual** table. A single class table `c_g = clsT Q a b` is not self-dual, and the per-class identity
`π Λ_{c_g}(1) = √3 Re 𝓔(z_g)` assumed by `BSDRVZC3.t1aAgg_of_classes` is **false** (e.g. `p = 19`, `g = (4, 9)`:
`Λ_{c_g}(1) = −0.0106`, `(√3/π) Re 𝓔 = −0.2400`; `scripts/explore/rvz/rvz_class.py` conventions). The true per-class
value is the whole-line integral

    J_g = ∫_ℝ eᵘ Ψ_{c_g}(u) du = I_{c_g}(1) + ∫_0^∞ e^{−u} Ψ_{c_g}(−u) du        (= ∫_0^∞ Θ^tr_g(t) dt),

which `rvz_class.py` checks against `(√3/π) Re 𝓔(z_g)` to `10⁻¹⁴`. The aggregate is recovered by applying the
self-duality of the **aggregate** table on the left half-line first and splitting into classes afterwards:

    K Λ_c(1) = K I_c(1) + K ∫_0^∞ e^{−u} Ψ_c(−u) du = Σ_g λ_g (I_{c_g}(1) + ∫_0^∞ e^{−u} Ψ_{c_g}(−u) du) = Σ_g λ_g J_g.

This file:
* **`phi_lin`**, **`phi_lin2`**: `K Φ_c(x) = Σ w_i Φ_{c_i}(x)` pointwise (single and double index); **`iv_lin2`**:
  `K I_c(v) = Σ_{a,b} w_{ab} I_{c_{ab}}(v)`;
* **`ClsLeft sc c hc`**: the left half-line integrand `e^{−u} Ψ_c(−u)` (`u ≥ 0`) packaged with its local uniform
  continuity and right decay (for a class table these come from the class theta transformation); its value
  **`ClsLeft.val`** `= ∫_0^∞ e^{−u} Ψ_c(−u) du` is independent of the package (`ClsLeft.val_congr`);
  **`JlinePE`** `= I_c(1) + val`, the whole-line integral `∫_ℝ eᵘ Ψ_c(u) du`;
* **`lam_line_split`**: under the aggregate theta transformation `ThetaFEPE sc 1 c hc` and `K c = Σ w_{ab} c_{ab}`,
  `K Λ_c(1) = Σ_{a,b<Q} w_{ab} J_{c_{ab}}`;
* **`t1aAgg_of_lines`**: `T1aAgg` from the per-class **whole-line** identities `π J_{c_{ab}} = √3 Re 𝓔(z_{ab})`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Millennium.BSD.CF (tcS tcS_congr)

set_option linter.style.longLine false

/-! ## 1. Pointwise linearity of `Φ`, double-index linearity of `I` -/

section Lin

variable (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (N : Nat) (wt : Nat → Int)
  (cs : Nat → Nat → Int) (Bs : Nat → Nat) (hcs : ∀ i, CBd (cs i) (Bs i))

/-- **Pointwise linearity of `Φ`**: `K Φ_c(x) = Σ_{i<N} w_i Φ_{c_i}(x)`. -/
theorem phi_lin (hK : ∀ m, K * c m = tcS (fun i => wt i * cs i m) N) (x : R) :
    Eqv (ofZ K * MCx.Phi c hc x) (esum (fun i => ofZ (wt i) * MCx.Phi (cs i) (hcs i) x) N) := by
  unfold MCx.Phi
  refine eqv_trans (eqv_symm (dLim_cmul (ofZ K) _ (DBound_cmul (ofZ K) (qB_dbound hc x)))) ?_
  refine eqv_trans (dLim_congr _ (lw_dbound (f := fun r m => qB (cs r) x m)
    (fun i => qB_dbound (hcs i) x) (fun i => ofZ (wt i)) N) fun m => ?_)
    (dLim_wesum (f := fun r m => qB (cs r) x m) (fun i => qB_dbound (hcs i) x) _ N _)
  show Eqv (ofZ K * (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp x))))
    (esum (fun r => ofZ (wt r) * (ofZ (cs r (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp x)))) N)
  refine eqv_trans (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))) ?_
  rw [hK (m + 1)]
  exact eqv_trans (ofZ_tcS_mul _ _ N) (esum_respects' fun i _ =>
    eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _))

end Lin

section Lin2

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (Q : Nat) (wt : Nat → Nat → Int)
  (cs : Nat → Nat → Nat → Int) (Bs : Nat → Nat → Nat) (hcs : ∀ a b, CBd (cs a b) (Bs a b))

/-- **Double-index pointwise linearity of `Φ`**. -/
theorem phi_lin2 (hK : ∀ m, K * c m = tcS (fun a => tcS (fun b => wt a b * cs a b m) Q) Q) (x : R) :
    Eqv (ofZ K * MCx.Phi c hc x) (QG.bsum Q (fun a b => ofZ (wt a b) * MCx.Phi (cs a b) (hcs a b) x)) := by
  have hD : ∀ a, CBd (fun m => tcS (fun b => wt a b * cs a b m) Q) (lwB (wt a) (Bs a) Q) :=
    fun a => cbd_tcS (wt a) (cs a) (Bs a) (hcs a) Q
  refine eqv_trans (phi_lin c hc K Q (fun _ => 1) (fun a m => tcS (fun b => wt a b * cs a b m) Q) _ hD
    (fun m => by rw [hK m]; exact tcS_congr Q fun a _ => (Int.one_mul _).symm) x) ?_
  exact esum_respects' fun a _ => phi_lin _ (hD a) 1 Q (wt a) (cs a) (Bs a) (hcs a) (fun m => Int.one_mul _) x

/-- **Double-index linearity of `I`**: `K I_c(v) = Σ_{a,b<Q} w_{ab} I_{c_{ab}}(v)`. -/
theorem iv_lin2 (hK : ∀ m, K * c m = tcS (fun a => tcS (fun b => wt a b * cs a b m) Q) Q) (v : Cx) :
    Eqv (ofZ K * IvCPE sc c hc v) (QG.bsum Q (fun a b => ofZ (wt a b) * IvCPE sc (cs a b) (hcs a b) v)) := by
  have hD : ∀ a, CBd (fun m => tcS (fun b => wt a b * cs a b m) Q) (lwB (wt a) (Bs a) Q) :=
    fun a => cbd_tcS (wt a) (cs a) (Bs a) (hcs a) Q
  refine eqv_trans (iv_lin sc c hc K Q (fun _ => 1) (fun a m => tcS (fun b => wt a b * cs a b m) Q) _ hD
    (fun m => by rw [hK m]; exact tcS_congr Q fun a _ => (Int.one_mul _).symm) v) ?_
  exact esum_respects' fun a _ => iv_lin sc _ (hD a) 1 Q (wt a) (cs a) (Bs a) (hcs a) (fun m => Int.one_mul _) v

end Lin2

/-! ## 2. The left half-line integrand and the whole-line integral -/

/-- **The left half-line integrand** `e^{−u} Ψ_c(−u)` (`u ≥ 0`), with a modulus of local uniform continuity and a
right decay constant. -/
structure ClsLeft (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) where
  f : R → Cx
  ω : Nat → Nat → Nat
  K : Nat
  hU : LocUC f ω
  hD : RDecay f K
  eq : ∀ u, R.Le (R.ofQ 0) u → Eqv (f u) (exp (-(ofR u)) * MCx.Phi c hc (-u + -sc.ℓ))

/-- `∫_0^∞ e^{−u} Ψ_c(−u) du`. -/
def ClsLeft.val {sc : ScaleE} {c : Nat → Int} {B : Nat} {hc : CBd c B} (L : ClsLeft sc c hc) : Cx :=
  HInt L.f L.hU L.hD

/-- The value does not depend on the package. -/
theorem ClsLeft.val_congr {sc : ScaleE} {c : Nat → Int} {B : Nat} {hc : CBd c B} (L L' : ClsLeft sc c hc) :
    Eqv L.val L'.val :=
  HInt_congr_nonneg L.hU L.hD L'.hU L'.hD fun u hu => eqv_trans (L.eq u hu) (eqv_symm (L'.eq u hu))

/-- **The whole-line integral** `∫_ℝ eᵘ Ψ_c(u) du = I_c(1) + ∫_0^∞ e^{−u} Ψ_c(−u) du`. -/
def JlinePE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (L : ClsLeft sc c hc) : Cx :=
  IvCPE sc c hc oneB + L.val

/-! ## 3. The split -/

theorem rvl_exp_alg (u : R) : Eqv (-(ofR u) + ofR (R.ofQ (mq 2) * u)) (oneB * ofR u) :=
  ⟨RE.eqv [u] (e1 := .add (.neg (.var 0)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) fun v => by qrv,
   RE.eqv [u] (e1 := .add (.neg (.const 0)) (.const 0))
      (e2 := .add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) fun v => by qrv⟩

theorem rvl_rearr (A E P : Cx) : Eqv (A * (ofZ 1 * (E * P))) ((A * E) * P) :=
  CE.eqv [A, E, P] (e1 := .mul (.var 0) (.mul (.const (ofInt 1)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun _ => by cering) (fun _ => by cering)

/-- **The aggregate fold on the left**: under `Ψ(−u) = e^{2u} Ψ(u)`, `e^{−u} Ψ(−u) = e^{u} Ψ(u)`. -/
theorem rvl_fold (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (hΨ : ThetaFEPE sc 1 c hc) (u : R) :
    Eqv (exp (-(ofR u)) * MCx.Phi c hc (-u + -sc.ℓ)) (exp (oneB * ofR u) * MCx.Phi c hc (u + -sc.ℓ)) :=
  eqv_trans (mul_respects (eqv_refl _) (hΨ u)) (eqv_trans (rvl_rearr _ _ _)
    (mul_respects (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (rvl_exp_alg u))) (eqv_refl _)))

theorem rvl_mul_bsum (k : Cx) (Q : Nat) (F : Nat → Nat → Cx) :
    Eqv (k * QG.bsum Q F) (QG.bsum Q (fun a b => k * F a b)) :=
  eqv_trans (mul_esum' k _ Q) (esum_respects' fun _ _ => mul_esum' k _ Q)

theorem rvl_bsum_add (Q : Nat) (F G : Nat → Nat → Cx) :
    Eqv (QG.bsum Q F + QG.bsum Q G) (QG.bsum Q (fun a b => F a b + G a b)) :=
  eqv_symm (eqv_trans (esum_respects' fun a _ => esum_plus (fun b => F a b) (fun b => G a b) Q)
    (esum_plus _ _ Q))

theorem rvl_alg2 (k A A' : Cx) (h : Eqv A' A) : Eqv (k * (A + ofZ 1 * A')) (k * A + k * A) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) h)))
    (CE.eqv [k, A] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (ofInt 1)) (.var 1))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (fun _ => by cering) (fun _ => by cering))

theorem rvl_alg3 (w I V : Cx) : Eqv (w * I + w * V) (w * (I + V)) :=
  CE.eqv [w, I, V] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun _ => by cering) (fun _ => by cering)

section Split

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (Q : Nat) (wt : Nat → Nat → Int)
  (cs : Nat → Nat → Nat → Int) (Bs : Nat → Nat → Nat) (hcs : ∀ a b, CBd (cs a b) (Bs a b))

/-- **The left half of the aggregate splits into the class left halves**:
`K I_c(1) = Σ_{a,b<Q} w_{ab} ∫_0^∞ e^{−u} Ψ_{c_{ab}}(−u) du` under the aggregate theta transformation. -/
theorem left_split (hΨ : ThetaFEPE sc 1 c hc)
    (hK : ∀ m, K * c m = tcS (fun a => tcS (fun b => wt a b * cs a b m) Q) Q)
    (L : ∀ a b, ClsLeft sc (cs a b) (hcs a b)) :
    Eqv (ofZ K * IvCPE sc c hc oneB) (QG.bsum Q (fun a b => ofZ (wt a b) * (L a b).val)) := by
  unfold IvCPE IvPE
  have hU := HvP_locucE sc c hc oneB (norm_le_cxM oneB)
  have hD := HvP_rdecayE sc c hc oneB (norm_le_cxM oneB)
  have tU : ∀ a, a < Q → ∃ ω, LocUC (fun u => esum (fun b => ofZ (wt a b) * (L a b).f u) Q) ω := fun a _ =>
    locuc_esum (fun b u => ofZ (wt a b) * (L a b).f u) Q fun b _ => ⟨_, locuc_cmul _ (L a b).hU⟩
  have tD : ∀ a, a < Q → ∃ K, RDecay (fun u => esum (fun b => ofZ (wt a b) * (L a b).f u) Q) K := fun a _ =>
    rdecay_esum (fun b u => ofZ (wt a b) * (L a b).f u) Q fun b _ => ⟨_, rdecay_cmul' _ (L a b).hD⟩
  obtain ⟨ω1, h1⟩ := locuc_esum (fun a u => esum (fun b => ofZ (wt a b) * (L a b).f u) Q) Q tU
  obtain ⟨K1, d1⟩ := rdecay_esum (fun a u => esum (fun b => ofZ (wt a b) * (L a b).f u) Q) Q tD
  refine eqv_trans (eqv_symm (HInt_cmul (ofZ K) hU hD (locuc_cmul _ hU) (rdecay_cmul' _ hD))) ?_
  refine eqv_trans (HInt_congr_nonneg _ _ h1 d1 fun u hu => ?_) ?_
  · refine eqv_trans (mul_respects (eqv_refl _) (HvP_splitE sc hc oneB (norm_le_cxM oneB) hu)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (rvl_fold sc c hc hΨ u))) ?_
    refine eqv_trans (swap_alg3 _ _ _) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (phi_lin2 c hc K Q wt cs Bs hcs hK _)) ?_
    refine eqv_trans (rvl_mul_bsum _ Q _) ?_
    exact QG.bsum_respects fun a _ b _ => eqv_trans (swap_alg3 _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm ((L a b).eq u hu)))
  · exact HInt_esum (fun a u => esum (fun b => ofZ (wt a b) * (L a b).f u) Q)
      (fun a => esum (fun b => ofZ (wt a b) * (L a b).val) Q) Q tU tD
      (fun a _ _ _ hU' hD' => HInt_esum (fun b u => ofZ (wt a b) * (L a b).f u)
        (fun b => ofZ (wt a b) * (L a b).val) Q (fun b _ => ⟨_, locuc_cmul _ (L a b).hU⟩)
        (fun b _ => ⟨_, rdecay_cmul' _ (L a b).hD⟩)
        (fun b _ _ _ hU'' hD'' => HInt_cmul _ (L a b).hU (L a b).hD hU'' hD'') hU' hD') h1 d1

/-- **The whole-line class split of `Λ(1)`**: under the aggregate theta transformation and
`K c = Σ_{a,b<Q} w_{ab} c_{ab}`, `K Λ_c(1) = Σ_{a,b<Q} w_{ab} ∫_ℝ eᵘ Ψ_{c_{ab}}(u) du`. -/
theorem lam_line_split (hΨ : ThetaFEPE sc 1 c hc)
    (hK : ∀ m, K * c m = tcS (fun a => tcS (fun b => wt a b * cs a b m) Q) Q)
    (L : ∀ a b, ClsLeft sc (cs a b) (hcs a b)) :
    Eqv (ofZ K * LamPE sc 1 c hc oneB)
      (QG.bsum Q (fun a b => ofZ (wt a b) * JlinePE sc (cs a b) (hcs a b) (L a b))) := by
  unfold LamPE
  refine eqv_trans (rvl_alg2 _ _ _ (IvCP_respectsE sc c hc two_one_B)) ?_
  refine eqv_trans (add_respects (iv_lin2 sc c hc K Q wt cs Bs hcs hK oneB)
    (left_split sc c hc K Q wt cs Bs hcs hΨ hK L)) ?_
  exact eqv_trans (rvl_bsum_add Q _ _) (QG.bsum_respects fun a _ b _ => rvl_alg3 _ _ _)

end Split

/-! ## 4. `T1aAgg` from the whole-line class identities -/

/-- **`T1aAgg` from the per-class whole-line identities**: under the aggregate theta transformation
(`ThetaFEPE sc 1 c hc`, root number `+1`), if every class table has its left half-line integrand `L a b`
(`e^{−u} Ψ_{c_{ab}}(−u)`, `u ≥ 0`) and `π ∫_ℝ eᵘ Ψ_{c_{ab}}(u) du = √3 Re E_{ab}` with `E_{ab} = 𝓔(z_{ab})` for every class with
`λ(a + bω) ≠ 0`, then the aggregate identity `T1aAgg` holds. -/
theorem t1aAgg_of_lines (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m) (hΨ : ThetaFEPE sc 1 c hc)
    (L : ∀ a b, ClsLeft sc (clsT Q a b) (clsT_bd hQ a b)) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (L a b)) (ofR s3 * ofR (E a b).re)) :
    T1aAgg sc c hc Q lam K := by
  have hsplit := lam_line_split sc c hc K Q (fun a b => (lam ⟨(a : ℤ), (b : ℤ)⟩).re) (fun a b => clsT Q a b)
    (fun _ _ => 24) (fun a b => clsT_bd hQ a b) hΨ (fun m => by
      rw [← hcirc m]
      exact (tcS_cls_decomp hQ (fun z => (lam z).re) (fun z => congrArg (·.re) (hlam z)) m).symm) L
  refine ⟨E, hE, eqv_trans (mul_respects (eqv_refl _) hsplit) ?_⟩
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun a ha => ?_) (esum_smul _ _ Q))
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun b hb => ?_) (esum_smul _ _ Q))
  show Eqv (piC * (ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (L a b)))
    (ofR s3 * (ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re))
  by_cases h0 : (lam ⟨(a : ℤ), (b : ℤ)⟩).re = 0
  · rw [h0]
    exact eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv _)) (eqv_trans (mul_zero_eqv _)
      (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv _)) (mul_zero_eqv _))))
  · have hne : lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 := fun h => h0 (by rw [h]; rfl)
    exact eqv_trans (swap_alg3 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (hJ a b ha hb hne))
      (swap_alg3 _ _ _))

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.phi_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_lin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.phi_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_lin2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.iv_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iv_lin2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ClsLeft.val_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClsLeft.val_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvl_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rvl_fold

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.left_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_line_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_line_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAgg_of_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAgg_of_lines
