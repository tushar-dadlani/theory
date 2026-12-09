import TDLean.Millennium.BSDRVZ1
import TDLean.Constructive.CxClassLimit6

/-!
# Route T, M1 (a2): linearity of the Mellin integral `IvCPE` and of `LamPE` in the coefficient table, and the
class split of `Λ(1)` for `T1aAgg`, choice-free

* **`dLim_wesum`**: a weighted finite sum of dominated series (bounds `K_r` per series) is summed termwise.
* **`hv_lin`**, **`iv_lin`**, **`lam_lin`**: if `K c(m) = Σ_{i<N} w_i c_i(m)` (integers, every `m`), then
  `K H_c = Σ w_i H_{c_i}` pointwise, `K I_c(v) = Σ w_i I_{c_i}(v)` and `K Λ_c(w) = Σ w_i Λ_{c_i}(w)`; the tables
  `c_i` may have different bounds `CBd (c_i) (B_i)`.
* **`lam_lin2`**: the double-index form `K Λ_c = Σ_{a,b<Q} w_{ab} Λ_{c_{ab}}` (`bsum`).
* **`lam_cls_split`**: for `K c(m) = Σ_{Nz=m} (λ z).re Tr z` with `λ` periodic mod `Q`,
  `π (K Λ(1)) = π Σ_{a,b<Q} (λ(a+bω)).re Λ_{c_{ab}}(1)` with the class tables `clsT Q a b`.
* **`t1aAgg_of_classes`**: `T1aAgg` follows from the per-class identities
  `π Λ_{c_{ab}}(1) = √3 Re 𝓔(z_{ab})` for the classes with `λ(a + bω) ≠ 0`.

The class tables enter with an assumed linear bound `CBd (clsT Q a b) B'` (not proved here).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Millennium.BSD.CF (tcS tcS_congr)

set_option linter.style.longLine false

/-! ## 1. Weighted finite sums of dominated series -/

/-- The bound constant of `Σ_{r<N} a_r f_r`. -/
def lwK (a : Nat → Cx) (Kf : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => lwK a Kf N + cxM (a N) * Kf N

theorem lw_dbound {f : Nat → Nat → Cx} {Kf : Nat → Nat} {j : Nat} (hf : ∀ r, DBound (f r) (Kf r) j)
    (a : Nat → Cx) : ∀ N, DBound (fun m => esum (fun r => a r * f r m) N) (lwK a Kf N) j
  | 0 => fun _ => R.le_trans norm_zero_le' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  | N + 1 => DBound_add (lw_dbound hf a N) (DBound_cmul (a N) (hf N))

/-- **Weighted finite sums of dominated series are summed termwise.** -/
theorem dLim_wesum {f : Nat → Nat → Cx} {Kf : Nat → Nat} {j : Nat} (hf : ∀ r, DBound (f r) (Kf r) j)
    (a : Nat → Cx) : ∀ N {K' j' : Nat} (h : DBound (fun m => esum (fun r => a r * f r m) N) K' j'),
      Eqv (dLim _ h) (esum (fun r => a r * dLim (f r) (hf r)) N)
  | 0, _, _, h => eqv_trans (dLim_congr h (DBound_cmul (ofR (R.ofQ 0)) (hf 0))
      fun m => eqv_symm (zero_mul_eqv (f 0 m))) (eqv_trans (dLim_cmul _ (hf 0) _) (zero_mul_eqv _))
  | N + 1, _, _, h => eqv_trans (dLim_congr h (DBound_add (lw_dbound hf a N) (DBound_cmul (a N) (hf N)))
      fun _ => eqv_refl _) (eqv_trans (dLim_add (lw_dbound hf a N) (DBound_cmul (a N) (hf N)) _)
        (add_respects (dLim_wesum hf a N _) (dLim_cmul _ _ _)))

theorem ofZ_tcS_mul (g : Nat → Int) (T : Cx) : ∀ N, Eqv (ofZ (tcS g N) * T) (esum (fun i => ofZ (g i) * T) N)
  | 0 => zero_mul_eqv T
  | N + 1 => eqv_trans (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl T))
      (eqv_trans (CE.eqv [ofZ (tcS g N), ofZ (g N), T] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun _ => by cering) (fun _ => by cering))
        (add_respects (ofZ_tcS_mul g T N) (eqv_refl _)))

theorem lam_alg1 (k A e A' : Cx) : Eqv (k * (A + e * A')) (k * A + e * (k * A')) :=
  CE.eqv [k, A, e, A'] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun _ => by cering) (fun _ => by cering)

theorem lam_alg2 (k A e A' : Cx) : Eqv (k * A + e * (k * A')) (k * (A + e * A')) :=
  eqv_symm (lam_alg1 k A e A')

theorem swap_alg3 (p k L : Cx) : Eqv (p * (k * L)) (k * (p * L)) :=
  CE.eqv [p, k, L] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)

/-! ## 2. Linearity in the table -/

section Lin

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (N : Nat) (wt : Nat → Int)
  (cs : Nat → Nat → Int) (Bs : Nat → Nat) (hcs : ∀ i, CBd (cs i) (Bs i))

/-- **Pointwise**: `K H_c(u) = Σ_{i<N} w_i H_{c_i}(u)`. -/
theorem hv_lin (hK : ∀ m, K * c m = tcS (fun i => wt i * cs i m) N) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (u : R) :
    Eqv (ofZ K * HvPE sc c hc v hS u) (esum (fun i => ofZ (wt i) * HvPE sc (cs i) (hcs i) v hS u) N) := by
  unfold HvPE tsumR
  refine eqv_trans (eqv_symm (dLim_cmul (ofZ K) _ (DBound_cmul (ofZ K) (rpb_dbound (hBP_rpbE sc hc hS) u)))) ?_
  refine eqv_trans (dLim_congr _ (lw_dbound (f := fun r m => hBPE sc (cs r) v m u)
    (fun i => rpb_dbound (hBP_rpbE sc (hcs i) hS) u) (fun i => ofZ (wt i)) N) fun m => ?_)
    (dLim_wesum (f := fun r m => hBPE sc (cs r) v m u) (fun i => rpb_dbound (hBP_rpbE sc (hcs i) hS) u) _ N _)
  show Eqv (ofZ K * (ofZ (c (m + 1)) * thBPE sc v m (R.rpos u)))
    (esum (fun r => ofZ (wt r) * (ofZ (cs r (m + 1)) * thBPE sc v m (R.rpos u))) N)
  refine eqv_trans (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))) ?_
  rw [hK (m + 1)]
  exact eqv_trans (ofZ_tcS_mul _ _ N) (esum_respects' fun i _ =>
    eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _))

/-- **Linearity of `I`**: `K I_c(v) = Σ_{i<N} w_i I_{c_i}(v)`. -/
theorem iv_lin (hK : ∀ m, K * c m = tcS (fun i => wt i * cs i m) N) (v : Cx) :
    Eqv (ofZ K * IvCPE sc c hc v) (esum (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) v) N) := by
  unfold IvCPE IvPE
  have hU := HvP_locucE sc c hc v (norm_le_cxM v)
  have hD := HvP_rdecayE sc c hc v (norm_le_cxM v)
  have tU : ∀ i, i < N → ∃ ω, LocUC (fun u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) ω :=
    fun i _ => ⟨_, locuc_cmul _ (HvP_locucE sc (cs i) (hcs i) v (norm_le_cxM v))⟩
  have tD : ∀ i, i < N → ∃ K, RDecay (fun u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) K :=
    fun i _ => ⟨_, rdecay_cmul' _ (HvP_rdecayE sc (cs i) (hcs i) v (norm_le_cxM v))⟩
  obtain ⟨ω1, h1⟩ := locuc_esum (fun i u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) N tU
  obtain ⟨K1, d1⟩ := rdecay_esum (fun i u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) N tD
  refine eqv_trans (eqv_symm (HInt_cmul (ofZ K) hU hD (locuc_cmul _ hU) (rdecay_cmul' _ hD))) ?_
  refine eqv_trans (HInt_congr _ _ h1 d1 fun u => hv_lin sc c hc K N wt cs Bs hcs hK v _ u) ?_
  exact HInt_esum _ _ N tU tD (fun i _ _ _ hU' hD' => HInt_cmul _ (HvP_locucE sc (cs i) (hcs i) v (norm_le_cxM v))
    (HvP_rdecayE sc (cs i) (hcs i) v (norm_le_cxM v)) hU' hD') h1 d1

/-- **Linearity of `Λ`**: `K Λ_c(w) = Σ_{i<N} w_i Λ_{c_i}(w)`. -/
theorem lam_lin (ε : Int) (hK : ∀ m, K * c m = tcS (fun i => wt i * cs i m) N) (w : Cx) :
    Eqv (ofZ K * LamPE sc ε c hc w) (esum (fun i => ofZ (wt i) * LamPE sc ε (cs i) (hcs i) w) N) := by
  have e1 := iv_lin sc c hc K N wt cs Bs hcs hK w
  have e2 := iv_lin sc c hc K N wt cs Bs hcs hK (MCx.two + -w)
  have e3 := esum_plus (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) w)
    (fun i => ofZ ε * (ofZ (wt i) * IvCPE sc (cs i) (hcs i) (MCx.two + -w))) N
  have e4 := esum_smul (ofZ ε) (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) (MCx.two + -w)) N
  refine eqv_trans (lam_alg1 _ _ _ _) (eqv_trans (add_respects e1 (mul_respects (eqv_refl _) e2)) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm e4)) (eqv_trans (eqv_symm e3) ?_)
  exact esum_respects' fun i _ => lam_alg2 _ _ _ _

end Lin

/-! ## 3. Double sums -/

/-- `|Σ_{b<Q} w_b c_b(m+1)| ≤ (Σ_{b<Q} |w_b| B_b)(m+1)`. -/
def lwB (wt : Nat → Int) (Bs : Nat → Nat) : Nat → Nat
  | 0 => 0
  | Q + 1 => lwB wt Bs Q + (wt Q).natAbs * Bs Q

theorem cbd_tcS (wt : Nat → Int) (cs : Nat → Nat → Int) (Bs : Nat → Nat) (hcs : ∀ i, CBd (cs i) (Bs i)) :
    ∀ Q, CBd (fun m => tcS (fun b => wt b * cs b m) Q) (lwB wt Bs Q)
  | 0 => fun m => by show (0 : Int).natAbs ≤ 0 * (m + 1); simp
  | Q + 1 => fun m => by
    show (tcS (fun b => wt b * cs b (m + 1)) Q + wt Q * cs Q (m + 1)).natAbs ≤ (lwB wt Bs Q + (wt Q).natAbs * Bs Q) * (m + 1)
    have h1 := cbd_tcS wt cs Bs hcs Q m
    have h2 := hcs Q m
    have h3 := Int.natAbs_add_le (tcS (fun b => wt b * cs b (m + 1)) Q) (wt Q * cs Q (m + 1))
    rw [Int.natAbs_mul] at h3
    have h4 := Nat.mul_le_mul_left (wt Q).natAbs h2
    have h1' : (tcS (fun b => wt b * cs b (m + 1)) Q).natAbs ≤ lwB wt Bs Q * (m + 1) := h1
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

section Lin2

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (Q : Nat) (wt : Nat → Nat → Int)
  (cs : Nat → Nat → Nat → Int) (Bs : Nat → Nat → Nat) (hcs : ∀ a b, CBd (cs a b) (Bs a b))

/-- **Double-index linearity of `Λ`**: `K c = Σ_{a,b<Q} w_{ab} c_{ab}` gives `K Λ_c(w) = Σ_{a,b<Q} w_{ab} Λ_{c_{ab}}(w)`. -/
theorem lam_lin2 (ε : Int) (hK : ∀ m, K * c m = tcS (fun a => tcS (fun b => wt a b * cs a b m) Q) Q) (w : Cx) :
    Eqv (ofZ K * LamPE sc ε c hc w)
      (QG.bsum Q (fun a b => ofZ (wt a b) * LamPE sc ε (cs a b) (hcs a b) w)) := by
  have hD : ∀ a, CBd (fun m => tcS (fun b => wt a b * cs a b m) Q) (lwB (wt a) (Bs a) Q) :=
    fun a => cbd_tcS (wt a) (cs a) (Bs a) (hcs a) Q
  refine eqv_trans (lam_lin sc c hc K Q (fun _ => 1) (fun a m => tcS (fun b => wt a b * cs a b m) Q) _ hD ε
    (fun m => by rw [hK m]; exact tcS_congr Q fun a _ => (Int.one_mul _).symm) w) ?_
  refine esum_respects' fun a _ => eqv_trans (mul_respects (eqv_refl _) (eqv_refl _)) ?_
  refine eqv_trans (lam_lin sc _ (hD a) 1 Q (wt a) (cs a) (Bs a) (hcs a) ε (fun m => Int.one_mul _) w) ?_
  exact eqv_refl _

end Lin2

/-! ## 4. The class split of `Λ(1)` and the reduction of `T1aAgg` to the classes -/

/-- **The class split**: for `λ` periodic mod `Q` and `K c(m) = Σ_{N z = m} (λ z).re Tr z`,
`π (K Λ(1)) = π Σ_{a,b<Q} (λ(a + bω)).re Λ_{c_{ab}}(1)`. -/
theorem lam_cls_split (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m)
    {B' : Nat} (hcls : ∀ a b, CBd (clsT Q a b) B') :
    Eqv (piC * (ofZ K * LamPE sc 1 c hc oneB))
      (piC * QG.bsum Q (fun a b => ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * LamPE sc 1 (clsT Q a b) (hcls a b) oneB)) :=
  mul_respects (eqv_refl _) (lam_lin2 sc c hc K Q (fun a b => (lam ⟨(a : ℤ), (b : ℤ)⟩).re) (fun a b => clsT Q a b)
    (fun _ _ => B') hcls 1 (fun m => by
      rw [← hcirc m]
      exact (tcS_cls_decomp hQ (fun z => (lam z).re) (fun z => congrArg (·.re) (hlam z)) m).symm) oneB)

/-- **`T1aAgg` from the classes**: if `π Λ_{c_{ab}}(1) = √3 Re E_{ab}` for every class with `λ(a + bω) ≠ 0`
(and `E_{ab} = 𝓔(z_{ab})` there), the aggregate identity holds. -/
theorem t1aAgg_of_classes (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m)
    {B' : Nat} (hcls : ∀ a b, CBd (clsT Q a b) B') (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * LamPE sc 1 (clsT Q a b) (hcls a b) oneB) (ofR s3 * ofR (E a b).re)) :
    T1aAgg sc c hc Q lam K := by
  refine ⟨E, hE, eqv_trans (lam_cls_split sc c hc K hQ lam hlam hcirc hcls) ?_⟩
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun a ha => ?_) (esum_smul _ _ Q))
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun b hb => ?_) (esum_smul _ _ Q))
  show Eqv (piC * (ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * LamPE sc 1 (clsT Q a b) (hcls a b) oneB))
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
/-- info: 'TDLean.Millennium.BSD.RVZ.lw_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lw_dbound

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.dLim_wesum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dLim_wesum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ofZ_tcS_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofZ_tcS_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_alg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_alg1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_alg2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.swap_alg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms swap_alg3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hv_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hv_lin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.iv_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iv_lin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_lin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cbd_tcS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cbd_tcS

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_lin2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_cls_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_cls_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAgg_of_classes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAgg_of_classes
