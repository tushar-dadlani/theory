/-
  TDLean.Constructive.CxDiagQ -- **D21 (Selberg): the diagonal of a pair of pairs, any weight `e^{qx}`, any interval**.

  W513 generalised: for any rational `q ≤ 2` and `[p₀, r₀] ⊂ [0, S]`, the diagonal
  `Σ_{U=V}∫_{p₀}^{r₀}e^{qx}e^{−zeˣ}` equals `∫_{p₀}^{r₀}e^{qx}ψ(e^{x+ℓ})dx` up to `2(r₀−p₀)e^{2R_b}/R_p` (`Cx.diagq_block`).
  With `q = ½` this is the `ε = 0` diagonal used on blocks (density `½e^{−ℓ/2}`, W506).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaSum
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The diagonal sum** `Σ_{n,n′ ≤ N₁, U = V}∫_{p₀}^{r₀}e^{qx}e^{−zeˣ}`. -/
abbrev DSPq (q : Q) (y : R) (a b a' b' N1 : Nat) {S : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S))
    (hr0 : Q.Le (Q.abs r0) (mq S)) : Cx :=
  dsum (fun n => dsum (fun n' => if Uf n a b' = Uf n' a' b then
    intI (eE (ofR (R.ofQ q)) (-zPr n n' (θab a b) (θab a' b') y)) (eE_uci' _ _ h1S) hp0 hr0 else ofR (R.ofQ 0)) N1) N1

section BlockQ
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- Step 1: the double sum with the diagonal term written through `n` alone. -/
theorem dspq_step1 (q : Q) (y : R) (a b a' b' N1 : Nat) {S : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) :
    Eqv (DSPq q y a b a' b' N1 h1S hp0 hr0)
      (dsum (fun n => dsum (fun n' => if (n + 1) * ApP a b' = (n' + 1) * BpP a' b then
        intI (eE (ofR (R.ofQ q)) (-zPr n ((n + 1) / B1P a b a' b' * A1P a b a' b' - 1) (θab a b) (θab a' b') y))
          (eE_uci' _ _ h1S) hp0 hr0 else ofR (R.ofQ 0)) N1) N1) := by
  obtain ⟨hA1, hB1, _⟩ := gcd_facts a b a' b'
  refine dsum_congr_le N1 fun n _ => dsum_congr_le N1 fun n' _ => ?_
  have hc : (Uf n a b' = Uf n' a' b) ↔ ((n + 1) * ApP a b' = (n' + 1) * BpP a' b) := by rw [Uf_eq, Uf_eq]
  by_cases h : (n + 1) * ApP a b' = (n' + 1) * BpP a' b
  · rw [if_pos (hc.mpr h), if_pos h]
    obtain ⟨r, h1, h2⟩ := (diag_nat (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).mp h
    have hn' : n' = (n + 1) / B1P a b a' b' * A1P a b a' b' - 1 := by
      have e1 : (n + 1) / B1P a b a' b' = r + 1 := by
        have h1' : n + 1 = (r + 1) * B1P a b a' b' := h1
        rw [h1']; exact Nat.mul_div_cancel _ hB1
      rw [e1]
      have h2' : n' + 1 = (r + 1) * A1P a b a' b' := h2
      omega
    subst hn'; exact eqv_refl _
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]; exact eqv_refl _

/-- The `r`-th diagonal integrand `e^{qx}e^{−zeˣ}` at `n = (r+1)B′−1`, `n′ = (r+1)A′−1`. -/
abbrev GrPq (q : Q) (y : R) (a b a' b' r : Nat) : R → Cx :=
  eE (ofR (R.ofQ q)) (-zPr ((r + 1) * B1P a b a' b' - 1) ((r + 1) * A1P a b a' b' - 1) (θab a b) (θab a' b') y)

/-- Step 2: **the diagonal sum is `Σ_{r < R_p}∫G_r`**. -/
theorem dspq_step2 (q : Q) (y : R) (a b a' b' N1 : Nat) {S : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S))
    (hRp : 1 ≤ RpP a b a' b' N1) :
    Eqv (DSPq q y a b a' b' N1 h1S hp0 hr0)
      (dsum (fun r => intI (GrPq q y a b a' b' r) (eE_uci' _ _ h1S) hp0 hr0)
        (RpP a b a' b' N1 - 1)) := by
  obtain ⟨hA1, hB1, _⟩ := gcd_facts a b a' b'
  refine eqv_trans (dspq_step1 q y a b a' b' N1 h1S hp0 hr0) (eqv_trans (diag_reindex (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) N1 _) ?_)
  have hRN : RpP a b a' b' N1 - 1 ≤ N1 := by
    have h1 : Nat.min ((N1 + 1) / A1P a b a' b') ((N1 + 1) / B1P a b a' b') ≤ (N1 + 1) / A1P a b a' b' := Nat.min_le_left _ _
    have h2 : (N1 + 1) / A1P a b a' b' ≤ N1 + 1 := Nat.div_le_self _ _
    show Nat.min ((N1 + 1) / A1P a b a' b') ((N1 + 1) / B1P a b a' b') - 1 ≤ N1
    omega
  refine eqv_trans (dsum_congr_le N1 fun r _ => ?_) (dsum_trunc _ hRN)
  have hcd : ((r + 1) * A1P a b a' b' ≤ N1 + 1 ∧ (r + 1) * B1P a b a' b' ≤ N1 + 1) ↔ r + 1 ≤ RpP a b a' b' N1 :=
    diag_cond hA1 hB1 N1 r
  by_cases hc : (r + 1) * A1P a b a' b' ≤ N1 + 1 ∧ (r + 1) * B1P a b a' b' ≤ N1 + 1
  · have h' : r + 1 ≤ RpP a b a' b' N1 - 1 + 1 := by have := hcd.mp hc; clear hc hcd; omega
    rw [if_pos hc, if_pos h']
    have hB1r : 1 ≤ (r + 1) * B1P a b a' b' := Nat.mul_pos (Nat.succ_pos _) hB1
    have e1 : ((r + 1) * B1P a b a' b' - 1 + 1) / B1P a b a' b' * A1P a b a' b' - 1 = (r + 1) * A1P a b a' b' - 1 := by
      rw [Nat.sub_add_cancel hB1r, Nat.mul_div_cancel _ hB1]
    show Eqv (intI (eE (ofR (R.ofQ q)) (-zPr ((r + 1) * B1P a b a' b' - 1)
      (((r + 1) * B1P a b a' b' - 1 + 1) / B1P a b a' b' * A1P a b a' b' - 1) (θab a b) (θab a' b') y)) _ _ _) _
    rw [e1]; exact eqv_refl _
  · have h' : ¬ r + 1 ≤ RpP a b a' b' N1 - 1 + 1 := fun h'' => hc (hcd.mpr (by clear hc hcd; omega))
    rw [if_neg hc, if_neg h']; exact eqv_refl _

theorem GrPq_pt (q : Q) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (a b a' b' R0 : Nat) (x : R) :
    Eqv (dsum (fun r => GrPq q y a b a' b' r x) R0)
      (ofR (R.exp (R.ofQ q * x)) * dsum (fun r => qt (x + ellPP ℓc a b a' b') r) R0) := by
  obtain ⟨hA1, hB1, hAB⟩ := gcd_facts a b a' b'
  refine eqv_trans (dsum_respects (fun r => ?_) R0) (dsum_cmul _ _ R0)
  have hB1r : 1 ≤ (r + 1) * B1P a b a' b' := Nat.mul_pos (Nat.succ_pos _) hB1
  have hA1r : 1 ≤ (r + 1) * A1P a b a' b' := Nat.mul_pos (Nat.succ_pos _) hA1
  have hU : Uf ((r + 1) * B1P a b a' b' - 1) a b' = (r + 1) * LPP a b a' b' := by
    rw [Uf_eq, Nat.sub_add_cancel hB1r]; unfold LPP ApP; iring
  have hUV : Uf ((r + 1) * B1P a b a' b' - 1) a b' = Uf ((r + 1) * A1P a b a' b' - 1) a' b := by
    rw [Uf_eq, Uf_eq, Nat.sub_add_cancel hB1r, Nat.sub_add_cancel hA1r]
    calc (r + 1) * B1P a b a' b' * ((a + 1) * (b' + 1)) = (r + 1) * (B1P a b a' b' * ApP a b') := by unfold ApP; iring
      _ = (r + 1) * (A1P a b a' b' * BpP a' b) := by rw [hAB]
      _ = (r + 1) * A1P a b a' b' * ((a' + 1) * (b + 1)) := by unfold BpP; iring
  exact diag_term q hℓc hUV hU x


include hy0 hcos in
/-- **The diagonal of a pair of pairs**: `|Σ_{U=V}∫_{p₀}^{r₀}e^{qx}e^{−zeˣ} − ∫_{p₀}^{r₀}e^{qx}ψ(e^{x+ℓ})| ≤ 2(r₀−p₀)e^{2R_b}/R_p`. -/
theorem diagq_block (q : Q) (hq2 : Q.Le q 2) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (a b a' b' N1 : Nat)
    {S Rb : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) (h0p : Q.Le 0 p0)
    (hpr : Q.Le p0 r0) (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) (hRp : 1 ≤ RpP a b a' b' N1)
    {ωD : Nat → Nat} (hD : UCI (fun x => ofR (R.exp (R.ofQ q * x)) * psL A hy0 hcos (x + ellPP ℓc a b a' b')) S ωD) :
    R.Le (norm (DSPq q y a b a' b' N1 h1S hp0 hr0 + -intI _ hD hp0 hr0))
      (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0)) +
        R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0))) := by
  have hF : ∀ r, UCI (GrPq q y a b a' b' r) S _ := fun r => eE_uci' _ _ h1S
  have hsum := intI_dsum hF hp0 hr0 (RpP a b a' b' N1 - 1)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (dspq_step2 q y a b a' b' N1 h1S hp0 hr0 hRp) (eqv_symm hsum))
    (eqv_refl _))) ?_
  refine intI_sub_bd _ hD _ _ hpr (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _))) fun x h1 h2 => ?_
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h0p) h1
  have hx : R.Le (R.abs x) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hx0)) (R.le_trans h2
    (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hr0)))
  have hz := abs_shift_le hx hℓb hbox
  iset u := x + ellPP ℓc a b a' b'
  have hT : Eqv (ofR (R.exp (R.ofQ q * x)) * psL A hy0 hcos u) (ofR (R.exp (R.ofQ q * x)) * dLim (qt u) (qt_dbound hz)) :=
    mul_respects (eqv_refl _) (eqv_trans (psL_eq A hy0 hcos hz) (psR_eq hz _))
  have ht := qt_tail u (qt_dbound hz) (RpP a b a' b' N1 - 1)
  have hE0 := R.exp_nonneg (R.ofQ q * x)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (GrPq_pt q hℓc a b a' b' _ x) (neg_respects hT))) ?_
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects (cmsub_alg _ _ _)) (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.abs_of_nonneg hE0) (R.eqv_trans (norm_respects (nsub_alg _ _)) (norm_neg _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' hE0 ht) ?_
  have hl : R.Le (-(ellPP ℓc a b a' b')) (R.ofQ (mq Rb)) := R.le_trans (R.le_trans (R.le_abs_self' _)
    (R.le_of_eqv (R.abs_neg_eqv _))) hℓb
  have hexp : R.Le (R.exp (R.ofQ q * x) * R.exp (-(u + u))) (R.exp (R.ofQ (mq (2 * Rb)))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    have hqx : R.Le (R.ofQ q * x) (R.ofQ 2 * x) := R.mul_le_mul_nonneg (R.ofQ_le hq2) hx0
    refine R.le_trans (R.add_le_add hqx (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [x, ellPP ℓc a b a' b']
      (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))
      (e2 := .add (.neg (.var 1)) (.neg (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
        push_cast; iring)) (R.le_trans (R.add_le_add hl hl) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq Rb)) (.const (mq Rb)))
          (e2 := .const (mq (2 * Rb))) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ q * x), R.exp (-(u + u)), R.ofQ (invSucc (RpP a b a' b' N1 - 1))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA))
    (R.mul_le_mul_nonneg hexp (R.ofQ_le (invSucc_nonneg _)))

/-- **`g_pḡ_{p′} = w·Σ_{n,n′}e^{x/2}e^{−zeˣ}`** (no weight). -/
theorem ppq_pt (c c' θ θ' y : R) (N1 : Nat) (x : R) :
    Eqv (gTr c θ y N1 x * conj (gTr c' θ' y N1 x))
      (ofR (wPP c c' θ θ') * dsum (fun n => dsum (fun n' => eE (ofR (R.ofQ (invSucc 1))) (-zPr n n' θ θ' y) x) N1) N1) := by
  refine eqv_trans (eqv_trans (mul_respects (eqv_refl _) (conj_dsum _ N1)) (dsum_prod _ _ N1 N1)) ?_
  refine eqv_trans (dsum_congr_le N1 fun n _ => dsum_congr_le N1 fun n' _ => pair_prod c c' θ θ' y x n n') ?_
  exact eqv_trans (dsum_congr_le N1 fun n _ => dsum_cmul _ _ N1) (dsum_cmul _ _ N1)

theorem ppq_uci (c c' θ θ' y : R) (N1 : Nat) {S : Nat} (h1S : 1 ≤ S) :
    UCI (fun x => gTr c θ y N1 x * conj (gTr c' θ' y N1 x)) S
      (fun k => ωDS (fun n => ωDS (fun n' => ωEU (ofR (R.ofQ (invSucc 1))) (-zPr n n' θ θ' y) S) N1) N1
        (cxM (ofR (wPP c c' θ θ')) * (k + 1))) :=
  uci_congr (uci_cmul _ (uci_dsum (fun n => uci_dsum (fun n' => eE_uci' (ofR (R.ofQ (invSucc 1))) (-zPr n n' θ θ' y) h1S) N1) N1))
    (fun x => eqv_symm (ppq_pt c c' θ θ' y N1 x))

include hy0 hcos in
/-- **One pair of pairs, unweighted, on `[p₀, r₀]`**: `|∫g_pḡ_{p′} − w∫e^{x/2}ψ(e^{x+ℓ})| ≤ |w|(E_diag + E_off)`. -/
theorem ppq_int_bd {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (hcy : R.Le (R.ofQ 0) (R.cos y))
    (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (c c' : R) (a b a' b' N1 : Nat) {S Rb : Nat} (h1S : 1 ≤ S)
    {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) (h0p : Q.Le 0 p0) (hpr : Q.Le p0 r0)
    (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) (hRp : 1 ≤ RpP a b a' b' N1)
    {ωD : Nat → Nat} (hD : UCI (D0g A hy0 hcos (ellPP ℓc a b a' b')) S ωD) :
    R.Le (norm (intI _ (ppq_uci c c' (θab a b) (θab a' b') y N1 h1S) hp0 hr0 +
      -(ofR (wPP c c' (θab a b) (θab a' b')) * intI (D0g A hy0 hcos (ellPP ℓc a b a' b')) hD hp0 hr0)))
      (R.abs (wPP c c' (θab a b) (θab a' b')) *
        ((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0)) +
          R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0))) +
         R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
          (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))))) := by
  have hF2 : ∀ n n', UCI (eE (ofR (R.ofQ (invSucc 1))) (-zPr n n' (θab a b) (θab a' b') y)) S _ := fun n n' => eE_uci' _ _ h1S
  have hFn : ∀ n, UCI (fun x => dsum (fun n' => eE (ofR (R.ofQ (invSucc 1))) (-zPr n n' (θab a b) (θab a' b') y) x) N1) S _ :=
    fun n => uci_dsum (hF2 n) N1
  have hS2 := uci_dsum hFn N1
  have hW := uci_cmul (ofR (wPP c c' (θab a b) (θab a' b'))) hS2
  have I1 := intI_congr (ppq_uci c c' (θab a b) (θab a' b') y N1 h1S) hW hp0 hr0 hp0 hr0
    (fun x => ppq_pt c c' (θab a b) (θab a' b') y N1 x)
  have I2 := intI_cmul _ hS2 hW hp0 hr0
  have I3 := intI_dsum hFn hp0 hr0 N1
  have I4 : Eqv (dsum (fun n => intI _ (hFn n) hp0 hr0) N1)
      (dsum (fun n => dsum (fun n' => intI _ (hF2 n n') hp0 hr0) N1) N1) :=
    dsum_congr_le N1 fun n _ => intI_dsum (hF2 n) hp0 hr0 N1
  have I5 := dsum2_split (fun n n' => Uf n a b' = Uf n' a' b) (fun n n' => intI _ (hF2 n n') hp0 hr0) N1
  have hall : Eqv (intI _ (ppq_uci c c' (θab a b) (θab a' b') y N1 h1S) hp0 hr0) (ofR (wPP c c' (θab a b) (θab a' b')) *
      (DSPq (invSucc 1) y a b a' b' N1 h1S hp0 hr0 + dsum (fun n => dsum (fun n' => if Uf n a b' = Uf n' a' b then ofR (R.ofQ 0) else
        intI _ (hF2 n n') hp0 hr0) N1) N1)) :=
    eqv_trans I1 (eqv_trans I2 (mul_respects (eqv_refl _) (eqv_trans I3 (eqv_trans I4 I5))))
  have hDB := diagq_block A hy0 hcos (invSucc 1) (by unfold Q.Le invSucc; decide) hℓc a b a' b' N1 h1S hp0 hr0 h0p hpr hℓb hbox hRp hD
  have hOB := offd_block (q := invSucc 1) (invSucc_nonneg 1) (invSucc_le_one 1) hcy hsy a b a' b' N1 h1S hp0 hr0 h0p hpr hF2
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hall (eqv_refl _)) (cx3_alg _ _ _ _)))
    (R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.mul_le_mul_left' (R.abs_nonneg _)
      (R.le_trans (norm_add_le _ _) (R.add_le_add hDB hOB))))

end BlockQ

end Cx

end TDLean.Constructive
