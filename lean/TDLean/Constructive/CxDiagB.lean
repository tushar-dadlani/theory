/-
  TDLean.Constructive.CxDiagB -- **D13 (Selberg): the diagonal of one pair of pairs**.

  For mollifier pairs `(a,b)`, `(a′,b′)` with `A = (a+1)(b′+1)`, `B = (a′+1)(b+1)`, `g = gcd(A,B)`, the diagonal
  `Σ_{n,n′ ≤ N₁, U=V}∫e^{qx}e^{−zeˣ}` is (W511 re-indexing, W512 θ-terms) the truncated theta series
  `∫e^{qx}Σ_{r < R_p}e^{−π(r+1)²e^{x+ℓ}}`, `R_p = min(⌊(N₁+1)/A′⌋, ⌊(N₁+1)/B′⌋)`, and so it is
  **`∫₀^{S₀}e^{−εx/2}e^{x/2}ψ(e^{x+ℓ})dx` up to `2S₀e^{2R_b}/R_p`** (`Cx.diag_block`; series tail `e^{−2u}/(M+1)`,
  `Cx.qt_tail`).  So `N₁` (polynomial in `T`) makes the truncation negligible.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEEmod
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem diag_cond {A' B' : Nat} (hA : 1 ≤ A') (hB : 1 ≤ B') (N r : Nat) :
    ((r + 1) * A' ≤ N + 1 ∧ (r + 1) * B' ≤ N + 1) ↔ r + 1 ≤ Nat.min ((N + 1) / A') ((N + 1) / B') := by
  rw [Nat.le_min, Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega)]

theorem dsum_ext0' (f : Nat → Cx) (n : Nat) : ∀ k, (∀ i, n < i → i ≤ n + k → Eqv (f i) (ofR (R.ofQ 0))) →
    Eqv (dsum f (n + k)) (dsum f n)
  | 0, _ => eqv_refl _
  | k + 1, h => by
    show Eqv (dsum f (n + k) + f (n + k + 1)) _
    refine eqv_trans (add_respects (dsum_ext0' f n k fun i h1 h2 => h i h1 (by omega)) (h _ (by omega) (by omega))) ?_
    exact ⟨RE.eqv [(dsum f n).re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [(dsum f n).im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩

/-- `Σ_{r ≤ N}[r ≤ R]G_r = Σ_{r ≤ R}G_r`. -/
theorem dsum_trunc (G : Nat → Cx) {Rr N : Nat} (hRN : Rr ≤ N) :
    Eqv (dsum (fun r => if r + 1 ≤ Rr + 1 then G r else ofR (R.ofQ 0)) N) (dsum G Rr) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = Rr + k := ⟨N - Rr, by omega⟩
  refine eqv_trans (dsum_ext0' _ Rr k fun i h1 _ => by rw [if_neg (by omega)]; exact eqv_refl _) ?_
  exact dsum_congr_le Rr fun i hi => by rw [if_pos (by omega)]; exact eqv_refl _

theorem exp_neg_lnat (M : Nat) : R.Eqv (R.exp (-R.lnat M)) (R.ofQ (invSucc M)) := by
  have e1 := R.exp_lnat M
  have e2 := R.exp_mul_exp_neg (R.lnat M)
  have e3 : R.Eqv (R.ofQ (mq (M + 1)) * R.ofQ (invSucc M)) (R.ofQ 1) := R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring))
  generalize R.exp (-R.lnat M) = X at e2 ⊢
  generalize R.exp (R.lnat M) = E at e1 e2
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by simp only [RE.ev]; qeqA)
    (R.eqv_trans (R.mul_respects (R.eqv_refl X) (R.eqv_symm e3)) (R.eqv_trans (R.mul_respects (R.eqv_refl X)
      (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))) ?_))
  refine R.eqv_trans (RE.eqv [X, E, R.ofQ (invSucc M)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA) (R.eqv_trans
      (R.mul_respects e2 (R.eqv_refl _)) ?_)
  exact RE.eqv [R.ofQ (invSucc M)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

/-- **The tail of the real theta series**: `|ψ(eᵘ) − Σ_{r ≤ M}e^{−λ_reᵘ}| ≤ e^{−2u}/(M+1)`. -/
theorem qt_tail (u : R) {K : Nat} (h : DBound (qt u) K 0) (M : Nat) :
    R.Le (norm (dLim (qt u) h + -dsum (qt u) M)) (R.exp (-(u + u)) * R.ofQ (invSucc M)) := by
  have hc := R.exp_nonneg (-(u + u))
  have hf : ∀ m, R.Le (norm (qt u m)) (R.exp (-(u + u)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := fun m => by
    have hb := qt_sq_bd u m
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))) ?_
    refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m))))
    have ee := R.exp_mul_exp_neg (u + u)
    have hW0 := R.exp_nonneg (-(R.exp (R.Lm m) * R.exp u))
    generalize R.exp (-(R.exp (R.Lm m) * R.exp u)) = W at hb hW0 ⊢
    generalize R.exp (u + u) = E2 at hb ee
    generalize R.exp (-(u + u)) = E2' at ee hc ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hc hb)
    refine R.eqv_trans (RE.eqv [W] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)
      (R.eqv_trans (R.mul_respects (R.eqv_symm ee) (R.eqv_refl _)) ?_)
    exact RE.eqv [E2, E2', W] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (dLim_tail_real h hc hf M) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) ?_))
  refine R.eqv_trans (RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) M] (e1 := .mul (.const (mq (0 + 1))) (.var 0)) (e2 := .var 0)
    fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) ?_
  exact R.eqv_trans (R.exp_respects (RE.eqv [R.lnat M] (e1 := .neg (.mul (.const (invSucc 0)) (.var 0))) (e2 := .neg (.var 0))
    fun _ => by simp only [RE.ev]; qeqA)) (exp_neg_lnat M)

/-- `‖∫ f − ∫ g‖ ≤ 2C(b−a)` from a bound on `[a, b]` only. -/
theorem intI_sub_bd {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1) (hg : UCI g M ω2) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (norm (f y + -g y)) C) :
    R.Le (norm (intI f hf ha hb + -intI g hg ha hb)) (C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))) := by
  have hs := uci_sub hf hg
  have hn : UCI (fun x => -g x) M ω2 := uci_neg hg
  have e := intI_add hf hn hs ha hb
  have e2 := intI_neg hg hn ha hb
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e (add_respects (eqv_refl _) e2)))) (intI_bound_on hs ha hb hab hC hB)

/-! ## The data of a pair of pairs -/

/-- `q = ½ − ε/2`. -/
abbrev qe (e : Nat) : Q := invSucc 1 + -hqe e
abbrev ApP (a b' : Nat) : Nat := (a + 1) * (b' + 1)
abbrev BpP (a' b : Nat) : Nat := (a' + 1) * (b + 1)
abbrev A1P (a b a' b' : Nat) : Nat := ApP a b' / Nat.gcd (ApP a b') (BpP a' b)
abbrev B1P (a b a' b' : Nat) : Nat := BpP a' b / Nat.gcd (ApP a b') (BpP a' b)
abbrev LPP (a b a' b' : Nat) : Nat := B1P a b a' b' * ApP a b'
/-- The pair shift `ℓ = ℓ_c + 2log L − 2log D`. -/
abbrev ellPP (ℓc : R) (a b a' b' : Nat) : R := ellP ℓc (LPP a b a' b') ((b + 1) * (b' + 1))
/-- The number of diagonal terms `R_p`. -/
abbrev RpP (a b a' b' N1 : Nat) : Nat := Nat.min ((N1 + 1) / A1P a b a' b') ((N1 + 1) / B1P a b a' b')

/-- **The diagonal sum** `Σ_{n,n′ ≤ N₁, U = V}∫₀^{S₀}e^{qx}e^{−zeˣ}`. -/
abbrev DSP (e : Nat) (y : R) (a b a' b' N1 : Nat) {S S0 : Nat} (h1S : 1 ≤ S) (hS0S : S0 ≤ S) : Cx :=
  dsum (fun n => dsum (fun n' => if Uf n a b' = Uf n' a' b then
    intI (eE (ofR (R.ofQ (qe e))) (-zPr n n' (θab a b) (θab a' b') y)) (eE_uci' _ _ h1S) (mq_abs_le' (Nat.zero_le S))
      (mq_abs_le' hS0S) else ofR (R.ofQ 0)) N1) N1

theorem gcd_facts (a b a' b' : Nat) : 1 ≤ A1P a b a' b' ∧ 1 ≤ B1P a b a' b' ∧
    B1P a b a' b' * ApP a b' = A1P a b a' b' * BpP a' b := by
  have hA : 0 < ApP a b' := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hB : 0 < BpP a' b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hg : 0 < Nat.gcd (ApP a b') (BpP a' b) := Nat.gcd_pos_of_pos_left _ hA
  have eA : ApP a b' / Nat.gcd (ApP a b') (BpP a' b) * Nat.gcd (ApP a b') (BpP a' b) = ApP a b' :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have eB : BpP a' b / Nat.gcd (ApP a b') (BpP a' b) * Nat.gcd (ApP a b') (BpP a' b) = BpP a' b :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  show 1 ≤ ApP a b' / Nat.gcd (ApP a b') (BpP a' b) ∧ 1 ≤ BpP a' b / Nat.gcd (ApP a b') (BpP a' b) ∧
    BpP a' b / Nat.gcd (ApP a b') (BpP a' b) * ApP a b' = ApP a b' / Nat.gcd (ApP a b') (BpP a' b) * BpP a' b
  generalize Nat.gcd (ApP a b') (BpP a' b) = g at hg eA eB
  generalize ApP a b' / g = A1 at eA ⊢
  generalize BpP a' b / g = B1 at eB ⊢
  generalize ApP a b' = A at hA eA ⊢
  generalize BpP a' b = B at hB eB ⊢
  subst eA eB
  refine ⟨Nat.pos_of_ne_zero (fun h => by subst h; omega), Nat.pos_of_ne_zero (fun h => by subst h; omega), by iring⟩

section Block
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- Step 1: the double sum with the diagonal term written through `n` alone. -/
theorem dsp_step1 (e : Nat) (y : R) (a b a' b' N1 : Nat) {S S0 : Nat} (h1S : 1 ≤ S) (hS0S : S0 ≤ S) :
    Eqv (DSP e y a b a' b' N1 h1S hS0S)
      (dsum (fun n => dsum (fun n' => if (n + 1) * ApP a b' = (n' + 1) * BpP a' b then
        intI (eE (ofR (R.ofQ (qe e))) (-zPr n ((n + 1) / B1P a b a' b' * A1P a b a' b' - 1) (θab a b) (θab a' b') y))
          (eE_uci' _ _ h1S) (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S) else ofR (R.ofQ 0)) N1) N1) := by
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
abbrev GrP (e : Nat) (y : R) (a b a' b' r : Nat) : R → Cx :=
  eE (ofR (R.ofQ (qe e))) (-zPr ((r + 1) * B1P a b a' b' - 1) ((r + 1) * A1P a b a' b' - 1) (θab a b) (θab a' b') y)

/-- Step 2: **the diagonal sum is `Σ_{r < R_p}∫G_r`**. -/
theorem dsp_step2 (e : Nat) (y : R) (a b a' b' N1 : Nat) {S S0 : Nat} (h1S : 1 ≤ S) (hS0S : S0 ≤ S)
    (hRp : 1 ≤ RpP a b a' b' N1) :
    Eqv (DSP e y a b a' b' N1 h1S hS0S)
      (dsum (fun r => intI (GrP e y a b a' b' r) (eE_uci' _ _ h1S) (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S))
        (RpP a b a' b' N1 - 1)) := by
  obtain ⟨hA1, hB1, _⟩ := gcd_facts a b a' b'
  refine eqv_trans (dsp_step1 e y a b a' b' N1 h1S hS0S) (eqv_trans (diag_reindex (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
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
    show Eqv (intI (eE (ofR (R.ofQ (qe e))) (-zPr ((r + 1) * B1P a b a' b' - 1)
      (((r + 1) * B1P a b a' b' - 1 + 1) / B1P a b a' b' * A1P a b a' b' - 1) (θab a b) (θab a' b') y)) _ _ _) _
    rw [e1]; exact eqv_refl _
  · have h' : ¬ r + 1 ≤ RpP a b a' b' N1 - 1 + 1 := fun h'' => hc (hcd.mpr (by clear hc hcd; omega))
    rw [if_neg hc, if_neg h']; exact eqv_refl _

theorem nsub_alg (X Y : Cx) : Eqv (X + -Y) (-(Y + -X)) :=
  ⟨RE.eqv [X.re, Y.re] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun _ => by
      simp only [RE.ev]; qeqA,
   RE.eqv [X.im, Y.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun _ => by
      simp only [RE.ev]; qeqA⟩

theorem GrP_pt (e : Nat) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (a b a' b' R0 : Nat) (x : R) :
    Eqv (dsum (fun r => GrP e y a b a' b' r x) R0)
      (ofR (R.exp (R.ofQ (qe e) * x)) * dsum (fun r => qt (x + ellPP ℓc a b a' b') r) R0) := by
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
  exact diag_term (qe e) hℓc hUV hU x

theorem qe_le (e : Nat) : Q.Le (qe e) 2 := by
  unfold Q.Le qe hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; omega

include hy0 hcos in
/-- **The diagonal of one pair of pairs**: `|Σ_{U=V}∫₀^{S₀}e^{qx}e^{−zeˣ} − ∫₀^{S₀}D| ≤ 2S₀e^{2R_b}/R_p`. -/
theorem diag_block (e : Nat) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (a b a' b' N1 : Nat)
    {S0 S Rb : Nat} (h1S : 1 ≤ S) (hS0S : S0 ≤ S) (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hbox : S + Rb ≤ A) (hRp : 1 ≤ RpP a b a' b' N1) {ωD : Nat → Nat} (hD : UCI (Dg A hy0 hcos e (ellPP ℓc a b a' b')) S ωD) :
    R.Le (norm (DSP e y a b a' b' N1 h1S hS0S + -intI (Dg A hy0 hcos e (ellPP ℓc a b a' b')) hD (mq_abs_le' (Nat.zero_le S))
      (mq_abs_le' hS0S)))
      (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)) +
        R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0))) := by
  have hF : ∀ r, UCI (GrP e y a b a' b' r) S _ := fun r => eE_uci' _ _ h1S
  have hsum := intI_dsum hF (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S) (RpP a b a' b' N1 - 1)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (dsp_step2 e y a b a' b' N1 h1S hS0S hRp) (eqv_symm hsum))
    (eqv_refl _))) ?_
  refine intI_sub_bd _ hD _ _ (show Q.Le (mq 0) (mq S0) by unfold Q.Le mq ofInt; push_cast; omega)
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _))) fun x h1 h2 => ?_
  -- pointwise
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))) h1
  have hx : R.Le (R.abs x) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hx0)) (R.le_trans h2 (mqle hS0S))
  have hz := abs_shift_le hx hℓb hbox
  iset u := x + ellPP ℓc a b a' b'
  have hDg : Eqv (Dg A hy0 hcos e (ellPP ℓc a b a' b') x) (ofR (R.exp (R.ofQ (qe e) * x)) * dLim (qt u) (qt_dbound hz)) := by
    refine eqv_trans (ofR_mul_assoc _ _ _) (mul_respects (ofR_respects' ?_) (eqv_trans (psL_eq A hy0 hcos hz) (psR_eq hz _)))
    exact R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x] (e1 := .add (.mul (.const (-(hqe e))) (.var 0))
      (.mul (.const (invSucc 1)) (.var 0))) (e2 := .mul (.const (qe e)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA))
  have ht := qt_tail u (qt_dbound hz) (RpP a b a' b' N1 - 1)
  have hE0 := R.exp_nonneg (R.ofQ (qe e) * x)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (GrP_pt e hℓc a b a' b' _ x) (neg_respects hDg))) ?_
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects (cmsub_alg _ _ _)) (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.abs_of_nonneg hE0) (R.eqv_trans (norm_respects (nsub_alg _ _)) (norm_neg _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' hE0 ht) ?_
  -- `e^{qx}e^{−2(x+ℓ)} ≤ e^{2R_b}`
  have hl : R.Le (-(ellPP ℓc a b a' b')) (R.ofQ (mq Rb)) := R.le_trans (R.le_trans (R.le_abs_self' _)
    (R.le_of_eqv (R.abs_neg_eqv _))) hℓb
  have hexp : R.Le (R.exp (R.ofQ (qe e) * x) * R.exp (-(u + u))) (R.exp (R.ofQ (mq (2 * Rb)))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    have hqx : R.Le (R.ofQ (qe e) * x) (R.ofQ 2 * x) := R.mul_le_mul_nonneg (R.ofQ_le (qe_le e)) hx0
    refine R.le_trans (R.add_le_add hqx (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [x, ellPP ℓc a b a' b']
      (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))
      (e2 := .add (.neg (.var 1)) (.neg (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
        push_cast; iring)) (R.le_trans (R.add_le_add hl hl) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq Rb)) (.const (mq Rb)))
          (e2 := .const (mq (2 * Rb))) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (qe e) * x), R.exp (-(u + u)), R.ofQ (invSucc (RpP a b a' b' N1 - 1))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA))
    (R.mul_le_mul_nonneg hexp (R.ofQ_le (invSucc_nonneg _)))

end Block

end Cx

end TDLean.Constructive
