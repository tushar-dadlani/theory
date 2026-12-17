/-
  TDLean.Constructive.CxQSer -- **A5a (Selberg): the series over `S`-smooth numbers**.

  * `cSm S`: the indicator of `S`-smooth numbers (all prime factors in `S`); `cid`: `n ↦ n`
    (`mulN_cid`); `σ_S(M) = Σ_{d ∣ M} M/d` for `M = ∏_{i∈S, i<L} pᵢᴺ` and **`σ_S(M)·∏(pᵢ − 1) ≤ M·∏ pᵢ`**
    (`sigma_le`), hence `Σ_{n ≤ N, S-smooth} 1/n ≤ ∏_{i∈S} pᵢ/(pᵢ − 1)` (`smooth_recip_le`).
  * `Q_S(w) = Σ_{S-smooth} n^{−w}`, **`M_S(w) = U(w)·Q_S(w)`** (`muSSer_eq`, `U = Σ μ(n)n^{−w} = 1/ζ`), and
    **`‖Q_S(w)‖ ≤ ∏_{i∈S} pᵢ/(pᵢ − 1)`** on `Re w > 1` (`QSer_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxAlphaSer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Local data -/

/-- The indicator of `S`-smooth numbers. -/
def cSm (S : Nat → Bool) (i k : Nat) : Int := if S i then 1 else if k = 0 then 1 else 0

/-- `n ↦ n`. -/
def cid (i k : Nat) : Int := (nthPrime i : Int) ^ k

theorem zprod_cast (f : Nat → Nat) : ∀ n, zprod (fun i => (f i : Int)) n = ((prodTo f n : Nat) : Int)
  | 0 => rfl
  | n + 1 => by show zprod _ n * (f n : Int) = ((prodTo f n * f n : Nat) : Int); rw [zprod_cast f n]; push_cast; rfl

/-- **`mulN cid n = n`.** -/
theorem mulN_cid {n : Nat} (hn : 0 < n) : mulN cid n = n := by
  unfold mulN mulV cid
  have h := zprod_cast (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) n
  push_cast at h
  rw [h, ← eval_eq (ofNat_stage hn), eval_ofNat n hn]

/-- The local data of `μ ⋆ 1_S`. -/
theorem cconv_mu_cSm (S : Nat → Bool) (i e : Nat) : cconv cMu (cSm S) i e = restr S cMu i e := by
  unfold cconv cSm restr
  by_cases hS : S i = true
  · simp only [hS, if_true]
    cases e with
    | zero => rfl
    | succ m =>
      rw [lsum_range_succ', lsum_range_succ']
      rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun k _ => by
        show (if k + 1 + 1 = 0 then 1 else if k + 1 + 1 = 1 then -1 else 0) * 1 = 0
        rw [if_neg (by omega), if_neg (by omega)]; rfl, lsum_range_const, Int.mul_zero, Int.add_zero]
      rw [if_neg (by omega)]; rfl
  · simp only [hS, Bool.false_eq_true, if_false]
    rw [lsum_range_succ]
    rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun k hk => by
      rw [if_neg (show ¬ e - k = 0 by omega), Int.mul_zero], lsum_range_const, Int.mul_zero, Int.zero_add, Nat.sub_self,
      if_pos rfl, Int.mul_one]

/-! ## Smooth numbers divide `M` -/

theorem lt_two_pow : ∀ e : Nat, e < 2 ^ e
  | 0 => Nat.one_pos
  | e + 1 => by have := lt_two_pow e; rw [Nat.pow_succ]; omega

theorem exp_lt_eval (g : FactorGraph) (i : Nat) : FactorGraph.exp g i < eval g := by
  obtain ⟨R, hR, _, hR0⟩ := eval_split g i
  have h2 : 2 ≤ nthPrime i := by have := nthPrime_ge i; omega
  have h3 : 2 ^ FactorGraph.exp g i ≤ nthPrime i ^ FactorGraph.exp g i := Nat.pow_le_pow_left h2 _
  have h4 : nthPrime i ^ FactorGraph.exp g i ≤ eval g := by
    rw [hR]; exact Nat.le_mul_of_pos_right _ hR0
  have := lt_two_pow (FactorGraph.exp g i)
  omega

theorem zprod_ne_zero {f : Nat → Int} : ∀ n, zprod f n ≠ 0 → ∀ i, i < n → f i ≠ 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : zprod f n * f n ≠ 0 := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact zprod_ne_zero n (fun h0 => h' (by rw [h0, Int.zero_mul])) i hlt
    · rw [heq]; exact fun h0 => h' (by rw [h0, Int.mul_zero])

/-- A number with `mulN (cSm S) n ≠ 0` has all prime factors in `S`. -/
theorem smooth_supp (S : Nat → Bool) {n : Nat} (hn : 0 < n) (h : mulN (cSm S) n ≠ 0) (i : Nat)
    (hi : 0 < FactorGraph.exp (ofNat n) i) : S i = true := by
  by_cases hin : i < n
  · have := zprod_ne_zero n h i hin
    unfold cSm at this
    by_cases hS : S i = true
    · exact hS
    · exfalso; apply this; rw [if_neg hS, if_neg (by omega)]
  · exact absurd (ofNat_stage hn i (by omega)) (by omega)

/-- `M = ∏_{i∈S, i<L} pᵢ^{N+1}`. -/
abbrev expM (S : Nat → Bool) (N : Nat) (i : Nat) : Nat := if S i then N + 1 else 0

abbrev Mof (S : Nat → Bool) (L N : Nat) : Nat := eval (gOf L (expM S N))

theorem smooth_dvd (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {N n : Nat} (hn : 0 < n) (hnN : n ≤ N + 1)
    (h : mulN (cSm S) n ≠ 0) : n ∣ Mof S L N := by
  have hx : Extends (ofNat n) (gOf L (expM S N)) := fun i => by
    by_cases h0 : FactorGraph.exp (ofNat n) i = 0
    · rw [h0]; exact Nat.zero_le _
    · have hS := smooth_supp S hn h i (by omega)
      have hiL : i < L := by
        by_cases hh : i < L
        · exact hh
        · exact absurd (hL i (by omega)) (by rw [hS]; decide)
      rw [exp_gOf, if_pos hiL]
      show FactorGraph.exp (ofNat n) i ≤ if S i = true then N + 1 else 0
      rw [if_pos hS]
      have := exp_lt_eval (ofNat n) i
      rw [eval_ofNat n hn] at this
      omega
  have := (extends_iff_dvd_eval _ _).mp hx
  rwa [eval_ofNat n hn] at this

/-! ## `σ_S(M) ∏(pᵢ − 1) ≤ M ∏ pᵢ` -/

/-- `∏_{i∈S} (pᵢ − 1)` and `∏_{i∈S} pᵢ`, as local data independent of the exponent. -/
abbrev cFs (S : Nat → Bool) (i : Nat) (_ : Nat) : Int := if S i then (nthPrime i : Int) - 1 else 1
abbrev cRs (S : Nat → Bool) (i : Nat) (_ : Nat) : Int := if S i then (nthPrime i : Int) else 1

theorem geo_sum (p : Int) : ∀ k, lsum (fun j => p ^ (k - j)) (List.range (k + 1)) * (p - 1) = p ^ (k + 1) - 1
  | 0 => by show (p ^ 0 + 0) * (p - 1) = p ^ 1 - 1; rw [Int.pow_zero, Int.pow_one]; iring
  | k + 1 => by
    rw [lsum_range_succ']
    rw [lsum_range_congr (g := fun j => p ^ (k - j)) _ fun j hj => by
      show p ^ (k + 1 - (j + 1)) = p ^ (k - j); congr 1; omega]
    have ih := geo_sum p k
    rw [Nat.sub_zero, Int.add_mul, ih, Int.pow_succ, Int.pow_succ, Int.pow_succ]
    iring

theorem cconv_cSm_cid (S : Nat → Bool) (i k : Nat) :
    cconv (cSm S) cid i k = if S i then lsum (fun j => (nthPrime i : Int) ^ (k - j)) (List.range (k + 1)) else (nthPrime i : Int) ^ k := by
  unfold cconv cSm cid
  by_cases hS : S i = true
  · simp only [hS, if_true, Int.one_mul]
  · simp only [hS, Bool.false_eq_true, if_false]
    rw [lsum_range_succ']
    rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun j _ => by rw [if_neg (by omega), Int.zero_mul], lsum_range_const,
      Int.mul_zero, Int.add_zero, if_pos rfl, Int.one_mul, Nat.sub_zero]

theorem nthPrime_two (i : Nat) : (2 : Int) ≤ nthPrime i := by
  have h := nthPrime_ge i
  have h2 : (2 : Nat) ≤ nthPrime i := by omega
  exact Int.ofNat_le.mpr h2

theorem local_sigma_le (S : Nat → Bool) (i k : Nat) :
    cconv (cSm S) cid i k * cFs S i k ≤ cid i k * cRs S i k := by
  rw [cconv_cSm_cid]
  have hp := nthPrime_two i
  by_cases hS : S i = true
  · simp only [cFs, cRs, hS, if_true, cid]
    rw [geo_sum, Int.pow_succ]; omega
  · simp only [cFs, cRs, hS, Bool.false_eq_true, if_false, cid, Int.mul_one]; exact Int.le_refl _

theorem cconv_cSm_cid_nonneg (S : Nat → Bool) (i k : Nat) : 0 ≤ cconv (cSm S) cid i k := by
  rw [cconv_cSm_cid]
  have hp := nthPrime_two i
  split
  · exact lsum_range_nonneg _ fun j _ => Int.pow_nonneg (by omega)
  · exact Int.pow_nonneg (by omega)

theorem zprod_le {f g : Nat → Int} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : ∀ n, zprod f n ≤ zprod g n
  | 0 => Int.le_refl _
  | n + 1 => by
    show zprod f n * f n ≤ zprod g n * g n
    have hz : ∀ m, 0 ≤ zprod f m := fun m => by
      induction m with
      | zero => show (0 : Int) ≤ 1; decide
      | succ m ih => exact Int.mul_nonneg ih (h0 m)
    exact Int.mul_le_mul (zprod_le h0 h n) (h n) (h0 n) (Int.le_trans (hz n) (zprod_le h0 h n))

/-- **`σ_S(M)·F ≤ R·M`** with `F = ∏_{i∈S,i<M}(pᵢ−1)`, `R = ∏_{i∈S,i<M} pᵢ`. -/
theorem sigma_le (S : Nat → Bool) (M : Nat) (hM : 0 < M) :
    mulN (cconv (cSm S) cid) M * zprod (fun i => cFs S i 0) M ≤ M * zprod (fun i => cRs S i 0) M := by
  have h1 := zprod_le (f := fun i => cconv (cSm S) cid i (FactorGraph.exp (ofNat M) i) * cFs S i 0)
    (g := fun i => cid i (FactorGraph.exp (ofNat M) i) * cRs S i 0)
    (fun i => Int.mul_nonneg (cconv_cSm_cid_nonneg S i _) (by
      have hp := nthPrime_two i; unfold cFs; split <;> omega))
    (fun i => local_sigma_le S i _) M
  rw [zprod_mul, zprod_mul] at h1
  have e := mulN_cid hM
  unfold mulN mulV at e
  rw [e] at h1
  exact h1

/-! ## The series -/

theorem cSm_le (S : Nat → Bool) (i k : Nat) : -1 ≤ cSm S i k ∧ cSm S i k ≤ 1 := by
  unfold cSm
  by_cases hS : S i = true
  · rw [if_pos hS]; exact ⟨by decide, by decide⟩
  · rw [if_neg hS]; by_cases hk : k = 0
    · rw [if_pos hk]; exact ⟨by decide, by decide⟩
    · rw [if_neg hk]; exact ⟨by decide, by decide⟩

theorem cSm_nonneg (S : Nat → Bool) (i k : Nat) : 0 ≤ cSm S i k := by
  unfold cSm; by_cases hS : S i = true
  · rw [if_pos hS]; decide
  · rw [if_neg hS]; by_cases hk : k = 0
    · rw [if_pos hk]; decide
    · exact Int.le_of_eq (by rw [if_neg hk])

theorem mulN_cSm_le (S : Nat → Bool) (n : Nat) : ((mulN (cSm S) n).natAbs : Int) ≤ 1 := by
  refine Int.le_trans (mulN_abs_le (c' := fun _ _ => 1) (cSm_le S) n) (Int.le_of_eq ?_)
  exact zprod_one n

theorem mulN_cSm_nonneg (S : Nat → Bool) (n : Nat) : 0 ≤ mulN (cSm S) n := by
  unfold mulN mulV
  generalize FactorGraph.exp (ofNat n) = v
  induction n with
  | zero => show (0 : Int) ≤ 1; decide
  | succ m ih => exact Int.mul_nonneg ih (cSm_nonneg S m (v m))

/-- The terms `1_S(n+1)(n+1)^{−w}`. -/
abbrev qSmT (S : Nat → Bool) (w : Cx) (n : Nat) : Cx := cxInt (mulN (cSm S) (n + 1)) * npow w n

theorem qSmT_dbound (S : Nat → Bool) {j : Nat} {w : Cx} (hw : ZHalf j w) : DBound (qSmT S w) 2 j := fun n =>
  R.le_trans (norm_mul_le_of (norm_cxInt_le1 (mulN_cSm_le S (n + 1))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (npow_dbound hw n))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
        (e1 := .mul (.const (mq 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
          simp only [RE.ev]; qeqA)))

/-- **`Q_S(w) = Σ_{S-smooth} n^{−w}`.** -/
def QSer (S : Nat → Bool) {j : Nat} (w : Cx) (hw : ZHalf j w) : Cx := dLim (qSmT S w) (qSmT_dbound S hw)

theorem zsum_muS (S : Nat → Bool) (n : Nat) :
    TDLean.Factor.zsum (fun d => if (n + 1) % d = 0 then muNat d * mulN (cSm S) ((n + 1) / d) else 0) (n + 1) =
      muS S (n + 1) := by
  have hc : ∀ i, cMu i 0 = 1 := fun _ => rfl
  have hc' : ∀ i, cSm S i 0 = 1 := fun i => by unfold cSm; split <;> rfl
  rw [TDLean.Factor.zsum_congr (g := fun d => if (n + 1) % d = 0 then mulN cMu d * mulN (cSm S) ((n + 1) / d) else 0) _
    fun d h1 _ => by dsimp only; rw [mulN_cMu (by omega)]]
  rw [conv_range _ _ hc hc' (Nat.succ_pos n)]
  show mulN (cconv cMu (cSm S)) (n + 1) = mulN (restr S cMu) (n + 1)
  rw [show cconv cMu (cSm S) = restr S cMu from funext fun i => funext fun e => cconv_mu_cSm S i e]

theorem dconv_muQ (S : Nat → Bool) (w : Cx) (n : Nat) : Eqv (dconv (muT w) (qSmT S w) n) (muST S w n) := by
  have hw : ∀ d e n, (d + 1) * (e + 1) = n + 1 → Eqv (npow w d * npow w e) (npow w n) := fun d e n h => by
    have hn : d + e + d * e = n := by
      have : (d + 1) * (e + 1) = d * e + d + e + 1 := by iring
      omega
    exact eqv_trans (npow_mul w d e) (by rw [hn]; exact eqv_refl _)
  refine eqv_trans (dconv_int (fun m => muNat m) (fun m => mulN (cSm S) m) (npow w) (npow w) (npow w) hw n) ?_
  rw [zsum_muS]; exact eqv_refl _

/-- **`M_S(w) = U(w)·Q_S(w)`**, `U = Σ μ(n)n^{−w}`. -/
theorem muSSer_eq (S : Nat → Bool) {j : Nat} {w : Cx} (hw : ZHalf j w) :
    Eqv (muSer j w hw * QSer S w hw) (muSSer S w hw) :=
  have hc : DBound (dconv (muT w) (qSmT S w)) 2 j := fun n =>
    R.le_of_eqv_of_le (norm_respects (dconv_muQ S w n)) (muST_dbound S hw n)
  eqv_trans (dmul_lim (muT_dbound hw) (qSmT_dbound S hw) hc) (dLim_congr hc (muST_dbound S hw) (dconv_muQ S w))

/-! ## The bound `‖Q_S‖ ≤ 2∏ p/(p−1)` -/

theorem norm_dsum_leQ (f : Nat → Cx) : ∀ N, R.Le (norm (dsum f N)) (R.sumR (fun k => norm (f k)) N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (norm_dsum_leQ f N) (R.le_refl _))

/-- `g(m) = 1_S(m)·M/m` on divisors of `M`. -/
abbrev gSm (S : Nat → Bool) (M m : Nat) : Int := if M % m = 0 then mulN (cSm S) m * mulN cid (M / m) else 0

theorem gS_nonneg (S : Nat → Bool) (M m : Nat) : 0 ≤ gSm S M m := by
  unfold gSm; split
  · refine Int.mul_nonneg (mulN_cSm_nonneg S m) ?_
    unfold mulN mulV cid
    generalize FactorGraph.exp (ofNat (M / m)) = v
    generalize M / m = q
    induction q with
    | zero => show (0 : Int) ≤ 1; decide
    | succ r ih => exact Int.mul_nonneg ih (Int.pow_nonneg (Int.ofNat_nonneg _))
  · exact Int.le_refl _

theorem zsum_mono_len {f : Nat → Int} (h : ∀ n, 0 ≤ f n) (x : Nat) : ∀ y, TDLean.Factor.zsum f x ≤ TDLean.Factor.zsum f (x + y)
  | 0 => Int.le_refl _
  | y + 1 => by
    show _ ≤ TDLean.Factor.zsum f (x + y) + f (x + y + 1)
    exact Int.le_trans (zsum_mono_len h x y) (Int.le_add_of_nonneg_right (h _))

theorem zsum_tail_zero {f : Nat → Int} {x : Nat} (h : ∀ n, x < n → f n = 0) : ∀ y, TDLean.Factor.zsum f (x + y) = TDLean.Factor.zsum f x
  | 0 => rfl
  | y + 1 => by
    show TDLean.Factor.zsum f (x + y) + f (x + y + 1) = _
    rw [zsum_tail_zero h y, h _ (by omega), Int.add_zero]

/-- **`Σ_{m ≤ K} g(m) ≤ σ_S(M)`.** -/
theorem zsum_gS_le (S : Nat → Bool) {M : Nat} (hM : 0 < M) (K : Nat) :
    TDLean.Factor.zsum (gSm S M) K ≤ mulN (cconv (cSm S) cid) M := by
  have hc : ∀ i, cSm S i 0 = 1 := fun i => by unfold cSm; split <;> rfl
  have hc' : ∀ i, cid i 0 = 1 := fun _ => rfl
  rw [← conv_range _ _ hc hc' hM]
  refine Int.le_trans (zsum_mono_len (gS_nonneg S M) K M) (Int.le_of_eq ?_)
  rw [Nat.add_comm, ← Nat.add_zero (M + K)]
  rw [show M + K + 0 = M + K from rfl, zsum_tail_zero (x := M) (fun n hn => by
    unfold gSm; rw [if_neg (by rw [Nat.mod_eq_of_lt hn]; omega)]) K]

/-- The products `∏_{i∈S,i<L} pᵢ` and `∏_{i∈S,i<L} (pᵢ − 1)`. -/
abbrev RSp (S : Nat → Bool) (L : Nat) : Int := zprod (fun i => cRs S i 0) L
abbrev FSp (S : Nat → Bool) (L : Nat) : Int := zprod (fun i => cFs S i 0) L

theorem FSp_pos (S : Nat → Bool) (L : Nat) : 0 < FSp S L := by
  unfold FSp
  induction L with
  | zero => show (0 : Int) < 1; decide
  | succ m ih =>
    refine Int.mul_pos ih ?_
    have hp := nthPrime_two m
    show 0 < (if S m = true then (nthPrime m : Int) - 1 else 1)
    split <;> omega

/-- **`B_S = ∏_{i∈S} pᵢ/(pᵢ − 1)`.** -/
def BS (S : Nat → Bool) (L : Nat) : Q := ⟨RSp S L, (FSp S L).toNat, by have := FSp_pos S L; omega⟩

theorem prime_le_Mof (S : Nat → Bool) {L N i : Nat} (hi : i < L) (hS : S i = true) : nthPrime i ≤ Mof S L N := by
  have h1 : 1 ≤ FactorGraph.exp (gOf L (expM S N)) i := by
    rw [exp_gOf, if_pos hi]; show 1 ≤ if S i = true then N + 1 else 0; rw [if_pos hS]; omega
  exact Nat.le_of_dvd (eval_pos _) (ZGraph.prime_dvd_eval h1)

theorem zprod_L_M {S : Nat → Bool} {L : Nat} (hL : ∀ i, L ≤ i → S i = false) (N : Nat) (f : Nat → Int)
    (hf : ∀ i, S i = false → f i = 1) : zprod f (Mof S L N) = zprod f L := by
  have h1 : ∀ i, Mof S L N ≤ i → f i = 1 := fun i hi => hf i (by
    by_cases hiL : i < L
    · by_cases hS : S i = true
      · have := prime_le_Mof S (N := N) hiL hS
        have := nthPrime_ge i
        omega
      · cases h : S i
        · rfl
        · exact absurd h hS
    · exact hL i (by omega))
  have h2 : ∀ i, L ≤ i → f i = 1 := fun i hi => hf i (hL i hi)
  rw [← zprod_stable h1 L, ← zprod_stable h2 (Mof S L N), Nat.add_comm]

/-- **The reciprocal sum of `S`-smooth numbers**, integer form: `F·Σ_{m≤N+1} 1_S(m) M/m ≤ R·M`. -/
theorem smooth_int (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) (N : Nat) :
    FSp S L * TDLean.Factor.zsum (gSm S (Mof S L N)) (N + 1) ≤ RSp S L * (Mof S L N : Int) := by
  have hM := eval_pos (gOf L (expM S N))
  have hs := sigma_le S (Mof S L N) hM
  rw [zprod_L_M hL N _ (fun i h => by unfold cFs; rw [h]; rfl), zprod_L_M hL N _ (fun i h => by unfold cRs; rw [h]; rfl)] at hs
  have hz := zsum_gS_le S hM (N + 1)
  have hF := FSp_pos S L
  calc FSp S L * TDLean.Factor.zsum (gSm S (Mof S L N)) (N + 1) ≤ FSp S L * mulN (cconv (cSm S) cid) (Mof S L N) :=
        Int.mul_le_mul_of_nonneg_left hz (Int.le_of_lt hF)
    _ = mulN (cconv (cSm S) cid) (Mof S L N) * FSp S L := Int.mul_comm _ _
    _ ≤ _ := by rw [Int.mul_comm (RSp S L)]; exact hs

/-! ## From integers to the series -/

/-- `Σ_{n ≤ N} a n`. -/
def isumZ (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | N + 1 => isumZ a N + a (N + 1)

theorem isumZ_zsum (g : Nat → Int) : ∀ N, isumZ (fun n => g (n + 1)) N = TDLean.Factor.zsum g (N + 1)
  | 0 => by show g 1 = 0 + g (0 + 1); rw [Int.zero_add]
  | N + 1 => by show isumZ _ N + g (N + 1 + 1) = TDLean.Factor.zsum g (N + 1) + g (N + 1 + 1); rw [isumZ_zsum g N]

theorem sumTo_common (a : Nat → Int) {M : Nat} (hM : 0 < M) : ∀ N,
    Q.Eqv (sumTo (fun n => (⟨a n, M, hM⟩ : Q)) N) ⟨isumZ a N, M, hM⟩
  | 0 => Q.eqv_refl _
  | N + 1 => by
    refine Q.eqv_trans (Q.add_respects (sumTo_common a hM N) (Q.eqv_refl _)) ?_
    unfold Q.Eqv; simp only [add_num, add_den]; show _ = (isumZ a N + a (N + 1)) * _; push_cast; iring

theorem sumTo_cmul (c : Q) (f : Nat → Q) : ∀ N, Q.Eqv (sumTo (fun n => c * f n) N) (c * sumTo f N)
  | 0 => Q.eqv_refl _
  | N + 1 => by
    show Q.Eqv (sumTo (fun n => c * f n) N + c * f (N + 1)) (c * (sumTo f N + f (N + 1)))
    refine Q.eqv_trans (Q.add_respects (sumTo_cmul c f N) (Q.eqv_refl _)) ?_
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem term_common (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {N n : Nat} (hn : n ≤ N) :
    Q.Eqv (ofInt (mulN (cSm S) (n + 1)) * invSucc n) ⟨gSm S (Mof S L N) (n + 1), Mof S L N, eval_pos _⟩ := by
  unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]
  show mulN (cSm S) (n + 1) * 1 * ((Mof S L N : Nat) : Int) = gSm S (Mof S L N) (n + 1) * ((1 * (n + 1) : Nat) : Int)
  by_cases hc : mulN (cSm S) (n + 1) = 0
  · rw [hc]; unfold gSm; split
    · rw [hc]; simp only [Int.zero_mul, Int.mul_one]
    · simp only [Int.zero_mul, Int.mul_one]
  · have hle : n + 1 ≤ N + 1 := by omega
    have hd := smooth_dvd S hL (N := N) (Nat.succ_pos n) hle hc
    have hmod : Mof S L N % (n + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
    obtain ⟨q, hq⟩ := hd
    have hqpos : 0 < q := by
      have : 0 < Mof S L N := eval_pos _
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · exfalso; rw [h0, Nat.mul_zero] at hq; omega
      · exact h0
    have hdiv : Mof S L N / (n + 1) = q := by rw [hq]; exact Nat.mul_div_cancel_left q (Nat.succ_pos n)
    unfold gSm; rw [if_pos hmod, hdiv, mulN_cid hqpos, hq]
    push_cast; iring

/-- **The partial sums of `Q_S`**: `‖Σ_{n≤N} 1_S(n+1)(n+1)^{−w}‖ ≤ 2 B_S` on `Re w ≥ 1`. -/
theorem dsum_qSmT_le (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {w : Cx} (hw : R.Le (R.ofQ 1) w.re) (N : Nat) :
    R.Le (norm (dsum (qSmT S w) N)) (R.ofQ (mq 2 * BS S L)) := by
  have hM := eval_pos (gOf L (expM S N))
  have h1 : ∀ n, R.Le (norm (qSmT S w n)) (R.ofQ (mq 2 * (ofInt (mulN (cSm S) (n + 1)) * invSucc n))) := fun n => by
    have hc := mulN_cSm_nonneg S (n + 1)
    have hcn : R.Le (norm (cxInt (mulN (cSm S) (n + 1)))) (R.ofQ (ofInt (mulN (cSm S) (n + 1)))) := by
      refine R.le_of_eqv_of_le (norm_ofR _) (absQle ?_)
      unfold Q.Le Q.abs ofInt; simp only
      show ((mulN (cSm S) (n + 1)).natAbs : Int) * 1 ≤ mulN (cSm S) (n + 1) * 1
      exact Int.le_of_eq (by rw [Int.natAbs_of_nonneg hc])
    have hnp : R.Le (norm (npow w n)) (R.ofQ (mq 2) * R.ofQ (invSucc n)) :=
      R.le_trans (norm_npow_le w n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.rpow_anti hw n)
        (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.neg_respects (RE.eqv [R.lnat n] (e1 := .mul (.const 1) (.var 0))
          (e2 := .var 0) fun v => by simp only [RE.ev]; try qeqA))) (R.exp_neg_lnat n)))))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hcn hnp (R.ofQ_le (by
      unfold Q.Le ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)) (norm_nonneg _)) ?_)
    exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (ofInt (mulN (cSm S) (n + 1)))) (.mul (.const (mq 2)) (.const (invSucc n))))
      (e2 := .const (mq 2 * (ofInt (mulN (cSm S) (n + 1)) * invSucc n))) fun v => by simp only [RE.ev]; qeqA)
  refine R.le_trans (norm_dsum_leQ _ N) (R.le_trans (R.sumR_le fun n _ => h1 n) (R.le_trans (R.le_of_eqv (R.sumR_ofQ _ N))
    (R.ofQ_le ?_)))
  -- the rational sum
  refine Q.le_trans (sumTo_le (g := fun n => mq 2 * (⟨gSm S (Mof S L N) (n + 1), Mof S L N, hM⟩ : Q)) fun n hn =>
    Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (term_common S hL hn))) ?_
  refine Q.le_of_eqv_of_le (Q.eqv_symm (sumTo_cmul _ _ N)) (Q.mul_le_mul_left' (ofInt_nonneg 2) ?_)
  refine Q.le_of_eqv_of_le (Q.eqv_symm (sumTo_common _ hM N)) ?_
  rw [isumZ_zsum (gSm S (Mof S L N)) N]
  have hsi := smooth_int S hL N
  have hF := FSp_pos S L
  unfold Q.Le BS
  show TDLean.Factor.zsum (gSm S (Mof S L N)) (N + 1) * (((FSp S L).toNat : Nat) : Int) ≤ RSp S L * ((Mof S L N : Nat) : Int)
  rw [Int.toNat_of_nonneg (by omega), Int.mul_comm]; exact hsi

theorem split_algQ (D Q : Cx) : Eqv (D + (Q + -D)) Q :=
  ⟨RE.eqv [D.re, Q.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by simp only [RE.ev]; qeqA,
   RE.eqv [D.im, Q.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by simp only [RE.ev]; qeqA⟩

/-- **`‖Q_S(w)‖ ≤ 2∏_{i∈S} pᵢ/(pᵢ − 1)`** on `Re w > 1`. -/
theorem QSer_le (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {j : Nat} {w : Cx} (hw : ZHalf j w) :
    R.Le (norm (QSer S w hw)) (R.ofQ (mq 2 * BS S L)) := by
  have hw1 : R.Le (R.ofQ 1) w.re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg j)))) hw
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have hsp := dLim_spec (qSmT_dbound S hw) k (dμ 2 j k) (Nat.le_refl _)
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (eqv_symm (split_algQ (dsum (qSmT S w) (dμ 2 j k)) (QSer S w hw))))
    (norm_add_le _ _)) (R.add_le_add (dsum_qSmT_le S hL hw1 _) ?_)
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans hsp (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc k + invSucc k)) (e2 := .mul (.const (ofInt ((2 : Nat) : Int))) (.const (invSucc k)))
    fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
