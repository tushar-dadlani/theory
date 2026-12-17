/-
  TDLean.Constructive.CxLchEuler -- **W1333: the Euler product for completely multiplicative coefficient data,
  with a rate** (Dirichlet L-function layer, rung L1d).

  UNCONDITIONAL STATEMENTS ABOUT DIRICHLET SERIES WITH COEFFICIENT DATA on `Re s > 1`. RH and GRH are open; nothing
  here is about zeros in the strip. Coefficients `a : Nat → Cx` (`a n` the coefficient of `(n+1)^{−s}`) are
  **completely multiplicative** (`Cx.LchCM a`: `a(m + n + mn) = a m · a n`, i.e. `χ((m+1)(n+1)) = χ(m+1)χ(n+1)`),
  with `a 0 = 1` and `‖a n‖ ≤ 1`; Dirichlet characters are the main example, but neither periodicity nor any
  property of characters is used.
  * `Cx.wza a χ s m = [χ(m+1)] a m (m+1)^{−s}` and the sieved sums **`Cx.Za a χ`** (`Σ_{χ(n)} a(n) n^{−s}`);
  * **`Cx.blockA`/`Cx.esumA_reindex`**: the sieve's block identity with weights — in a block of `p` consecutive
    terms only the last is a multiple of `p`, and its term is `a(p)p^{−s} · a(K)K^{−s}` by complete multiplicativity;
  * **`Cx.ZaSieve`**: for `p = P + 1` prime, `Z_{χ'} = (1 − a(p)p^{−s}) Z_χ` (`χ = sdf P`, `χ' = χ ∧ p ∤ ·`);
  * `Cx.eulerA a s P = Π_{p ≤ P prime} (1 − a(p) p^{−s})` and **`Cx.lch_euler_sieve`**:
    `Π_{p ≤ P}(1 − a(p)p^{−s}) · L(s, a) = Σ_{n : no divisor in [2, P]} a(n) n^{−s}`, with `L(s, a) = Cx.lchD`;
  * **`Cx.lch_euler`** (the Euler product with a rate): on `Re s ≥ 1 + 1/(j+1)`,
    `‖Π_{p ≤ M+1}(1 − a(p)p^{−s}) · L(s, a) − 1‖ ≤ 2(j+1)(M+1)^{−1/(j+1)}` — the same rate as `Cx.euler_product`
    for ζ (the case `a ≡ 1`). No unique factorisation is used;
  * `Cx.eulerA_bd`: `‖Π_{p ≤ P}(1 − a(p)p^{−s})‖ ≤ 3^P`, and **`Cx.lch_lower`**: `‖L(s, a)‖ ≥ 1/(2·3^{P+1} + 2)`,
    `P = (4j+4)^{j+1}` (`Cx.zKe j`, the rate of `Cx.zeta_lower_euler`) on `Re s ≥ 1 + 1/(j+1)` — `L(s, a)` is apart
    from `0` right of the line `Re s = 1`, uniformly in the data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLchGrow
import TDLean.Constructive.CxEuler
import TDLean.Constructive.CxDirPoly
import TDLean.Constructive.CxZetaApart
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Completely multiplicative data** in the shifted index: `a((m+1)(n+1) − 1) = a m · a n`. -/
abbrev LchCM (a : Nat → Cx) : Prop := ∀ m n, Eqv (a (m + n + m * n)) (a m * a n)

/-- The term `[χ(m+1)] a m (m+1)^{−s}`. -/
def wza (a : Nat → Cx) (χ : Nat → Bool) (s : Cx) (m : Nat) : Cx :=
  cond (χ (m + 1)) (lchT a s m) (ofR (R.ofQ 0))

theorem wza_true {a : Nat → Cx} {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = true) (s : Cx) :
    wza a χ s m = lchT a s m := by unfold wza; rw [h]; rfl

theorem wza_false {a : Nat → Cx} {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = false) (s : Cx) :
    wza a χ s m = ofR (R.ofQ 0) := by unfold wza; rw [h]; rfl

theorem lchT_le2 {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j : Nat} {s : Cx}
    (hs : ZHalf j s) (n : Nat) : R.Le (norm (lchT a s n)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_mul_le_of (ha n)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (norm_npow_le_two hs n)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq 2)))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))

theorem wza_bound {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (χ : Nat → Bool) {j : Nat}
    {s : Cx} (hs : ZHalf j s) : DBound (wza a χ s) 2 j := fun m => by
  cases h : χ (m + 1) with
  | true => rw [wza_true h]; exact lchT_dbound ha hs m
  | false =>
    rw [wza_false h]
    exact R.le_trans norm_zero_le' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))

/-- **`Σ_{χ(n)} a(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Za {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (χ : Nat → Bool) {j : Nat} {s : Cx}
    (hs : ZHalf j s) : Cx :=
  (dSeq (wza a χ s) 2 j (wza_bound ha χ hs)).lim

theorem Za_spec {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (χ : Nat → Bool) {j : Nat}
    {s : Cx} (hs : ZHalf j s) (k N : Nat) (hN : dμ 2 j k ≤ N) :
    R.Le (norm (dsum (wza a χ s) N + -Za ha χ hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (wza a χ s) 2 j (wza_bound ha χ hs)).lim_spec k N hN

theorem Za_congr {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {χ χ' : Nat → Bool}
    (h : ∀ n, χ n = χ' n) {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (Za ha χ hs) (Za ha χ' hs) :=
  CauchySeq.lim_eqv _ _ (dsum_respects fun m => by unfold wza; rw [h]; exact eqv_refl _)

/-- The unsieved sum is the Dirichlet series `L(s, a)` (`Cx.lchD`). -/
theorem Za_zero {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j : Nat} {s : Cx}
    (hs : ZHalf j s) : Eqv (lchD ha hs) (Za ha (sdf 0) hs) :=
  dLim_congr (lchT_dbound ha hs) (wza_bound ha (sdf 0) hs) fun m => by
    rw [wza_true (sdf_zero _)]; exact eqv_refl _

/-! ## The weighted block identity -/

/-- `(m+1)^{−s}`-weighted terms multiply: `a(m)m^{−s} · a(n)n^{−s} = a(mn)(mn)^{−s}`. -/
theorem lchT_mul {a : Nat → Cx} (hcm : LchCM a) (s : Cx) (m n : Nat) :
    Eqv (lchT a s m * lchT a s n) (lchT a s (m + n + m * n)) :=
  eqv_trans (mul4E _ _ _ _) (mul_respects (eqv_symm (hcm m n)) (npow_mul s m n))

theorem blockA {a : Nat → Cx} (hcm : LchCM a) {q : Nat} (χ : Nat → Bool) (hcl : ∀ n, χ ((q + 1) * n) = χ n)
    (s : Cx) (K : Nat) :
    Eqv (esum (fun t => wza a χ s ((q + 1) * K + t)) (q + 1))
      (esum (fun t => wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (q + 1) +
        lchT a s q * wza a χ s K) := by
  have hpre := esum_congr (n := q) (f := fun t => wza a χ s ((q + 1) * K + t))
    (g := fun t => wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (fun t ht => by
      change Eqv (cond (χ ((q + 1) * K + t + 1)) _ _) (cond (χ ((q + 1) * K + t + 1) &&
        !decide ((q + 1) ∣ (q + 1) * K + t + 1)) _ _)
      rw [decide_eq_false (not_dvd_block q K t ht), Bool.not_false, Bool.and_true]
      exact eqv_refl _) q (Nat.le_refl q)
  have hlast : (q + 1) * K + q + 1 = (q + 1) * (K + 1) := by rw [Nat.mul_succ]; omega
  have hdv : (q + 1) ∣ (q + 1) * K + q + 1 := by rw [hlast]; exact Nat.dvd_mul_right _ _
  have hG : wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) = ofR (R.ofQ 0) := by
    change cond (χ ((q + 1) * K + q + 1) && !decide ((q + 1) ∣ (q + 1) * K + q + 1)) _ _ = _
    rw [decide_eq_true hdv, Bool.not_true, Bool.and_false]; rfl
  have hF : Eqv (wza a χ s ((q + 1) * K + q)) (lchT a s q * wza a χ s K) := by
    unfold wza
    rw [hlast, hcl (K + 1)]
    cases χ (K + 1) with
    | true =>
      have e : (q + 1) * K + q = q + K + q * K := by
        rw [Nat.succ_mul]; omega
      change Eqv (lchT a s ((q + 1) * K + q)) (lchT a s q * lchT a s K)
      rw [e]; exact eqv_symm (lchT_mul hcm s q K)
    | false => exact eqv_symm (mul_zero_eqv _)
  change Eqv (esum (fun t => wza a χ s ((q + 1) * K + t)) q + wza a χ s ((q + 1) * K + q))
    (esum (fun t => wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) q +
      wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) + lchT a s q * wza a χ s K)
  rw [hG]
  exact eqv_trans (add_respects hpre hF) (eqv_trans (add_respects (add_zero' _) (eqv_refl _))
    (eqv_refl _))

/-- **The weighted reindexing**: `Σ_{m < pN} F = Σ_{m < pN} G + a(p)p^{−s} Σ_{n < N} F`. -/
theorem esumA_reindex {a : Nat → Cx} (hcm : LchCM a) {q : Nat} (χ : Nat → Bool)
    (hcl : ∀ n, χ ((q + 1) * n) = χ n) (s : Cx) : ∀ N,
    Eqv (esum (wza a χ s) ((q + 1) * N))
      (esum (wza a (fun n => χ n && !decide ((q + 1) ∣ n)) s) ((q + 1) * N) +
        lchT a s q * esum (wza a χ s) N)
  | 0 => eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_symm (mul_zero_eqv _)))
  | N + 1 => by
    rw [Nat.mul_succ]
    refine eqv_trans (esum_add _ _ _) (eqv_trans (add_respects (esumA_reindex hcm χ hcl s N)
      (blockA hcm χ hcl s N)) (eqv_trans (r4_alg _ _ _ _) (add_respects
        (eqv_symm (esum_add _ _ _)) ?_)))
    exact eqv_symm (dist_alg _ _ _)

/-! ## The sieve on the limits -/

/-- **The weighted sieve by a prime `p = P+1`**: `Z_{χ'} = (1 − a(p)p^{−s}) Z_χ` for `χ = sdf P`,
  `χ' = χ ∧ ¬ p ∣ ·`. -/
theorem ZaSieve {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a) {P j : Nat}
    (hp : isPrimeB (P + 1) = true) {s : Cx} (hs : ZHalf j s) :
    Eqv (Za ha (fun n => sdf P n && !decide ((P + 1) ∣ n)) hs)
      (Za ha (sdf P) hs + -(lchT a s P * Za ha (sdf P) hs)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8) fun k => ?_)
  have hL : (P + 1) * (dμ 2 j k + 1) = ((P + 1) * dμ 2 j k + P) + 1 := by
    rw [Nat.mul_succ]; omega
  have hre := esumA_reindex hcm (sdf P) (sdf_mul_prime hp) s (dμ 2 j k + 1)
  rw [hL] at hre
  have hfin : Eqv (dsum (wza a (sdf P) s) ((P + 1) * dμ 2 j k + P))
      (dsum (wza a (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * dμ 2 j k + P) +
        lchT a s P * dsum (wza a (sdf P) s) (dμ 2 j k)) :=
    eqv_trans (dsum_esum _ _) (eqv_trans hre (add_respects (eqv_symm (dsum_esum _ _))
      (mul_respects (eqv_refl _) (eqv_symm (dsum_esum _ _)))))
  have hNL : dμ 2 j k ≤ (P + 1) * dμ 2 j k + P :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos P)) (Nat.le_add_right _ _)
  have e1 := Za_spec ha (sdf P) hs k _ hNL
  have e2 := Za_spec ha (fun n => sdf P n && !decide ((P + 1) ∣ n)) hs k _ hNL
  have e3 := Za_spec ha (sdf P) hs k _ (Nat.le_refl _)
  have hc := lchT_le2 ha hs P
  generalize dsum (wza a (sdf P) s) ((P + 1) * dμ 2 j k + P) = SF at e1 hfin
  generalize dsum (wza a (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * dμ 2 j k + P) = SG
    at e2 hfin
  generalize dsum (wza a (sdf P) s) (dμ 2 j k) = SFN at e3 hfin
  generalize Za ha (sdf P) hs = Z at e1 e3 ⊢
  generalize Za ha (fun n => sdf P n && !decide ((P + 1) ∣ n)) hs = Zp at e2 ⊢
  generalize lchT a s P = c at hc hfin ⊢
  have h0 : R.Le (norm ((SG + c * SFN) + -SF)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm hfin) (eqv_refl _))
      (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects (sieve_alg Zp Z c SG SF SFN)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e2) e1))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hc) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) e3))))) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.mul (.const (mq 2)) (.const (invSucc k + invSucc k))))
    (.const 0)) (e2 := .add (.const 0) (.const (ofInt ((8 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring

/-! ## The Euler product -/

/-- `Π_{p ≤ P prime} (1 − a(p) p^{−s})` (`a(p)` is `a (p − 1)` in the shifted index). -/
def eulerA (a : Nat → Cx) (s : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | P + 1 => cond (isPrimeB (P + 1)) (eulerA a s P * (ofR (R.ofQ 1) + -lchT a s P)) (eulerA a s P)

/-- **`Π_{p ≤ P}(1 − a(p)p^{−s}) · L(s, a) = Σ_{n : no divisor in [2, P]} a(n) n^{−s}`.** -/
theorem lch_euler_sieve {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a)
    {j : Nat} {s : Cx} (hs : ZHalf j s) : ∀ P, Eqv (eulerA a s P * lchD ha hs) (Za ha (sdf P) hs)
  | 0 => eqv_trans (one_mul_eqv _) (Za_zero ha hs)
  | P + 1 => by
    change Eqv (cond (isPrimeB (P + 1)) (eulerA a s P * (ofR (R.ofQ 1) + -lchT a s P)) (eulerA a s P) *
      lchD ha hs) _
    cases h : isPrimeB (P + 1) with
    | false =>
      exact eqv_trans (lch_euler_sieve ha hcm hs P) (Za_congr ha (fun n => (sdf_succ_comp h n).symm) hs)
    | true =>
      exact eqv_trans (eul_step_alg _ _ _) (eqv_trans (add_respects (lch_euler_sieve ha hcm hs P)
        (neg_respects (mul_respects (eqv_refl _) (lch_euler_sieve ha hcm hs P)))) (eqv_trans
          (eqv_symm (ZaSieve ha hcm h hs)) (Za_congr ha (fun n => (sdf_succ_prime h n).symm) hs)))

theorem lch_sum_small (a : Nat → Cx) (s : Cx) (Q : Nat) : ∀ m, m ≤ Q →
    Eqv (dsum (wza a (sdf (Q + 1)) s) m) (lchT a s 0)
  | 0, _ => by
    change Eqv (wza a (sdf (Q + 1)) s 0) _; rw [wza_true (sdf_one _)]; exact eqv_refl _
  | m + 1, hm => by
    change Eqv (dsum (wza a (sdf (Q + 1)) s) m + wza a (sdf (Q + 1)) s (m + 1)) _
    rw [wza_false (sdf_small (by omega) (by omega))]
    exact eqv_trans (add_respects (lch_sum_small a s Q m (by omega)) (eqv_refl _))
      (eqv_symm (add_zero' _))

/-- **The Euler product with a rate**: for completely multiplicative `a` with `a 0 = 1`, `‖a n‖ ≤ 1`,
  on `Re s ≥ 1 + 1/(j+1)`: `‖Π_{p ≤ M+1}(1 − a(p)p^{−s}) · L(s, a) − 1‖ ≤ 2(j+1)(M+1)^{−1/(j+1)}`. -/
theorem lch_euler {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a)
    (h0 : Eqv (a 0) (ofR (R.ofQ 1))) {j : Nat} {s : Cx} (hs : ZHalf j s) (M : Nat) :
    R.Le (norm (eulerA a s (M + 1) * lchD ha hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M) := by
  refine R.le_of_eqv_of_le (norm_respects (add_respects (lch_euler_sieve ha hcm hs (M + 1)) (eqv_refl _)))
    (R.le_of_le_add_small (c := 2) fun k => ?_)
  have e := Za_spec ha (sdf (M + 1)) hs k (M + dμ 2 j k) (Nat.le_add_left _ _)
  have d := dclose (wza_bound ha (sdf (M + 1)) hs) (Nat.le_add_right M (dμ 2 j k))
  have hT0 : Eqv (lchT a s 0) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects h0 (npow_zero s)) (one_mul_eqv _)
  have hQ : R.Le (norm (dsum (wza a (sdf (M + 1)) s) M + -ofR (R.ofQ 1))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_trans (lch_sum_small a s M M
      (Nat.le_refl _)) hT0) (eqv_refl _)) (sub_self_zero _)))
  have hY := R.ofQ_mul_nonneg (ofInt_nonneg (2 * (j + 1))) (R.rpow_nonneg (R.ofQ (invSucc j)) M)
  generalize dsum (wza a (sdf (M + 1)) s) (M + dμ 2 j k) = SL at e d
  generalize dsum (wza a (sdf (M + 1)) s) M = SQ at d hQ
  generalize Za ha (sdf (M + 1)) hs = Z at e ⊢
  generalize R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M = Y at d hY ⊢
  refine R.le_of_eqv_of_le (norm_respects (rate_alg Z SL SQ)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le
      (norm_neg _) e) d)) hQ) (R.le_of_eqv ?_)))
  exact RE.eqv [Y] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.var 0)) (.const 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; iring

/-! ## `L(s, a)` apart from `0` on `Re s > 1` -/

/-- **`‖Π_{p ≤ P}(1 − a(p)p^{−s})‖ ≤ 3^P`** on `Re s > 1`. -/
theorem eulerA_bd {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j : Nat} {s : Cx}
    (hs : ZHalf j s) : ∀ P, R.Le (norm (eulerA a s P)) (R.ofQ (mq (3 ^ P)))
  | 0 => one_le_mq1
  | P + 1 => by
    have ih := eulerA_bd ha hs P
    change R.Le (norm (cond (isPrimeB (P + 1)) (eulerA a s P * (ofR (R.ofQ 1) + -lchT a s P))
      (eulerA a s P))) _
    cases isPrimeB (P + 1) with
    | false =>
      simp only [cond_false]
      exact R.le_trans ih (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.pow_le_pow_right
        (by decide) (Nat.le_succ P)))))
    | true =>
      simp only [cond_true]
      rw [show 3 ^ (P + 1) = 3 ^ P * (1 + 2) by rw [Nat.pow_succ]]
      exact bd_mul ih (bd_add one_le_mq1 (bd_neg (lchT_le2 ha hs P)))

/-- **`L(s, a)` is apart from `0` on `Re s ≥ 1 + 1/(j+1)`**: `‖L(s, a)‖ ≥ 1/(2·3^{P+1} + 2)`,
  `P = (4j+4)^{j+1}`, for completely multiplicative `a` with `a 0 = 1`, `‖a n‖ ≤ 1`. -/
theorem lch_lower {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a)
    (h0 : Eqv (a 0) (ofR (R.ofQ 1))) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc (zKe j))) (norm (lchD ha hs)) := by
  have hε := R.le_trans (lch_euler ha hcm h0 hs (zP j)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.rpow_small j (4 * j + 3) (zP j) (Nat.le_succ _)))
  have hE := eulerA_bd ha hs (zP j + 1)
  have h1 : R.Le (R.ofQ 1) (norm (eulerA a s (zP j + 1) * lchD ha hs) +
      R.ofQ (mq (2 * (j + 1))) * R.ofQ (invSucc (4 * j + 3))) :=
    R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects (back1_alg _))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv_of_le (norm_neg _) hε))))
  have h2 : R.Le (R.ofQ (invSucc 1)) (norm (eulerA a s (zP j + 1) * lchD ha hs)) := by
    generalize norm (eulerA a s (zP j + 1) * lchD ha hs) = Y at h1 ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.mul (.const (mq (2 * (j + 1)))) (.const (invSucc (4 * j +
        3))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [Y] (e1 := .add (.add (.var 0) (.mul (.const (mq (2 * (j + 1))))
      (.const (invSucc (4 * j + 3))))) (.neg (.mul (.const (mq (2 * (j + 1))))
      (.const (invSucc (4 * j + 3)))))) (e2 := .var 0) fun v => by qring
  have h3 := R.le_trans h2 (R.le_trans (norm_mul_le_of (R.le_trans hE (R.ofQ_le (ofInt_le
    (Int.ofNat_le.2 (Nat.le_succ (3 ^ (zP j + 1)))))))) (R.le_refl _))
  refine div_out1 h3 (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring

end Cx

end TDLean.Constructive
