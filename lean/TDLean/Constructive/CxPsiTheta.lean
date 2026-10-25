/-
  TDLean.Constructive.CxPsiTheta -- **W377: `ψ(N) = θ(N) + E`, `0 ≤ E ≤ 2a²·2^a` for `N ≤ 4^a`**.

  Swapping the von Mangoldt sum over primes (as for `Σ_{d∣n} Λ(d) = log n`):
  * `Cx.vonM_fsum_swap`: `Σ_{d<n} Λ(d) = Σ_{p<n} [p prime]·#{k : p^{k+1} < n}·log p`;
  * `Cx.cntK_split`: `#{k : p^{k+1} < n} = [p < n] + #{k : p^{k+2} < n}`, so the `k = 0` terms give `θ`;
  * `Cx.cnt2_le`, `Cx.cnt2_big`: the higher powers number at most `2a` when `n ≤ 4^a`, and none once `p ≥ 2^a`;
  * **`Cx.psi_theta`**: `ψ(N+1) = θ(N+1) + E` with **`0 ≤ E ≤ 2a·a·2^a`** whenever `N + 2 ≤ 4^a`, i.e.
    `ψ − θ = O(√N log²N)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiDiff
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxBudgetTools

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Counting prime powers -/

/-- `#{k : p^{k+1} < n}`. -/
def cntK (p n : Nat) : Nat := nsum (fun k => ind (decide (p ^ (k + 1) < n))) n
/-- `#{k : p^{k+2} < n}`, the higher powers. -/
def cnt2 (p n : Nat) : Nat := nsum (fun k => ind (decide (p ^ (k + 2) < n))) n

theorem ind_dec_false {P : Prop} [inst : Decidable P] (h : ¬ P) : ind (decide P) = 0 := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

theorem ind_dec_true {P : Prop} [inst : Decidable P] (h : P) : ind (decide P) = 1 := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

theorem nsum_le_n {f : Nat → Nat} (h1 : ∀ i, f i ≤ 1) : ∀ n, nsum f n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    change nsum f n + f n ≤ n + 1
    have := nsum_le_n h1 n; have := h1 n; omega

theorem nsum_le_of {f : Nat → Nat} (h1 : ∀ i, f i ≤ 1) {B : Nat} (h0 : ∀ i, B ≤ i → f i = 0) (n : Nat) :
    nsum f n ≤ B := by
  cases Nat.le_total n B with
  | inl h => exact Nat.le_trans (nsum_le_n h1 n) h
  | inr h => rw [nsum_tail' h0 h]; exact nsum_le_n h1 B

/-- **`Σ_{d<n} #{k : p^{k+1} = d} = #{k : p^{k+1} < n}`.** -/
theorem cntE_sum {p : Nat} (hp : 2 ≤ p) (n : Nat) : nsum (fun d => cntE p d) n = cntK p n := by
  rw [nsum_congr (g := fun d => nsum (fun k => ind (decide (p ^ (k + 1) = d))) n)
    (fun d hd => cntE_extend hp (Nat.le_of_lt hd)) n (Nat.le_refl _)]
  rw [nsum_swap]
  unfold cntK
  refine nsum_congr (fun k _ => ?_) n (Nat.le_refl _)
  cases Nat.decLt (p ^ (k + 1)) n with
  | isTrue hlt =>
    rw [nsum_single (q := p ^ (k + 1)) n hlt (fun i _ hne => by
      exact ind_dec_false (show p ^ (k + 1) ≠ i from fun e => hne e.symm))]
    rw [ind_dec_true (inst := _) (rfl : p ^ (k + 1) = p ^ (k + 1)), ind_dec_true (inst := _) hlt]
  | isFalse hge =>
    rw [ind_dec_false (inst := _) hge]
    exact nsum_zero (fun i hi => by exact ind_dec_false (show p ^ (k + 1) ≠ i by omega)) n (Nat.le_refl _)

/-- **`#{k : p^{k+1} < n} = [p < n] + #{k : p^{k+2} < n}`.** -/
theorem cntK_split {p : Nat} (hp : 2 ≤ p) : ∀ n, cntK p n = ind (decide (p < n)) + cnt2 p n
  | 0 => rfl
  | n + 1 => by
    unfold cntK cnt2
    rw [nsum_shift]
    have e0 : (p ^ (0 + 1) < n + 1) = (p < n + 1) := by rw [Nat.zero_add, Nat.pow_one]
    have ht : nsum (fun k => ind (decide (p ^ (k + 2) < n + 1))) (n + 1) =
        nsum (fun k => ind (decide (p ^ (k + 2) < n + 1))) n :=
      nsum_tail' (fun i hi => by
        have : i + 2 < p ^ (i + 2) := pow_succ_gt hp (i + 1)
        exact ind_dec_false (show ¬ p ^ (i + 2) < n + 1 by omega)) (Nat.le_succ n)
    rw [ht]
    simp only [e0]

theorem cnt2_le {p n a : Nat} (hp : 2 ≤ p) (hn : n ≤ 2 ^ (2 * a)) : cnt2 p n ≤ 2 * a :=
  nsum_le_of (fun _ => ind_le_one _) (fun k hk => by
    have h1 : 2 ^ (k + 2) ≤ p ^ (k + 2) := Nat.pow_le_pow_left hp _
    have h2 : 2 ^ (2 * a) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ind_dec_false (show ¬ p ^ (k + 2) < n by omega)) n

theorem cnt2_big {p n a : Nat} (hp : 2 ≤ p) (hn : n ≤ 2 ^ (2 * a)) (hpa : 2 ^ a ≤ p) : cnt2 p n = 0 :=
  nsum_zero (fun k _ => by
    have h1 : p ^ 2 ≤ p ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ a * 2 ^ a ≤ p * p := Nat.mul_le_mul hpa hpa
    have e : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [Nat.two_mul, Nat.pow_add]
    have e2 : p ^ 2 = p * p := Nat.pow_two p
    exact ind_dec_false (show ¬ p ^ (k + 2) < n by omega)) n (Nat.le_refl _)

/-! ### `ψ` and `θ` as sums over primes -/

theorem vonM_zero : R.Eqv (R.vonM 0) (R.ofQ 0) := by
  show R.Eqv (R.ofQ 0 + R.ofQ (mq (lamC 0 0)) * R.lg 0) _
  have : lamC 0 0 = 0 := rfl
  rw [this]; exact R.eqv_trans (R.zero_add0 _) (R.mq_zero_mul _)

/-- **`ψ(N+1) = Σ_{d < N+2} Λ(d)`.** -/
theorem psiN_fsum : ∀ N, R.Eqv (psiN N) (R.fsum R.vonM (N + 2))
  | 0 => by
    show R.Eqv (R.vonM 1) ((R.ofQ 0 + R.vonM 0) + R.vonM 1)
    exact R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_trans (R.zero_add0 _) vonM_zero) (R.eqv_refl _))
      (R.zero_add0 _))
  | N + 1 => R.add_respects (psiN_fsum N) (R.eqv_refl _)

/-- **`θ(N) = Σ_{p ≤ N} [p prime] log p`.** -/
theorem theta_fsum : ∀ N, R.Eqv (R.theta N) (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p))) * R.lg p) (N + 1))
  | 0 => by
    show R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ (mq (ind (isPrimeB 0))) * R.lg 0)
    have : ind (isPrimeB 0) = 0 := rfl
    rw [this]; exact R.eqv_symm (R.eqv_trans (R.zero_add0 _) (R.mq_zero_mul _))
  | N + 1 => by
    show R.Eqv (R.theta N + cond (isPrimeB (N + 1)) (R.lnat N) (R.ofQ 0))
      (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p))) * R.lg p) (N + 1) +
        R.ofQ (mq (ind (isPrimeB (N + 1)))) * R.lnat N)
    refine R.add_respects (theta_fsum N) ?_
    cases isPrimeB (N + 1)
    · exact R.eqv_symm (R.mq_zero_mul _)
    · exact R.eqv_symm (R.mq_one_mul _)

/-- **`Σ_{d<n} Λ(d) = Σ_{p<n} [p prime]·#{k : p^{k+1} < n}·log p`.** -/
theorem vonM_fsum_swap (n : Nat) : R.Eqv (R.fsum R.vonM n)
    (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * cntK p n)) * R.lg p) n) := by
  have h1 : R.Eqv (R.fsum R.vonM n)
      (R.fsum (fun d => R.fsum (fun p => R.ofQ (mq (lamC p d)) * R.lg p) n) n) :=
    R.fsum_congr (fun d hd => R.eqv_symm (R.fsum_tail' (f := fun p => R.ofQ (mq (lamC p d)) * R.lg p)
      (fun p hp => by
        change R.Eqv (R.ofQ (mq (lamC p d)) * R.lg p) _
        rw [lamC_zero_of_gt (show d < p by omega)]; exact R.mq_zero_mul _) (show d + 1 ≤ n by omega)))
      _ (Nat.le_refl _)
  have h2 := R.fsum_swap (fun d p => R.ofQ (mq (lamC p d)) * R.lg p) n n
  have h3 : ∀ p, p < n → R.Eqv (R.fsum (fun d => R.ofQ (mq (lamC p d)) * R.lg p) n)
      (R.ofQ (mq (ind (isPrimeB p) * cntK p n)) * R.lg p) := fun p _ => by
    refine R.eqv_trans (R.fsum_natmul (fun d => lamC p d) (R.lg p) n) ?_
    have hN : nsum (fun d => lamC p d) n = ind (isPrimeB p) * cntK p n := by
      unfold lamC; rw [nsum_mul_left]
      cases hp : isPrimeB p with
      | false => show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
      | true => rw [cntE_sum (prime_two_le hp)]
    rw [hN]; exact R.eqv_refl _
  exact R.eqv_trans h1 (R.eqv_trans h2 (R.fsum_congr h3 _ (Nat.le_refl _)))

/-- **The higher prime powers** `E(n) = Σ_{p<n} [p prime]·#{k : p^{k+2} < n}·log p`. -/
def ppE (n : Nat) : R := R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * cnt2 p n)) * R.lg p) n

theorem ind_cnt (p n : Nat) (hpn : p < n) :
    ind (isPrimeB p) * cntK p n = ind (isPrimeB p) + ind (isPrimeB p) * cnt2 p n := by
  cases hp : isPrimeB p with
  | false => show 0 * _ = 0 + 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
  | true =>
    rw [cntK_split (prime_two_le hp), ind_dec_true (inst := _) hpn]
    show 1 * (1 + cnt2 p n) = 1 + 1 * cnt2 p n
    rw [Nat.one_mul, Nat.one_mul]

/-- **`ψ(N+1) = θ(N+1) + E(N+2)`.** -/
theorem psi_theta_eq (N : Nat) : R.Eqv (psiN N) (R.theta (N + 1) + ppE (N + 2)) := by
  refine R.eqv_trans (psiN_fsum N) (R.eqv_trans (vonM_fsum_swap (N + 2)) ?_)
  refine R.eqv_trans (R.fsum_congr (g := fun p => R.ofQ (mq (ind (isPrimeB p))) * R.lg p +
      R.ofQ (mq (ind (isPrimeB p) * cnt2 p (N + 2))) * R.lg p) (fun p hp => by
    rw [ind_cnt p (N + 2) hp]; exact R.mq_add_mul _ _ _) _ (Nat.le_refl _)) ?_
  exact R.eqv_trans (R.fsum_add _ _ _) (R.add_respects (R.eqv_symm (theta_fsum (N + 1))) (R.eqv_refl _))

theorem ppE_nonneg (n : Nat) : R.Le (R.ofQ 0) (ppE n) := R.fsum_nonneg (fun p => R.mq_lg_nonneg _ p) _

theorem ppE_term {p n a : Nat} (hn : n ≤ 2 ^ (2 * a)) :
    R.Le (R.ofQ (mq (ind (isPrimeB p) * cnt2 p n)) * R.lg p) (R.ofQ (mq (ind (decide (p < 2 ^ a)) * (2 * a))) * R.ofQ (mq a)) := by
  cases hpr : isPrimeB p with
  | false =>
    show R.Le (R.ofQ (mq (0 * cnt2 p n)) * R.lg p) _
    rw [Nat.zero_mul]
    refine R.le_trans (R.le_of_eqv (R.mq_zero_mul _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
  | true =>
    have hp := prime_two_le hpr
    cases Nat.decLt p (2 ^ a) with
    | isTrue hlt =>
      rw [ind_dec_true (inst := _) hlt]
      have hc : 1 * cnt2 p n ≤ 1 * (2 * a) := by rw [Nat.one_mul, Nat.one_mul]; exact cnt2_le hp hn
      exact rmul_le2 (mq_cast_le hc) (lnat_le_pow2 (show p - 1 + 1 ≤ 2 ^ a by omega)) (R.ofQ_le (ofInt_nonneg _))
        (R.lg_nonneg p)
    | isFalse hge =>
      rw [ind_dec_false (inst := _) hge]
      have hz : 1 * cnt2 p n = 0 := by rw [cnt2_big hp hn (by omega)]
      show R.Le (R.ofQ (mq (1 * cnt2 p n)) * R.lg p) (R.ofQ (mq (0 * (2 * a))) * R.ofQ (mq a))
      rw [hz, Nat.zero_mul]
      exact R.le_trans (R.le_of_eqv (R.mq_zero_mul _)) (R.le_of_eqv (R.eqv_symm (R.mq_zero_mul _)))

/-- **`0 ≤ E(n) ≤ 2a·a·2^a`** for `n ≤ 4^a`. -/
theorem ppE_le {n a : Nat} (hn : n ≤ 2 ^ (2 * a)) : R.Le (ppE n) (R.ofQ (mq (2 ^ a * (2 * a) * a))) := by
  refine R.le_trans (R.fsum_le (fun p => ppE_term (p := p) hn) n) ?_
  refine R.le_trans (R.le_of_eqv (R.fsum_natmul (fun p => ind (decide (p < 2 ^ a)) * (2 * a)) _ n)) ?_
  have hs : nsum (fun p => ind (decide (p < 2 ^ a)) * (2 * a)) n ≤ 2 ^ a * (2 * a) := by
    have e : nsum (fun p => ind (decide (p < 2 ^ a)) * (2 * a)) n = (2 * a) * nsum (fun p => ind (decide (p < 2 ^ a))) n := by
      rw [← nsum_mul_left]; exact nsum_congr (fun i _ => Nat.mul_comm _ _) n (Nat.le_refl _)
    rw [e, Nat.mul_comm (2 ^ a)]
    exact Nat.mul_le_mul_left _ (nsum_le_of (fun _ => ind_le_one _) (fun i hi => by
      exact ind_dec_false (show ¬ i < 2 ^ a by omega)) n)
  refine R.le_trans (R.mul_le_mul_nonneg (mq_cast_le hs) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact R.eqv_symm (mq_mul_eqv _ _)

/-- **`ψ(N+1) = θ(N+1) + E` with `0 ≤ E ≤ 2a·a·2^a`** whenever `N + 2 ≤ 4^a`. -/
theorem psi_theta {N a : Nat} (hN : N + 2 ≤ 2 ^ (2 * a)) :
    R.Le (R.theta (N + 1)) (psiN N) ∧
      R.Le (psiN N) (R.theta (N + 1) + R.ofQ (mq (2 ^ a * (2 * a) * a))) := by
  have e := psi_theta_eq N
  refine ⟨R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _)))
    (R.add_le_add (R.le_refl _) (ppE_nonneg _))) (R.eqv_symm e), ?_⟩
  exact R.le_of_eqv_of_le e (R.add_le_add (R.le_refl _) (ppE_le hN))

end Cx

end TDLean.Constructive
