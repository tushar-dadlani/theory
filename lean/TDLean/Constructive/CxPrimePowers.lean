/-
  TDLean.Constructive.CxPrimePowers -- `L = Φ + P₂`: the Dirichlet series of `Λ` splits into the
  primes and the higher prime powers, and `P₂ = R`.

  * **`Λ(p) = log p`** for a prime `p` (`R.vonM_prime`): in `Λ(p) = Σ_q log q · #{k : q^{k+1} = p}`
    only `q = p`, `k = 0` survives (`lamC_self`, `lamC_other`).
  * **`Λ₂(n) = Λ(n) − [n prime] log n`** (`R.p2c`), with `0 ≤ Λ₂(n) ≤ log n` and `Λ₂(p) = 0`
    (`R.p2c_nonneg`, `R.p2c_le`, `R.p2c_prime`); **`P₂(s) = Σ Λ₂(n) n^{−s}`** (`Cx.P2`).
  * **`L = Φ + P₂`** termwise (`Cx.L_split`), linking path B to `Φ = Σ_p log p p^{−s}` directly,
    and with `G = L` and `G = Φ + R`: **`P₂ = R`** (`Cx.P2_eq_R`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPathsAgree

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## `Λ(p) = log p` -/

theorem lamC_other {p q : Nat} (hp : isPrimeB p = true) (hne : q ≠ p) : lamC q p = 0 := by
  unfold lamC
  cases hq : isPrimeB q with
  | false => exact Nat.zero_mul _
  | true =>
    change 1 * cntE q p = 0
    rw [Nat.one_mul]
    exact nsum_zero (fun k _ => by
      rw [decide_eq_false (fun h : q ^ (k + 1) = p => hne (prime_eq_of_dvd hq hp
        (h ▸ ⟨q ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩)))]; rfl) p (Nat.le_refl _)

theorem lamC_self {p : Nat} (hp : isPrimeB p = true) : lamC p p = 1 := by
  have hp2 := prime_two_le hp
  unfold lamC cntE
  rw [hp]
  change 1 * nsum (fun k => ind (decide (p ^ (k + 1) = p))) p = 1
  rw [Nat.one_mul, nsum_single (q := 0) p (by omega) (fun k _ hk => by
    rw [decide_eq_false (fun h : p ^ (k + 1) = p => by
      have h1 : p ≤ p ^ k := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact le_pow_succ hp2 k'
      have h2 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
      rw [Nat.pow_succ] at h
      omega)]; rfl)]
  rw [decide_eq_true (Nat.pow_one p)]; rfl

/-- **`Λ(p) = log p`** for a prime `p`. -/
theorem R.vonM_prime {p : Nat} (hp : isPrimeB p = true) : R.Eqv (R.vonM p) (R.lg p) := by
  unfold R.vonM
  refine R.eqv_trans (R.fsum_single (q := p) (p + 1) (Nat.lt_succ_self p) (fun q _ hne => by
    rw [lamC_other hp hne]; exact R.mq_zero_mul _)) ?_
  change R.Eqv (R.ofQ (mq (lamC p p)) * R.lg p) _
  rw [lamC_self hp]; exact R.mq_one_mul _

/-! ## The prime-power part `Λ₂` -/

/-- **`Λ₂(m+1) = Λ(m+1) − [m+1 prime] log (m+1)`**. -/
def R.p2c (m : Nat) : R :=
  R.vonM (m + 1) + -(cond (isPrimeB (m + 1)) (R.lnat m) (R.ofQ 0))

theorem R.p2c_prime {m : Nat} (h : isPrimeB (m + 1) = true) : R.Eqv (R.p2c m) (R.ofQ 0) := by
  unfold R.p2c; rw [h]
  exact R.eqv_trans (R.add_respects (R.vonM_prime h) (R.eqv_refl _)) (R.sub_self_eqv _)

theorem R.p2c_comp {m : Nat} (h : isPrimeB (m + 1) = false) : R.Eqv (R.p2c m) (R.vonM (m + 1)) := by
  unfold R.p2c; rw [h]
  exact RE.eqv [R.vonM (m + 1)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    fun v => by qringc

theorem R.p2c_nonneg (m : Nat) : R.Le (R.ofQ 0) (R.p2c m) := by
  cases h : isPrimeB (m + 1) with
  | true => exact R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.p2c_prime h))
  | false => exact R.le_of_le_of_eqv (R.vonM_nonneg _) (R.eqv_symm (R.p2c_comp h))

theorem R.p2c_le (m : Nat) : R.Le (R.p2c m) (R.lnat m) := by
  cases h : isPrimeB (m + 1) with
  | true => exact R.le_of_eqv_of_le (R.p2c_prime h) (R.lnat_nonneg m)
  | false => exact R.le_of_eqv_of_le (R.p2c_comp h) (R.vonM_le (n := m + 1) (by omega))

namespace Cx

/-- The term `Λ₂(m+1) (m+1)^{−s}`. -/
def p2T (s : Cx) (m : Nat) : Cx := ofR (R.p2c m) * npow s m

theorem p2T_le (s : Cx) (m : Nat) : R.Le (norm (p2T s m)) (norm (gterm s m)) := by
  have h : R.Le (R.abs (R.p2c m)) (R.abs (R.lnat m)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.p2c_nonneg m)) (R.le_trans (R.p2c_le m)
      (R.le_abs_self' _))
  exact R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg h
    (norm_nonneg _)) (R.eqv_trans (R.eqv_symm (norm_ofR_mul _ _)) (R.eqv_symm (norm_neg _))))

theorem p2T_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (p2T s) (2 * (8 * j + 8)) (2 * j + 1) :=
  fun m => R.le_trans (p2T_le s m) (gterm_bound hs m)

/-- **`P₂(s) = Σ Λ₂(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def P2 (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (p2T s) (2 * (8 * j + 8)) (2 * j + 1) (p2T_bound hs)).lim

theorem wl_cond (χ : Nat → Bool) (s : Cx) (m : Nat) :
    Eqv (wl χ s m) (ofR (cond (χ (m + 1)) (R.lnat m) (R.ofQ 0)) * npow s m) := by
  unfold wl
  cases χ (m + 1) with
  | false => exact eqv_symm (zero_mul_eqv _)
  | true => exact eqv_refl _

theorem lamT_split (s : Cx) (m : Nat) : Eqv (lamT s m) (wl isPrimeB s m + p2T s m) := by
  refine eqv_trans ?_ (add_respects (eqv_symm (wl_cond isPrimeB s m)) (eqv_refl _))
  unfold lamT p2T R.p2c
  generalize cond (isPrimeB (m + 1)) (R.lnat m) (R.ofQ 0) = a
  refine eqv_trans (mul_respects (ofR_respects (RE.eqv [R.vonM (m + 1), a] (e1 := .var 0)
    (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (eqv_refl _))
    (ofR_add_mul _ _ _)

theorem dsum_lsplit (s : Cx) : ∀ N,
    Eqv (dsum (lamT s) N) (dsum (wl isPrimeB s) N + dsum (p2T s) N)
  | 0 => lamT_split s 0
  | N + 1 => eqv_trans (add_respects (dsum_lsplit s N) (lamT_split s (N + 1))) (r4_alg _ _ _ _)

/-- **`L = Φ + P₂`**: `Σ Λ(n) n^{−s} = Σ_p log p p^{−s} + Σ Λ₂(n) n^{−s}`. -/
theorem L_split {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (Lam j s hs) (Phi j s hs + P2 j s hs) :=
  CauchySeq.lim_add _ _ _ (dsum_lsplit s)

/-- **`P₂ = R`**: the prime-power part of `L` is path A's `Σ_p log p p^{−2s}/(1 − p^{−s})`. -/
theorem P2_eq_R {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (P2 j s hs) (Rs j s hs) :=
  eqv_trans (eqv_symm (addsub_alg _ _)) (eqv_trans (add_respects (eqv_trans (eqv_symm (L_split hs))
    (eqv_symm (Phi_R_eq_L hs))) (eqv_refl _)) (addsub_alg _ _))

end Cx

end TDLean.Constructive
