/-
  TDLean.Constructive.CxD4Exp -- expanding `Σ_{n ≤ N} χ₄(n) log n / n` over prime powers.

  * **Multiples** (`Cx.d4mult`): `Σ_{n ≤ N, q ∣ n} χ₄(n)/n = (χ₄(q)/q)·T(⌊N/q⌋)`, from complete
    multiplicativity and `⌊(N+1)/q⌋ = ⌊N/q⌋ + [q ∣ N+1]` (`Cx.mrtSuccDiv`).
  * **Expansion** (`Cx.d4expand`): with `log n = Σ_p v_p(n) log p` and `v_p(n) = Σ_k [p^{k+1} ∣ n]`,
    `Σ_{n ≤ N} χ₄(n) log n / n = Σ_{p ≤ N} Σ_{k < N} [p prime] log p · χ₄(p^{k+1})/p^{k+1} · T(⌊N/p^{k+1}⌋)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxD4Chi
import TDLean.Constructive.CxLambdaSeries

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "d4q" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))

/-! ## Multiples -/

/-- `1/((c+1)(m+1)) = 1/(c+1) · 1/(m+1)` with characters attached. -/
theorem d4qmul (a b : Int) (c m : Nat) :
    Q.Eqv (mq 1 * (ofInt (a * b) * invSucc (c * m + c + m))) (ofInt a * invSucc c * (ofInt b * invSucc m)) := by
  unfold Q.Eqv
  simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  iring

/-- **Multiples**: `Σ_{n < N, q ∣ n+1} χ₄(n+1)/(n+1) = (χ₄(q)/q)·T(⌊N/q⌋)`. -/
theorem d4mult (c : Nat) : ∀ N, R.Eqv (R.fsum (fun n => R.ofQ (mq (ind (decide (c + 1 ∣ n + 1))) * d4t n)) N)
    (R.ofQ (ofInt (d4c (c + 1)) * invSucc c) * d4T (N / (c + 1)))
  | 0 => by
    rw [Nat.zero_div]
    exact RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (ofInt (d4c (c + 1)) * invSucc c)) (.const 0)) fun v => by d4q
  | N + 1 => by
    have ih := d4mult c N
    have hs := mrtSuccDiv (m := c + 1) (by omega) N
    show R.Eqv (R.fsum (fun n => R.ofQ (mq (ind (decide (c + 1 ∣ n + 1))) * d4t n)) N +
      R.ofQ (mq (ind (decide (c + 1 ∣ N + 1))) * d4t N)) _
    by_cases h : c + 1 ∣ N + 1
    · rw [decide_eq_true h] at hs ⊢
      obtain ⟨k, hk⟩ := h
      have hk' : (N + 1) / (c + 1) = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
      have hm : k = N / (c + 1) + 1 := by rw [← hk']; exact hs
      rw [hs]
      show R.Eqv _ (R.ofQ (ofInt (d4c (c + 1)) * invSucc c) * (d4T (N / (c + 1)) + R.ofQ (d4t (N / (c + 1)))))
      generalize N / (c + 1) = m at ih hm
      subst hm
      have hN : N = c * m + c + m := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hk; omega
      subst hN
      have hd : d4t (c * m + c + m) = ofInt (d4c (c + 1) * d4c (m + 1)) * invSucc (c * m + c + m) := by
        unfold d4t; rw [← d4c_mul]
        rw [show (c + 1) * (m + 1) = c * m + c + m + 1 by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega]
      have hq := d4qmul (d4c (c + 1)) (d4c (m + 1)) c m
      rw [show ind true = 1 from rfl, hd]
      refine R.eqv_trans (R.add_respects ih (R.ofQ_eqv hq)) ?_
      generalize d4T m = T
      exact RE.eqv [T] (e1 := .add (.mul (.const (ofInt (d4c (c + 1)) * invSucc c)) (.var 0))
          (.const (ofInt (d4c (c + 1)) * invSucc c * (ofInt (d4c (m + 1)) * invSucc m))))
        (e2 := .mul (.const (ofInt (d4c (c + 1)) * invSucc c)) (.add (.var 0) (.const (ofInt (d4c (m + 1)) * invSucc m))))
        fun v => by d4q
    · rw [decide_eq_false h] at hs ⊢
      rw [show ind false = 0 from rfl] at hs ⊢
      rw [hs, Nat.add_zero]
      refine R.eqv_trans (R.add_respects ih (R.eqv_refl _)) ?_
      generalize R.ofQ (ofInt (d4c (c + 1)) * invSucc c) * d4T (N / (c + 1)) = X
      exact RE.eqv [X] (e1 := .add (.var 0) (.const (mq 0 * d4t N))) (e2 := .var 0) fun v => by d4q

/-! ## The expansion over prime powers -/

/-- The `(p, k)` term: `[p prime] log p · χ₄(p^{k+1})/p^{k+1} · T(⌊N/p^{k+1}⌋)`. -/
def d4E (p k N : Nat) : R :=
  R.ofQ (mq (ind (isPrimeB p))) * R.lg p * (R.ofQ (ofInt (d4c (p ^ (k + 1))) * invSucc (p ^ (k + 1) - 1)) * d4T (N / p ^ (k + 1)))

/-- The `(n, p, k)` term before summing over `n`. -/
def d4F (n p k : Nat) : R :=
  R.ofQ (mq (ind (isPrimeB p) * ind (decide (p ^ (k + 1) ∣ n + 1)))) * (R.ofQ (d4t n) * R.lg p)

theorem d4vp (N n p : Nat) (hn : n < N) :
    ind (isPrimeB p) * TDLean.Constructive.vp p (n + 1) = nsum (fun k => ind (isPrimeB p) * ind (decide (p ^ (k + 1) ∣ n + 1))) N := by
  rw [nsum_mul_left]
  cases hp : isPrimeB p with
  | false => show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
  | true => rw [vp_extend (prime_two_le hp) (by omega) (by omega)]

/-- Step A: one `n`. -/
theorem d4stepA (N n : Nat) (hn : n < N) :
    R.Eqv (R.ofQ (d4t n) * R.lnat n) (R.fsum (fun p => R.fsum (fun k => d4F n p k) N) (N + 1)) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (mrtLgVsum N n hn)) ?_
  refine R.eqv_trans (R.fsum_smul _ _ _) (R.fsum_congr (n := N + 1) (fun p _ => ?_) (N + 1) (Nat.le_refl _))
  show R.Eqv (R.ofQ (d4t n) * (R.ofQ (mq (ind (isPrimeB p) * TDLean.Constructive.vp p (n + 1))) * R.lg p)) _
  rw [d4vp N n p hn]
  refine R.eqv_trans ?_ (R.eqv_symm (R.fsum_natmul (fun k => ind (isPrimeB p) * ind (decide (p ^ (k + 1) ∣ n + 1)))
    (R.ofQ (d4t n) * R.lg p) N))
  generalize nsum (fun k => ind (isPrimeB p) * ind (decide (p ^ (k + 1) ∣ n + 1))) N = S
  exact RE.eqv [R.lg p] (e1 := .mul (.const (d4t n)) (.mul (.const (mq S)) (.var 0)))
    (e2 := .mul (.const (mq S)) (.mul (.const (d4t n)) (.var 0))) fun v => by d4q

/-- Step C: one `(p, k)`. -/
theorem d4stepC (N p k : Nat) : R.Eqv (R.fsum (fun n => d4F n p k) N) (d4E p k N) := by
  have h1 : R.Eqv (R.fsum (fun n => d4F n p k) N)
      (R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.fsum (fun n => R.ofQ (mq (ind (decide (p ^ (k + 1) ∣ n + 1))) * d4t n)) N) :=
    R.eqv_trans (R.fsum_congr (n := N) (fun n _ => RE.eqv [R.lg p]
      (e1 := .mul (.const (mq (ind (isPrimeB p) * ind (decide (p ^ (k + 1) ∣ n + 1))))) (.mul (.const (d4t n)) (.var 0)))
      (e2 := .mul (.mul (.const (mq (ind (isPrimeB p)))) (.var 0)) (.const (mq (ind (decide (p ^ (k + 1) ∣ n + 1))) * d4t n)))
      fun v => by d4q) N (Nat.le_refl _)) (R.eqv_symm (R.fsum_smul _ _ _))
  refine R.eqv_trans h1 ?_
  unfold d4E
  cases hp : isPrimeB p with
  | false =>
    generalize R.fsum (fun n => R.ofQ (mq (ind (decide (p ^ (k + 1) ∣ n + 1))) * d4t n)) N = X
    generalize R.ofQ (ofInt (d4c (p ^ (k + 1))) * invSucc (p ^ (k + 1) - 1)) * d4T (N / p ^ (k + 1)) = Y
    exact RE.eqv [R.lg p, X, Y] (e1 := .mul (.mul (.const (mq (ind false))) (.var 0)) (.var 1))
      (e2 := .mul (.mul (.const (mq (ind false))) (.var 0)) (.var 2)) fun v => by
        simp only [show ind false = 0 from rfl]; d4q
  | true =>
    have h2 := prime_two_le hp
    have hpos : 1 ≤ p ^ (k + 1) := Nat.pow_pos (by omega)
    have hm := d4mult (p ^ (k + 1) - 1) N
    rw [show p ^ (k + 1) - 1 + 1 = p ^ (k + 1) by omega] at hm
    exact R.mul_respects (R.eqv_refl _) hm

/-- **The expansion**: `Σ_{n ≤ N} χ₄(n) log n/n = Σ_{p ≤ N} Σ_{k < N} [p prime] log p · χ₄(p^{k+1})/p^{k+1} · T(⌊N/p^{k+1}⌋)`. -/
theorem d4expand (N : Nat) : R.Eqv (d4L N) (R.fsum (fun p => R.fsum (fun k => d4E p k N) N) (N + 1)) := by
  refine R.eqv_trans (R.fsum_congr (n := N) (fun n hn => d4stepA N n hn) N (Nat.le_refl _)) ?_
  refine R.eqv_trans (R.fsum_swap (fun n p => R.fsum (fun k => d4F n p k) N) (N + 1) N) ?_
  refine R.fsum_congr (n := N + 1) (fun p _ => ?_) (N + 1) (Nat.le_refl _)
  refine R.eqv_trans (R.fsum_swap (fun n k => d4F n p k) N N) ?_
  exact R.fsum_congr (n := N) (fun k _ => d4stepC N p k) N (Nat.le_refl _)

end Cx

end TDLean.Constructive
