/-
  TDLean.Constructive.CxD4Main -- **Dirichlet's theorem for `q = 4`, with a count.**

  From the expansion `Σ_{n ≤ N} χ₄(n) log n / n = Σ_{p, k} [p prime] log p · χ₄(p^{k+1})/p^{k+1} ·
  T(⌊N/p^{k+1}⌋)` (`Cx.d4expand`):
  * the prime powers `k ≥ 1` contribute at most `Σ_p log p/(p(p−1)) ≤ 3` (`Cx.d4err`), since
    `|χ₄ · T| ≤ 1` and `Σ_{k ≥ 1} p^{−k−1} ≤ 1/(p(p−1))`;
  * the left side is in `[−1, 1]` (`Cx.d4L_bounds`), so the prime part `Main = Σ_p χ₄(p) log p/p · T(⌊N/p⌋)`
    is in `[−4, 4]`;
  * `2/3 ≤ T ≤ 1` (`Cx.d4T_bounds`) gives `(2/3)·S₁ − S₃ ≤ Main ≤ S₁ − (2/3)·S₃` for the class sums
    `S_r = Σ_{p ≤ N, p ≡ r (4)} log p / p`;
  * with Mertens (`Cx.mertens1`), `S₁ + S₃ ≥ log N − 5`, hence **`S_r ≥ log N / 4 − 5`** for `r = 1, 3`
    (`Cx.d4dirichlet`).

  No limit `L(1, χ₄)` and no complex analysis: only `T(M) ≥ 2/3`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxD4Exp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "d4q" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))

local macro "d4d" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; decide))

/-! ## One term: `|χ · x · T| ≤ x` -/

theorem d4T01 (M : Nat) : R.Le (R.ofQ 0) (d4T M) ∧ R.Le (d4T M) (R.ofQ 1) := by
  cases M with
  | zero => exact ⟨R.le_refl _, R.ofQ_le (by unfold Q.Le; decide)⟩
  | succ M =>
    obtain ⟨h1, h2⟩ := d4T_bounds (M := M + 1) (by omega)
    exact ⟨R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h1, h2⟩

theorem d4term_bd {c : Int} (hc : -1 ≤ c ∧ c ≤ 1) {x : Q} (hx : Q.Le 0 x) {T : R} (h0 : R.Le (R.ofQ 0) T)
    (h1 : R.Le T (R.ofQ 1)) : R.Le (-R.ofQ x) (R.ofQ (ofInt c * x) * T) ∧ R.Le (R.ofQ (ofInt c * x) * T) (R.ofQ x) := by
  have hX : R.Le (R.ofQ 0) (R.ofQ x) := R.ofQ_le hx
  have hxT : R.Le (R.ofQ x * T) (R.ofQ x) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' hX h1) (RE.eqv [] (e1 := .mul (.const x) (.const 1)) (e2 := .const x) fun v => by d4q)
  have hxT0 : R.Le (R.ofQ 0) (R.ofQ x * T) := R.mul_nonneg hX h0
  have hnx : R.Le (-R.ofQ x) (R.ofQ 0) :=
    R.le_of_le_of_eqv (R.neg_le_neg hX) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by d4d)
  have hc' : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hc' with h | h | h <;> subst h
  · have e : R.Eqv (R.ofQ (ofInt (-1) * x) * T) (-(R.ofQ x * T)) :=
      RE.eqv [T] (e1 := .mul (.const (ofInt (-1) * x)) (.var 0)) (e2 := .neg (.mul (.const x) (.var 0))) fun v => by d4q
    refine ⟨R.le_of_le_of_eqv (R.neg_le_neg hxT) (R.eqv_symm e), R.le_of_eqv_of_le e (R.le_trans ?_ hX)⟩
    exact R.le_of_le_of_eqv (R.neg_le_neg hxT0) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by d4d)
  · have e : R.Eqv (R.ofQ (ofInt 0 * x) * T) (R.ofQ 0) :=
      RE.eqv [T] (e1 := .mul (.const (ofInt 0 * x)) (.var 0)) (e2 := .const 0) fun v => by d4q
    exact ⟨R.le_trans hnx (R.le_of_eqv (R.eqv_symm e)), R.le_of_eqv_of_le e hX⟩
  · have e : R.Eqv (R.ofQ (ofInt 1 * x) * T) (R.ofQ x * T) :=
      RE.eqv [T] (e1 := .mul (.const (ofInt 1 * x)) (.var 0)) (e2 := .mul (.const x) (.var 0)) fun v => by d4q
    exact ⟨R.le_trans hnx (R.le_trans hxT0 (R.le_of_eqv (R.eqv_symm e))), R.le_of_eqv_of_le e hxT⟩

/-! ## The geometric tail -/

/-- `1/q` for `q ≥ 1` written as `invSucc (q − 1)`. -/
theorem d4inv_pos (q : Nat) : Q.Le 0 (invSucc (q - 1)) := invSucc_nonneg _

/-- `Σ_{k < K} 1/p^{k+2} + 1/(p^{K+1}(p−1)) = 1/(p(p−1))` for `p = P + 2`. -/
theorem d4geo (P : Nat) : ∀ K,
    R.Eqv (R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K + R.ofQ (invSucc ((P + 2) ^ (K + 1) * (P + 1) - 1)))
      (R.ofQ (mrtE (P + 2)))
  | 0 => by
    show R.Eqv (R.ofQ 0 + R.ofQ (invSucc ((P + 2) ^ (0 + 1) * (P + 1) - 1))) (R.ofQ (invSucc (P + 1) * invSucc P))
    rw [show (P + 2) ^ (0 + 1) * (P + 1) - 1 = P * P + P + P + P + 1 by
      rw [Nat.pow_one]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_two, Nat.two_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega]
    exact RE.eqv [] (e1 := .add (.const 0) (.const (invSucc (P * P + P + P + P + 1)))) (e2 := .const (invSucc (P + 1) * invSucc P))
      fun v => by d4q
  | K + 1 => by
    have ih := d4geo P K
    show R.Eqv ((R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K + R.ofQ (invSucc ((P + 2) ^ (K + 1 + 1) - 1))) +
      R.ofQ (invSucc ((P + 2) ^ (K + 1 + 1) * (P + 1) - 1))) _
    refine R.eqv_trans ?_ ih
    have hX : 1 ≤ (P + 2) ^ (K + 1) := Nat.pow_pos (by omega)
    rw [Nat.pow_succ (P + 2) (K + 1)]
    generalize (P + 2) ^ (K + 1) = X at hX
    generalize R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K = S
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    rw [show (Y + 1) * (P + 2) - 1 = Y * P + Y + Y + P + 1 by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_two, Nat.two_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega,
      show (Y + 1) * (P + 2) * (P + 1) - 1 = Y * P * P + Y * P + Y * P + Y * P + Y + Y + P * P + P + P + P + 1 by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_two, Nat.two_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega,
      show (Y + 1) * (P + 1) - 1 = Y * P + Y + P by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_two, Nat.two_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]; omega]
    exact RE.eqv [S] (e1 := .add (.add (.var 0) (.const (invSucc (Y * P + Y + Y + P + 1))))
        (.const (invSucc (Y * P * P + Y * P + Y * P + Y * P + Y + Y + P * P + P + P + P + 1))))
      (e2 := .add (.var 0) (.const (invSucc (Y * P + Y + P)))) fun v => by d4q

theorem d4geo_le (P K : Nat) :
    R.Le (R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K) (R.ofQ (mrtE (P + 2))) :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by d4q)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg _)))) (d4geo P K)

/-! ## The prime powers `k ≥ 1` -/

theorem d4w_nn (p : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq (ind (isPrimeB p))) * R.lg p) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lg_nonneg _)

/-- `[p prime] log p · Σ_{k < K} 1/p^{k+2} ≤ log p/(p(p−1))`. -/
theorem d4wgeo (p K : Nat) :
    R.Le (R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.fsum (fun k => R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) K)
      (R.ofQ (mrtE p) * R.lg p) := by
  cases hp : isPrimeB p with
  | false =>
    refine R.le_of_eqv_of_le (RE.eqv [R.lg p, R.fsum (fun k => R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) K]
      (e1 := .mul (.mul (.const (mq (ind false))) (.var 0)) (.var 1)) (e2 := .const 0) fun v => by
        simp only [show ind false = 0 from rfl]; d4q) ?_
    exact R.mul_nonneg (R.ofQ_le (mrtE_nn p)) (R.lg_nonneg _)
  | true =>
    have h2 := prime_two_le hp
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 2 := ⟨p - 2, by omega⟩
    have g := d4geo_le P K
    generalize R.fsum (fun k => R.ofQ (invSucc ((P + 2) ^ (k + 1 + 1) - 1))) K = G at g ⊢
    generalize R.ofQ (mrtE (P + 2)) = E at g ⊢
    have hw : R.Le (R.ofQ 0) (R.ofQ (mq (ind true)) * R.lg (P + 2)) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lg_nonneg _)
    refine R.le_of_le_of_eqv (R.mul_le_mul_left' hw g) ?_
    exact RE.eqv [R.lg (P + 2), E] (e1 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.var 1))
      (e2 := .mul (.var 1) (.var 0)) fun v => by simp only [show ind true = 1 from rfl]; d4q

/-- **The prime-power part of one `p`**: `|Σ_{k < M} E(p, k+1)| ≤ log p/(p(p−1))`. -/
theorem d4errp (p M : Nat) :
    R.Le (-(R.ofQ (mrtE p) * R.lg p)) (R.fsum (fun k => d4E p (k + 1) (M + 1)) M) ∧
      R.Le (R.fsum (fun k => d4E p (k + 1) (M + 1)) M) (R.ofQ (mrtE p) * R.lg p) := by
  have hw := d4w_nn p
  have hb : ∀ k, R.Le (-(R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1)))) (d4E p (k + 1) (M + 1)) ∧
      R.Le (d4E p (k + 1) (M + 1)) (R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) := fun k => by
    obtain ⟨t0, t1⟩ := d4T01 ((M + 1) / p ^ (k + 1 + 1))
    obtain ⟨b1, b2⟩ := d4term_bd (d4c_bd (p ^ (k + 1 + 1))) (invSucc_nonneg (p ^ (k + 1 + 1) - 1)) t0 t1
    unfold d4E
    generalize R.ofQ (mq (ind (isPrimeB p))) * R.lg p = w at hw
    refine ⟨R.le_of_eqv_of_le ?_ (R.mul_le_mul_left' hw b1), R.mul_le_mul_left' hw b2⟩
    exact RE.eqv [w] (e1 := .neg (.mul (.var 0) (.const (invSucc (p ^ (k + 1 + 1) - 1)))))
      (e2 := .mul (.var 0) (.neg (.const (invSucc (p ^ (k + 1 + 1) - 1))))) fun v => by d4q
  have hs : R.Eqv (R.fsum (fun k => R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) M)
      (R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.fsum (fun k => R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) M) :=
    R.eqv_symm (R.fsum_smul _ _ _)
  have hU := R.le_of_eqv_of_le hs (d4wgeo p M)
  refine ⟨?_, R.le_trans (R.fsum_le (fun k => (hb k).2) M) hU⟩
  have hn : R.Eqv (R.fsum (fun k => -(R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1)))) M)
      (-(R.fsum (fun k => R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) M)) :=
    R.eqv_trans (R.fsum_congr (n := M) (fun k _ => RE.eqv [R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))]
        (e1 := .neg (.var 0)) (e2 := .mul (.const (-1)) (.var 0)) fun v => by d4q) M (Nat.le_refl _))
      (R.eqv_trans (R.eqv_symm (R.fsum_smul _ _ _))
        (RE.eqv [R.fsum (fun k => R.ofQ (mq (ind (isPrimeB p))) * R.lg p * R.ofQ (invSucc (p ^ (k + 1 + 1) - 1))) M]
          (e1 := .mul (.const (-1)) (.var 0)) (e2 := .neg (.var 0)) fun v => by d4q))
  exact R.le_trans (R.neg_le_neg hU) (R.le_of_eqv_of_le (R.eqv_symm hn) (R.fsum_le (fun k => (hb k).1) M))

/-! ## The prime part split by classes -/

/-- `S_r(N) = Σ_{p ≤ N, p prime, p ≡ r (4)} log p / p`. -/
def d4S (r N : Nat) : R :=
  R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = r))) * invSucc (p - 1)) * R.lg p) (N + 1)

/-- The `k = 0` term against the class terms. -/
theorem d4main_term (N p : Nat) (hp : p < N + 1) :
    R.Le (d4E p 0 N) (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p +
        -(R.ofQ ⟨2, 3, by decide⟩ * (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p))) ∧
    R.Le (R.ofQ ⟨2, 3, by decide⟩ * (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p) +
        -(R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p)) (d4E p 0 N) := by
  unfold d4E
  rw [show p ^ (0 + 1) = p from Nat.pow_one p]
  cases hpr : isPrimeB p with
  | false =>
    simp only [show ind false = 0 from rfl, Nat.zero_mul]
    generalize R.ofQ (ofInt (d4c p) * invSucc (p - 1)) * d4T (N / p) = Y
    constructor
    · exact R.le_of_eqv (RE.eqv [R.lg p, Y] (e1 := .mul (.mul (.const (mq 0)) (.var 0)) (.var 1))
        (e2 := .add (.mul (.const (mq 0 * invSucc (p - 1))) (.var 0)) (.neg (.mul (.const ⟨2, 3, by decide⟩)
          (.mul (.const (mq 0 * invSucc (p - 1))) (.var 0))))) fun v => by d4q)
    · exact R.le_of_eqv (RE.eqv [R.lg p, Y] (e2 := .mul (.mul (.const (mq 0)) (.var 0)) (.var 1))
        (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq 0 * invSucc (p - 1))) (.var 0)))
          (.neg (.mul (.const (mq 0 * invSucc (p - 1))) (.var 0)))) fun v => by d4q)
  | true =>
    have h2 := prime_two_le hpr
    have hT := d4T_bounds (M := N / p) ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
    obtain ⟨t1, t2⟩ := hT
    have ha : R.Le (R.ofQ 0) (R.ofQ (invSucc (p - 1)) * R.lg p) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.lg_nonneg _)
    generalize d4T (N / p) = T at t1 t2
    -- `a T ≤ a` and `(2/3) a ≤ a T`
    have u1 : R.Le (R.ofQ (invSucc (p - 1)) * R.lg p * T) (R.ofQ (invSucc (p - 1)) * R.lg p) :=
      R.le_of_le_of_eqv (R.mul_le_mul_left' ha t2) (RE.eqv [R.ofQ (invSucc (p - 1)) * R.lg p]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by d4q)
    have u2 : R.Le (R.ofQ ⟨2, 3, by decide⟩ * (R.ofQ (invSucc (p - 1)) * R.lg p)) (R.ofQ (invSucc (p - 1)) * R.lg p * T) :=
      R.le_of_eqv_of_le (RE.eqv [R.ofQ (invSucc (p - 1)) * R.lg p]
        (e1 := .mul (.const ⟨2, 3, by decide⟩) (.var 0)) (e2 := .mul (.var 0) (.const ⟨2, 3, by decide⟩)) fun v => by d4q)
        (R.mul_le_mul_left' ha t1)
    have hr : p % 4 = 1 ∨ p % 4 = 3 ∨ (p % 4 ≠ 1 ∧ p % 4 ≠ 3) := by
      by_cases a1 : p % 4 = 1
      · exact Or.inl a1
      · by_cases a3 : p % 4 = 3
        · exact Or.inr (Or.inl a3)
        · exact Or.inr (Or.inr ⟨a1, a3⟩)
    have e0 : R.Eqv (R.ofQ 0) (R.ofQ 0) := R.eqv_refl _
    rcases hr with h | h | ⟨h1, h3⟩
    · have hc : d4c p = 1 := by unfold d4c; rw [if_pos h]
      rw [hc, decide_eq_true h, decide_eq_false (by omega : ¬ p % 4 = 3)]
      constructor
      · refine R.le_of_eqv_of_le (RE.eqv [R.lg p, T]
          (e1 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt 1 * invSucc (p - 1))) (.var 1)))
          (e2 := .mul (.mul (.const (invSucc (p - 1))) (.var 0)) (.var 1)) fun v => by
            simp only [show ind true = 1 from rfl]; d4q) (R.le_of_le_of_eqv u1 ?_)
        exact RE.eqv [R.lg p] (e1 := .mul (.const (invSucc (p - 1))) (.var 0))
          (e2 := .add (.mul (.const (mq (ind true * ind true) * invSucc (p - 1))) (.var 0))
            (.neg (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0)))))
          fun v => by simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q
      · refine R.le_of_eqv_of_le (RE.eqv [R.lg p]
          (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind true) * invSucc (p - 1))) (.var 0)))
            (.neg (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0))))
          (e2 := .mul (.const ⟨2, 3, by decide⟩) (.mul (.const (invSucc (p - 1))) (.var 0))) fun v => by
            simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q) (R.le_of_le_of_eqv u2 ?_)
        exact RE.eqv [R.lg p, T] (e1 := .mul (.mul (.const (invSucc (p - 1))) (.var 0)) (.var 1))
          (e2 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt 1 * invSucc (p - 1))) (.var 1)))
          fun v => by simp only [show ind true = 1 from rfl]; d4q
    · have hc : d4c p = -1 := by unfold d4c; rw [if_neg (by omega), if_pos h]
      rw [hc, decide_eq_true h, decide_eq_false (by omega : ¬ p % 4 = 1)]
      constructor
      · refine R.le_of_eqv_of_le (RE.eqv [R.lg p, T]
          (e1 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt (-1) * invSucc (p - 1))) (.var 1)))
          (e2 := .neg (.mul (.mul (.const (invSucc (p - 1))) (.var 0)) (.var 1))) fun v => by
            simp only [show ind true = 1 from rfl]; d4q) (R.le_of_le_of_eqv (R.neg_le_neg u2) ?_)
        exact RE.eqv [R.lg p] (e1 := .neg (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (invSucc (p - 1))) (.var 0))))
          (e2 := .add (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0))
            (.neg (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind true) * invSucc (p - 1))) (.var 0)))))
          fun v => by simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q
      · refine R.le_of_eqv_of_le (RE.eqv [R.lg p]
          (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0)))
            (.neg (.mul (.const (mq (ind true * ind true) * invSucc (p - 1))) (.var 0))))
          (e2 := .neg (.mul (.const (invSucc (p - 1))) (.var 0))) fun v => by
            simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q) (R.le_of_le_of_eqv (R.neg_le_neg u1) ?_)
        exact RE.eqv [R.lg p, T] (e1 := .neg (.mul (.mul (.const (invSucc (p - 1))) (.var 0)) (.var 1)))
          (e2 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt (-1) * invSucc (p - 1))) (.var 1)))
          fun v => by simp only [show ind true = 1 from rfl]; d4q
    · have hc : d4c p = 0 := by unfold d4c; rw [if_neg h1, if_neg h3]
      rw [hc, decide_eq_false h1, decide_eq_false h3]
      constructor
      · exact R.le_of_eqv (RE.eqv [R.lg p, T]
          (e1 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt 0 * invSucc (p - 1))) (.var 1)))
          (e2 := .add (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0))
            (.neg (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0)))))
          fun v => by simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q)
      · exact R.le_of_eqv (RE.eqv [R.lg p, T]
          (e2 := .mul (.mul (.const (mq (ind true))) (.var 0)) (.mul (.const (ofInt 0 * invSucc (p - 1))) (.var 1)))
          (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0)))
            (.neg (.mul (.const (mq (ind true * ind false) * invSucc (p - 1))) (.var 0))))
          fun v => by simp only [show ind true = 1 from rfl, show ind false = 0 from rfl]; d4q)

/-! ## Assembly -/

theorem d4fsum_le {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → R.Le (f i) (g i)) :
    ∀ m, m ≤ n → R.Le (R.fsum f m) (R.fsum g m)
  | 0, _ => R.le_refl _
  | m + 1, hm => R.add_le_add (d4fsum_le h m (by omega)) (h m (by omega))

theorem d4fsum_neg (f : Nat → R) : ∀ n, R.Eqv (R.fsum (fun i => -(f i)) n) (-(R.fsum f n))
  | 0 => RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by d4d
  | n + 1 => R.eqv_trans (R.add_respects (d4fsum_neg f n) (R.eqv_refl _))
      (RE.eqv [R.fsum f n, f n] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
        fun v => by d4q)

/-- `Main(N) = Σ_{p ≤ N} [p prime] χ₄(p) log p / p · T(⌊N/p⌋)`. -/
def d4Main (N : Nat) : R := R.fsum (fun p => d4E p 0 N) (N + 1)

/-- **`−4 ≤ Main(N) ≤ 4`** for `N ≥ 1`. -/
theorem d4Main_bounds (M : Nat) : R.Le (-R.ofQ (mq 4)) (d4Main (M + 1)) ∧ R.Le (d4Main (M + 1)) (R.ofQ (mq 4)) := by
  have hx := d4expand (M + 1)
  have hs : R.Eqv (R.fsum (fun p => R.fsum (fun k => d4E p k (M + 1)) (M + 1)) (M + 1 + 1))
      (d4Main (M + 1) + R.fsum (fun p => R.fsum (fun k => d4E p (k + 1) (M + 1)) M) (M + 1 + 1)) :=
    R.eqv_trans (R.fsum_congr (n := M + 1 + 1) (fun p _ => R.fsum_shift (fun k => d4E p k (M + 1)) M) _ (Nat.le_refl _))
      (R.fsum_add _ _ _)
  have hE := R.eqv_trans hx hs
  have eU : R.Le (R.fsum (fun p => R.fsum (fun k => d4E p (k + 1) (M + 1)) M) (M + 1 + 1)) (mrtTail (M + 1)) :=
    R.fsum_le (fun p => (d4errp p M).2) _
  have eL : R.Le (-(mrtTail (M + 1))) (R.fsum (fun p => R.fsum (fun k => d4E p (k + 1) (M + 1)) M) (M + 1 + 1)) :=
    R.le_of_eqv_of_le (R.eqv_symm (d4fsum_neg (fun p => R.ofQ (mrtE p) * R.lg p) _)) (R.fsum_le (fun p => (d4errp p M).1) _)
  have t3 := mrtTail_le M
  obtain ⟨l1, l2⟩ := d4L_bounds (M + 1)
  generalize R.fsum (fun p => R.fsum (fun k => d4E p (k + 1) (M + 1)) M) (M + 1 + 1) = Er at eU eL hE
  generalize d4Main (M + 1) = Mn at hE ⊢
  generalize d4L (M + 1) = L at hE l1 l2
  generalize mrtTail (M + 1) = Tl at eU eL t3
  have hMn : R.Eqv Mn (L + -Er) := R.eqv_trans (RE.eqv [Mn, Er] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    fun v => by d4q) (R.add_respects (R.eqv_symm hE) (R.eqv_refl _))
  constructor
  · refine R.le_of_le_of_eqv ?_ (R.eqv_symm hMn)
    refine R.le_trans ?_ (R.add_le_add l1 (R.neg_le_neg (R.le_trans eU t3)))
    exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 4))) (e2 := .add (.const (-1)) (.neg (.const 3))) fun v => by d4d)
  · refine R.le_of_eqv_of_le hMn ?_
    refine R.le_trans (R.add_le_add l2 (R.le_trans (R.neg_le_neg eL) (R.le_of_le_of_eqv (R.le_refl _)
      (RE.eqv [Tl] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by d4q)) |> fun h => R.le_trans h t3)) ?_
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 3)) (e2 := .const (mq 4)) fun v => by d4d)

/-- **`(2/3) S₁ − S₃ ≤ Main ≤ S₁ − (2/3) S₃`.** -/
theorem d4Main_cls (N : Nat) :
    R.Le (d4Main N) (d4S 1 N + -(R.ofQ ⟨2, 3, by decide⟩ * d4S 3 N)) ∧
      R.Le (R.ofQ ⟨2, 3, by decide⟩ * d4S 1 N + -d4S 3 N) (d4Main N) := by
  have eqU : R.Eqv (R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p +
        -(R.ofQ ⟨2, 3, by decide⟩ * (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p))) (N + 1))
      (d4S 1 N + -(R.ofQ ⟨2, 3, by decide⟩ * d4S 3 N)) :=
    R.eqv_trans (R.fsum_add _ _ _) (R.add_respects (R.eqv_refl _) (R.eqv_trans (d4fsum_neg _ _)
      (R.neg_respects (R.eqv_symm (R.fsum_smul _ _ _)))))
  have eqL : R.Eqv (R.fsum (fun p => R.ofQ ⟨2, 3, by decide⟩ * (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p) +
        -(R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p)) (N + 1))
      (R.ofQ ⟨2, 3, by decide⟩ * d4S 1 N + -d4S 3 N) :=
    R.eqv_trans (R.fsum_add _ _ _) (R.add_respects (R.eqv_symm (R.fsum_smul _ _ _)) (d4fsum_neg _ _))
  exact ⟨R.le_of_le_of_eqv (d4fsum_le (fun p hp => (d4main_term N p hp).1) _ (Nat.le_refl _)) eqU,
    R.le_of_eqv_of_le (R.eqv_symm eqL) (d4fsum_le (fun p hp => (d4main_term N p hp).2) _ (Nat.le_refl _))⟩

/-! ## Mertens splits into the two classes (and `p = 2`) -/

theorem d4cls_nat (p : Nat) :
    ind (isPrimeB p) ≤ ind (isPrimeB p) * ind (decide (p % 4 = 1)) + ind (isPrimeB p) * ind (decide (p % 4 = 3)) +
      ind (decide (p = 2)) := by
  cases hpr : isPrimeB p with
  | false => exact Nat.zero_le _
  | true =>
    have h := (isPrimeB_iff p).1 hpr
    by_cases h2 : p = 2
    · rw [decide_eq_true h2]; show 1 ≤ _ + 1; omega
    · have hodd : p % 2 = 1 := by
        have hn := h.2 2 (by omega) (Nat.le_refl 2)
        have : p % 2 ≠ 0 := fun e => hn (Nat.dvd_of_mod_eq_zero e)
        omega
      rw [decide_eq_false h2]
      have hr : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hr with r | r
      · rw [decide_eq_true r, decide_eq_false (by omega : ¬ p % 4 = 3)]; show 1 ≤ 1 * 1 + 1 * 0 + 0; omega
      · rw [decide_eq_false (by omega : ¬ p % 4 = 1), decide_eq_true r]; show 1 ≤ 1 * 0 + 1 * 1 + 0; omega

theorem d4two (N : Nat) :
    R.Le (R.fsum (fun p => R.ofQ (mq (ind (decide (p = 2))) * invSucc (p - 1)) * R.lg p) (N + 1)) (R.ofQ 1) := by
  by_cases hN : 2 < N + 1
  · refine R.le_of_eqv_of_le (R.fsum_single (q := 2) (N + 1) hN (fun i _ hi => ?_)) ?_
    · rw [decide_eq_false hi]
      exact RE.eqv [R.lg i] (e1 := .mul (.const (mq (ind false) * invSucc (i - 1))) (.var 0)) (e2 := .const 0) fun v => by
        simp only [show ind false = 0 from rfl]; d4q
    · show R.Le (R.ofQ (mq (ind (decide (2 = 2))) * invSucc 1) * R.lnat 1) (R.ofQ 1)
      rw [decide_eq_true rfl]
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 1))) (R.lnat_le_nat 1)) ?_
      exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (ind true) * invSucc 1)) (.const (mq 1)))
        (e2 := .const ⟨1, 2, by decide⟩) fun v => by simp only [show ind true = 1 from rfl]; d4d) (R.ofQ_le (by unfold Q.Le; decide))
  · refine R.le_of_eqv_of_le (R.fsum_zero (n := N + 1) (fun i hi => ?_) (N + 1) (Nat.le_refl _)) (R.ofQ_le (by unfold Q.Le; decide))
    rw [decide_eq_false (by omega : ¬ i = 2)]
    exact RE.eqv [R.lg i] (e1 := .mul (.const (mq (ind false) * invSucc (i - 1))) (.var 0)) (e2 := .const 0) fun v => by
      simp only [show ind false = 0 from rfl]; d4q

/-- **`Σ_{p ≤ N} log p/p ≤ S₁(N) + S₃(N) + 1`.** -/
theorem d4mrt_split (N : Nat) : R.Le (mrtS N) (d4S 1 N + d4S 3 N + R.ofQ 1) := by
  have hterm : ∀ p, R.Le (R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p)
      (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p +
        R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p +
        R.ofQ (mq (ind (decide (p = 2))) * invSucc (p - 1)) * R.lg p) := fun p => by
    have hn := d4cls_nat p
    generalize ind (isPrimeB p) * ind (decide (p % 4 = 1)) = b1 at hn ⊢
    generalize ind (isPrimeB p) * ind (decide (p % 4 = 3)) = b3 at hn ⊢
    generalize ind (decide (p = 2)) = b2 at hn ⊢
    generalize ind (isPrimeB p) = a at hn ⊢
    have hx : R.Le (R.ofQ 0) (R.ofQ (invSucc (p - 1)) * R.lg p) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.lg_nonneg _)
    have hq : R.Le (R.ofQ (mq a)) (R.ofQ (mq (b1 + b3 + b2))) := R.ofQ_le (by unfold Q.Le; simp only [mq, ofInt]; omega)
    refine R.le_of_eqv_of_le (RE.eqv [R.lg p] (e1 := .mul (.const (mq a * invSucc (p - 1))) (.var 0))
      (e2 := .mul (.const (mq a)) (.mul (.const (invSucc (p - 1))) (.var 0))) fun v => by d4q)
      (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hq hx) ?_)
    exact RE.eqv [R.lg p] (e1 := .mul (.const (mq (b1 + b3 + b2))) (.mul (.const (invSucc (p - 1))) (.var 0)))
      (e2 := .add (.add (.mul (.const (mq b1 * invSucc (p - 1))) (.var 0)) (.mul (.const (mq b3 * invSucc (p - 1))) (.var 0)))
        (.mul (.const (mq b2 * invSucc (p - 1))) (.var 0))) fun v => by d4q
  have hsum := R.fsum_le hterm (N + 1)
  have e1 := R.fsum_add (fun p => R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p +
      R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p)
    (fun p => R.ofQ (mq (ind (decide (p = 2))) * invSucc (p - 1)) * R.lg p) (N + 1)
  have e2 := R.fsum_add (fun p => R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 1))) * invSucc (p - 1)) * R.lg p)
    (fun p => R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = 3))) * invSucc (p - 1)) * R.lg p) (N + 1)
  have h2 := d4two N
  have hS : mrtS N = R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p) (N + 1) := rfl
  rw [hS]
  unfold d4S
  exact R.le_trans hsum (R.le_of_eqv_of_le (R.eqv_trans e1 (R.add_respects e2 (R.eqv_refl _))) (R.add_le_add (R.le_refl _) h2))

/-! ## The final inequality -/

/-- From `L − 5 ≤ A + B` and `(2/3) B ≤ A + 4` with `L ≥ 0`: `L/4 − 5 ≤ A`. -/
theorem d4fin {L A B : R} (hL : R.Le (R.ofQ 0) L) (h1 : R.Le (L + -R.ofQ (mq 5)) (A + B))
    (h2 : R.Le (R.ofQ ⟨2, 3, by decide⟩ * B) (A + R.ofQ (mq 4))) : R.Le (L * R.ofQ (invSucc 3) + -R.ofQ (mq 5)) A := by
  have d1 := R.sub_nonneg h1
  have d2 := R.sub_nonneg h2
  have hy : R.Le (R.ofQ 0) (R.ofQ ⟨2, 5, by decide⟩ * (A + B + -(L + -R.ofQ (mq 5))) +
      R.ofQ ⟨3, 5, by decide⟩ * (A + R.ofQ (mq 4) + -(R.ofQ ⟨2, 3, by decide⟩ * B)) + R.ofQ ⟨3, 20, by decide⟩ * L + R.ofQ ⟨3, 5, by decide⟩) :=
    R.add_nonneg' (R.add_nonneg' (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) d1)
      (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) d2)) (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hL))
      (R.ofQ_le (by unfold Q.Le; decide))
  refine R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [L] (e1 := .add (.mul (.var 0) (.const (invSucc 3))) (.neg (.const (mq 5))))
    (e2 := .add (.add (.mul (.var 0) (.const (invSucc 3))) (.neg (.const (mq 5)))) (.const 0)) fun v => by d4q)
    (R.add_le_add (R.le_refl _) hy)) ?_
  exact RE.eqv [L, A, B]
    (e1 := .add (.add (.mul (.var 0) (.const (invSucc 3))) (.neg (.const (mq 5))))
      (.add (.add (.add (.mul (.const ⟨2, 5, by decide⟩) (.add (.add (.var 1) (.var 2)) (.neg (.add (.var 0) (.neg (.const (mq 5)))))))
        (.mul (.const ⟨3, 5, by decide⟩) (.add (.add (.var 1) (.const (mq 4))) (.neg (.mul (.const ⟨2, 3, by decide⟩) (.var 2))))))
        (.mul (.const ⟨3, 20, by decide⟩) (.var 0))) (.const ⟨3, 5, by decide⟩)))
    (e2 := .var 1) fun v => by d4q

/-- **Dirichlet's theorem for `q = 4`, with a count**: for `N ≥ 1` and `r ∈ {1, 3}`,
  `Σ_{p ≤ N, p ≡ r (mod 4)} log p / p ≥ log N / 4 − 5`. -/
theorem d4dirichlet (M : Nat) :
    R.Le (R.lg (M + 1) * R.ofQ (invSucc 3) + -R.ofQ (mq 5)) (d4S 1 (M + 1)) ∧
      R.Le (R.lg (M + 1) * R.ofQ (invSucc 3) + -R.ofQ (mq 5)) (d4S 3 (M + 1)) := by
  obtain ⟨mL, _⟩ := mertens1 M
  have hs := d4mrt_split (M + 1)
  obtain ⟨b1, b2⟩ := d4Main_bounds M
  obtain ⟨c1, c2⟩ := d4Main_cls (M + 1)
  have hL := R.lg_nonneg (M + 1)
  generalize d4S 1 (M + 1) = A at hs c1 c2 ⊢
  generalize d4S 3 (M + 1) = B at hs c1 c2 ⊢
  generalize d4Main (M + 1) = Mn at b1 b2 c1 c2
  generalize mrtS (M + 1) = S at mL hs
  generalize R.lg (M + 1) = L at mL hL ⊢
  have h1 : R.Le (L + -R.ofQ (mq 5)) (A + B) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .add (.var 0) (.neg (.const (mq 5))))
      (e2 := .add (.add (.var 0) (.neg (.const (mq 4)))) (.neg (.const 1))) fun v => by d4q)) ?_
    refine R.le_trans (R.add_le_add (R.le_trans mL hs) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [A, B] (e1 := .add (.add (.add (.var 0) (.var 1)) (.const 1)) (.neg (.const 1))) (e2 := .add (.var 0) (.var 1))
      fun v => by d4q
  constructor
  · refine d4fin hL h1 ?_
    -- `−4 ≤ Main ≤ A − (2/3) B`
    have h := R.sub_nonneg (R.le_trans b1 c1)
    refine R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [B] (e1 := .mul (.const ⟨2, 3, by decide⟩) (.var 0))
      (e2 := .add (.mul (.const ⟨2, 3, by decide⟩) (.var 0)) (.const 0)) fun v => by d4q) (R.add_le_add (R.le_refl _) h)) ?_
    exact RE.eqv [A, B] (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.var 1))
        (.add (.add (.var 0) (.neg (.mul (.const ⟨2, 3, by decide⟩) (.var 1)))) (.neg (.neg (.const (mq 4))))))
      (e2 := .add (.var 0) (.const (mq 4))) fun v => by d4q
  · refine d4fin hL (R.le_of_le_of_eqv h1 (RE.eqv [A, B] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
      fun v => by d4q)) ?_
    -- `(2/3) A − B ≤ Main ≤ 4`
    have h := R.sub_nonneg (R.le_trans c2 b2)
    refine R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [A] (e1 := .mul (.const ⟨2, 3, by decide⟩) (.var 0))
      (e2 := .add (.mul (.const ⟨2, 3, by decide⟩) (.var 0)) (.const 0)) fun v => by d4q) (R.add_le_add (R.le_refl _) h)) ?_
    exact RE.eqv [A, B] (e1 := .add (.mul (.const ⟨2, 3, by decide⟩) (.var 0))
        (.add (.const (mq 4)) (.neg (.add (.mul (.const ⟨2, 3, by decide⟩) (.var 0)) (.neg (.var 1))))))
      (e2 := .add (.var 1) (.const (mq 4))) fun v => by d4q

/-- info: 'TDLean.Constructive.Cx.d4dirichlet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d4dirichlet

end Cx

end TDLean.Constructive
