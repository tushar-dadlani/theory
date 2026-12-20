/-
  TDLean.Constructive.CxDBNMom -- **W1213: super-geometric decay of the Taylor coefficients of Ξ (Newman moments)**
  (de Bruijn plan, Part B, first module).

  With `Xi(1/4 + h) = Σ b_n h^{2n}` (`Cx.jb`, W1070) the heat flow `H_t` of `H_0(z) = (1/8)·Xi(1/4 + iz/4)` needs
  coefficients decaying faster than every geometric sequence *times* `nⁿ` (the weight `e^{tu²}` has order 2). The
  bound `|b_n| ≤ A_p (p+1)^{−2n}` (`Cx.jb_bd`) holds for every `p`; choosing `p = ⌊n/2⌋` depending on `n` gives it.

  * `Cx.dbm_fact_le`: `k! ≤ kᵏ`; `Cx.dbm_jbA_le`: `A_p ≤ 433·(p + c₀)!` with `c₀ = cxM jq + 7`;
  * `Cx.dbm_main`, **`Cx.dbm_sg_nat`**: `∀ B c n, 433·(⌊n/2⌋ + c)!·Bⁿ·(n+1)ⁿ ≤ C_{B,c}·(⌊n/2⌋ + 1)^{2n}`
    (pure natural-number arithmetic; `C = Cx.dbmC B c` is an explicit finite sum, so it is data);
  * **`Cx.dbm_sg`**: `∀ B n, (B(n+1))ⁿ·|b_n| ≤ dbmC B (cxM jq + 7)`;
  * `Cx.dbm_b_nonneg`: `b_n ≥ 0` (from `γ(n) ≥ 0`, `Cx.jg_gam_nonneg`); the Newman moments
    `Cx.dbM n = (2n)!·b_n/(8·16ⁿ) = ∫₀^∞ u^{2n}Φ(u)du` and `Cx.dbM_nonneg`.

  Unconditional facts about the Taylor coefficients of `ξ`; RH is open and nothing here bears on it.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgPos1
import TDLean.Constructive.CxJgLim
import TDLean.Constructive.CxLiTail

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Natural-number inequalities -/

theorem dbm_fact_le : ∀ k, fact k ≤ k ^ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := dbm_fact_le k
    show (k + 1) * fact k ≤ (k + 1) ^ (k + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((k + 1) ^ k)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))

theorem dbm_le_two_pow : ∀ k, k ≤ 2 ^ k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := dbm_le_two_pow k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- **`A_p ≤ 433·(p + c₀)!`**, `c₀ = cxM jq + 7`. -/
theorem dbm_jbA_le (p : Nat) : jbA p ≤ 433 * fact (p + (cxM jq + 7)) := by
  have e : p + (cxM jq + 7) = (cxM jq + (p + 1) + 4) + 1 + 1 := by omega
  rw [e]
  show 17 * ((p + 1) * (p + 1) * (2 * (6 * fact (cxM jq + (p + 1) + 4)) * (0 + 2))) +
      2 * (6 * fact (cxM jq + (p + 1) + 4)) * (0 + 2) + 1 ≤
    433 * ((cxM jq + (p + 1) + 4 + 1 + 1) * ((cxM jq + (p + 1) + 4 + 1) * fact (cxM jq + (p + 1) + 4)))
  generalize hF : fact (cxM jq + (p + 1) + 4) = F
  have hF1 : 1 ≤ F := hF ▸ fact_pos _
  generalize cxM jq = S
  have hX : (p + 1) * (p + 1) ≤ (S + (p + 1) + 4 + 1 + 1) * (S + (p + 1) + 4 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hX1 : 1 ≤ (S + (p + 1) + 4 + 1 + 1) * (S + (p + 1) + 4 + 1) := Nat.mul_pos (by omega) (by omega)
  have h1 := Nat.mul_le_mul hX (Nat.le_refl F)
  have h2 := Nat.mul_le_mul hX1 (Nat.le_refl F)
  have e1 : 17 * ((p + 1) * (p + 1) * (2 * (6 * F) * (0 + 2))) + 2 * (6 * F) * (0 + 2) + 1 =
      408 * ((p + 1) * (p + 1) * F) + 24 * F + 1 := by iring
  have e2 : 433 * ((S + (p + 1) + 4 + 1 + 1) * ((S + (p + 1) + 4 + 1) * F)) =
      433 * ((S + (p + 1) + 4 + 1 + 1) * (S + (p + 1) + 4 + 1) * F) := by iring
  rw [e1, e2]
  generalize (p + 1) * (p + 1) * F = Z at h1 ⊢
  generalize (S + (p + 1) + 4 + 1 + 1) * (S + (p + 1) + 4 + 1) * F = Y at h1 h2 ⊢
  omega

/-- The main estimate for large `n = 2(c+k) + e`. -/
theorem dbm_main (B c k e : Nat) (he : e ≤ 1)
    (hA : 433 * 2 ^ (4 * c) * (B + 1) ^ (2 * c) ≤ 2 ^ k) (hq : 2 * 2 * 2 * 2 * (B + 1) * (B + 1) ≤ c + k + 1) :
    433 * fact (c + k + c) * B ^ (2 * (c + k) + e) * (2 * (c + k) + e + 1) ^ (2 * (c + k) + e) ≤
      (c + k + 1) ^ (2 * (2 * (c + k) + e)) := by
  generalize hq' : c + k + 1 = q at hq
  generalize hB : B + 1 = B' at hA hq
  have h1 : fact (c + k + c) ≤ (2 * q) ^ (c + k + c) :=
    Nat.le_trans (dbm_fact_le _) (Nat.pow_le_pow_left (by omega) _)
  have h2 : B ^ (2 * (c + k) + e) ≤ B' ^ (2 * (c + k) + e) := Nat.pow_le_pow_left (by omega) _
  have h3 : (2 * (c + k) + e + 1) ^ (2 * (c + k) + e) ≤ (2 * q) ^ (2 * (c + k) + e) :=
    Nat.pow_le_pow_left (by omega) _
  have s1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 433 h1) h2) h3
  have s2 : 433 * (2 * q) ^ (c + k + c) * B' ^ (2 * (c + k) + e) * (2 * q) ^ (2 * (c + k) + e) =
      (433 * 2 ^ (4 * c) * B' ^ (2 * c)) * (2 ^ k * 2 ^ k * 2 ^ k * B' ^ k * B' ^ k) * (2 * B') ^ e *
        q ^ (4 * c + 3 * k + e) := by simp only [Nat.mul_add, Nat.pow_add, Nat.pow_mul', Nat.mul_pow]; iring
  have s3 : (433 * 2 ^ (4 * c) * B' ^ (2 * c)) * (2 ^ k * 2 ^ k * 2 ^ k * B' ^ k * B' ^ k) ≤ q ^ k := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ hA) ?_
    have : 2 ^ k * (2 ^ k * 2 ^ k * 2 ^ k * B' ^ k * B' ^ k) = (2 * 2 * 2 * 2 * B' * B') ^ k := by
      simp only [Nat.mul_pow]; ac_rfl
    rw [this]; exact Nat.pow_le_pow_left hq k
  have hB1 : 1 ≤ B' := by omega
  have s4 : (2 * B') ^ e ≤ q ^ e := by
    refine Nat.pow_le_pow_left (Nat.le_trans ?_ hq) e
    exact Nat.mul_le_mul (show 2 ≤ 2 * 2 * 2 * 2 * B' by omega) (Nat.le_refl B')
  have s5 := Nat.mul_le_mul (Nat.mul_le_mul s3 s4) (Nat.le_refl (q ^ (4 * c + 3 * k + e)))
  have s6 : q ^ k * q ^ e * q ^ (4 * c + 3 * k + e) = q ^ (2 * (2 * (c + k) + e)) := by
    simp only [Nat.mul_add, Nat.pow_add, Nat.pow_mul']; iring
  rw [s2] at s1; rw [s6] at s5
  exact Nat.le_trans s1 s5

/-- Finite sums of natural numbers. -/
def dbmS (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => dbmS f N + f N

theorem dbmS_le (f : Nat → Nat) {n : Nat} : ∀ {N}, n < N → f n ≤ dbmS f N
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show f n ≤ dbmS f N + f N
    rcases Nat.lt_or_ge n N with h' | h'
    · exact Nat.le_trans (dbmS_le f h') (Nat.le_add_right _ _)
    · have : n = N := by omega
      subst this; exact Nat.le_add_left _ _

/-- The constant of the super-geometric bound (a finite sum over the small indices). -/
def dbmC (B c : Nat) : Nat := dbmS (fun n => 433 * fact (n / 2 + c) * B ^ n * (n + 1) ^ n)
    (2 * (c + (433 * 2 ^ (4 * c) * (B + 1) ^ (2 * c) + 2 * 2 * 2 * 2 * (B + 1) * (B + 1)))) + 1

/-- **Super-geometric decay, natural-number core**: `433·(⌊n/2⌋ + c)!·Bⁿ·(n+1)ⁿ ≤ C·(⌊n/2⌋ + 1)^{2n}`. -/
theorem dbm_sg_nat (B c : Nat) :
    ∀ n, 433 * fact (n / 2 + c) * B ^ n * (n + 1) ^ n ≤ dbmC B c * (n / 2 + 1) ^ (2 * n) := by
  intro n
  unfold dbmC
  generalize hK : 433 * 2 ^ (4 * c) * (B + 1) ^ (2 * c) = A0
  generalize hQ : 2 * 2 * 2 * 2 * (B + 1) * (B + 1) = Q0
  have hp : 1 ≤ (n / 2 + 1) ^ (2 * n) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rcases Nat.lt_or_ge n (2 * (c + (A0 + Q0))) with h | h
  · have := dbmS_le (fun n => 433 * fact (n / 2 + c) * B ^ n * (n + 1) ^ n) h
    exact Nat.le_trans (Nat.le_trans this (Nat.le_succ _)) (Nat.le_mul_of_pos_right _ hp)
  · obtain ⟨k, e, he, hn⟩ : ∃ k e, e ≤ 1 ∧ n = 2 * (c + k) + e := ⟨n / 2 - c, n % 2, by omega, by omega⟩
    subst hn
    have hk : A0 + Q0 ≤ k := by omega
    have hm : (2 * (c + k) + e) / 2 = c + k := by omega
    rw [hm]
    have hA : 433 * 2 ^ (4 * c) * (B + 1) ^ (2 * c) ≤ 2 ^ k := by
      rw [hK]; exact Nat.le_trans (by omega) (dbm_le_two_pow k)
    have hq : 2 * 2 * 2 * 2 * (B + 1) * (B + 1) ≤ c + k + 1 := by rw [hQ]; omega
    have := dbm_main B c k e he hA hq
    exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-! ## The real bound -/

theorem dbm_qle {a C p k : Nat} (h : a ≤ C * (p + 1) ^ k) :
    R.Le (R.ofQ (mq a * liPq (invSucc p) k)) (R.ofQ (mq C)) := by
  have hL := ls_pq_nonneg (invSucc_nonneg p) k
  refine R.le_trans (jg_mq_le h hL) (R.le_of_eqv (R.ofQ_eqv ?_))
  have e1 := jg_pq_nat (p + 1) k
  have e2 := lc_pq_inv p k
  have a1 : Q.Eqv (mq (C * (p + 1) ^ k) * liPq (invSucc p) k)
      (mq C * (liPq (invSucc p) k * mq ((p + 1) ^ k))) := by
    generalize liPq (invSucc p) k = l
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans a1 (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _)
    (Q.eqv_symm e1))) (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) e2) ?_))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **Super-geometric decay of the Taylor coefficients of `ξ` at `1/2`**: for every `B`,
`(B(n+1))ⁿ·|b_n| ≤ C_B` for all `n`, with the explicit constant `C_B = dbmC B (cxM jq + 7)`. -/
theorem dbm_sg (B : Nat) (n : Nat) :
    R.Le (R.ofQ (mq ((B * (n + 1)) ^ n)) * R.abs (jb n)) (R.ofQ (mq (dbmC B (cxM jq + 7)))) := by
  have hC := dbm_sg_nat B (cxM jq + 7)
  have hb := jb_bd (n / 2) n
  have hX : Q.Le 0 (mq ((B * (n + 1)) ^ n)) := ofInt_nonneg _
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hX) hb) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (?_ : Q.Eqv _ (mq ((B * (n + 1)) ^ n * jbA (n / 2)) *
      liPq (invSucc (n / 2)) (2 * n)))))) (dbm_qle ?_))
  · generalize liPq (invSucc (n / 2)) (2 * n) = l
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  · have h1 := Nat.mul_le_mul_left ((B * (n + 1)) ^ n) (dbm_jbA_le (n / 2))
    have h2 := hC n
    have e : (B * (n + 1)) ^ n * (433 * fact (n / 2 + (cxM jq + 7))) =
        433 * fact (n / 2 + (cxM jq + 7)) * B ^ n * (n + 1) ^ n := by rw [Nat.mul_pow]; iring
    rw [e] at h1
    exact Nat.le_trans h1 h2

/-! ## Signs and the Newman moments -/

theorem dbm_inv_q (n : Nat) : Q.Eqv ((tm (mq 1) n * invSucc 7 * liPq (mq 4) n) *
    (mq (8 * fact n) * liPq (invSucc 3) n)) 1 := by
  have e1 := tm_fact n
  have e2 := li_pq_inv4 n
  have a : Q.Eqv ((tm (mq 1) n * invSucc 7 * liPq (mq 4) n) * (mq (8 * fact n) * liPq (invSucc 3) n))
      ((mq (fact n) * tm (mq 1) n) * (liPq (invSucc 3) n * liPq (mq 4) n)) := by
    generalize tm (mq 1) n = a; generalize liPq (mq 4) n = c; generalize liPq (invSucc 3) n = b
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans a (Q.eqv_trans (Q.mul_respects e1 e2) (by decide))

/-- **`b_n ≥ 0`**. -/
theorem dbm_b_nonneg (n : Nat) : R.Le (R.ofQ 0) (jb n) := by
  have hr : Q.Le 0 (tm (mq 1) n * invSucc 7 * liPq (mq 4) n) :=
    Q.mul_nonneg (Q.mul_nonneg (tm_nonneg 1 n) (invSucc_nonneg 7)) (ls_pq_nonneg (ofInt_nonneg 4) n)
  refine R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le hr) (jg_gam_nonneg n)) ?_
  show R.Eqv (R.ofQ (tm (mq 1) n * invSucc 7 * liPq (mq 4) n) *
    (R.ofQ (mq (8 * fact n) * liPq (invSucc 3) n) * jb n)) (jb n)
  refine R.eqv_trans (RE.eqv [jb n] (e1 := .mul (.const (tm (mq 1) n * invSucc 7 * liPq (mq 4) n))
      (.mul (.const (mq (8 * fact n) * liPq (invSucc 3) n)) (.var 0)))
    (e2 := .mul (.const ((tm (mq 1) n * invSucc 7 * liPq (mq 4) n) * (mq (8 * fact n) * liPq (invSucc 3) n)))
      (.var 0)) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) n * invSucc 7 * liPq (mq 4) n = a
        generalize mq (8 * fact n) * liPq (invSucc 3) n = b; generalize v 0 = x
        unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
    (R.eqv_trans (R.mul_respects (R.ofQ_eqv (dbm_inv_q n)) (R.eqv_refl _))
      (RE.eqv [jb n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- **The Newman moments** `M_{2n} = ∫₀^∞ u^{2n}Φ(u)du = (2n)!·b_n/(8·16ⁿ)` (moment form, real). -/
def dbM (n : Nat) : R := R.ofQ (mq (fact (2 * n)) * invSucc 7 * liPq (invSucc 15) n) * jb n

theorem dbM_nonneg (n : Nat) : R.Le (R.ofQ 0) (dbM n) :=
  R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 7))
    (ls_pq_nonneg (invSucc_nonneg 15) n))) (dbm_b_nonneg n)

end Cx

end TDLean.Constructive
