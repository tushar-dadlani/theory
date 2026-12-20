/-
  TDLean.Constructive.CxMertens1 -- **Mertens' first theorem**: `|Σ_{p ≤ N} log p / p − log N| ≤ 4`.

  Elementary, through `log N!`:
  * `Cx.mrtCnt_eq`: `#{1 ≤ n ≤ N : m ∣ n} = ⌊N/m⌋`;
  * **Legendre**: `V_p(N) = Σ_{n ≤ N} v_p(n) = Σ_k ⌊N/p^{k+1}⌋` (`Cx.mrtV_eq`), with `⌊N/p⌋ ≤ V_p(N)` and
    `(p − 1)·V_p(N) ≤ N` (`Cx.mrtV_lower`, `Cx.mrtV_upper`), and
    `log N! = Σ_{p ≤ N} V_p(N) log p` (`Cx.mrtLegendre`, from `Σ_p v_p(n) log p = log n`, `R.vsum_log`);
  * `N log N − N ≤ log N! ≤ N log N` (`Cx.mrtLF_lower`, `Cx.mrtLF_upper`), from
    `log(n+1) − log n ≤ 1/n` (`Cx.R.lnat_inc_le`);
  * `Σ_{n ≤ N} log n /(n(n−1)) ≤ 3` (`Cx.mrtTail_le`), by a telescoping invariant;
  * **`Cx.mertens1`**: `log N − 4 ≤ Σ_{p ≤ N} log p / p ≤ log N + 4` for `N ≥ 1`, from
    `N·S − θ(N) ≤ log N! ≤ N·S + N·T` and `θ(N) ≤ 4N` (`R.chebyshev`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.VonMangoldt
import TDLean.Constructive.Chebyshev
import TDLean.Constructive.CxStirAsym
import TDLean.Constructive.CxCoefLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Rational-coefficient identities over `RE` with symbolic `Nat` constants. -/
local macro "mrq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; iring))

/-! ## Counting multiples and Legendre's `V_p(N)` -/

/-- `#{0 ≤ n < N : m ∣ n + 1}`. -/
def mrtCnt (m N : Nat) : Nat := nsum (fun n => ind (decide (m ∣ n + 1))) N

/-- `(N+1)/m = N/m + [m ∣ N+1]`, choice-free (core `Nat.succ_div_of_dvd` uses `Classical.choice`). -/
theorem mrtSuccDiv {m : Nat} (hm : 1 ≤ m) (N : Nat) : (N + 1) / m = N / m + ind (decide (m ∣ N + 1)) := by
  have hd := Nat.div_add_mod N m
  have hr := Nat.mod_lt N (by omega : m > 0)
  generalize N / m = q at hd ⊢
  generalize N % m = r at hd hr
  have hc : m * q = q * m := Nat.mul_comm m q
  by_cases h : m ∣ N + 1
  · rw [decide_eq_true h]
    obtain ⟨c, hc'⟩ := h
    have h1 : q + 1 ≤ c := by
      refine Nat.not_lt.1 fun hlt => ?_
      have := Nat.mul_le_mul_left m (Nat.le_of_lt_succ hlt); omega
    have h2 : c ≤ q + 1 := by
      refine Nat.not_lt.1 fun hlt => ?_
      have := Nat.mul_le_mul_left m (show q + 2 ≤ c by omega)
      have e : m * (q + 2) = m * q + m + m := by iring
      omega
    have hcq : c = q + 1 := by omega
    rw [hc', hcq, Nat.mul_div_cancel_left _ (by omega : 0 < m)]; rfl
  · rw [decide_eq_false h]
    have hr1 : r + 1 < m := by
      refine Nat.lt_of_le_of_ne (by omega) fun he => h ⟨q + 1, ?_⟩
      have e : m * (q + 1) = m * q + m := by iring
      omega
    show (N + 1) / m = q + 0
    rw [Nat.add_zero]
    have e : (q + 1) * m = q * m + m := by iring
    have lo : q * m ≤ N + 1 := by omega
    have hi : N + 1 < (q + 1) * m := by omega
    exact Nat.div_eq_of_lt_le lo hi

theorem mrtCnt_eq {m : Nat} (hm : 1 ≤ m) : ∀ N, mrtCnt m N = N / m
  | 0 => by simp only [mrtCnt, nsum, Nat.zero_div]
  | N + 1 => by
    show mrtCnt m N + ind (decide (m ∣ N + 1)) = (N + 1) / m
    rw [mrtCnt_eq hm N, mrtSuccDiv hm N]

/-- **`V_p(N) = Σ_{1 ≤ n ≤ N} v_p(n)`** (the exponent of `p` in `N!`). -/
def mrtV (p N : Nat) : Nat := nsum (fun n => TDLean.Constructive.vp p (n + 1)) N

/-- **Legendre**: `V_p(N) = Σ_{k < N} ⌊N/p^{k+1}⌋`. -/
theorem mrtV_eq {p : Nat} (hp : 2 ≤ p) (N : Nat) : mrtV p N = nsum (fun k => N / p ^ (k + 1)) N := by
  unfold mrtV
  rw [nsum_congr (n := N) (g := fun n => nsum (fun k => ind (decide (p ^ (k + 1) ∣ n + 1))) N)
    (fun n hn => (vp_extend hp (by omega) (by omega)).symm) N (Nat.le_refl N)]
  rw [nsum_swap]
  exact nsum_congr (n := N) (fun k _ => mrtCnt_eq (Nat.le_trans (by omega) (le_pow_succ hp k)) N) N (Nat.le_refl N)

/-- `(p−1)·Σ_{k<K} ⌊N/p^{k+1}⌋ + ⌊N/p^K⌋ ≤ N`. -/
theorem mrtGeo {p : Nat} (hp : 2 ≤ p) (N : Nat) :
    ∀ K, (p - 1) * nsum (fun k => N / p ^ (k + 1)) K + N / p ^ K ≤ N
  | 0 => by simp only [nsum, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.div_one, Nat.le_refl]
  | K + 1 => by
    have ih := mrtGeo hp N K
    show (p - 1) * (nsum (fun k => N / p ^ (k + 1)) K + N / p ^ (K + 1)) + N / p ^ (K + 1) ≤ N
    have e : N / p ^ (K + 1) = N / p ^ K / p := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have h1 : p * (N / p ^ K / p) ≤ N / p ^ K := Nat.mul_div_le _ _
    have e2 : (p - 1) * (nsum (fun k => N / p ^ (k + 1)) K + N / p ^ K / p) + N / p ^ K / p
        = (p - 1) * nsum (fun k => N / p ^ (k + 1)) K + p * (N / p ^ K / p) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; iring
    rw [e, e2]; omega

/-- **`(p − 1)·V_p(N) ≤ N`.** -/
theorem mrtV_upper {p : Nat} (hp : 2 ≤ p) (N : Nat) : (p - 1) * mrtV p N ≤ N := by
  rw [mrtV_eq hp]; exact Nat.le_trans (Nat.le_add_right _ _) (mrtGeo hp N N)

/-- **`⌊N/p⌋ ≤ V_p(N)`.** -/
theorem mrtV_lower {p : Nat} (hp : 2 ≤ p) : ∀ N, N / p ≤ mrtV p N
  | 0 => by simp only [Nat.zero_div, Nat.zero_le]
  | M + 1 => by
    rw [mrtV_eq hp, nsum_shift]; simp only [Nat.zero_add, Nat.pow_one]; omega

/-- `N ≤ p·(V_p(N) + 1)`. -/
theorem mrtV_lower2 {p : Nat} (hp : 2 ≤ p) (N : Nat) : N ≤ p * (mrtV p N + 1) := by
  have h1 := mrtV_lower hp N
  have h2 : N < p * (N / p + 1) := by
    have := Nat.lt_mul_div_succ N (by omega : 0 < p); exact this
  have h3 : p * (N / p + 1) ≤ p * (mrtV p N + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## `log N! = Σ_{p ≤ N} V_p(N) log p` -/

/-- **`log N! = Σ_{n < N} log(n+1)`.** -/
def mrtLF (N : Nat) : R := R.fsum (fun n => R.lg (n + 1)) N

/-- The term `[p prime]·c·log p`. -/
abbrev mrtT (c : Nat) (p : Nat) : R := R.ofQ (mq (ind (isPrimeB p) * c)) * R.lg p

theorem mrtLgVsum (N n : Nat) (hn : n < N) :
    R.Eqv (R.lg (n + 1)) (R.fsum (fun p => mrtT (TDLean.Constructive.vp p (n + 1)) p) (N + 1)) := by
  refine R.eqv_trans (R.eqv_symm (R.vsum_log (n + 1) (n + 1) (by omega) (Nat.le_refl _))) ?_
  refine R.eqv_symm (R.fsum_tail' (A := n + 1 + 1) (fun i hi => ?_) (by omega))
  show R.Eqv (R.ofQ (mq (ind (isPrimeB i) * TDLean.Constructive.vp i (n + 1))) * R.lg i) (R.ofQ 0)
  rw [vp_gt (by omega) (by omega) (by omega), Nat.mul_zero]
  exact R.mq_zero_mul _

/-- **Legendre**: `log N! = Σ_{p ≤ N} [p prime] V_p(N) log p`. -/
theorem mrtLegendre (N : Nat) : R.Eqv (mrtLF N) (R.fsum (fun p => mrtT (mrtV p N) p) (N + 1)) := by
  refine R.eqv_trans (R.fsum_congr (n := N) (g := fun n => R.fsum (fun p => mrtT (TDLean.Constructive.vp p (n + 1)) p) (N + 1))
    (fun n hn => mrtLgVsum N n hn) N (Nat.le_refl N)) ?_
  refine R.eqv_trans (R.fsum_swap (fun n p => mrtT (TDLean.Constructive.vp p (n + 1)) p) (N + 1) N) ?_
  refine R.fsum_congr (n := N + 1) (fun p _ => ?_) (N + 1) (Nat.le_refl _)
  refine R.eqv_trans (R.fsum_natmul (fun n => ind (isPrimeB p) * TDLean.Constructive.vp p (n + 1)) (R.lg p) N) ?_
  show R.Eqv (R.ofQ (mq (nsum (fun n => ind (isPrimeB p) * TDLean.Constructive.vp p (n + 1)) N)) * R.lg p)
    (R.ofQ (mq (ind (isPrimeB p) * mrtV p N)) * R.lg p)
  rw [nsum_mul_left]; exact R.eqv_refl _

/-! ## `θ` as a sum over primes -/

theorem mrtT_one (n : Nat) : R.Eqv (mrtT 1 n) (cond (isPrimeB n) (R.lg n) (R.ofQ 0)) := by
  show R.Eqv (R.ofQ (mq (ind (isPrimeB n) * 1)) * R.lg n) _
  cases isPrimeB n
  · exact R.mq_zero_mul _
  · exact R.mq_one_mul _

/-- **`θ(N) = Σ_{p ≤ N} [p prime] log p`.** -/
theorem mrtTheta : ∀ N, R.Eqv (R.fsum (fun p => mrtT 1 p) (N + 1)) (R.theta N)
  | 0 => by
    show R.Eqv (R.ofQ 0 + mrtT 1 0) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (mrtT_one 0)) ?_
    cases isPrimeB 0
    · exact R.zero_add0 _
    · exact R.eqv_trans (R.zero_add0 _) R.lnat_zero
  | N + 1 => by
    show R.Eqv (R.fsum (fun p => mrtT 1 p) (N + 1) + mrtT 1 (N + 1))
      (R.theta N + cond (isPrimeB (N + 1)) (R.lnat N) (R.ofQ 0))
    exact R.add_respects (mrtTheta N) (mrtT_one (N + 1))

/-! ## `N log N − N ≤ log N! ≤ N log N` -/

theorem mrtLF_upper (N : Nat) : R.Le (mrtLF N) (R.ofQ (mq N) * R.lg N) :=
  fsum_le_const N fun i hi => R.lg_le (by omega)

/-- `N·(log(N+1) − log N) ≤ 1`. -/
theorem mrtStep : ∀ N, R.Le (R.ofQ (mq N) * (R.lg (N + 1) + -R.lg N)) (R.ofQ 1)
  | 0 => R.le_of_eqv_of_le (R.mq_zero_mul _) (R.ofQ_le (by decide))
  | M + 1 => by
    show R.Le (R.ofQ (mq (M + 1)) * (R.lnat (M + 1) + -R.lnat M)) (R.ofQ 1)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.lnat_inc_le M)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (M + 1))) (.const (invSucc M))) (e2 := .const 1) fun v => by mrq

theorem mrtLF_lower : ∀ N, R.Le (R.ofQ (mq N) * R.lg N) (mrtLF N + R.ofQ (mq N))
  | 0 => R.le_of_eqv (R.eqv_trans (R.mq_zero_mul _) (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const (mq 0))) fun v => by mrq))
  | N + 1 => by
    show R.Le (R.ofQ (mq (N + 1)) * R.lg (N + 1)) ((mrtLF N + R.lg (N + 1)) + R.ofQ (mq (N + 1)))
    have ih := mrtLF_lower N
    have hs := mrtStep N
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lg N, R.lg (N + 1)]
      (e1 := .mul (.const (mq (N + 1))) (.var 1))
      (e2 := .add (.add (.mul (.const (mq N)) (.var 0)) (.mul (.const (mq N)) (.add (.var 1) (.neg (.var 0))))) (.var 1))
      fun v => by mrq)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add ih hs) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [mrtLF N, R.lg (N + 1)]
      (e1 := .add (.add (.add (.var 0) (.const (mq N))) (.const 1)) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.const (mq (N + 1)))) fun v => by mrq

/-! ## `Σ_{n ≤ N} log n /(n(n−1)) ≤ 3` -/

/-- `1/(n(n−1))` for `n ≥ 2`, else `0`. -/
def mrtE : Nat → Q
  | 0 => 0
  | 1 => 0
  | n + 2 => invSucc (n + 1) * invSucc n

/-- `T(N) = Σ_{n ≤ N} log n /(n(n−1))`. -/
def mrtTail (N : Nat) : R := R.fsum (fun n => R.ofQ (mrtE n) * R.lg n) (N + 1)

private theorem le_of_diff {a b : Int} (c : Nat) (h : b - a = c) : a ≤ b := by omega

theorem mrtQ1 (M : Nat) : Q.Le (invSucc M * invSucc M + mq 2 * invSucc (M + 1)) (mq 2 * invSucc M) := by
  unfold Q.Le
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  refine le_of_diff (M * M + M) ?_
  simp only [Int.natCast_add, Int.natCast_mul]; iring

theorem mrtInvNn (M : Nat) : Q.Le 0 (invSucc M) := by
  unfold Q.Le; simp only [invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- The telescoping invariant: `T(M+1) + (2 + log(M+1))/(M+1) ≤ 3`. -/
theorem mrtTail_inv : ∀ M, R.Le (mrtTail (M + 1) + R.ofQ (invSucc M) * (R.ofQ 2 + R.lg (M + 1))) (R.ofQ 3)
  | 0 => by
    show R.Le (((R.ofQ 0 + R.ofQ 0 * R.lg 0) + R.ofQ 0 * R.lg 1) + R.ofQ (invSucc 0) * (R.ofQ 2 + R.lg 1)) (R.ofQ 3)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lg 0, R.lg 1]
      (e1 := .add (.add (.add (.const 0) (.mul (.const 0) (.var 0))) (.mul (.const 0) (.var 1)))
        (.mul (.const (invSucc 0)) (.add (.const 2) (.var 1))))
      (e2 := .add (.const 2) (.var 1)) fun v => by mrq)) ?_
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) R.lg_one)) (R.le_of_eqv_of_le
      (RE.eqv [] (e1 := .add (.const 2) (.const 0)) (e2 := .const 2) fun v => by mrq) (R.ofQ_le (by decide)))
  | M + 1 => by
    have hd : R.Le (R.lg (M + 1 + 1) + -R.lg (M + 1)) (R.ofQ (invSucc M)) := R.lnat_inc_le M
    have k1 : R.Le (R.ofQ (invSucc M) * (R.lg (M + 1 + 1) + -R.lg (M + 1))) (R.ofQ (invSucc M) * R.ofQ (invSucc M)) :=
      R.mul_le_mul_left' (R.ofQ_le (mrtInvNn M)) hd
    have k2 : R.Le (R.ofQ (invSucc M) * R.ofQ (invSucc M) + R.ofQ (mq 2 * invSucc (M + 1))) (R.ofQ (mq 2 * invSucc M)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.mul (.const (invSucc M)) (.const (invSucc M))) (.const (mq 2 * invSucc (M + 1))))
        (e2 := .const (invSucc M * invSucc M + mq 2 * invSucc (M + 1))) fun v => Q.eqv_refl _) (R.ofQ_le (mrtQ1 M))
    have key : R.Le (R.ofQ (invSucc (M + 1) * invSucc M) * R.lg (M + 1 + 1) + R.ofQ (invSucc (M + 1)) * (R.ofQ 2 + R.lg (M + 1 + 1)))
        (R.ofQ (invSucc M) * (R.ofQ 2 + R.lg (M + 1))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.lg (M + 1), R.lg (M + 1 + 1)]
        (e1 := .add (.mul (.const (invSucc (M + 1) * invSucc M)) (.var 1)) (.mul (.const (invSucc (M + 1))) (.add (.const 2) (.var 1))))
        (e2 := .add (.mul (.const (invSucc M)) (.var 0))
          (.add (.mul (.const (invSucc M)) (.add (.var 1) (.neg (.var 0)))) (.const (mq 2 * invSucc (M + 1)))))
        fun v => by mrq)) ?_
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add k1 (R.le_refl _)) k2)) (R.le_of_eqv ?_)
      exact RE.eqv [R.lg (M + 1)] (e1 := .add (.mul (.const (invSucc M)) (.var 0)) (.const (mq 2 * invSucc M)))
        (e2 := .mul (.const (invSucc M)) (.add (.const 2) (.var 0))) fun v => by mrq
    show R.Le ((mrtTail (M + 1) + R.ofQ (invSucc (M + 1) * invSucc M) * R.lg (M + 1 + 1)) +
      R.ofQ (invSucc (M + 1)) * (R.ofQ 2 + R.lg (M + 1 + 1))) (R.ofQ 3)
    refine R.le_trans (R.le_of_eqv (RE.eqv [mrtTail (M + 1), R.ofQ (invSucc (M + 1) * invSucc M) * R.lg (M + 1 + 1),
      R.ofQ (invSucc (M + 1)) * (R.ofQ 2 + R.lg (M + 1 + 1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by mrq)) ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) key) (mrtTail_inv M)

/-- **`Σ_{n ≤ N} log n /(n(n−1)) ≤ 3`.** -/
theorem mrtTail_le (M : Nat) : R.Le (mrtTail (M + 1)) (R.ofQ 3) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc M) * (R.ofQ 2 + R.lg (M + 1))) :=
    R.mul_nonneg (R.ofQ_le (mrtInvNn M)) (R.add_nonneg' (R.ofQ_le (by decide)) (R.lg_nonneg _))
  refine R.le_trans (R.le_of_eqv_of_le (RE.eqv [mrtTail (M + 1)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by mrq) (R.add_le_add (R.le_refl _) h0)) (mrtTail_inv M)

/-! ## The termwise bounds -/

theorem mrtE_nn : ∀ p, Q.Le 0 (mrtE p)
  | 0 => Q.le_refl _
  | 1 => Q.le_refl _
  | _ + 2 => Q.mul_nonneg (mrtInvNn _) (mrtInvNn _)

/-- `N/p ≤ V + 1` from `N ≤ p(V + 1)`, `p = P + 2`. -/
theorem mrtQU {N V P : Nat} (h : N ≤ (P + 2) * (V + 1)) :
    Q.Le (mq N * (mq 1 * invSucc (P + 1))) (mq (1 * V) + mq (1 * 1)) := by
  unfold Q.Le
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  refine le_of_diff ((P + 2) * (V + 1) - N) ?_
  rw [Int.ofNat_sub h]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  iring

/-- `V ≤ N/p + N/(p(p−1))` from `(p − 1)V ≤ N`, `p = P + 2`. -/
theorem mrtQL {N V P : Nat} (h : (P + 1) * V ≤ N) :
    Q.Le (mq (1 * V)) (mq N * (mq 1 * invSucc (P + 1)) + mq N * (invSucc (P + 1) * invSucc P)) := by
  unfold Q.Le
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  refine le_of_diff ((P + 2) * (P + 2) * (N - (P + 1) * V)) ?_
  rw [Int.natCast_mul, Int.ofNat_sub h]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  iring

/-- `S(N) = Σ_{p ≤ N} log p / p`. -/
def mrtS (N : Nat) : R := R.fsum (fun p => R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p) (N + 1)

theorem mrtMqNn (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq n)) := R.ofQ_le (ofInt_nonneg _)

/-- `N·[p prime] log p / p ≤ [p prime] (V_p(N) + 1) log p`. -/
theorem mrtTermU (N p : Nat) : R.Le (R.ofQ (mq N) * (R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p))
    (mrtT (mrtV p N) p + mrtT 1 p) := by
  show R.Le (R.ofQ (mq N) * (R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p))
    (R.ofQ (mq (ind (isPrimeB p) * mrtV p N)) * R.lg p + R.ofQ (mq (ind (isPrimeB p) * 1)) * R.lg p)
  cases h : isPrimeB p
  · exact R.le_of_eqv (RE.eqv [R.lg p] (e1 := .mul (.const (mq N)) (.mul (.const (mq 0 * invSucc (p - 1))) (.var 0)))
      (e2 := .add (.mul (.const (mq (0 * mrtV p N))) (.var 0)) (.mul (.const (mq (0 * 1))) (.var 0))) fun v => by mrq)
  · obtain ⟨P, rfl⟩ : ∃ P, p = P + 2 := ⟨p - 2, by have := prime_two_le h; omega⟩
    have hV := mrtV_lower2 (p := P + 2) (by omega) N
    show R.Le (R.ofQ (mq N) * (R.ofQ (mq 1 * invSucc (P + 1)) * R.lg (P + 2)))
      (R.ofQ (mq (1 * mrtV (P + 2) N)) * R.lg (P + 2) + R.ofQ (mq (1 * 1)) * R.lg (P + 2))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lg (P + 2)] (e1 := .mul (.const (mq N)) (.mul (.const (mq 1 * invSucc (P + 1))) (.var 0)))
      (e2 := .mul (.const (mq N * (mq 1 * invSucc (P + 1)))) (.var 0)) fun v => by mrq)) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mrtQU hV)) (R.lg_nonneg _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.lg (P + 2)] (e1 := .mul (.const (mq (1 * mrtV (P + 2) N) + mq (1 * 1))) (.var 0))
      (e2 := .add (.mul (.const (mq (1 * mrtV (P + 2) N))) (.var 0)) (.mul (.const (mq (1 * 1))) (.var 0))) fun v => by mrq

/-- `[p prime] V_p(N) log p ≤ N·[p prime] log p / p + N·log p /(p(p−1))`. -/
theorem mrtTermL (N p : Nat) : R.Le (mrtT (mrtV p N) p)
    (R.ofQ (mq N) * (R.ofQ (mq (ind (isPrimeB p)) * invSucc (p - 1)) * R.lg p) + R.ofQ (mq N) * (R.ofQ (mrtE p) * R.lg p)) := by
  show R.Le (R.ofQ (mq (ind (isPrimeB p) * mrtV p N)) * R.lg p) _
  cases h : isPrimeB p
  · refine R.le_of_eqv_of_le (RE.eqv [R.lg p] (e1 := .mul (.const (mq (0 * mrtV p N))) (.var 0)) (e2 := .const 0)
      fun v => by mrq) (R.add_nonneg' (R.mul_nonneg (mrtMqNn N) (R.mul_nonneg (R.ofQ_le ?_) (R.lg_nonneg _)))
        (R.mul_nonneg (mrtMqNn N) (R.mul_nonneg (R.ofQ_le (mrtE_nn p)) (R.lg_nonneg _))))
    exact Q.mul_nonneg (ofInt_nonneg _) (mrtInvNn _)
  · obtain ⟨P, rfl⟩ : ∃ P, p = P + 2 := ⟨p - 2, by have := prime_two_le h; omega⟩
    have hV : (P + 1) * mrtV (P + 2) N ≤ N := by have := mrtV_upper (p := P + 2) (by omega) N; simpa using this
    show R.Le (R.ofQ (mq (1 * mrtV (P + 2) N)) * R.lg (P + 2))
      (R.ofQ (mq N) * (R.ofQ (mq 1 * invSucc (P + 1)) * R.lg (P + 2)) + R.ofQ (mq N) * (R.ofQ (invSucc (P + 1) * invSucc P) * R.lg (P + 2)))
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mrtQL hV)) (R.lg_nonneg _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.lg (P + 2)]
      (e1 := .mul (.const (mq N * (mq 1 * invSucc (P + 1)) + mq N * (invSucc (P + 1) * invSucc P))) (.var 0))
      (e2 := .add (.mul (.const (mq N)) (.mul (.const (mq 1 * invSucc (P + 1))) (.var 0)))
        (.mul (.const (mq N)) (.mul (.const (invSucc (P + 1) * invSucc P)) (.var 0)))) fun v => by mrq

/-! ## Mertens' first theorem -/

/-- `N·S(N) ≤ log N! + θ(N)`. -/
theorem mrtSumU (N : Nat) : R.Le (R.ofQ (mq N) * mrtS N) (mrtLF N + R.theta N) :=
  R.le_trans (R.le_of_eqv (R.fsum_smul _ _ _)) (R.le_trans (R.fsum_le (mrtTermU N) (N + 1))
    (R.le_of_eqv (R.eqv_trans (R.fsum_add (fun p => mrtT (mrtV p N) p) (fun p => mrtT 1 p) (N + 1))
      (R.add_respects (R.eqv_symm (mrtLegendre N)) (mrtTheta N)))))

/-- `log N! ≤ N·S(N) + N·T(N)`. -/
theorem mrtSumL (N : Nat) : R.Le (mrtLF N) (R.ofQ (mq N) * mrtS N + R.ofQ (mq N) * mrtTail N) :=
  R.le_of_eqv_of_le (mrtLegendre N) (R.le_trans (R.fsum_le (mrtTermL N) (N + 1)) (R.le_of_eqv
    (R.eqv_trans (R.fsum_add _ _ (N + 1)) (R.add_respects (R.eqv_symm (R.fsum_smul _ _ _)) (R.eqv_symm (R.fsum_smul _ _ _))))))

/-- **Mertens' first theorem**: `log N − 4 ≤ Σ_{p ≤ N} log p / p ≤ log N + 4` (here `N = M + 1`). -/
theorem mertens1 (M : Nat) :
    R.Le (R.lg (M + 1) + -R.ofQ (mq 4)) (mrtS (M + 1)) ∧ R.Le (mrtS (M + 1)) (R.lg (M + 1) + R.ofQ (mq 4)) := by
  have hw : R.Le (R.ofQ 0) (R.ofQ (invSucc M)) := R.ofQ_le (mrtInvNn M)
  constructor
  · have h1 : R.Le (R.ofQ (mq (M + 1)) * R.lg (M + 1))
        ((R.ofQ (mq (M + 1)) * mrtS (M + 1) + R.ofQ (mq (M + 1)) * R.ofQ 3) + R.ofQ (mq (M + 1))) :=
      R.le_trans (mrtLF_lower (M + 1)) (R.add_le_add (R.le_trans (mrtSumL (M + 1))
        (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (mrtMqNn _) (mrtTail_le M)))) (R.le_refl _))
    have h2 := R.mul_le_mul_left' hw h1
    have h3 : R.Le (R.lg (M + 1)) (mrtS (M + 1) + R.ofQ (mq 4)) :=
      R.le_of_eqv_of_le (RE.eqv [R.lg (M + 1)] (e1 := .var 0)
        (e2 := .mul (.const (invSucc M)) (.mul (.const (mq (M + 1))) (.var 0))) fun v => by mrq)
        (R.le_of_le_of_eqv h2 (RE.eqv [mrtS (M + 1)]
          (e1 := .mul (.const (invSucc M)) (.add (.add (.mul (.const (mq (M + 1))) (.var 0)) (.mul (.const (mq (M + 1))) (.const 3)))
            (.const (mq (M + 1)))))
          (e2 := .add (.var 0) (.const (mq 4))) fun v => by mrq))
    exact R.le_of_le_of_eqv (R.add_le_add h3 (R.le_refl (-R.ofQ (mq 4))))
      (RE.eqv [mrtS (M + 1)] (e1 := .add (.add (.var 0) (.const (mq 4))) (.neg (.const (mq 4)))) (e2 := .var 0)
        fun v => by mrq)
  · have h1 : R.Le (R.ofQ (mq (M + 1)) * mrtS (M + 1)) (R.ofQ (mq (M + 1)) * R.lg (M + 1) + R.ofQ (mq (4 * (M + 1)))) :=
      R.le_trans (mrtSumU (M + 1)) (R.add_le_add (mrtLF_upper (M + 1)) (R.chebyshev (M + 1)))
    have h2 := R.mul_le_mul_left' hw h1
    exact R.le_of_eqv_of_le (RE.eqv [mrtS (M + 1)] (e1 := .var 0)
        (e2 := .mul (.const (invSucc M)) (.mul (.const (mq (M + 1))) (.var 0))) fun v => by mrq)
      (R.le_of_le_of_eqv h2 (RE.eqv [R.lg (M + 1)]
        (e1 := .mul (.const (invSucc M)) (.add (.mul (.const (mq (M + 1))) (.var 0)) (.const (mq (4 * (M + 1))))))
        (e2 := .add (.var 0) (.const (mq 4))) fun v => by mrq))

/-- info: 'TDLean.Constructive.Cx.mertens1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mertens1

end Cx

end TDLean.Constructive
