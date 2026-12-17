/-
  TDLean.Constructive.CxPNTPi -- **`π(N) log N ~ N`**, the prime number theorem.

  From `θ(N) ~ N` (`Cx.pnt_theta`): `θ(N) ≤ π(N) log(N+1)` gives the lower bound, and
  `π(N) log(M+1) ≤ θ(N) + M log(M+1)` with `M = ⌊N / 2^c⌋`, `c ≈ log₂ N/(D+2)`, gives the upper
  bound, since then `log(N+1) ≤ (1 + 1/(D+1)) log(M+1)` and `M log(M+1) ≤ N/(D+1)`. The
  threshold `Cx.NPi D` is explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The prime counting function -/

/-- **`π(N)`**, the number of primes `≤ N`. -/
def primePi : Nat → Nat
  | 0 => 0
  | N + 1 => primePi N + cond (isPrimeB (N + 1)) 1 0

/-- `π(N)` as a real number. -/
abbrev piR (N : Nat) : R := R.ofQ (mq (primePi N))

theorem primePi_le : ∀ N, primePi N ≤ N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    have ih := primePi_le N
    show primePi N + cond (isPrimeB (N + 1)) 1 0 ≤ N + 1
    cases isPrimeB (N + 1) <;> simp only [cond] <;> omega

theorem piR_nonneg (N : Nat) : R.Le (R.ofQ 0) (piR N) := R.ofQ_le (ofInt_nonneg _)

theorem mq_succ_eqv (a : Nat) : R.Eqv (R.ofQ (mq (a + 1))) (R.ofQ (mq a) + R.ofQ 1) :=
  RE.eqv [] (e1 := .const (mq (a + 1))) (e2 := .add (.const (mq a)) (.const 1)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-- **`θ(N) ≤ π(N) log(N+1)`.** -/
theorem theta_le_pi : ∀ N, R.Le (R.theta N) (piR N * R.lnat N)
  | 0 => R.le_of_eqv (RE.eqv [R.lnat 0] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0))
      fun v => by qr2)
  | N + 1 => by
    have ih := theta_le_pi N
    have hl := R.lnat_le (Nat.le_succ N)
    have hp := piR_nonneg N
    change R.Le (R.theta N + cond (isPrimeB (N + 1)) (R.lnat N) (R.ofQ 0))
      (R.ofQ (mq (primePi N + cond (isPrimeB (N + 1)) 1 0)) * R.lnat (N + 1))
    cases isPrimeB (N + 1)
    · simp only [cond, Nat.add_zero]
      exact R.le_trans (R.le_of_eqv (RE.eqv [R.theta N] (e1 := .add (.var 0) (.const 0))
        (e2 := .var 0) fun v => by qr2)) (R.le_trans ih (R.mul_le_mul_left' hp hl))
    · simp only [cond]
      refine R.le_trans (R.add_le_add (R.le_trans ih (R.mul_le_mul_left' hp hl)) hl)
        (R.le_of_eqv ?_)
      exact R.eqv_trans (RE.eqv [piR N, R.lnat (N + 1)]
        (e1 := .add (.mul (.var 0) (.var 1)) (.var 1))
        (e2 := .mul (.add (.var 0) (.const 1)) (.var 1)) fun v => by qringc)
        (R.mul_respects (R.eqv_symm (mq_succ_eqv _)) (R.eqv_refl _))

/-- **`π(M+d) log(M+1) ≤ θ(M+d) − θ(M) + π(M) log(M+1)`.** -/
theorem pi_split (M : Nat) : ∀ d, R.Le (piR (M + d) * R.lnat M)
    ((R.theta (M + d) + -R.theta M) + piR M * R.lnat M)
  | 0 => R.le_of_eqv (RE.eqv [R.theta M, piR M * R.lnat M] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.neg (.var 0))) (.var 1)) fun v => by qring)
  | d + 1 => by
    have ih := pi_split M d
    have hl := R.lnat_le (Nat.le_add_right M d)
    change R.Le (R.ofQ (mq (primePi (M + d) + cond (isPrimeB (M + d + 1)) 1 0)) * R.lnat M)
      ((R.theta (M + d) + cond (isPrimeB (M + d + 1)) (R.lnat (M + d)) (R.ofQ 0) + -R.theta M) +
        piR M * R.lnat M)
    cases isPrimeB (M + d + 1)
    · simp only [cond, Nat.add_zero]
      exact R.le_trans ih (R.le_of_eqv (RE.eqv [R.theta (M + d), R.theta M, piR M * R.lnat M]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 2))
        (e2 := .add (.add (.add (.var 0) (.const 0)) (.neg (.var 1))) (.var 2)) fun v => by qr2))
    · simp only [cond]
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (mq_succ_eqv _)
        (R.eqv_refl _)) (RE.eqv [piR (M + d), R.lnat M]
          (e1 := .mul (.add (.var 0) (.const 1)) (.var 1))
          (e2 := .add (.mul (.var 0) (.var 1)) (.var 1)) fun v => by qringc)))
        (R.le_trans (R.add_le_add ih hl) (R.le_of_eqv ?_))
      exact RE.eqv [R.theta (M + d), R.theta M, piR M * R.lnat M, R.lnat (M + d)]
        (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
        (e2 := .add (.add (.add (.var 0) (.var 3)) (.neg (.var 1))) (.var 2)) fun v => by qring

/-- **`π(N) log(M+1) ≤ θ(N) + M log(M+1)`** for `M ≤ N`. -/
theorem pi_upper {M N : Nat} (h : M ≤ N) :
    R.Le (piR N * R.lnat M) (R.theta N + R.ofQ (mq M) * R.lnat M) := by
  have hs := pi_split M (N - M)
  have e : M + (N - M) = N := by omega
  rw [e] at hs
  have hθ := R.theta_nonneg M
  have hpm : R.Le (piR M * R.lnat M) (R.ofQ (mq M) * R.lnat M) :=
    R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (primePi_le M)))) (R.lnat_nonneg M)
  refine R.le_trans hs (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg hθ))
    hpm) (R.le_of_eqv (RE.eqv [R.theta N, R.ofQ (mq M) * R.lnat M]
      (e1 := .add (.add (.var 0) (.neg (.const 0))) (.var 1)) (e2 := .add (.var 0) (.var 1))
      fun v => by qr2)))

/-! ## Logarithms of powers of two -/

theorem lnat_pow2 (a : Nat) : R.Eqv (R.lnat (2 ^ a - 1)) (R.ofQ (mq a) * R.lnat 1) := by
  have e : 2 ^ a - 1 + 1 = (1 + 1) ^ a := by
    have := Nat.one_le_two_pow (n := a)
    rw [show (1 + 1 : Nat) = 2 from rfl]; omega
  have h1 : R.Eqv (R.exp (R.lnat (2 ^ a - 1))) (R.exp (R.ofQ (mq a) * R.lnat 1)) := by
    refine R.eqv_trans (R.exp_lnat _) (R.eqv_trans ?_ (R.eqv_symm (R.exp_mul_lnat 1 a)))
    rw [e]; exact R.eqv_refl _
  exact R.le_antisymm (R.le_of_exp_le (R.le_of_eqv h1)) (R.le_of_exp_le (R.le_of_eqv
    (R.eqv_symm h1)))

theorem lnat_le_bits {N a : Nat} (h : N + 1 ≤ 2 ^ a) :
    R.Le (R.lnat N) (R.ofQ (mq a) * R.lnat 1) :=
  R.le_trans (R.lnat_le (by omega)) (R.le_of_eqv (lnat_pow2 a))

theorem lnat_ge_bits {M a : Nat} (h : 2 ^ a ≤ M + 1) :
    R.Le (R.ofQ (mq a) * R.lnat 1) (R.lnat M) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (lnat_pow2 a))) (R.lnat_le (by omega))

/-! ## The integer bookkeeping -/

theorem sq_le_pow2 : ∀ c, 4 ≤ c → c * c ≤ 2 ^ c
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, h => absurd h (by omega)
  | 4, _ => by decide
  | c + 5, _ => by
    have ih := sq_le_pow2 (c + 4) (by omega)
    have e1 : (c + 5) * (c + 5) = (c + 4) * (c + 4) + 2 * c + 9 := by iring
    have e2 : 2 ^ (c + 5) = 2 ^ (c + 4) + 2 ^ (c + 4) := by
      rw [Nat.pow_succ]; omega
    have e3 : (c + 4) * (c + 4) = c * c + 8 * c + 16 := by iring
    rw [e1, e2]; omega

/-- The shift `c = ⌊(b − D − 1)/(D+2)⌋`. -/
abbrev cShift (D b : Nat) : Nat := (b - D - 1) / (D + 2)

/-- The bit threshold. -/
abbrev B0 (D : Nat) : Nat := (D + 2) * (4 * ((D + 2) * (D + 2)) + 5) + D + 1

theorem shift_ratio {D b : Nat} (hb : D + 1 ≤ b) :
    (D + 1) * (b + 1) ≤ (D + 2) * (b - cShift D b) := by
  have h := Nat.div_mul_le_self (b - D - 1) (D + 2)
  have e2 : (b - D - 1) / (D + 2) * (D + 2) = (D + 2) * cShift D b := Nat.mul_comm _ _
  have e : (D + 2) * (b - cShift D b) = (D + 2) * b - (D + 2) * cShift D b := Nat.mul_sub _ _ _
  have e3 : (D + 2) * b = (D + 1) * b + b := by iring
  have e4 : (D + 1) * (b + 1) = (D + 1) * b + (D + 1) := by iring
  omega

theorem shift_big {D b : Nat} (hb : B0 D ≤ b) : (D + 1) * (b + 1) ≤ 2 ^ cShift D b := by
  unfold B0 at hb
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (D + 2) * (D + 2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cShift D b := ⟨_, rfl⟩
  have hc1 : 4 * Q + 5 ≤ c := by
    rw [hc, hQ]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by
      have e : (4 * ((D + 2) * (D + 2)) + 5) * (D + 2) = (D + 2) * (4 * ((D + 2) * (D + 2)) + 5) :=
        Nat.mul_comm _ _
      omega)
  have hlt : b - D - 1 < (D + 2) * (c + 1) := by
    rw [hc]; exact Nat.lt_mul_div_succ _ (by omega)
  have hb1 : b + 1 ≤ (D + 2) * (c + 2) := by
    have e : (D + 2) * (c + 2) = (D + 2) * (c + 1) + (D + 2) := by iring
    omega
  have h1 : (D + 1) * (b + 1) ≤ (D + 2) * ((D + 2) * (c + 2)) :=
    Nat.mul_le_mul (by omega) hb1
  have e1 : (D + 2) * ((D + 2) * (c + 2)) = Q * c + 2 * Q := by rw [hQ]; iring
  have h2 : (4 * Q + 5) * c ≤ c * c := Nat.mul_le_mul_right c hc1
  have e2 : (4 * Q + 5) * c = 4 * (Q * c) + 5 * c := by iring
  have hQc : Q ≤ Q * c := Nat.le_mul_of_pos_right Q (by omega)
  have h3 := sq_le_pow2 c (by omega)
  rw [← hc]; omega

/-! ## Rational facts -/

theorem qfloor (N K D : Nat) (h : D + 1 ≤ K) : Q.Le (mq (N / K)) (mq N * invSucc D) := by
  have h1 : N / K * (D + 1) ≤ N / K * K := Nat.mul_le_mul_left _ h
  have h2 := Nat.div_mul_le_self N K
  have h3 : ((N / K * (D + 1) : Nat) : Int) ≤ (N : Int) := Int.ofNat_le.2 (by omega)
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, Int.natCast_mul] at h3 ⊢
  push_cast at h3 ⊢
  iring_nf at h3 ⊢
  omega

theorem qfinal (D : Nat) :
    Q.Le (invSucc D * (mq (D + 2) * (1 + mq 3 * invSucc D))) (1 + mq 7 * invSucc D) := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  push_cast
  iring_nf
  have h : (0 : Int) ≤ (D : Int) ^ 2 := by
    exact Int.pow_nonneg (Int.natCast_nonneg D)
  omega

theorem q_inv_mul (D : Nat) : Q.Eqv (invSucc D * mq (D + 1)) 1 := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `x ≤ y/(D+1)` from `(D+1) x ≤ y`. -/
theorem div_le_of {x y : R} {D : Nat} (h : R.Le (R.ofQ (mq (D + 1)) * x) y) :
    R.Le x (R.ofQ (invSucc D) * y) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [x] (e1 := .var 0)
    (e2 := .mul (.mul (.const (invSucc D)) (.const (mq (D + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)) (RE.eqv [x]
      (e1 := .mul (.mul (.const (invSucc D)) (.const (mq (D + 1)))) (.var 0))
      (e2 := .mul (.const (invSucc D)) (.mul (.const (mq (D + 1))) (.var 0))) fun v => by qr2)))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg D)) h)

theorem mq_mul_eqv (a b : Nat) : R.Eqv (R.ofQ (mq (a * b))) (R.ofQ (mq a) * R.ofQ (mq b)) :=
  RE.eqv [] (e1 := .const (mq (a * b))) (e2 := .mul (.const (mq a)) (.const (mq b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-! ## The prime number theorem -/

/-- **The explicit threshold.** -/
def NPi (D : Nat) : Nat := NU D + NL D + 2 ^ B0 D

/-- **The prime number theorem** `π(N) log(N+1) ~ N`, with an explicit threshold:
  `|π(N) log(N+1) − N| ≤ 7N/(D+1)` for `N ≥ NPi D`. -/
theorem pnt_pi (D : Nat) : ∀ N, NPi D ≤ N →
    R.Le (R.abs (piR N * R.lnat N + -R.ofQ (mq N))) (R.ofQ (mq N * (mq 7 * invSucc D))) := by
  intro N hN
  unfold NPi at hN
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ B0 D := ⟨_, rfl⟩
  rw [← hP] at hN
  have hu := theta_upper D N (by omega)
  have hl := theta_lower D N (by omega)
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := B0 D); omega
  have hb : B0 D ≤ Nat.log2 N := (Nat.le_log2 hN0).2 (by rw [← hP]; omega)
  have hN1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hN2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le hN0
  generalize Nat.log2 N = b at hb hN1 hN2
  have hbD : D + 1 ≤ b := by unfold B0 at hb; omega
  obtain ⟨c, hc⟩ : ∃ c, c = cShift D b := ⟨_, rfl⟩
  have hcb : c ≤ b := by rw [hc]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = N / 2 ^ c := ⟨_, rfl⟩
  have hMc : M * 2 ^ c ≤ N := hM ▸ Nat.div_mul_le_self N (2 ^ c)
  have hM2 : 2 ^ (b - c) ≤ M := by
    rw [hM]; refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos c)).2 ?_
    rw [← Nat.pow_add, Nat.sub_add_cancel hcb]; exact hN2
  have hMN : M ≤ N := hM ▸ Nat.div_le_self _ _
  have hL20 := R.lnat_nonneg 1
  have hL21 : R.Le (R.lnat 1) (R.ofQ (mq 1)) := R.lnat_le_nat 1
  have hlogN := lnat_le_bits (N := N) (a := b + 1) (by omega)
  have hlogM := lnat_ge_bits (M := M) (a := b - c) (by omega)
  -- `(D+1) log(N+1) ≤ (D+2) log(M+1)`
  have hratio : R.Le (R.ofQ (mq (D + 1)) * R.lnat N) (R.ofQ (mq (D + 2)) * R.lnat M) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hlogN) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.lnat 1]
      (e1 := .mul (.const (mq (D + 1))) (.mul (.const (mq (b + 1))) (.var 0)))
      (e2 := .mul (.mul (.const (mq (D + 1))) (.const (mq (b + 1)))) (.var 0)) fun v => by qr2)
      (R.mul_respects (R.eqv_symm (mq_mul_eqv _ _)) (R.eqv_refl _)))) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (hc ▸ shift_ratio hbD)))) hL20) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (mq_mul_eqv _ _)
      (R.eqv_refl _)) (RE.eqv [R.lnat 1]
        (e1 := .mul (.mul (.const (mq (D + 2))) (.const (mq (b - c)))) (.var 0))
        (e2 := .mul (.const (mq (D + 2))) (.mul (.const (mq (b - c))) (.var 0)))
        fun v => by qr2))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hlogM)
  -- `(D+1) M log(M+1) ≤ N`
  have hML : R.Le (R.ofQ (mq (D + 1)) * (R.ofQ (mq M) * R.lnat M)) (R.ofQ (mq N)) := by
    have h1 : R.Le (R.lnat M) (R.ofQ (mq (b + 1))) := R.le_trans (R.lnat_le hMN)
      (R.le_trans hlogN (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hL21)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (b + 1))) (.const (mq 1)))
          (e2 := .const (mq (b + 1))) fun v => by qr2))))
    have hn : M * ((D + 1) * (b + 1)) ≤ N :=
      Nat.le_trans (Nat.mul_le_mul_left M (hc ▸ shift_big hb)) hMc
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1)) (R.le_trans (R.le_of_eqv ?_)
        (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hn))))
    exact RE.eqv [] (e1 := .mul (.const (mq (D + 1))) (.mul (.const (mq M))
      (.const (mq (b + 1))))) (e2 := .const (mq (M * ((D + 1) * (b + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring)
  -- the upper bound
  have hpu := pi_upper hMN
  have hX1 : R.Le (R.ofQ (mq (D + 1)) * (piR N * R.lnat N))
      (R.ofQ (mq (D + 2)) * (R.theta N + R.ofQ (mq M) * R.lnat M)) := by
    have hp := piR_nonneg N
    have e1 : R.Eqv (R.ofQ (mq (D + 1)) * (piR N * R.lnat N))
        (piR N * (R.ofQ (mq (D + 1)) * R.lnat N)) :=
      RE.eqv [piR N, R.lnat N] (e1 := .mul (.const (mq (D + 1))) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.var 0) (.mul (.const (mq (D + 1))) (.var 1))) fun v => by qring
    have e2 : R.Eqv (piR N * (R.ofQ (mq (D + 2)) * R.lnat M))
        (R.ofQ (mq (D + 2)) * (piR N * R.lnat M)) :=
      RE.eqv [piR N, R.lnat M] (e1 := .mul (.var 0) (.mul (.const (mq (D + 2))) (.var 1)))
        (e2 := .mul (.const (mq (D + 2))) (.mul (.var 0) (.var 1))) fun v => by qring
    have h1 : R.Le (piR N * (R.ofQ (mq (D + 1)) * R.lnat N))
        (piR N * (R.ofQ (mq (D + 2)) * R.lnat M)) := R.mul_le_mul_left' hp hratio
    have h2 : R.Le (R.ofQ (mq (D + 2)) * (piR N * R.lnat M))
        (R.ofQ (mq (D + 2)) * (R.theta N + R.ofQ (mq M) * R.lnat M)) :=
      R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hpu
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans h1 (R.le_trans (R.le_of_eqv e2) h2))
  have hsum : R.Le (R.theta N + R.ofQ (mq M) * R.lnat M)
      (R.ofQ (mq N * (1 + mq 3 * invSucc D))) := by
    have ht : R.Le (R.theta N) (R.ofQ (mq N + mq 2 * (mq N * invSucc D))) :=
      R.le_trans hu (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (mq (N + 2 * (N / (D + 1))))
        (mq N + mq 2 * mq (N / (D + 1))) by
          unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
          first | iring | (push_cast; iring))) (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left' (ofInt_nonneg _)
            (qfloor N (D + 1) D (Nat.le_refl _))))))
    have hm := div_le_of hML
    refine R.le_trans (R.add_le_add ht hm) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq N + mq 2 * (mq N * invSucc D)))
        (.mul (.const (invSucc D)) (.const (mq N))))
      (e2 := .const (mq N * (1 + mq 3 * invSucc D))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
          ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          Int.natCast_mul]; first | iring | (push_cast; iring)))
  have hX : R.Le (piR N * R.lnat N) (R.ofQ (mq N * (1 + mq 7 * invSucc D))) := by
    refine R.le_trans (div_le_of (R.le_trans hX1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      hsum))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc D)) (.mul (.const (mq (D + 2)))
          (.const (mq N * (1 + mq 3 * invSucc D)))))
        (e2 := .const (mq N * (invSucc D * (mq (D + 2) * (1 + mq 3 * invSucc D)))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
            ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
              (qfinal D))))
  -- the lower bound
  have hF : 2 * (N / (D + 2)) ≤ N := by
    have := Nat.div_mul_le_self N (D + 2)
    have h' : N / (D + 2) * 2 ≤ N / (D + 2) * (D + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨F, hFd⟩ : ∃ F, F = N / (D + 2) := ⟨_, rfl⟩
  rw [← hFd] at hl hF
  obtain ⟨B, hB⟩ : ∃ B, B + 2 * F = N := ⟨N - 2 * F, by omega⟩
  have hBe : N - 2 * F = B := by omega
  rw [hBe] at hl
  have hlow := R.le_trans hl (theta_le_pi N)
  have hFq : Q.Le (mq F) (mq N * invSucc D) := hFd ▸ qfloor N (D + 2) D (by omega)
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add hX (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq N * (1 + mq 7 * invSucc D))) (.neg (.const (mq N))))
      (e2 := .const (mq N * (mq 7 * invSucc D))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)))
  · have hq : Q.Le (mq N + -mq B) (mq N * (mq 7 * invSucc D)) := by
      refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (mq N + -mq B) (mq 2 * mq F) by
        rw [← hB]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))
        (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) hFq) ?_)
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast
      iring_nf
      have h0 : (0 : Int) ≤ (N : Int) * (D : Int) := Int.mul_nonneg (Int.natCast_nonneg _)
        (Int.natCast_nonneg _)
      omega
    refine R.le_trans (R.le_of_eqv (RE.eqv [piR N * R.lnat N]
      (e1 := .neg (.add (.var 0) (.neg (.const (mq N)))))
      (e2 := .add (.const (mq N)) (.neg (.var 0))) fun v => by qring)) (R.le_trans
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hlow)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq N)) (.neg (.const (mq B))))
          (e2 := .const (mq N + -mq B)) fun _ => Q.eqv_refl _)) (R.ofQ_le hq)))

end Cx

end TDLean.Constructive
