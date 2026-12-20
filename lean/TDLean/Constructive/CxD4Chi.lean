/-
  TDLean.Constructive.CxD4Chi -- the character `χ₄` and its partial sums `T(M) = Σ_{m ≤ M} χ₄(m)/m`.

  * `Cx.d4c n = χ₄(n)` (`1`, `−1`, `0` for `n ≡ 1, 3`, even), **completely multiplicative**
    (`Cx.d4c_mul`).
  * `Cx.d4T M = Σ_{m ≤ M} χ₄(m)/m`, and **`2/3 ≤ T(M) ≤ 1` for every `M ≥ 1`** (`Cx.d4T_bounds`), by the
    invariant `2/3 ≤ T(4J+4)`, `T(4J+4) + 1/(4J+5) ≤ 1` (pairs `1/(4j+1) − 1/(4j+3)` are positive, pairs
    `1/(4j+3) − 1/(4j+5)` are positive). No limit `L(1, χ₄)` is needed downstream.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertens1
import TDLean.Constructive.CxLogSieve

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Rational-coefficient identities over `RE` with symbolic `Nat` constants. -/
local macro "d4q" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, Int.natCast_one, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))

/-! ## `χ₄` -/

/-- `χ₄(n)`. -/
def d4c (n : Nat) : Int := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem d4c_tab : ∀ x, x < 4 → ∀ y, y < 4 →
    (if x * y % 4 = 1 then (1 : Int) else if x * y % 4 = 3 then -1 else 0) =
      (if x % 4 = 1 then (1 : Int) else if x % 4 = 3 then -1 else 0) *
        (if y % 4 = 1 then (1 : Int) else if y % 4 = 3 then -1 else 0) := by decide

/-- **`χ₄` is completely multiplicative.** -/
theorem d4c_mul (a b : Nat) : d4c (a * b) = d4c a * d4c b := by
  have h := d4c_tab (a % 4) (Nat.mod_lt _ (by decide)) (b % 4) (Nat.mod_lt _ (by decide))
  have hm : a * b % 4 = a % 4 * (b % 4) % 4 := Nat.mul_mod a b 4
  have ha : a % 4 % 4 = a % 4 := Nat.mod_mod _ _
  have hb : b % 4 % 4 = b % 4 := Nat.mod_mod _ _
  unfold d4c; rw [hm]; rw [ha, hb] at h; exact h

theorem d4c_bd (n : Nat) : -1 ≤ d4c n ∧ d4c n ≤ 1 := by
  unfold d4c
  by_cases h1 : n % 4 = 1
  · rw [if_pos h1]; exact ⟨by decide, by decide⟩
  · rw [if_neg h1]
    by_cases h3 : n % 4 = 3
    · rw [if_pos h3]; exact ⟨by decide, by decide⟩
    · rw [if_neg h3]; exact ⟨by decide, by decide⟩

theorem d4c_r1 (J : Nat) : d4c (4 * J + 1) = 1 := by unfold d4c; rw [if_pos (by omega)]
theorem d4c_r3 (J : Nat) : d4c (4 * J + 3) = -1 := by
  unfold d4c; rw [if_neg (by omega), if_pos (by omega)]
theorem d4c_r0 (J : Nat) : d4c (4 * J) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
theorem d4c_r2 (J : Nat) : d4c (4 * J + 2) = 0 := by
  unfold d4c; rw [if_neg (by omega), if_neg (by omega)]

/-! ## `T(M) = Σ_{m ≤ M} χ₄(m)/m` -/

/-- `χ₄(m+1)/(m+1)`. -/
def d4t (m : Nat) : Q := ofInt (d4c (m + 1)) * invSucc m

/-- `T(M) = Σ_{m < M} χ₄(m+1)/(m+1)`. -/
def d4T (M : Nat) : R := R.fsum (fun m => R.ofQ (d4t m)) M

theorem d4inv_le {a b : Nat} (h : a ≤ b) : Q.Le (invSucc b) (invSucc a) := by
  unfold Q.Le; simp only [invSucc]; omega

/-- One period: `T(4J+8) = T(4J+4) + 1/(4J+5) − 1/(4J+7)`. -/
theorem d4T_step (J : Nat) :
    R.Eqv (d4T (4 * J + 8)) (d4T (4 * J + 4) + R.ofQ (invSucc (4 * J + 4)) + -R.ofQ (invSucc (4 * J + 6))) := by
  show R.Eqv ((((d4T (4 * J + 4) + R.ofQ (d4t (4 * J + 4))) + R.ofQ (d4t (4 * J + 5))) +
      R.ofQ (d4t (4 * J + 6))) + R.ofQ (d4t (4 * J + 7))) _
  unfold d4t
  have h1 : d4c (4 * J + 4 + 1) = 1 := by unfold d4c; rw [if_pos (by omega)]
  have h2 : d4c (4 * J + 5 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  have h3 : d4c (4 * J + 6 + 1) = -1 := by unfold d4c; rw [if_neg (by omega), if_pos (by omega)]
  have h4 : d4c (4 * J + 7 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, h3, h4]
  exact RE.eqv [d4T (4 * J + 4)]
    (e1 := .add (.add (.add (.add (.var 0) (.const (ofInt 1 * invSucc (4 * J + 4))))
      (.const (ofInt 0 * invSucc (4 * J + 5)))) (.const (ofInt (-1) * invSucc (4 * J + 6))))
      (.const (ofInt 0 * invSucc (4 * J + 7))))
    (e2 := .add (.add (.var 0) (.const (invSucc (4 * J + 4)))) (.neg (.const (invSucc (4 * J + 6)))))
    fun v => by d4q

theorem d4T_four : R.Eqv (d4T 4) (R.ofQ ⟨2, 3, by decide⟩) :=
  RE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const (d4t 0))) (.const (d4t 1))) (.const (d4t 2)))
    (.const (d4t 3))) (e2 := .const ⟨2, 3, by decide⟩) fun v => by
      simp only [RE.ev]; unfold Q.Eqv d4t; decide

theorem d4le_add_sub {A a c : R} (h : R.Le c a) : R.Le A (A + a + -c) :=
  R.le_of_eqv_of_le (RE.eqv [A] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by d4q)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl A) (R.sub_nonneg h))
      (RE.eqv [A, a, c] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 2))))
        (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by d4q))

theorem d4sub_nonpos {e c : R} (h : R.Le e c) : R.Le (e + -c) (R.ofQ 0) :=
  R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (-c)))
    (RE.eqv [c] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by d4q)

/-- **The invariant**: `2/3 ≤ T(4J+4)` and `T(4J+4) + 1/(4J+5) ≤ 1`. -/
theorem d4T_inv : ∀ J, R.Le (R.ofQ ⟨2, 3, by decide⟩) (d4T (4 * J + 4)) ∧
    R.Le (d4T (4 * J + 4) + R.ofQ (invSucc (4 * J + 4))) (R.ofQ 1)
  | 0 => ⟨R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm d4T_four),
      R.le_of_eqv_of_le (R.add_respects d4T_four (R.eqv_refl _)) (R.le_of_eqv_of_le R.ofQ_add
        (R.ofQ_le (by unfold Q.Le; decide)))⟩
  | J + 1 => by
    obtain ⟨ih1, ih2⟩ := d4T_inv J
    have e := d4T_step J
    rw [show 4 * (J + 1) + 4 = 4 * J + 8 by omega]
    have hc : R.Le (R.ofQ (invSucc (4 * J + 6))) (R.ofQ (invSucc (4 * J + 4))) := R.ofQ_le (d4inv_le (by omega))
    have he : R.Le (R.ofQ (invSucc (4 * J + 8))) (R.ofQ (invSucc (4 * J + 6))) := R.ofQ_le (d4inv_le (by omega))
    refine ⟨R.le_trans ih1 (R.le_of_le_of_eqv (d4le_add_sub hc) (R.eqv_symm e)), ?_⟩
    refine R.le_trans (R.le_of_eqv_of_le (R.add_respects e (R.eqv_refl _)) ?_) ih2
    generalize d4T (4 * J + 4) = A
    generalize R.ofQ (invSucc (4 * J + 4)) = a at hc
    generalize R.ofQ (invSucc (4 * J + 6)) = c at hc he
    generalize R.ofQ (invSucc (4 * J + 8)) = e at he
    refine R.le_of_eqv_of_le (RE.eqv [A, a, c, e] (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.var 3))
      (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 3) (.neg (.var 2)))) fun v => by d4q) ?_
    refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (d4sub_nonpos he)) ?_
    exact RE.eqv [A, a] (e1 := .add (.add (.var 0) (.var 1)) (.const 0)) (e2 := .add (.var 0) (.var 1))
      fun v => by d4q

theorem d4T_5 (J : Nat) : R.Eqv (d4T (4 * J + 5)) (d4T (4 * J + 4) + R.ofQ (invSucc (4 * J + 4))) := by
  show R.Eqv (d4T (4 * J + 4) + R.ofQ (d4t (4 * J + 4))) _
  unfold d4t
  have h1 : d4c (4 * J + 4 + 1) = 1 := by unfold d4c; rw [if_pos (by omega)]
  rw [h1]
  exact RE.eqv [d4T (4 * J + 4)] (e1 := .add (.var 0) (.const (ofInt 1 * invSucc (4 * J + 4))))
    (e2 := .add (.var 0) (.const (invSucc (4 * J + 4)))) fun v => by d4q

theorem d4T_6 (J : Nat) : R.Eqv (d4T (4 * J + 6)) (d4T (4 * J + 5)) := by
  show R.Eqv (d4T (4 * J + 5) + R.ofQ (d4t (4 * J + 5))) _
  unfold d4t
  have h2 : d4c (4 * J + 5 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h2]
  exact RE.eqv [d4T (4 * J + 5)] (e1 := .add (.var 0) (.const (ofInt 0 * invSucc (4 * J + 5))))
    (e2 := .var 0) fun v => by d4q

theorem d4T_7 (J : Nat) : R.Eqv (d4T (4 * (J + 1) + 4)) (d4T (4 * J + 7)) := by
  rw [show 4 * (J + 1) + 4 = 4 * J + 7 + 1 by omega]
  show R.Eqv (d4T (4 * J + 7) + R.ofQ (d4t (4 * J + 7))) _
  unfold d4t
  have h2 : d4c (4 * J + 7 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h2]
  exact RE.eqv [d4T (4 * J + 7)] (e1 := .add (.var 0) (.const (ofInt 0 * invSucc (4 * J + 7))))
    (e2 := .var 0) fun v => by d4q

theorem d4T_small : R.Eqv (d4T 1) (R.ofQ 1) ∧ R.Eqv (d4T 2) (R.ofQ 1) ∧ R.Eqv (d4T 3) (R.ofQ ⟨2, 3, by decide⟩) :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.const (d4t 0))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv d4t; decide,
   RE.eqv [] (e1 := .add (.add (.const 0) (.const (d4t 0))) (.const (d4t 1))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv d4t; decide,
   RE.eqv [] (e1 := .add (.add (.add (.const 0) (.const (d4t 0))) (.const (d4t 1))) (.const (d4t 2)))
      (e2 := .const ⟨2, 3, by decide⟩) fun v => by simp only [RE.ev]; unfold Q.Eqv d4t; decide⟩

theorem d4inv_nn (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg n)

/-- **`2/3 ≤ T(M) ≤ 1` for `M ≥ 1`.** -/
theorem d4T_bounds {M : Nat} (hM : 1 ≤ M) :
    R.Le (R.ofQ ⟨2, 3, by decide⟩) (d4T M) ∧ R.Le (d4T M) (R.ofQ 1) := by
  have h23 : R.Le (R.ofQ ⟨2, 3, by decide⟩) (R.ofQ 1) := R.ofQ_le (by unfold Q.Le; decide)
  obtain ⟨s1, s2, s3⟩ := d4T_small
  match M, hM with
  | 1, _ => exact ⟨R.le_of_le_of_eqv h23 (R.eqv_symm s1), R.le_of_eqv s1⟩
  | 2, _ => exact ⟨R.le_of_le_of_eqv h23 (R.eqv_symm s2), R.le_of_eqv s2⟩
  | 3, _ => exact ⟨R.le_of_eqv (R.eqv_symm s3), R.le_of_eqv_of_le s3 h23⟩
  | M + 4, _ =>
    have hM' : M + 4 = 4 * (M / 4) + 4 + M % 4 := by omega
    have hr : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
    generalize M / 4 = J at hM'
    obtain ⟨i1, i2⟩ := d4T_inv J
    have ha := d4inv_nn (4 * J + 4)
    have lo : R.Le (d4T (4 * J + 4)) (d4T (4 * J + 4) + R.ofQ (invSucc (4 * J + 4))) :=
      R.le_of_eqv_of_le (RE.eqv [d4T (4 * J + 4)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by d4q) (R.add_le_add (R.le_refl _) ha)
    have up : R.Le (d4T (4 * J + 4)) (R.ofQ 1) := R.le_trans lo i2
    rcases hr with h | h | h | h <;> rw [hM', h]
    · exact ⟨i1, up⟩
    · exact ⟨R.le_trans i1 (R.le_of_le_of_eqv lo (R.eqv_symm (d4T_5 J))), R.le_of_eqv_of_le (d4T_5 J) i2⟩
    · exact ⟨R.le_trans i1 (R.le_of_le_of_eqv lo (R.eqv_symm (R.eqv_trans (d4T_6 J) (d4T_5 J)))),
        R.le_of_eqv_of_le (R.eqv_trans (d4T_6 J) (d4T_5 J)) i2⟩
    · obtain ⟨j1, j2⟩ := d4T_inv (J + 1)
      have lo' : R.Le (d4T (4 * (J + 1) + 4)) (d4T (4 * (J + 1) + 4) + R.ofQ (invSucc (4 * (J + 1) + 4))) :=
        R.le_of_eqv_of_le (RE.eqv [d4T (4 * (J + 1) + 4)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
          fun v => by d4q) (R.add_le_add (R.le_refl _) (d4inv_nn _))
      exact ⟨R.le_of_le_of_eqv j1 (d4T_7 J), R.le_of_eqv_of_le (R.eqv_symm (d4T_7 J)) (R.le_trans lo' j2)⟩

/-! ## An abstract alternating invariant -/

/-- If `S(J+1) = S(J) + a(2J) − a(2J+1)` and `a` is nonincreasing, then `S(0) ≤ S(J)` and
  `S(J) + a(2J) ≤ S(0) + a(0)`. -/
theorem d4alt (S a : Nat → R) (hs : ∀ J, R.Eqv (S (J + 1)) (S J + a (2 * J) + -a (2 * J + 1)))
    (hm : ∀ k, R.Le (a (k + 1)) (a k)) : ∀ J, R.Le (S 0) (S J) ∧ R.Le (S J + a (2 * J)) (S 0 + a 0)
  | 0 => ⟨R.le_refl _, R.le_refl _⟩
  | J + 1 => by
    obtain ⟨ih1, ih2⟩ := d4alt S a hs hm J
    have e := hs J
    have hc := hm (2 * J)
    have he := hm (2 * J + 1)
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by omega]
    refine ⟨R.le_trans ih1 (R.le_of_le_of_eqv (d4le_add_sub hc) (R.eqv_symm e)), ?_⟩
    refine R.le_trans (R.le_of_eqv_of_le (R.add_respects e (R.eqv_refl _)) ?_) ih2
    generalize S J = A
    generalize a (2 * J) = x at hc
    generalize a (2 * J + 1) = c at hc he
    generalize a (2 * J + 1 + 1) = y at he
    refine R.le_of_eqv_of_le (RE.eqv [A, x, c, y] (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.var 3))
      (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 3) (.neg (.var 2)))) fun v => by d4q) ?_
    refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (d4sub_nonpos he)) ?_
    exact RE.eqv [A, x] (e1 := .add (.add (.var 0) (.var 1)) (.const 0)) (e2 := .add (.var 0) (.var 1))
      fun v => by d4q

/-! ## `log 4 ≥ 1` and the monotonicity of `log n / n` for `n ≥ 5` -/

theorem d4lg4 : R.Le (R.ofQ 1) (R.lnat 3) := by
  have g0 := R.lnat_gap 0
  have g1 := R.lnat_gap 1
  have g2 := R.lnat_gap 2
  have z := R.lnat_zero
  refine R.le_trans ?_ (R.le_of_le_of_eqv (R.add_le_add (R.add_le_add (R.add_le_add g2 g1) g0) (R.le_of_eqv (R.eqv_symm z)))
    (RE.eqv [R.lnat 0, R.lnat 1, R.lnat 2, R.lnat 3]
      (e1 := .add (.add (.add (.add (.var 3) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        (.add (.var 1) (.neg (.var 0)))) (.var 0))
      (e2 := .var 3) fun v => by d4q))
  exact R.le_of_le_of_eqv (R.ofQ_le (by unfold Q.Le; decide))
    (R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_refl _))
      (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)))

/-- `log(m+7)/(m+7) ≤ log(m+5)/(m+5)`. -/
theorem d4g_mono (m : Nat) :
    R.Le (R.ofQ (invSucc (m + 6)) * R.lnat (m + 6)) (R.ofQ (invSucc (m + 4)) * R.lnat (m + 4)) := by
  have hx : R.Le (R.ofQ 1) (R.lnat (m + 4)) := R.le_trans d4lg4 (R.lnat_le (by omega))
  have i1 := R.lnat_inc_le (m + 5)
  have i2 := R.lnat_inc_le (m + 4)
  have hy : R.Le (R.lnat (m + 6)) (R.lnat (m + 4) + R.ofQ (invSucc (m + 5)) + R.ofQ (invSucc (m + 4))) := by
    refine R.le_of_eqv_of_le (RE.eqv [R.lnat (m + 4), R.lnat (m + 5), R.lnat (m + 6)] (e1 := .var 2)
      (e2 := .add (.add (.var 0) (.add (.var 2) (.neg (.var 1)))) (.add (.var 1) (.neg (.var 0)))) fun v => by d4q) ?_
    exact R.le_of_le_of_eqv (R.add_le_add (R.add_le_add (R.le_refl _) i1) i2) (R.eqv_refl _)
  have hp : R.Le (R.ofQ 0) (R.ofQ (invSucc (m + 6))) := d4inv_nn _
  refine R.le_trans (R.mul_le_mul_left' hp hy) ?_
  have hx1 := R.sub_nonneg hx
  generalize R.lnat (m + 4) = x at hx1 ⊢
  have hk : R.Le (R.ofQ 0) (R.ofQ (⟨2, (m + 5) * (m + 7), by simp only [Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)]⟩ : Q)) :=
    R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)
  have hl : R.Le (R.ofQ 0) (R.ofQ (⟨1, (m + 5) * (m + 6) * (m + 7), by simp only [Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)]⟩ : Q)) :=
    R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ (invSucc (m + 6)) * (x + R.ofQ (invSucc (m + 5)) + R.ofQ (invSucc (m + 4)))))
    (R.add_nonneg' (R.mul_nonneg hk hx1) hl)) ?_ |> fun h => R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (m + 6)) * (x + R.ofQ (invSucc (m + 5)) + R.ofQ (invSucc (m + 4)))] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by d4q)) h
  exact RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc (m + 6))) (.add (.add (.var 0) (.const (invSucc (m + 5)))) (.const (invSucc (m + 4)))))
      (.add (.mul (.const ⟨2, (m + 5) * (m + 7), by simp only [Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)]⟩) (.add (.var 0) (.neg (.const 1))))
        (.const ⟨1, (m + 5) * (m + 6) * (m + 7), by simp only [Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)]⟩)))
    (e2 := .mul (.const (invSucc (m + 4))) (.var 0)) fun v => by d4q

/-! ## `|Σ_{n ≤ N} χ₄(n) log n / n| ≤ 1` -/

/-- `L(N) = Σ_{n < N} χ₄(n+1) log(n+1)/(n+1)`. -/
def d4L (N : Nat) : R := R.fsum (fun n => R.ofQ (d4t n) * R.lnat n) N

/-- `a(k) = log(2k+5)/(2k+5)`. -/
def d4a (k : Nat) : R := R.ofQ (invSucc (2 * k + 4)) * R.lnat (2 * k + 4)

theorem d4a_mono (k : Nat) : R.Le (d4a (k + 1)) (d4a k) := by
  unfold d4a; rw [show 2 * (k + 1) + 4 = 2 * k + 6 by omega]; exact d4g_mono (2 * k)

theorem d4a_nn (k : Nat) : R.Le (R.ofQ 0) (d4a k) := R.mul_nonneg (d4inv_nn _) (R.lnat_nonneg _)

theorem d4L_step (J : Nat) :
    R.Eqv (d4L (4 * (J + 1) + 4)) (d4L (4 * J + 4) + d4a (2 * J) + -d4a (2 * J + 1)) := by
  rw [show 4 * (J + 1) + 4 = 4 * J + 4 + 1 + 1 + 1 + 1 by omega]
  show R.Eqv ((((d4L (4 * J + 4) + R.ofQ (d4t (4 * J + 4)) * R.lnat (4 * J + 4)) +
      R.ofQ (d4t (4 * J + 4 + 1)) * R.lnat (4 * J + 4 + 1)) + R.ofQ (d4t (4 * J + 4 + 1 + 1)) * R.lnat (4 * J + 4 + 1 + 1)) +
      R.ofQ (d4t (4 * J + 4 + 1 + 1 + 1)) * R.lnat (4 * J + 4 + 1 + 1 + 1)) _
  unfold d4t d4a
  have h1 : d4c (4 * J + 4 + 1) = 1 := by unfold d4c; rw [if_pos (by omega)]
  have h2 : d4c (4 * J + 4 + 1 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  have h3 : d4c (4 * J + 4 + 1 + 1 + 1) = -1 := by unfold d4c; rw [if_neg (by omega), if_pos (by omega)]
  have h4 : d4c (4 * J + 4 + 1 + 1 + 1 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, h3, h4, show 2 * (2 * J) + 4 = 4 * J + 4 by omega, show 2 * (2 * J + 1) + 4 = 4 * J + 4 + 1 + 1 by omega]
  exact RE.eqv [d4L (4 * J + 4), R.lnat (4 * J + 4), R.lnat (4 * J + 4 + 1), R.lnat (4 * J + 4 + 1 + 1),
      R.lnat (4 * J + 4 + 1 + 1 + 1)]
    (e1 := .add (.add (.add (.add (.var 0) (.mul (.const (ofInt 1 * invSucc (4 * J + 4))) (.var 1)))
      (.mul (.const (ofInt 0 * invSucc (4 * J + 4 + 1))) (.var 2)))
      (.mul (.const (ofInt (-1) * invSucc (4 * J + 4 + 1 + 1))) (.var 3)))
      (.mul (.const (ofInt 0 * invSucc (4 * J + 4 + 1 + 1 + 1))) (.var 4)))
    (e2 := .add (.add (.var 0) (.mul (.const (invSucc (4 * J + 4))) (.var 1)))
      (.neg (.mul (.const (invSucc (4 * J + 4 + 1 + 1))) (.var 3)))) fun v => by d4q

theorem d4L_inv (J : Nat) : R.Le (d4L 4) (d4L (4 * J + 4)) ∧ R.Le (d4L (4 * J + 4) + d4a (2 * J)) (d4L 4 + d4a 0) :=
  d4alt (fun J => d4L (4 * J + 4)) d4a d4L_step d4a_mono J

theorem d4t0 : d4t 0 = ofInt 1 * invSucc 0 := rfl
theorem d4t1 : d4t 1 = ofInt 0 * invSucc 1 := rfl
theorem d4t2 : d4t 2 = ofInt (-1) * invSucc 2 := rfl
theorem d4t3 : d4t 3 = ofInt 0 * invSucc 3 := rfl

local macro "d4v" : tactic => `(tactic| (simp only [d4t0, d4t1, d4t2, d4t3]; d4q))
local macro "d4d" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; decide))

theorem d4L_four : R.Eqv (d4L 4) (-(R.ofQ (invSucc 2) * R.lnat 2) + R.lnat 0) :=
  RE.eqv [R.lnat 0, R.lnat 1, R.lnat 2, R.lnat 3]
    (e1 := .add (.add (.add (.add (.const 0) (.mul (.const (d4t 0)) (.var 0))) (.mul (.const (d4t 1)) (.var 1)))
      (.mul (.const (d4t 2)) (.var 2))) (.mul (.const (d4t 3)) (.var 3)))
    (e2 := .add (.neg (.mul (.const (invSucc 2)) (.var 2))) (.var 0)) fun v => by
      d4v

theorem d4L_small : R.Eqv (d4L 1) (R.lnat 0) ∧ R.Eqv (d4L 2) (R.lnat 0) ∧ R.Eqv (d4L 3) (d4L 4) := by
  refine ⟨RE.eqv [R.lnat 0] (e1 := .add (.const 0) (.mul (.const (d4t 0)) (.var 0))) (e2 := .var 0) fun v => by
      d4v,
    RE.eqv [R.lnat 0, R.lnat 1] (e1 := .add (.add (.const 0) (.mul (.const (d4t 0)) (.var 0))) (.mul (.const (d4t 1)) (.var 1)))
      (e2 := .var 0) fun v => by
      d4v, ?_⟩
  show R.Eqv (d4L 3) (d4L 3 + R.ofQ (d4t 3) * R.lnat 3)
  exact RE.eqv [d4L 3, R.lnat 3] (e1 := .var 0) (e2 := .add (.var 0) (.mul (.const (d4t 3)) (.var 1))) fun v => by
    d4v

theorem d4L_5 (J : Nat) : R.Eqv (d4L (4 * J + 5)) (d4L (4 * J + 4) + d4a (2 * J)) := by
  show R.Eqv (d4L (4 * J + 4) + R.ofQ (d4t (4 * J + 4)) * R.lnat (4 * J + 4)) _
  unfold d4t d4a
  have h1 : d4c (4 * J + 4 + 1) = 1 := by unfold d4c; rw [if_pos (by omega)]
  rw [h1, show 2 * (2 * J) + 4 = 4 * J + 4 by omega]
  exact RE.eqv [d4L (4 * J + 4), R.lnat (4 * J + 4)] (e1 := .add (.var 0) (.mul (.const (ofInt 1 * invSucc (4 * J + 4))) (.var 1)))
    (e2 := .add (.var 0) (.mul (.const (invSucc (4 * J + 4))) (.var 1))) fun v => by d4q

theorem d4L_6 (J : Nat) : R.Eqv (d4L (4 * J + 6)) (d4L (4 * J + 5)) := by
  show R.Eqv (d4L (4 * J + 5) + R.ofQ (d4t (4 * J + 5)) * R.lnat (4 * J + 5)) _
  unfold d4t
  have h2 : d4c (4 * J + 5 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h2]
  exact RE.eqv [d4L (4 * J + 5), R.lnat (4 * J + 5)] (e1 := .add (.var 0) (.mul (.const (ofInt 0 * invSucc (4 * J + 5))) (.var 1)))
    (e2 := .var 0) fun v => by d4q

theorem d4L_7 (J : Nat) : R.Eqv (d4L (4 * (J + 1) + 4)) (d4L (4 * J + 7)) := by
  rw [show 4 * (J + 1) + 4 = 4 * J + 7 + 1 by omega]
  show R.Eqv (d4L (4 * J + 7) + R.ofQ (d4t (4 * J + 7)) * R.lnat (4 * J + 7)) _
  unfold d4t
  have h2 : d4c (4 * J + 7 + 1) = 0 := by unfold d4c; rw [if_neg (by omega), if_neg (by omega)]
  rw [h2]
  exact RE.eqv [d4L (4 * J + 7), R.lnat (4 * J + 7)] (e1 := .add (.var 0) (.mul (.const (ofInt 0 * invSucc (4 * J + 7))) (.var 1)))
    (e2 := .var 0) fun v => by d4q

/-- **`−1 ≤ Σ_{n ≤ N} χ₄(n) log n / n ≤ 1`** for every `N`. -/
theorem d4L_bounds (N : Nat) : R.Le (R.ofQ (-1)) (d4L N) ∧ R.Le (d4L N) (R.ofQ 1) := by
  -- the two constants: `−1 ≤ L(4)` and `L(4) + a(0) ≤ 1`
  have l2 : R.Le (R.lnat 2) (R.ofQ (mq 2)) := R.lnat_le_nat 2
  have l4 : R.Le (R.lnat 4) (R.ofQ (mq 4)) := R.lnat_le_nat 4
  have z := R.lnat_zero
  have n2 := R.lnat_nonneg 2
  have F1 : R.Le (R.ofQ (-1)) (d4L 4) := by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm d4L_four)
    refine R.le_trans ?_ (R.add_le_add (R.neg_le_neg (R.mul_le_mul_left' (d4inv_nn 2) l2)) (R.le_of_eqv (R.eqv_symm z)))
    exact R.le_of_le_of_eqv (R.ofQ_le (q := -(invSucc 2 * mq 2) + 0) (by unfold Q.Le; decide))
      (RE.eqv [] (e1 := .const (-(invSucc 2 * mq 2) + 0)) (e2 := .add (.neg (.mul (.const (invSucc 2)) (.const (mq 2)))) (.const 0))
        fun v => by d4d)
  have F2 : R.Le (d4L 4 + d4a 0) (R.ofQ 1) := by
    refine R.le_of_eqv_of_le (R.add_respects d4L_four (R.eqv_refl _)) ?_
    have hneg : R.Le (-(R.ofQ (invSucc 2) * R.lnat 2)) (R.ofQ 0) :=
      R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg (d4inv_nn 2) n2)) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by d4d)
    have ha : R.Le (d4a 0) (R.ofQ (invSucc 4 * mq 4)) :=
      R.le_of_le_of_eqv (R.mul_le_mul_left' (d4inv_nn 4) l4) (RE.eqv [] (e1 := .mul (.const (invSucc 4)) (.const (mq 4)))
        (e2 := .const (invSucc 4 * mq 4)) fun v => by d4d)
    refine R.le_trans (R.add_le_add (R.add_le_add hneg (R.le_of_eqv z)) ha) ?_
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.const 0) (.const 0)) (.const (invSucc 4 * mq 4)))
      (e2 := .const (invSucc 4 * mq 4)) fun v => by d4d) (R.ofQ_le (by unfold Q.Le; decide))
  have F3 : R.Le (d4L 4) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [d4L 4] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by d4q)
      (R.add_le_add (R.le_refl _) (d4a_nn 0))) F2
  obtain ⟨s1, s2, s3⟩ := d4L_small
  have hz0 : R.Le (R.ofQ (-1)) (R.lnat 0) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.lnat_nonneg 0)
  have hz1 : R.Le (R.lnat 0) (R.ofQ 1) := R.le_trans (R.le_of_eqv z) (R.ofQ_le (by unfold Q.Le; decide))
  match N with
  | 0 => exact ⟨R.ofQ_le (by unfold Q.Le; decide), R.ofQ_le (by unfold Q.Le; decide)⟩
  | 1 => exact ⟨R.le_of_le_of_eqv hz0 (R.eqv_symm s1), R.le_of_eqv_of_le s1 hz1⟩
  | 2 => exact ⟨R.le_of_le_of_eqv hz0 (R.eqv_symm s2), R.le_of_eqv_of_le s2 hz1⟩
  | 3 => exact ⟨R.le_of_le_of_eqv F1 (R.eqv_symm s3), R.le_of_eqv_of_le s3 F3⟩
  | M + 4 =>
    have hM' : M + 4 = 4 * (M / 4) + 4 + M % 4 := by omega
    have hr : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
    generalize M / 4 = J at hM'
    obtain ⟨i1, i2⟩ := d4L_inv J
    have lo : R.Le (d4L (4 * J + 4)) (d4L (4 * J + 4) + d4a (2 * J)) :=
      R.le_of_eqv_of_le (RE.eqv [d4L (4 * J + 4)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by d4q) (R.add_le_add (R.le_refl _) (d4a_nn _))
    have G : R.Le (d4L 4 + d4a 0) (R.ofQ 1) := F2
    rcases hr with h | h | h | h <;> rw [hM', h]
    · exact ⟨R.le_trans F1 i1, R.le_trans lo (R.le_trans i2 G)⟩
    · exact ⟨R.le_trans F1 (R.le_trans i1 (R.le_of_le_of_eqv lo (R.eqv_symm (d4L_5 J)))),
        R.le_of_eqv_of_le (d4L_5 J) (R.le_trans i2 G)⟩
    · exact ⟨R.le_trans F1 (R.le_trans i1 (R.le_of_le_of_eqv lo (R.eqv_symm (R.eqv_trans (d4L_6 J) (d4L_5 J))))),
        R.le_of_eqv_of_le (R.eqv_trans (d4L_6 J) (d4L_5 J)) (R.le_trans i2 G)⟩
    · obtain ⟨j1, j2⟩ := d4L_inv (J + 1)
      have lo' : R.Le (d4L (4 * (J + 1) + 4)) (d4L (4 * (J + 1) + 4) + d4a (2 * (J + 1))) :=
        R.le_of_eqv_of_le (RE.eqv [d4L (4 * (J + 1) + 4)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
          fun v => by d4q) (R.add_le_add (R.le_refl _) (d4a_nn _))
      exact ⟨R.le_of_le_of_eqv (R.le_trans F1 j1) (d4L_7 J),
        R.le_of_eqv_of_le (R.eqv_symm (d4L_7 J)) (R.le_trans lo' (R.le_trans j2 G))⟩

/-- info: 'TDLean.Constructive.Cx.d4c_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms d4c_mul

/-- info: 'TDLean.Constructive.Cx.d4c_bd' does not depend on any axioms -/
#guard_msgs in #print axioms d4c_bd

/-- info: 'TDLean.Constructive.Cx.d4T_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d4T_bounds

/-- info: 'TDLean.Constructive.Cx.d4L_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d4L_bounds

/-- info: 'TDLean.Constructive.Cx.d4g_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d4g_mono

end Cx

end TDLean.Constructive
