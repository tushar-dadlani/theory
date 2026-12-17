/-
  TDLean.Constructive.CxKnSel -- **Kneser's dominant scale**: the combinatorial heart of the
  constructive fundamental theorem of algebra.

  Values `v s j` (scale `s`, index `1 ≤ j ≤ n`) scale like `v (s+d) j · Gʲᵈ = v s j`. At each scale a
  leader is chosen from rational approximations; a scale is *good* if the leader beats every
  other index by the test factor. A *bad* scale has a witness pair that is *close* (each value
  within a factor `C` of the other); a pair cannot be close at two scales once `G > C²`
  (`Cx.close_contra`), so the pigeonhole principle (`CountingCore.pigeonhole`) gives a good
  scale among `(n+1)² + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRoot
import TDLean.Core.CountingCore
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.pw_add (x : R) (a : Nat) : ∀ b, R.Eqv (R.pw x (a + b)) (R.pw x a * R.pw x b)
  | 0 => RE.eqv [R.pw x a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc
  | b + 1 => R.eqv_trans (R.mul_respects (R.pw_add x a b) (R.eqv_refl _)) (RE.eqv [R.pw x a, R.pw x b, x]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring)

theorem R.pw_ge_one {x : R} (hx : R.Le (R.ofQ 1) x) : ∀ m, R.Le (R.ofQ 1) (R.pw x m)
  | 0 => R.le_refl _
  | m + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun v => by qr2)) (Cx.rmul_le2 (R.pw_ge_one hx m) hx (R.le_trans (R.ofQ_le (by unfold Q.Le; decide))
        (R.pw_ge_one hx m)) (R.ofQ_le (by unfold Q.Le; decide)))

theorem R.pw_ge_base {x : R} (hx : R.Le (R.ofQ 1) x) : ∀ m, 1 ≤ m → R.Le x (R.pw x m)
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | m + 1, _ => R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc)) (R.mul_le_mul_nonneg (R.pw_ge_one hx m) (R.le_trans (R.ofQ_le
        (by unfold Q.Le; decide)) hx))

namespace Cx

/-- **A pair cannot be close at two scales**: with `va ≥ ℓ > 0`, `vb ≤ C·va` at one scale and
  `va' ≤ C·vb'` at a smaller one, where `v' P = v` and `P_b = P_a·P_{ab}` with `P_{ab} ≥ G`, the gap
  `G ≥ C² + 1` is violated. -/
theorem close_contra {va vb va' vb' C Gr Pa Pb Pab : R} {ℓ : Q} (hC0 : R.Le (R.ofQ 0) C)
    (hgap : R.Le (C * C + R.ofQ 1) Gr) (hPa0 : R.Le (R.ofQ 0) Pa) (hPb0 : R.Le (R.ofQ 0) Pb)
    (hP : R.Eqv Pb (Pa * Pab)) (hPab : R.Le Gr Pab)
    (hℓ : R.Le (R.ofQ ℓ) va) (hℓ0 : Q.Lt 0 ℓ)
    (h1 : R.Le vb (C * va)) (h2 : R.Le va' (C * vb'))
    (sa : R.Eqv (va' * Pa) va) (sb : R.Eqv (vb' * Pb) vb) : False := by
  have hva : R.Le (R.ofQ 0) va := R.le_trans (R.ofQ_le (Q.le_of_lt hℓ0)) hℓ
  have t1 : R.Le (va' * Pb) (C * vb) :=
    R.le_trans (R.mul_le_mul_nonneg h2 hPb0) (R.le_of_eqv (R.eqv_trans (R.mul_assoc _ _ _)
      (R.mul_respects (R.eqv_refl _) sb)))
  have t2 : R.Le (va * Gr) (va' * Pb) := by
    refine R.le_trans (R.mul_le_mul_left' hva hPab) (R.le_of_eqv (R.eqv_symm ?_))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hP) (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
      (R.mul_respects sa (R.eqv_refl _)))
  have t3 : R.Le (va * Gr) (C * C * va) :=
    R.le_trans t2 (R.le_trans t1 (R.le_trans (R.mul_le_mul_left' hC0 h1) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _)))))
  have t4 : R.Le (va * (C * C + R.ofQ 1)) (C * C * va) := R.le_trans (R.mul_le_mul_left' hva hgap) t3
  have t5 : R.Le va (R.ofQ 0) := by
    have e1 : R.Eqv va (va * (C * C + R.ofQ 1) + -(C * C * va)) :=
      RE.eqv [va, C] (e1 := .var 0)
        (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.const 1))) (.neg (.mul (.mul (.var 1) (.var 1)) (.var 0))))
        fun v => by qringc
    have e2 : R.Eqv (C * C * va + -(C * C * va)) (R.ofQ 0) := R.add_neg_eqv _
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add t4 (R.le_refl _)) (R.le_of_eqv e2))
  exact Q.not_lt_of_le (R.ofQ_le_reflect (R.le_trans hℓ t5)) hℓ0

/-! ## Finite searches -/

/-- An index in `[1, m+1]` maximising `f`. -/
def lead (f : Nat → Q) : Nat → Nat
  | 0 => 1
  | m + 1 => if Q.Le (f (lead f m)) (f (m + 2)) then m + 2 else lead f m

theorem lead_range (f : Nat → Q) : ∀ m, 1 ≤ lead f m ∧ lead f m ≤ m + 1
  | 0 => ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | m + 1 => by
    have ih := lead_range f m
    unfold lead
    by_cases h : Q.Le (f (lead f m)) (f (m + 2))
    · rw [if_pos h]; exact ⟨Nat.le_add_left 1 (m + 1), Nat.le_refl _⟩
    · rw [if_neg h]; exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

theorem lead_max (f : Nat → Q) : ∀ m j, 1 ≤ j → j ≤ m + 1 → Q.Le (f j) (f (lead f m))
  | 0, j, h1, h2 => by
    have : j = 1 := Nat.le_antisymm h2 h1
    subst this; exact Q.le_refl _
  | m + 1, j, h1, h2 => by
    have ih := lead_max f m
    unfold lead
    by_cases h : Q.Le (f (lead f m)) (f (m + 2))
    · rw [if_pos h]
      rcases Nat.lt_or_ge j (m + 2) with hj | hj
      · exact Q.le_trans (ih j h1 (Nat.le_of_lt_succ hj)) h
      · have : j = m + 2 := Nat.le_antisymm h2 hj
        subst this; exact Q.le_refl _
    · rw [if_neg h]
      rcases Nat.lt_or_ge j (m + 2) with hj | hj
      · exact ih j h1 (Nat.le_of_lt_succ hj)
      · have : j = m + 2 := Nat.le_antisymm h2 hj
        subst this; exact qnot_le h

/-- The first `j ≤ m` with `P j`. -/
def findIdx (P : Nat → Prop) [DecidablePred P] : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | m + 1 => match findIdx P m with
    | some j => some j
    | none => if P (m + 1) then some (m + 1) else none

theorem findIdx_some (P : Nat → Prop) [DecidablePred P] : ∀ m j, findIdx P m = some j → P j ∧ j ≤ m
  | 0, j, h => by
    unfold findIdx at h
    by_cases hp : P 0
    · rw [if_pos hp] at h; cases h; exact ⟨hp, Nat.le_refl 0⟩
    · rw [if_neg hp] at h; cases h
  | m + 1, j, h => by
    unfold findIdx at h
    cases hm : findIdx P m with
    | some i =>
      have hi := findIdx_some P m i hm
      rw [hm] at h; cases h
      exact ⟨hi.1, Nat.le_succ_of_le hi.2⟩
    | none =>
      rw [hm] at h
      by_cases hp : P (m + 1)
      · rw [if_pos hp] at h; cases h; exact ⟨hp, Nat.le_refl _⟩
      · rw [if_neg hp] at h; cases h

theorem findIdx_none (P : Nat → Prop) [DecidablePred P] : ∀ m, findIdx P m = none → ∀ j, j ≤ m → ¬ P j
  | 0, h, j, hj => by
    have : j = 0 := Nat.le_zero.mp hj
    subst this
    unfold findIdx at h
    by_cases hp : P 0
    · rw [if_pos hp] at h; cases h
    · exact hp
  | m + 1, h, j, hj => by
    unfold findIdx at h
    cases hm : findIdx P m with
    | some i => rw [hm] at h; cases h
    | none =>
      rw [hm] at h
      by_cases hp : P (m + 1)
      · rw [if_pos hp] at h; cases h
      · rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
        · exact findIdx_none P m hm j (Nat.le_of_lt_succ hj')
        · have : j = m + 1 := Nat.le_antisymm hj hj'
          subst this; exact hp

/-! ## The dominant scale, on exact rational values -/

theorem ofQ_mul2 (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun v => Q.eqv_refl _

section Sel
variable (u : Nat → Nat → Q) (n Dt : Nat)

/-- The leader at scale `s`: an index in `[1, n]` with the largest value. -/
def leadS (s : Nat) : Nat := lead (u s) (n - 1)

/-- `j` beats the test against the leader (a witness of a bad scale). -/
def badP (s j : Nat) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ j ≠ leadS u n s ∧ ¬ Q.Le (u s j * mq Dt) (u s (leadS u n s))

instance (s : Nat) : DecidablePred (badP u n Dt s) := fun j => by unfold badP; infer_instance

/-- The first witness of badness at scale `s`, if any. -/
def witS (s : Nat) : Option Nat := findIdx (badP u n Dt s) n

/-- A good scale: positive, and no witness of badness. -/
def goodP (s : Nat) : Prop := 1 ≤ s ∧ witS u n Dt s = none

instance : DecidablePred (goodP u n Dt) := fun s => by unfold goodP; infer_instance

/-- **The first good scale** among `1, …, (n+1)² + 1`. -/
def goodScale : Option Nat := findIdx (goodP u n Dt) ((n + 1) * (n + 1) + 1)

end Sel

theorem leadS_range {u : Nat → Nat → Q} {n : Nat} (hn : 1 ≤ n) (s : Nat) :
    1 ≤ leadS u n s ∧ leadS u n s ≤ n := by
  have h := lead_range (u s) (n - 1)
  exact ⟨h.1, Nat.le_trans h.2 (by omega)⟩

theorem leadS_max {u : Nat → Nat → Q} {n : Nat} (hn : 1 ≤ n) (s j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    Q.Le (u s j) (u s (leadS u n s)) :=
  lead_max (u s) (n - 1) j h1 (by omega)

/-- The pair code `min·(n+1) + max`. -/
def pcode (n a b : Nat) : Nat := min a b * (n + 1) + max a b

theorem pcode_lt {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) : pcode n a b < (n + 1) * (n + 1) := by
  unfold pcode
  have h1 : min a b ≤ n := Nat.le_trans (Nat.min_le_left a b) ha
  have h2 : max a b < n + 1 := Nat.lt_succ_of_le (Nat.max_le.2 ⟨ha, hb⟩)
  calc min a b * (n + 1) + max a b < min a b * (n + 1) + (n + 1) := Nat.add_lt_add_left h2 _
    _ = (min a b + 1) * (n + 1) := (Nat.succ_mul _ _).symm
    _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ h1)

theorem pcode_inj {n a b a' b' : Nat} (hb : max a b < n + 1) (hb' : max a' b' < n + 1)
    (h : pcode n a b = pcode n a' b') : min a b = min a' b' ∧ max a b = max a' b' := by
  unfold pcode at h
  have hm := congrArg (· % (n + 1)) h
  have hd := congrArg (· / (n + 1)) h
  simp only at hm hd
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_comm (min a' b' * (n + 1)), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at hm
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.add_comm (min a' b' * (n + 1)),
    Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb'] at hd
  exact ⟨by omega, hm⟩

theorem qle_R {a b : Q} (h : Q.Le a b) : R.Le (R.ofQ a) (R.ofQ b) := R.ofQ_le h

/-- The two orders of closeness from `u_j ≤ u_k ≤ (D+1) u_j`. -/
theorem close_pair {vj vk : R} {D : Nat} (hk0 : R.Le (R.ofQ 0) vk) (hjk : R.Le vj vk)
    (hkj : R.Le vk (R.ofQ (mq (D + 1)) * vj)) : R.Le vj (R.ofQ (mq (D + 1)) * vk) :=
  R.le_trans hjk (R.le_trans (R.le_of_eqv (RE.eqv [vk] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qringc)) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left 1 D)))) hk0))

/-- **At a bad scale** the witness and the leader form a close pair with a positive lower bound. -/
theorem bad_facts {u : Nat → Nat → Q} {n D s w j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL0 : Q.Le 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n) (hlow : Q.Le L (u s j0))
    (hw : badP u n (D + 1) s w) :
    min w (leadS u n s) < max w (leadS u n s) ∧ max w (leadS u n s) ≤ n ∧
      R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s (min w (leadS u n s)))) ∧
      R.Le (R.ofQ (u s (max w (leadS u n s)))) (R.ofQ (mq (D + 1)) * R.ofQ (u s (min w (leadS u n s)))) ∧
      R.Le (R.ofQ (u s (min w (leadS u n s)))) (R.ofQ (mq (D + 1)) * R.ofQ (u s (max w (leadS u n s)))) := by
  obtain ⟨hw1, hwn, hne, hbad⟩ := hw
  have hk := leadS_range (u := u) hn s
  have hlead := leadS_max (u := u) hn s w hw1 hwn
  have hkj : Q.Le (u s (leadS u n s)) (u s w * mq (D + 1)) := Q.le_of_lt (Q.lt_of_not_le hbad)
  have hLk : Q.Le L (u s (leadS u n s)) := Q.le_trans hlow (leadS_max (u := u) hn s j0 hj0.1 hj0.2)
  generalize leadS u n s = k at hk hlead hkj hLk hne ⊢
  have vkj : R.Le (R.ofQ (u s k)) (R.ofQ (mq (D + 1)) * R.ofQ (u s w)) :=
    R.le_trans (R.ofQ_le hkj) (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_comm _ _)))
  have vjk : R.Le (R.ofQ (u s w)) (R.ofQ (mq (D + 1)) * R.ofQ (u s k)) :=
    close_pair (R.ofQ_le (hu0 s k)) (R.ofQ_le hlead) vkj
  have hi1 : Q.Le (invSucc D) 1 := invSucc_le_one D
  -- `L/(D+1) ≤ u_k` and `≤ u_w`
  have lk : R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s k)) :=
    R.ofQ_le (Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hL0 hi1) (qmul_one L)) hLk)
  have lw : R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s w)) := by
    have a1 : Q.Le (L * invSucc D) (u s w * mq (D + 1) * invSucc D) :=
      Q.mul_le_mul hL0 (Q.le_trans hLk hkj) (invSucc_nonneg D) (Q.le_refl _)
    refine R.ofQ_le (Q.le_of_le_of_eqv a1 ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
    exact ⟨h, hk.2, lw, vkj, vjk⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]
    exact ⟨h, hwn, lk, vjk, vkj⟩

theorem qpos_mul_inv {L : Q} (hL : Q.Lt 0 L) (D : Nat) : Q.Lt 0 (L * invSucc D) := by
  unfold Q.Lt at hL ⊢
  simp only [mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hL ⊢
  omega

/-- **No pair is the witness at two scales.** -/
theorem no_repeat {u : Nat → Nat → Q} {n D Gn s d w w' j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL : Q.Lt 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n)
    (hlow : Q.Le L (u s j0)) (hlow' : Q.Le L (u (s + d) j0))
    (hsc : ∀ s d j, Q.Eqv (u (s + d) j * mq (Gn ^ (j * d))) (u s j))
    (hG : (D + 1) * (D + 1) + 1 ≤ Gn) (hd : 1 ≤ d)
    (hw : badP u n (D + 1) s w) (hw' : badP u n (D + 1) (s + d) w')
    (heq : pcode n w (leadS u n s) = pcode n w' (leadS u n (s + d))) : False := by
  have f := bad_facts hn hu0 (Q.le_of_lt hL) hj0 hlow hw
  have f' := bad_facts hn hu0 (Q.le_of_lt hL) hj0 hlow' hw'
  have hinj := pcode_inj (Nat.lt_succ_of_le f.2.1) (Nat.lt_succ_of_le f'.2.1) heq
  rw [← hinj.1, ← hinj.2] at f'
  generalize min w (leadS u n s) = a at f f'
  generalize max w (leadS u n s) = b at f f'
  obtain ⟨hab, _, hℓ, h1, _⟩ := f
  obtain ⟨_, _, _, _, h2⟩ := f'
  have hbd : b * d = a * d + (b - a) * d := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
  have hP : R.Eqv (R.ofQ (mq (Gn ^ (b * d)))) (R.ofQ (mq (Gn ^ (a * d))) * R.ofQ (mq (Gn ^ ((b - a) * d)))) := by
    rw [hbd, Nat.pow_add]
    exact R.eqv_symm (mq_mul _ _)
  have hPab : R.Le (R.ofQ (mq Gn)) (R.ofQ (mq (Gn ^ ((b - a) * d)))) :=
    R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.sub_pos_of_lt hab) hd)) Gn)))
  have hgap : R.Le (R.ofQ (mq (D + 1)) * R.ofQ (mq (D + 1)) + R.ofQ 1) (R.ofQ (mq Gn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq (D + 1))) (.const (mq (D + 1)))) (.const 1))
      (e2 := .const (mq ((D + 1) * (D + 1) + 1))) fun v => by qrh2)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hG)))
  have sa : R.Eqv (R.ofQ (u (s + d) a) * R.ofQ (mq (Gn ^ (a * d)))) (R.ofQ (u s a)) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (hsc s d a))
  have sb : R.Eqv (R.ofQ (u (s + d) b) * R.ofQ (mq (Gn ^ (b * d)))) (R.ofQ (u s b)) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (hsc s d b))
  exact close_contra (R.ofQ_le (ofInt_nonneg _)) hgap (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
    hP hPab hℓ (qpos_mul_inv hL D) h1 h2 sa sb

/-- **A good scale exists** among `1, …, (n+1)² + 1` (pigeonhole). -/
theorem goodScale_ne_none {u : Nat → Nat → Q} {n D Gn j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL : Q.Lt 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n)
    (hlow : ∀ s, s ≤ (n + 1) * (n + 1) + 1 → Q.Le L (u s j0))
    (hsc : ∀ s d j, Q.Eqv (u (s + d) j * mq (Gn ^ (j * d))) (u s j))
    (hG : (D + 1) * (D + 1) + 1 ≤ Gn) : goodScale u n (D + 1) ≠ none := by
  intro hnone
  have hng := findIdx_none _ _ hnone
  have hbad : ∀ s, 1 ≤ s → s ≤ (n + 1) * (n + 1) + 1 →
      badP u n (D + 1) s ((witS u n (D + 1) s).getD 0) := by
    intro s h1 h2
    cases hw : witS u n (D + 1) s with
    | none => exact absurd ⟨h1, hw⟩ (hng s h2)
    | some w => exact (findIdx_some _ _ _ hw).1
  have hpig := TDLean.Core.CountingCore.pigeonhole ((n + 1) * (n + 1) + 1) ((n + 1) * (n + 1))
    (fun i => pcode n ((witS u n (D + 1) (i + 1)).getD 0) (leadS u n (i + 1)))
    (fun i hi => pcode_lt (hbad (i + 1) (Nat.le_add_left 1 i) hi).2.1 (leadS_range hn (i + 1)).2)
    (fun i i' hi hi' he => by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · exfalso
        have e : i' + 1 = (i + 1) + (i' - i) := by omega
        dsimp only at he
        rw [e] at he
        exact no_repeat hn hu0 hL hj0 (hlow (i + 1) (by omega)) (hlow _ (by omega)) hsc hG (by omega)
          (hbad (i + 1) (by omega) (by omega)) (by rw [← e]; exact hbad (i' + 1) (by omega) hi') he
      · exact h
      · exfalso
        have e : i + 1 = (i' + 1) + (i - i') := by omega
        dsimp only at he
        rw [e] at he
        exact no_repeat hn hu0 hL hj0 (hlow (i' + 1) (by omega)) (hlow _ (by omega)) hsc hG (by omega)
          (hbad (i' + 1) (by omega) (by omega)) (by rw [← e]; exact hbad (i + 1) (by omega) hi) he.symm)
  omega

/-- **The selected scale is good**: the leader beats every other index by the factor `Dt`. -/
theorem goodScale_spec {u : Nat → Nat → Q} {n Dt s : Nat} (h : goodScale u n Dt = some s) :
    1 ≤ s ∧ s ≤ (n + 1) * (n + 1) + 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → j ≠ leadS u n s → Q.Le (u s j * mq Dt) (u s (leadS u n s)) := by
  obtain ⟨⟨h1, hw⟩, hS⟩ := findIdx_some _ _ _ h
  refine ⟨h1, hS, fun j hj1 hjn hne => ?_⟩
  have hnb := findIdx_none _ _ hw j hjn
  exact Decidable.of_not_not fun hn => hnb ⟨hj1, hjn, hne, hn⟩

end Cx

end TDLean.Constructive
