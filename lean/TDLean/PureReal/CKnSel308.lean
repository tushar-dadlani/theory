/-
  TDLean.PureReal.CKnSel308 -- **H163: Kneser's dominant scale, with no axioms at all** (the parts of
  `TDLean.Constructive.CxKnSel` the height-308 chain uses): values `u s j` (scale `s`, index `1 ≤ j ≤ n`) with
  `u (s+d) j · Gʲᵈ = u s j`; a scale is good if its leader beats every other index by the test factor; a bad scale has a
  close pair, a pair cannot be close at two scales once `G > C²` (`C.close_contra`), and a pigeonhole principle proved
  here without `omega` (`C.pig`) gives a good scale among `(n+1)² + 1` (`C.goodScale_ne_none`, `C.goodScale_spec`).
  The pair code uses `if`-defined `lo`/`hi` and is decoded by comparison, with no `Nat.div`/`Nat.mod` lemmas; `Nat`
  distributivity, associativity and powers are re-proved (`C.nadd_mul`, `C.nmul_assoc`, `C.npow_add`), since the core
  versions carry `propext`.

  Guards: `TDLean/Audit/PureRealWave203.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRoot308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## `Nat` arithmetic without `propext` -/

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nmul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nmul_assoc a b c]

theorem npow_add (a m : Nat) : ∀ k, a ^ (m + k) = a ^ m * a ^ k
  | 0 => by rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | k + 1 => by rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, npow_add a m k, nmul_assoc]

theorem npow_pos {G : Nat} (hG : 1 ≤ G) : ∀ k, 1 ≤ G ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul (npow_pos hG k) hG
    rwa [Nat.one_mul] at this

theorem nle_pow {G : Nat} (hG : 1 ≤ G) : ∀ k, 1 ≤ k → G ≤ G ^ k
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | k + 1, _ => by
    rw [Nat.pow_succ]
    have h1 : 1 ≤ G ^ k := npow_pos hG k
    have := Nat.mul_le_mul_right G h1
    rwa [Nat.one_mul] at this

theorem nadd_lc : ∀ (k : Nat) {a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => by rwa [Nat.zero_add, Nat.zero_add] at h
  | k + 1, a, b, h => nadd_lc k (Nat.succ.inj (by rwa [Nat.succ_add, Nat.succ_add] at h))

theorem npred_inj : ∀ {a b : Nat}, 0 < a → 0 < b → Nat.pred a = Nat.pred b → a = b
  | 0, _, h, _, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, _, h, _ => absurd h (Nat.lt_irrefl 0)
  | a + 1, b + 1, _, _, h => congrArg Nat.succ h

/-- **The pigeonhole principle**: an injective map of `[0, n)` into `[0, m)` forces `n ≤ m`. -/
theorem pig : ∀ (n m : Nat) (f : Nat → Nat), (∀ i, i < n → f i < m) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, m, f, hb, hi => by
    have ha := hb n (Nat.lt_succ_self n)
    cases m with
    | zero => exact absurd ha (Nat.not_lt_zero _)
    | succ m =>
      have hne : ∀ i, i < n → f i ≠ f n := fun i hi' h =>
        Nat.ne_of_lt hi' (hi i n (Nat.lt_succ_of_lt hi') (Nat.lt_succ_self n) h)
      have gb : ∀ i, i < n → (if f i < f n then f i else Nat.pred (f i)) < m := by
        intro i hi'
        by_cases h : f i < f n
        · rw [if_pos h]; exact Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ha)
        · rw [if_neg h]
          have hlt : f n < f i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e => hne i hi' e.symm)
          have hfi := hb i (Nat.lt_succ_of_lt hi')
          cases e : f i with
          | zero => rw [e] at hlt; exact absurd hlt (Nat.not_lt_zero _)
          | succ k => rw [e] at hfi; exact Nat.lt_of_succ_lt_succ hfi
      have gi : ∀ i j, i < n → j < n → (if f i < f n then f i else Nat.pred (f i)) =
          (if f j < f n then f j else Nat.pred (f j)) → i = j := by
        intro i j hi' hj' he
        have pos : ∀ k, k < n → ¬ f k < f n → f n < f k := fun k hk h =>
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e => hne k hk e.symm)
        have mixed : ∀ a b, a < n → b < n → f a < f n → ¬ f b < f n → f a = Nat.pred (f b) → False := by
          intro a b _ hb' ha2 hb2 e
          have hl := pos b hb' hb2
          cases e2 : f b with
          | zero => rw [e2] at hl; exact absurd hl (Nat.not_lt_zero _)
          | succ k =>
            rw [e2] at hl e
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ha2 (by rw [e]; exact Nat.le_of_lt_succ hl))
        by_cases h1 : f i < f n
        · by_cases h2 : f j < f n
          · rw [if_pos h1, if_pos h2] at he
            exact hi i j (Nat.lt_succ_of_lt hi') (Nat.lt_succ_of_lt hj') he
          · rw [if_pos h1, if_neg h2] at he; exact absurd (mixed i j hi' hj' h1 h2 he) id
        · by_cases h2 : f j < f n
          · rw [if_neg h1, if_pos h2] at he; exact absurd (mixed j i hj' hi' h2 h1 he.symm) id
          · rw [if_neg h1, if_neg h2] at he
            have p1 := pos i hi' h1
            have p2 := pos j hj' h2
            exact hi i j (Nat.lt_succ_of_lt hi') (Nat.lt_succ_of_lt hj')
              (npred_inj (Nat.lt_of_le_of_lt (Nat.zero_le _) p1) (Nat.lt_of_le_of_lt (Nat.zero_le _) p2) he)
      exact Nat.succ_le_succ (pig n m _ gb gi)

/-! ## A pair cannot be close at two scales -/

theorem close_contra {va vb va' vb' Cc Gr Pa Pb Pab : R} {ℓ : Q} (hC0 : R.Le (R.ofQ 0) Cc)
    (hgap : R.Le (Cc * Cc + R.ofQ 1) Gr) (hPb0 : R.Le (R.ofQ 0) Pb)
    (hP : R.Eqv Pb (Pa * Pab)) (hPab : R.Le Gr Pab)
    (hℓ : R.Le (R.ofQ ℓ) va) (hℓ0 : Q.Lt 0 ℓ)
    (h1 : R.Le vb (Cc * va)) (h2 : R.Le va' (Cc * vb'))
    (sa : R.Eqv (va' * Pa) va) (sb : R.Eqv (vb' * Pb) vb) : False := by
  have hva : R.Le (R.ofQ 0) va := R.le_trans (R.ofQ_le (Q.le_of_lt' hℓ0)) hℓ
  have t1 : R.Le (va' * Pb) (Cc * vb) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left hPb0 h2) (R.le_of_eqv ?_))
    exact R.eqv_trans (RE.eqv [Pb, Cc, vb'] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by
        show Q.Eqv (v 0 * (v 1 * v 2)) (v 1 * (v 2 * v 0))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)
      (R.mul_respects (R.eqv_refl _) sb)
  have t2 : R.Le (va * Gr) (va' * Pb) := by
    refine R.le_trans (R.mul_le_mul_left hva hPab) (R.le_of_eqv (R.eqv_symm ?_))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) hP) (R.eqv_trans ?_ (R.mul_respects sa (R.eqv_refl _)))
    exact RE.eqv [va', Pa, Pab] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by
        show Q.Eqv (v 0 * (v 1 * v 2)) (v 0 * v 1 * v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have t3 : R.Le (va * Gr) (Cc * Cc * va) :=
    R.le_trans t2 (R.le_trans t1 (R.le_trans (R.mul_le_mul_left hC0 h1) (R.le_of_eqv
      (RE.eqv [Cc, va] (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1))
        fun v => by
          show Q.Eqv (v 0 * (v 0 * v 1)) (v 0 * v 0 * v 1)
          generalize v 0 = a; generalize v 1 = b; pring))))
  have t4 : R.Le (va * (Cc * Cc + R.ofQ 1)) (Cc * Cc * va) := R.le_trans (R.mul_le_mul_left hva hgap) t3
  have t5 : R.Le va (R.ofQ 0) := by
    have e1 : R.Eqv va (va * (Cc * Cc + R.ofQ 1) + -(Cc * Cc * va)) :=
      RE.eqv [va, Cc] (e1 := .var 0)
        (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.const 1))) (.neg (.mul (.mul (.var 1) (.var 1)) (.var 0))))
        fun v => by
          show Q.Eqv (v 0) (v 0 * (v 1 * v 1 + 1) + -(v 1 * v 1 * v 0))
          generalize v 0 = a; generalize v 1 = b; pring
    have e2 : R.Eqv (Cc * Cc * va + -(Cc * Cc * va)) (R.ofQ 0) :=
      RE.eqv [Cc * Cc * va] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 + -v 0) 0
        generalize v 0 = a; pring
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add t4 (R.le_refl _)) (R.le_of_eqv e2))
  exact Q.not_lt_of_le (R.le_of_ofQ_le (R.le_trans hℓ t5)) hℓ0

/-! ## Finite searches -/

/-- An index in `[1, m+1]` maximising `f`. -/
def lead (f : Nat → Q) : Nat → Nat
  | 0 => 1
  | m + 1 => if Q.Le (f (lead f m)) (f (m + 2)) then m + 2 else lead f m

theorem lead_range (f : Nat → Q) : ∀ m, 1 ≤ lead f m ∧ lead f m ≤ m + 1
  | 0 => ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | m + 1 => by
    have ih := lead_range f m
    show 1 ≤ (if Q.Le (f (lead f m)) (f (m + 2)) then m + 2 else lead f m) ∧
      (if Q.Le (f (lead f m)) (f (m + 2)) then m + 2 else lead f m) ≤ m + 2
    by_cases h : Q.Le (f (lead f m)) (f (m + 2))
    · rw [if_pos h]; exact ⟨Nat.le_add_left 1 (m + 1), Nat.le_refl _⟩
    · rw [if_neg h]; exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

theorem lead_max (f : Nat → Q) : ∀ m j, 1 ≤ j → j ≤ m + 1 → Q.Le (f j) (f (lead f m))
  | 0, j, h1, h2 => by
    have : j = 1 := Nat.le_antisymm h2 h1
    subst this; exact Q.le_refl _
  | m + 1, j, h1, h2 => by
    have ih := lead_max f m
    show Q.Le (f j) (f (if Q.Le (f (lead f m)) (f (m + 2)) then m + 2 else lead f m))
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
        subst this; exact Q.le_of_not_le h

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
    have : j = 0 := Nat.le_antisymm hj (Nat.zero_le _)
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

section Sel
variable (u : Nat → Nat → Q) (n Dt : Nat)

/-- The leader at scale `s`: an index in `[1, n]` with the largest value. -/
def leadS (s : Nat) : Nat := lead (u s) (n - 1)

/-- `j` beats the test against the leader (a witness of a bad scale). -/
def badP (s j : Nat) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ j ≠ leadS u n s ∧ ¬ Q.Le (u s j * qn Dt) (u s (leadS u n s))

instance (s : Nat) : DecidablePred (badP u n Dt s) := fun j => by unfold badP; infer_instance

/-- The first witness of badness at scale `s`, if any. -/
def witS (s : Nat) : Option Nat := findIdx (badP u n Dt s) n

/-- A good scale: positive, and no witness of badness. -/
def goodP (s : Nat) : Prop := 1 ≤ s ∧ witS u n Dt s = none

instance : DecidablePred (goodP u n Dt) := fun s => by unfold goodP; infer_instance

/-- **The first good scale** among `1, …, (n+1)² + 1`. -/
def goodScale : Option Nat := findIdx (goodP u n Dt) ((n + 1) * (n + 1) + 1)

end Sel

theorem nsub_one_le {n : Nat} (hn : 1 ≤ n) : n - 1 + 1 = n := by
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ k => rfl

theorem leadS_range {u : Nat → Nat → Q} {n : Nat} (hn : 1 ≤ n) (s : Nat) :
    1 ≤ leadS u n s ∧ leadS u n s ≤ n := by
  have h := lead_range (u s) (n - 1)
  exact ⟨h.1, by have h2 := h.2; rwa [nsub_one_le hn] at h2⟩

theorem leadS_max {u : Nat → Nat → Q} {n : Nat} (hn : 1 ≤ n) (s j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    Q.Le (u s j) (u s (leadS u n s)) :=
  lead_max (u s) (n - 1) j h1 (by rw [nsub_one_le hn]; exact h2)

/-- The smaller and the larger of two indices. -/
def lo (a b : Nat) : Nat := if a ≤ b then a else b
def hi (a b : Nat) : Nat := if a ≤ b then b else a

theorem hi_le {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : hi a b ≤ n := by
  unfold hi; by_cases h : a ≤ b
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact ha

theorem lo_le_hi (a b : Nat) : lo a b ≤ hi a b := by
  unfold lo hi; by_cases h : a ≤ b
  · rw [if_pos h, if_pos h]; exact h
  · rw [if_neg h, if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-- The pair code `lo·(n+1) + hi`. -/
def pcode (n a b : Nat) : Nat := lo a b * (n + 1) + hi a b

theorem pcode_lt {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) : pcode n a b < (n + 1) * (n + 1) := by
  unfold pcode
  have h1 : lo a b ≤ n := Nat.le_trans (lo_le_hi a b) (hi_le ha hb)
  have h2 : hi a b < n + 1 := Nat.lt_succ_of_le (hi_le ha hb)
  have h3 : lo a b * (n + 1) + hi a b < lo a b * (n + 1) + (n + 1) := Nat.add_lt_add_left h2 _
  have h4 : lo a b * (n + 1) + (n + 1) = (lo a b + 1) * (n + 1) := (Nat.succ_mul _ _).symm
  exact Nat.lt_of_lt_of_le h3 (by rw [h4]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h1))

/-- Decoding `x·(n+1) + y` with `y < n + 1`, by comparison. -/
theorem code_inj {n x y x' y' : Nat} (hy : y < n + 1) (hy' : y' < n + 1)
    (h : x * (n + 1) + y = x' * (n + 1) + y') : x = x' ∧ y = y' := by
  have key : ∀ {a b c d : Nat}, d < n + 1 → a < c → a * (n + 1) + d < c * (n + 1) + b := by
    intro a b c d hd hac
    have e1 : a * (n + 1) + d < a * (n + 1) + (n + 1) := Nat.add_lt_add_left hd _
    have e2 : a * (n + 1) + (n + 1) = (a + 1) * (n + 1) := (Nat.succ_mul _ _).symm
    have e3 : (a + 1) * (n + 1) ≤ c * (n + 1) := Nat.mul_le_mul_right _ hac
    exact Nat.lt_of_lt_of_le e1 (by rw [e2]; exact Nat.le_trans e3 (Nat.le_add_right _ _))
  rcases Nat.lt_trichotomy x x' with hx | hx | hx
  · exact absurd h (Nat.ne_of_lt (key hy hx))
  · subst hx; exact ⟨rfl, nadd_lc _ h⟩
  · exact absurd h.symm (Nat.ne_of_lt (key hy' hx))

theorem pcode_inj {n a b a' b' : Nat} (hb : hi a b < n + 1) (hb' : hi a' b' < n + 1)
    (h : pcode n a b = pcode n a' b') : lo a b = lo a' b' ∧ hi a b = hi a' b' :=
  code_inj hb hb' h

/-- The two orders of closeness from `u_j ≤ u_k ≤ (D+1) u_j`. -/
theorem close_pair {vj vk : R} {D : Nat} (hk0 : R.Le (R.ofQ 0) vk) (hjk : R.Le vj vk)
    (hkj : R.Le vk (R.ofQ (qn (D + 1)) * vj)) : R.Le vj (R.ofQ (qn (D + 1)) * vk) :=
  R.le_trans hjk (R.le_trans (R.le_of_eqv (RE.eqv [vk] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by show Q.Eqv (v 0) (1 * v 0); generalize v 0 = a; pring))
    (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hk0
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 D))))) (R.mul_comm _ _))))

theorem qmul_inv_eqv (L : Q) (D : Nat) : Q.Eqv (L * qn (D + 1) * invSucc D) L := by pring

/-- **At a bad scale** the witness and the leader form a close pair with a positive lower bound. -/
theorem bad_facts {u : Nat → Nat → Q} {n D s w j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL0 : Q.Le 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n) (hlow : Q.Le L (u s j0))
    (hw : badP u n (D + 1) s w) :
    lo w (leadS u n s) < hi w (leadS u n s) ∧ hi w (leadS u n s) ≤ n ∧
      R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s (lo w (leadS u n s)))) ∧
      R.Le (R.ofQ (u s (hi w (leadS u n s)))) (R.ofQ (qn (D + 1)) * R.ofQ (u s (lo w (leadS u n s)))) ∧
      R.Le (R.ofQ (u s (lo w (leadS u n s)))) (R.ofQ (qn (D + 1)) * R.ofQ (u s (hi w (leadS u n s)))) := by
  obtain ⟨hw1, hwn, hne, hbad⟩ := hw
  have hk := leadS_range (u := u) hn s
  have hlead := leadS_max (u := u) hn s w hw1 hwn
  have hkj : Q.Le (u s (leadS u n s)) (u s w * qn (D + 1)) := Q.le_of_not_le hbad
  have hLk : Q.Le L (u s (leadS u n s)) := Q.le_trans hlow (leadS_max (u := u) hn s j0 hj0.1 hj0.2)
  generalize leadS u n s = k at hk hlead hkj hLk hne ⊢
  have vkj : R.Le (R.ofQ (u s k)) (R.ofQ (qn (D + 1)) * R.ofQ (u s w)) :=
    R.le_trans (R.ofQ_le hkj) (R.le_of_eqv (RE.eqv [] (e1 := .const (u s w * qn (D + 1)))
      (e2 := .mul (.const (qn (D + 1))) (.const (u s w))) fun _ => by
        show Q.Eqv (u s w * qn (D + 1)) (qn (D + 1) * u s w)
        generalize u s w = a; generalize qn (D + 1) = b; pring))
  have vjk : R.Le (R.ofQ (u s w)) (R.ofQ (qn (D + 1)) * R.ofQ (u s k)) :=
    close_pair (R.ofQ_le (hu0 s k)) (R.ofQ_le hlead) vkj
  have hi1 : Q.Le (invSucc D) 1 := Q.invSucc_le_one D
  have lk : R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s k)) :=
    R.ofQ_le (Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hL0 hi1) (Q.mul_one L)) hLk)
  have lw : R.Le (R.ofQ (L * invSucc D)) (R.ofQ (u s w)) := by
    have a1 : Q.Le (L * invSucc D) (u s w * qn (D + 1) * invSucc D) :=
      Q.mul_le_mul hL0 (Q.le_trans hLk hkj) (Q.invSucc_nonneg D) (Q.le_refl _)
    exact R.ofQ_le (Q.le_of_le_of_eqv a1 (qmul_inv_eqv _ D))
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have e1 : lo w k = w := by unfold lo; rw [if_pos (Nat.le_of_lt h)]
    have e2 : hi w k = k := by unfold hi; rw [if_pos (Nat.le_of_lt h)]
    rw [e1, e2]
    exact ⟨h, hk.2, lw, vkj, vjk⟩
  · have hn' : ¬ w ≤ k := fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h h')
    have e1 : lo w k = k := by unfold lo; rw [if_neg hn']
    have e2 : hi w k = w := by unfold hi; rw [if_neg hn']
    rw [e1, e2]
    exact ⟨h, hwn, lk, vjk, vkj⟩

theorem qpos_mul_inv {L : Q} (hL : Q.Lt 0 L) (D : Nat) : Q.Lt 0 (L * invSucc D) :=
  Q.mul_pos hL (Q.invSucc_pos D)

theorem qn_pow_split (G a d e : Nat) :
    R.Eqv (R.ofQ (qn (G ^ (a * d + e)))) (R.ofQ (qn (G ^ (a * d))) * R.ofQ (qn (G ^ e))) := by
  rw [npow_add]; exact R.eqv_symm (qn_mul_eqv _ _)

/-- **No pair is the witness at two scales.** -/
theorem no_repeat {u : Nat → Nat → Q} {n D Gn s d w w' j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL : Q.Lt 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n)
    (hlow : Q.Le L (u s j0)) (hlow' : Q.Le L (u (s + d) j0))
    (hsc : ∀ s d j, Q.Eqv (u (s + d) j * qn (Gn ^ (j * d))) (u s j))
    (hG : (D + 1) * (D + 1) + 1 ≤ Gn) (hd : 1 ≤ d)
    (hw : badP u n (D + 1) s w) (hw' : badP u n (D + 1) (s + d) w')
    (heq : pcode n w (leadS u n s) = pcode n w' (leadS u n (s + d))) : False := by
  have f := bad_facts hn hu0 (Q.le_of_lt' hL) hj0 hlow hw
  have f' := bad_facts hn hu0 (Q.le_of_lt' hL) hj0 hlow' hw'
  have hinj := pcode_inj (Nat.lt_succ_of_le f.2.1) (Nat.lt_succ_of_le f'.2.1) heq
  rw [← hinj.1, ← hinj.2] at f'
  generalize lo w (leadS u n s) = a at f f'
  generalize hi w (leadS u n s) = b at f f'
  obtain ⟨hab, _, hℓ, h1, _⟩ := f
  obtain ⟨_, _, _, _, h2⟩ := f'
  obtain ⟨c, hc⟩ := le_split (Nat.succ_le_of_lt hab)
  have hbd : b * d = a * d + (c + 1) * d := by
    rw [← hc, Nat.succ_add]; exact nadd_mul a (c + 1) d
  have hP : R.Eqv (R.ofQ (qn (Gn ^ (b * d)))) (R.ofQ (qn (Gn ^ (a * d))) * R.ofQ (qn (Gn ^ ((c + 1) * d)))) := by
    rw [hbd]; exact qn_pow_split Gn a d _
  have hG1 : 1 ≤ Gn := Nat.le_trans (Nat.le_add_left 1 _) hG
  have hpos : 1 ≤ (c + 1) * d := by
    have := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le c)) hd
    rwa [Nat.one_mul] at this
  have hPab : R.Le (R.ofQ (qn Gn)) (R.ofQ (qn (Gn ^ ((c + 1) * d)))) :=
    R.ofQ_le (Q.ofZ_le (Z.ofNat_le (nle_pow hG1 _ hpos)))
  have hgap : R.Le (R.ofQ (qn (D + 1)) * R.ofQ (qn (D + 1)) + R.ofQ 1) (R.ofQ (qn Gn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (qn (D + 1))) (.const (qn (D + 1)))) (.const 1))
      (e2 := .const (qn ((D + 1) * (D + 1) + 1))) fun _ => by
        show Q.Eqv (qn (D + 1) * qn (D + 1) + 1) (qn ((D + 1) * (D + 1) + 1))
        pring)) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hG)))
  have sa : R.Eqv (R.ofQ (u (s + d) a) * R.ofQ (qn (Gn ^ (a * d)))) (R.ofQ (u s a)) :=
    R.eqv_trans (RE.eqv [] (e1 := .mul (.const (u (s + d) a)) (.const (qn (Gn ^ (a * d)))))
      (e2 := .const (u (s + d) a * qn (Gn ^ (a * d)))) fun _ => Q.eqv_refl' _) (R.ofQ_eqv (hsc s d a))
  have sb : R.Eqv (R.ofQ (u (s + d) b) * R.ofQ (qn (Gn ^ (b * d)))) (R.ofQ (u s b)) :=
    R.eqv_trans (RE.eqv [] (e1 := .mul (.const (u (s + d) b)) (.const (qn (Gn ^ (b * d)))))
      (e2 := .const (u (s + d) b * qn (Gn ^ (b * d)))) fun _ => Q.eqv_refl' _) (R.ofQ_eqv (hsc s d b))
  exact close_contra (R.ofQ_le (Q.ofNat_nonneg _)) hgap (R.ofQ_le (Q.ofNat_nonneg _))
    hP hPab hℓ (qpos_mul_inv hL D) h1 h2 sa sb

theorem opt_getD_some {w : Nat} {o : Option Nat} (h : o = some w) : o.getD 0 = w := by rw [h]; rfl

/-- **A good scale exists** among `1, …, (n+1)² + 1` (pigeonhole). -/
theorem goodScale_ne_none {u : Nat → Nat → Q} {n D Gn j0 : Nat} {L : Q} (hn : 1 ≤ n)
    (hu0 : ∀ s j, Q.Le 0 (u s j)) (hL : Q.Lt 0 L) (hj0 : 1 ≤ j0 ∧ j0 ≤ n)
    (hlow : ∀ s, s ≤ (n + 1) * (n + 1) + 1 → Q.Le L (u s j0))
    (hsc : ∀ s d j, Q.Eqv (u (s + d) j * qn (Gn ^ (j * d))) (u s j))
    (hG : (D + 1) * (D + 1) + 1 ≤ Gn) : goodScale u n (D + 1) ≠ none := by
  intro hnone
  have hng := findIdx_none _ _ hnone
  have hbad : ∀ s, 1 ≤ s → s ≤ (n + 1) * (n + 1) + 1 →
      badP u n (D + 1) s ((witS u n (D + 1) s).getD 0) := by
    intro s h1 h2
    cases hw : witS u n (D + 1) s with
    | none => exact absurd ⟨h1, hw⟩ (hng s h2)
    | some w => exact (findIdx_some _ _ _ hw).1
  have twoSc : ∀ i i', i < (n + 1) * (n + 1) + 1 → i' < (n + 1) * (n + 1) + 1 → i < i' →
      pcode n ((witS u n (D + 1) (i + 1)).getD 0) (leadS u n (i + 1)) =
        pcode n ((witS u n (D + 1) (i' + 1)).getD 0) (leadS u n (i' + 1)) → False := by
    intro i i' hi hi' hlt he
    obtain ⟨c, hc⟩ := le_split (Nat.succ_le_of_lt hlt)
    have e : i' + 1 = (i + 1) + (c + 1) := by subst hc; rfl
    rw [e] at he
    have hle : ∀ k, k < (n + 1) * (n + 1) + 1 → k + 1 ≤ (n + 1) * (n + 1) + 1 := fun k hk => Nat.succ_le_of_lt hk
    exact no_repeat hn hu0 hL hj0 (hlow (i + 1) (hle i hi)) (by rw [← e]; exact hlow _ (hle i' hi')) hsc hG
      (Nat.succ_le_succ (Nat.zero_le c)) (hbad (i + 1) (Nat.le_add_left 1 i) (hle i hi))
      (by rw [← e]; exact hbad (i' + 1) (Nat.le_add_left 1 i') (hle i' hi')) he
  have hpig := pig ((n + 1) * (n + 1) + 1) ((n + 1) * (n + 1))
    (fun i => pcode n ((witS u n (D + 1) (i + 1)).getD 0) (leadS u n (i + 1)))
    (fun i hi => pcode_lt (hbad (i + 1) (Nat.le_add_left 1 i) (Nat.succ_le_of_lt hi)).2.1 (leadS_range hn (i + 1)).2)
    (fun i i' hi hi' he => by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · exact absurd (twoSc i i' hi hi' h he) id
      · exact h
      · exact absurd (twoSc i' i hi' hi h he.symm) id)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hpig)

/-- **The selected scale is good**: the leader beats every other index by the factor `Dt`. -/
theorem goodScale_spec {u : Nat → Nat → Q} {n Dt s : Nat} (h : goodScale u n Dt = some s) :
    1 ≤ s ∧ s ≤ (n + 1) * (n + 1) + 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → j ≠ leadS u n s → Q.Le (u s j * qn Dt) (u s (leadS u n s)) := by
  obtain ⟨⟨h1, hw⟩, hS⟩ := findIdx_some _ _ _ h
  refine ⟨h1, hS, fun j hj1 hjn hne => ?_⟩
  have hnb := findIdx_none _ _ hw j hjn
  exact Decidable.of_not_not fun hn => hnb ⟨hj1, hjn, hne, hn⟩

end C

end TDLean.PureReal
