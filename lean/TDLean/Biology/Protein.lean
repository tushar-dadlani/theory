/-
  TDLean.Biology.Protein -- `biology/ProteinPrime.v`: words over a three-letter monoid, called
  protein sequences, and the "protein primes".

  ORACLE: biology/ProteinPrime.v

  WHAT THE ROCQ FILE PROVES. (Banner: "ALL PROOFS CLOSED. ZERO Admitted"; there is one
  Admitted, `crt_condition_implies_stable`.) `triadic_op` on `{I, N, F}` is associative
  (`level3_flat`); a sequence "folds stably" when its product is `I`; a "protein prime" is a
  stable sequence of length `≥ 2` with no split into two stable nonempty halves; `[N; N]` is
  one. Amino acids are classified by `side_chain_atoms mod 3, mod 2`, which is a literal tag
  (three instances checked: Gly, Leu, Ala). The rest is numerology (`2^5 − 1 = 31`,
  `4^3 = 64`, `64 / 20 = 3`) and RH vocabulary ("a stable fold = a spectral zero"), which
  has no mathematical content.

  HERE.
  * `triadic_op` is the multiplicative monoid `({1, −1, 0}, ×)` (`toInt_op`), so the fold is a
    product and is stable iff there is no `F` and the number of `N`s is even
    (`stable_iff`). Absent in Rocq.
  * The Admitted `crt_condition_implies_stable` is true but its conclusion ignores the
    sequence it quantifies over. The condition it names, `crt_fold_condition`
    (`#F ≡ 0 mod 3`, `#N ≡ 0 mod 2`), does NOT imply stability: `[F; F; F]`
    (`crt_fold_condition_not_stable`).
  * The protein primes are exactly `N Iᵏ N` (`protein_prime_iff`). Absent in Rocq, which
    has the single instance `[N; N]`.
  The biology (which residues are "I", "N" or "F"; that folding is this product) is not
  supported by anything in the file and is not ported.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Biology.Protein

/-- ORACLE: biology/ProteinPrime.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

open Sym3

/-- ORACLE: biology/ProteinPrime.v : triadic_op -/
def op : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

/-- The value in `({1, −1, 0}, ×)`.
  ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
def toInt : Sym3 → ℤ
  | I => 1 | N => -1 | F => 0

/-- `triadic_op` is multiplication on `{1, −1, 0}`; hence associative.
  ORACLE: biology/ProteinPrime.v : level3_flat, flat_fold_unique -/
theorem toInt_op (a b : Sym3) : toInt (op a b) = toInt a * toInt b := by
  cases a <;> cases b <;> decide

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem toInt_injective : Function.Injective toInt := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- ORACLE: biology/ProteinPrime.v : level3_flat -/
theorem op_assoc (a b c : Sym3) : op (op a b) c = op a (op b c) := by
  revert a b c; decide

/-- ORACLE: biology/ProteinPrime.v : protein_reduce -/
def reduce (s : List Sym3) : Sym3 := s.foldl op I

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem toInt_foldl (s : List Sym3) (a : Sym3) :
    toInt (s.foldl op a) = toInt a * (s.map toInt).prod := by
  induction s generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, toInt_op, mul_assoc]

/-- The fold is the product.
  ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem toInt_reduce (s : List Sym3) : toInt (reduce s) = (s.map toInt).prod := by
  rw [reduce, toInt_foldl, show toInt I = 1 from rfl, one_mul]

/-- ORACLE: biology/ProteinPrime.v : left_right_fold_equiv -/
theorem left_right_fold (s : List Sym3) : s.foldl op I = s.foldr op I := by
  apply toInt_injective
  rw [toInt_foldl]
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, toInt_op, ← ih]; simp [toInt]

/-- ORACLE: biology/ProteinPrime.v : is_stable_fold -/
def Stable (s : List Sym3) : Prop := reduce s = I

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem stable_iff_prod (s : List Sym3) : Stable s ↔ (s.map toInt).prod = 1 := by
  rw [Stable, ← toInt_reduce]
  exact ⟨fun h => by rw [h]; rfl, fun h => toInt_injective (by rw [h]; rfl)⟩

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem prod_spec (s : List Sym3) :
    (F ∈ s ∧ (s.map toInt).prod = 0) ∨
      (F ∉ s ∧ (s.map toInt).prod = if s.count N % 2 = 0 then 1 else -1) := by
  induction s with
  | nil => right; simp
  | cons a t ih =>
      cases a with
      | F => left; simp [toInt]
      | I =>
          rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; simp [h1, h2]
          · right; simp [h1, h2, toInt]
      | N =>
          rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; simp [h1, h2]
          · right
            refine ⟨by simp [h1], ?_⟩
            simp only [List.map_cons, List.prod_cons, h2, List.count_cons_self, toInt]
            split <;> split <;> first | rfl | omega

/-- A sequence folds stably iff it has no `F` and an even number of `N`s. Absent in Rocq.
  ORACLE: biology/ProteinPrime.v : is_stable_fold, crt_fold_condition -/
theorem stable_iff (s : List Sym3) : Stable s ↔ F ∉ s ∧ s.count N % 2 = 0 := by
  rw [stable_iff_prod]
  rcases prod_spec s with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h1 h.1⟩
  · rw [h2]
    by_cases hc : s.count N % 2 = 0
    · rw [if_pos hc]; exact ⟨fun _ => ⟨h1, hc⟩, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 hc⟩

/-- ORACLE: biology/ProteinPrime.v : count_sym, crt_fold_condition -/
def CrtFoldCondition (s : List Sym3) : Prop := s.count F % 3 = 0 ∧ s.count N % 2 = 0

/-- The named "CRT fold condition" does not imply stability: `[F; F; F]` meets it and folds to `F`.
  ORACLE: biology/ProteinPrime.v:289 crt_condition_implies_stable -/
theorem crt_fold_condition_not_stable :
    CrtFoldCondition [F, F, F] ∧ reduce [F, F, F] = F := by unfold CrtFoldCondition; decide

/-- The Admitted statement, proved: its conclusion does not mention `seq`.
  ORACLE: biology/ProteinPrime.v:289 crt_condition_implies_stable -/
theorem crt_condition_implies_stable (seq : List Sym3) (_ : CrtFoldCondition seq) (n : Nat)
    (_ : n % 3 = 0) (h2 : n % 2 = 0) : reduce (List.replicate n N) = I := by
  show Stable _
  rw [stable_iff]
  exact ⟨fun h => absurd (List.eq_of_mem_replicate h) (by decide),
    by rw [List.count_replicate_self]; exact h2⟩

/-- ORACLE: biology/ProteinPrime.v : extend_with_prime_preserves_fold, level3_always_flat -/
theorem reduce_facts (s : List Sym3) (a : Sym3) :
    reduce (s ++ [N, N]) = reduce s ∧ reduce [a] = a := by
  refine ⟨toInt_injective ?_, by cases a <;> rfl⟩
  rw [toInt_reduce, toInt_reduce]; simp [toInt]

/-- ORACLE: biology/ProteinPrime.v : is_protein_prime -/
def IsProteinPrime (s : List Sym3) : Prop :=
  2 ≤ s.length ∧ Stable s ∧
    ∀ s₁ s₂ : List Sym3, s = s₁ ++ s₂ → 1 ≤ s₁.length → 1 ≤ s₂.length →
      ¬ (Stable s₁ ∧ Stable s₂)

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem first_N {u : List Sym3} (h : N ∈ u) : ∃ p q, u = p ++ N :: q ∧ N ∉ p := by
  induction u with
  | nil => simp at h
  | cons a t ih =>
      by_cases ha : a = N
      · exact ⟨[], t, by simp [ha], by simp⟩
      · have ht : N ∈ t := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm ha
          · exact h
        obtain ⟨p, q, rfl, hp⟩ := ih ht
        exact ⟨a :: p, q, rfl, by simp [hp, Ne.symm ha]⟩

/-- ORACLE: biology/ProteinPrime.v -- auxiliary to this port -/
theorem prod_all_I {l : List Sym3} (h : ∀ y ∈ l, y = I) : (l.map toInt).prod = 1 :=
  List.prod_eq_one (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [h y hy]; rfl)

/-- The protein primes are exactly the words `N Iᵏ N`. Absent in Rocq (which proves only
  `NN_is_prime`, the case `k = 0`).
  ORACLE: biology/ProteinPrime.v : is_protein_prime, NN_is_prime, NN_is_stable -/
theorem protein_prime_iff (s : List Sym3) :
    IsProteinPrime s ↔ ∃ k, s = N :: List.replicate k I ++ [N] := by
  constructor
  · rintro ⟨hlen, hst, hsplit⟩
    have hP : (s.map toInt).prod = 1 := (stable_iff_prod s).1 hst
    have hF : F ∉ s := ((stable_iff s).1 hst).1
    obtain ⟨a, t, rfl⟩ : ∃ a t, s = a :: t := by
      cases s with
      | nil => exact absurd hlen (by decide)
      | cons a t => exact ⟨a, t, rfl⟩
    have htne : t ≠ [] := by rintro rfl; exact absurd hlen (by decide : ¬ 2 ≤ 1)
    -- the first letter is `N`
    have ha : a = N := by
      cases a with
      | N => rfl
      | F => simp at hF
      | I =>
          exfalso
          apply hsplit [I] t rfl (Nat.le_refl 1) (by
            cases t with
            | nil => exact absurd rfl htne
            | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _))
          refine ⟨rfl, (stable_iff_prod t).2 ?_⟩
          simpa [toInt] using hP
    subst ha
    -- the last letter is `N`
    obtain ⟨u, c, rfl⟩ : ∃ u c, t = u ++ [c] :=
      ⟨t.dropLast, t.getLast htne, (List.dropLast_append_getLast htne).symm⟩
    have hc : c = N := by
      cases c with
      | N => rfl
      | F => simp at hF
      | I =>
          exfalso
          apply hsplit (N :: u) [I] (by simp only [List.cons_append])
            (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl 1)
          refine ⟨(stable_iff_prod _).2 ?_, rfl⟩
          simpa [toInt] using hP
    subst hc
    -- no `N` in between
    have hFu : F ∉ u := fun h => hF (by simp [h])
    have hNu : N ∉ u := by
      intro hN
      obtain ⟨p, q, rfl, hp⟩ := first_N hN
      have hpI : ∀ y ∈ p, y = I := by
        intro y hy
        cases y with
        | I => rfl
        | N => exact absurd hy hp
        | F => exact absurd (by simp [hy]) hFu
      apply hsplit (N :: p ++ [N]) (q ++ [N]) (by simp only [List.append_assoc, List.cons_append,
          List.nil_append])
        (by rw [List.cons_append, List.length_cons]; exact Nat.succ_le_succ (Nat.zero_le _))
        (by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ (Nat.zero_le _))
      have h1 : ((N :: p ++ [N]).map toInt).prod = 1 := by
        simp [prod_all_I hpI, toInt]
      refine ⟨(stable_iff_prod _).2 h1, (stable_iff_prod _).2 ?_⟩
      have : ((N :: (p ++ N :: q ++ [N])).map toInt).prod =
          ((N :: p ++ [N]).map toInt).prod * ((q ++ [N]).map toInt).prod := by
        simp only [List.cons_append, List.map_cons, List.map_append, List.prod_cons,
          List.prod_append, List.map_nil, List.prod_nil]
        ring
      rw [this, h1, one_mul] at hP
      exact hP
    refine ⟨u.length, ?_⟩
    have : u = List.replicate u.length I := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun y hy => ?_⟩
      cases y with
      | I => rfl
      | N => exact absurd hy hNu
      | F => exact absurd hy hFu
    rw [← this]; rfl
  · rintro ⟨k, rfl⟩
    refine ⟨by simp only [List.cons_append, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]; omega, (stable_iff_prod _).2 ?_, ?_⟩
    · simp [toInt]
    · intro s₁ s₂ hs h1 h2 ⟨hs1, _⟩
      have hs2ne : s₂ ≠ [] := by rintro rfl; exact absurd h2 (by decide)
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, s₁ = x :: xs := by
        cases s₁ with
        | nil => exact absurd h1 (by decide)
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [← List.dropLast_append_getLast hs2ne] at hs
      have hs' : (N :: List.replicate k I) ++ [N] =
          (x :: xs ++ s₂.dropLast) ++ [s₂.getLast hs2ne] := by
        rw [hs]; simp
      obtain ⟨hpre, -⟩ := List.append_inj' hs' rfl
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨rfl, hxs⟩ := hpre
      have hxsI : ∀ y ∈ xs, y = I := by
        intro y hy
        have : y ∈ List.replicate k I := by rw [hxs]; simp [hy]
        exact List.eq_of_mem_replicate this
      have := (stable_iff_prod _).1 hs1
      simp [prod_all_I hxsI, toInt] at this

end TDLean.Biology.Protein
