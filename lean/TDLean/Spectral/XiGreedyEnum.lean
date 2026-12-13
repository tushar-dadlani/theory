/-
  TDLean.Spectral.XiGreedyEnum

  ORACLE: spectral-theory/XiGreedyEnum.v

  WHAT THE ROCQ FILE PROVES. The zero enumeration of `ξ = XiC`, built greedily: at each step
  take the lexicographically least (in `(‖z‖, Im z)`) zero whose multiplicity is not yet used up.
  * `lexle` and `lexle_refl`, `lexle_mod`, `lexle_trans`, `lexle_total`, `lexle_antisym_zero`
    (antisymmetric on the zeros, `XiLexCount.zero_determined`); `list_lex_min`;
  * `unsat`, `unsatb`, `unsatb_true`, `unsatb_of`, `Pnext`, `next_ex`, `next_uniq`, `nextz`
    (Rocq: `C_definite_description`; here `Classical.choose`), `nextz_spec`;
  * the sequence `L`, `grho`, `L_length`, `takeN_L`, `L_split`, `L_count_mono`, `L_in_zero`,
    `L_in_index`, `grho_mono` (no backtracking);
  * `cond_i`, `cond_ii`, `L_XiPeel`, `L_small_bound`, `cond_iii`, `cond_iv`, and
    `xi_zero_enum : ZeroEnum grho`, `xi_zero_enum_exists`, `xi_zero_enumG_exists`.
  All 32 results and the definitions are ported with their names.

  RELATION TO EXISTING LEAN. `XiZeroEnum.zeroEnum_exists` (stage-by-stage peeling, sorted by
  modulus) and `XiHcof.zeroEnumG_exists` already gave the two existence statements; this file
  adds Rocq's construction and its extra content: `grho` is lex-monotone (`grho_mono`), lists
  every zero exactly `Mult` times in each disc (`cond_iv`), and is onto (`XiEnumOnto`).

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiPeelExtend
import TDLean.Spectral.XiLexCount
import TDLean.Spectral.XiGseqSkolem

namespace TDLean.Spectral.XiGreedyEnum

open Classical
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_zero)
open TDLean.Spectral.XiCountData (Ncount Ncount_max)
open TDLean.Spectral.XiMultiplicity (Mult Mult_pos_iff)
open TDLean.Spectral.XiPeelExtend (sub_mult_peel ZeroEnum_of_spec)
open TDLean.Spectral.XiPeelEntire (xi_XiPeel)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.XiHcof (ZeroEnumG)

/-! ## A. The lexicographic order on `ℂ` -/

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : lexle. -/
def lexle (a b : ℂ) : Prop := ‖a‖ < ‖b‖ ∨ (‖a‖ = ‖b‖ ∧ a.im ≤ b.im)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : lexle_refl. -/
theorem lexle_refl (a : ℂ) : lexle a a := Or.inr ⟨rfl, le_rfl⟩

/-- ORACLE: spectral-theory/XiGreedyEnum.v : lexle_mod. -/
theorem lexle_mod (a b : ℂ) (h : lexle a b) : ‖a‖ ≤ ‖b‖ := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- ORACLE: spectral-theory/XiGreedyEnum.v : lexle_trans. -/
theorem lexle_trans (a b c : ℂ) (h1 : lexle a b) (h2 : lexle b c) : lexle a c := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_le h2.le)
  · exact Or.inl (h1.le.trans_lt h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- ORACLE: spectral-theory/XiGreedyEnum.v : lexle_total. -/
theorem lexle_total (a b : ℂ) : lexle a b ∨ lexle b a := by
  rcases lt_trichotomy ‖a‖ ‖b‖ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.im b.im with hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
  · exact Or.inr (Or.inl h)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : lexle_antisym_zero. -/
theorem lexle_antisym_zero (a b : ℂ) (ha : XiC a = 0) (hb : XiC b = 0) (hab : lexle a b)
    (hba : lexle b a) : a = b := by
  have hm : ‖a‖ = ‖b‖ := le_antisymm (lexle_mod a b hab) (lexle_mod b a hba)
  have hi : a.im = b.im := by
    rcases hab with h1 | ⟨_, h1⟩
    · exact absurd hm h1.ne
    rcases hba with h2 | ⟨_, h2⟩
    · exact absurd hm.symm h2.ne
    exact le_antisymm h1 h2
  exact XiLexCount.zero_determined a b ha hb hm hi

/-! ## B. A non-empty finite list has a lex-least element -/

/-- ORACLE: spectral-theory/XiGreedyEnum.v : list_lex_min. -/
theorem list_lex_min (s : List ℂ) (hne : s ≠ []) : ∃ w ∈ s, ∀ v ∈ s, lexle w v := by
  induction s with
  | nil => exact absurd rfl hne
  | cons a s ih =>
    rcases s with _ | ⟨b, s''⟩
    · exact ⟨a, List.mem_cons_self .., fun v hv => by
        rw [List.mem_singleton.1 hv]; exact lexle_refl a⟩
    · obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil _ _)
      rcases lexle_total a m with ham | hma
      · refine ⟨a, List.mem_cons_self .., fun v hv => ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact lexle_refl _
        · exact lexle_trans a m v ham (hmin v hv)
      · refine ⟨m, List.mem_cons_of_mem a hm, fun v hv => ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hma
        · exact hmin v hv

/-! ## C. The greedy step -/

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : unsat. -/
def unsat (l : List ℂ) (w : ℂ) : Prop := XiC w = 0 ∧ l.count w < Mult w

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : unsatb. -/
noncomputable def unsatb (l : List ℂ) (x : ℂ) : Bool := decide (l.count x < Mult x)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : unsatb_true. -/
theorem unsatb_true (l : List ℂ) (x : ℂ) (h : unsatb l x = true) : l.count x < Mult x :=
  of_decide_eq_true h

/-- ORACLE: spectral-theory/XiGreedyEnum.v : unsatb_of. -/
theorem unsatb_of (l : List ℂ) (x : ℂ) (h : l.count x < Mult x) : unsatb l x = true :=
  decide_eq_true h

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : Pnext. -/
def Pnext (l : List ℂ) (w : ℂ) : Prop := unsat l w ∧ ∀ v, unsat l v → lexle w v

/-- ORACLE: spectral-theory/XiGreedyEnum.v : next_ex. -/
theorem next_ex (l : List ℂ) : ∃ w, Pnext l w := by
  obtain ⟨w0, hz0, hnin0⟩ := XiInfinitelyManyZeros.xi_zero_outside l
  have hc0 : l.count w0 = 0 := List.count_eq_zero_of_not_mem hnin0
  have hm0 : 1 ≤ Mult w0 := (Mult_pos_iff w0).2 hz0
  obtain ⟨l0, -, -, hzl0, hcomp0⟩ := xi_XiPeel (‖w0‖ + 1) (by positivity)
  set cands := l0.filter (unsatb l)
  have hin0 : w0 ∈ cands :=
    List.mem_filter.2 ⟨hcomp0 w0 (by linarith) hz0, unsatb_of l w0 (by omega)⟩
  obtain ⟨m, hm, hmin⟩ := list_lex_min cands (List.ne_nil_of_mem hin0)
  obtain ⟨hml, hmb⟩ := List.mem_filter.1 hm
  have hmu : unsat l m := ⟨hzl0 m hml, unsatb_true l m hmb⟩
  refine ⟨m, hmu, fun v hv => ?_⟩
  rcases lexle_total m v with h | h
  · exact h
  · have hvw0 := lexle_trans v m w0 h (hmin w0 hin0)
    have hvm := lexle_mod v w0 hvw0
    exact hmin v (List.mem_filter.2 ⟨hcomp0 v (by linarith) hv.1, unsatb_of l v hv.2⟩)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : next_uniq. -/
theorem next_uniq (l : List ℂ) (w1 w2 : ℂ) (h1 : Pnext l w1) (h2 : Pnext l w2) : w1 = w2 :=
  lexle_antisym_zero w1 w2 h1.1.1 h2.1.1 (h1.2 w2 h2.1) (h2.2 w1 h1.1)

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : nextz.
The lex-least unsaturated zero (unique by `next_uniq`). -/
noncomputable def nextz (l : List ℂ) : ℂ := Classical.choose (next_ex l)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : nextz_spec. -/
theorem nextz_spec (l : List ℂ) : Pnext l (nextz l) := Classical.choose_spec (next_ex l)

/-! ## D. The sequence -/

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : L. The first `n` greedy picks. -/
noncomputable def L : ℕ → List ℂ
  | 0 => []
  | m + 1 => L m ++ [nextz (L m)]

/-- ORACLE (definition): spectral-theory/XiGreedyEnum.v : grho. The greedy enumeration. -/
noncomputable def grho (n : ℕ) : ℂ := nextz (L n)

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_length. -/
theorem L_length (n : ℕ) : (L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [L, ih]

/-- ORACLE: spectral-theory/XiGreedyEnum.v : takeN_L. -/
theorem takeN_L (N : ℕ) : takeN grho N = L N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [takeN] at ih ⊢
    rw [List.range_succ, List.map_append, ih]
    rfl

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_split. -/
theorem L_split (m n : ℕ) (hmn : m ≤ n) : ∃ r, L n = L m ++ r := by
  induction n with
  | zero => exact ⟨[], by rw [Nat.le_zero.1 hmn]; simp⟩
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ [nextz (L n)], by rw [L, hr, List.append_assoc]⟩
    · exact ⟨[], by rw [le_antisymm hmn h]; simp⟩

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_count_mono. -/
theorem L_count_mono (m n : ℕ) (w : ℂ) (hmn : m ≤ n) : (L m).count w ≤ (L n).count w := by
  obtain ⟨r, hr⟩ := L_split m n hmn
  rw [hr, List.count_append]; omega

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_in_index. -/
theorem L_in_index (n : ℕ) (w : ℂ) (hw : w ∈ L n) : ∃ k, k < n ∧ w = grho k := by
  rw [← takeN_L] at hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
  exact ⟨k, List.mem_range.1 hk, rfl⟩

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_in_zero. -/
theorem L_in_zero (n : ℕ) (w : ℂ) (hw : w ∈ L n) : XiC w = 0 := by
  obtain ⟨k, -, rfl⟩ := L_in_index n w hw
  exact (nextz_spec (L k)).1.1

/-! ## E. Greedy is monotone -/

/-- ORACLE: spectral-theory/XiGreedyEnum.v : grho_mono. -/
theorem grho_mono (m n : ℕ) (hmn : m ≤ n) : lexle (grho m) (grho n) :=
  (nextz_spec (L m)).2 _ ⟨(nextz_spec (L n)).1.1,
    (L_count_mono m n _ hmn).trans_lt (nextz_spec (L n)).1.2⟩

/-! ## F. The four conditions of `ZeroEnum_of_spec` -/

/-- ORACLE: spectral-theory/XiGreedyEnum.v : cond_i. -/
theorem cond_i (n : ℕ) : XiC (grho n) = 0 := (nextz_spec (L n)).1.1

/-- ORACLE: spectral-theory/XiGreedyEnum.v : cond_ii. -/
theorem cond_ii (N : ℕ) (w : ℂ) : (takeN grho N).count w ≤ Mult w := by
  rw [takeN_L]
  induction N with
  | zero => simp [L]
  | succ N ih =>
    rw [L, List.count_append]
    by_cases he : nextz (L N) = w
    · have hlt := (nextz_spec (L N)).1.2
      rw [he] at hlt
      rw [he, List.count_singleton_self]; omega
    · rw [List.count_eq_zero_of_not_mem fun h => he (List.mem_singleton.1 h).symm]; omega

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_XiPeel. -/
theorem L_XiPeel (n : ℕ) : XiPeel (L n) :=
  sub_mult_peel _ (L_in_zero n) fun w => by rw [← takeN_L]; exact cond_ii n w

/-- ORACLE: spectral-theory/XiGreedyEnum.v : L_small_bound. -/
theorem L_small_bound (n : ℕ) (B : ℝ) (hsm : ∀ m, m < n → ‖grho m‖ < B) : n ≤ Ncount B := by
  refine Ncount_max B n ⟨L n, L_XiPeel n, fun w hw => ?_, L_length n⟩
  obtain ⟨k, hk, rfl⟩ := L_in_index n w hw
  exact hsm k hk

/-- ORACLE: spectral-theory/XiGreedyEnum.v : cond_iii. -/
theorem cond_iii (B : ℝ) : ∃ N, ∀ n, N ≤ n → B ≤ ‖grho n‖ := by
  refine ⟨Ncount B + 1, fun n hn => le_of_not_gt fun h => ?_⟩
  have := L_small_bound n B fun m hm => (lexle_mod _ _ (grho_mono m n hm.le)).trans_lt h
  omega

/-- ORACLE: spectral-theory/XiGreedyEnum.v : cond_iv. -/
theorem cond_iv (R : ℝ) (_HR : 0 < R) :
    ∃ N, ∀ z, ‖z‖ < R → XiC z = 0 → (takeN grho N).count z = Mult z := by
  refine ⟨Ncount R + 1, fun z hz hzero => le_antisymm (cond_ii _ z) (le_of_not_gt fun H => ?_)⟩
  set N := Ncount R + 1
  rw [takeN_L] at H
  have hlex : lexle (grho N) z := (nextz_spec (L N)).2 z ⟨hzero, H⟩
  have hmodN : ‖grho N‖ < R := (lexle_mod _ _ hlex).trans_lt hz
  have := L_small_bound N R fun m hm => (lexle_mod _ _ (grho_mono m N hm.le)).trans_lt hmodN
  omega

/-! ## G. The enumeration -/

/-- ORACLE: spectral-theory/XiGreedyEnum.v : xi_zero_enum. -/
theorem xi_zero_enum : ZeroEnum grho :=
  ZeroEnum_of_spec grho cond_i cond_ii cond_iii cond_iv

/-- ORACLE: spectral-theory/XiGreedyEnum.v : xi_zero_enum_exists. -/
theorem xi_zero_enum_exists : ∃ rho, ZeroEnum rho := ⟨grho, xi_zero_enum⟩

/-- ORACLE: spectral-theory/XiGreedyEnum.v : xi_zero_enumG_exists. -/
theorem xi_zero_enumG_exists : ∃ (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ), ZeroEnumG rho Gseq := by
  obtain ⟨Gseq, hG⟩ := XiGseqSkolem.ZeroEnum_to_ZeroEnumG grho xi_zero_enum
  exact ⟨grho, Gseq, hG⟩

end TDLean.Spectral.XiGreedyEnum
