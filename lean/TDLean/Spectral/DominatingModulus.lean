/-
  TDLean.Spectral.DominatingModulus

  ORACLE: spectral-theory/DominatingModulus.v

  What the Rocq file proves (pure ℕ, axiom-free there):
  * `bigmax_ge`: `i ≤ k → h i ≤ max_{j ≤ k} h j`;
  * `countable_family_bounded`: for every `Fam : ℕ → (ℕ → ℕ)` some `g` eventually dominates
    every `Fam i` (witness: the diagonal `g n = 1 + max_{i ≤ n} Fam i n`);
  * `no_countable_dominating`: no `D : ℕ → (ℕ → ℕ)` is dominating.

  The header reads these as `ℵ₀ < 𝔟` and `ℵ₀ < 𝔡`, but the Rocq file defines neither
  cardinal; it proves only the statements about ℕ-indexed families. Here the cardinals are
  actually defined (`bNum`, `dNum`, as `sInf` of the cardinalities of unbounded / dominating
  families in `Cardinal.{0}`) and the claimed inequalities are proved:
  `aleph0_lt_bNum : ℵ₀ < 𝔟`, `aleph0_lt_dNum : ℵ₀ < 𝔡`, and also `bNum_le_dNum : 𝔟 ≤ 𝔡`,
  which the header asserts (`ℵ₀ < 𝔟 ≤ 𝔡`) but the Rocq file does not prove.

  mathlib identifications.
  * `dominates g f ↔ f ≤ᶠ[atTop] g` (`dominates_iff_eventuallyLE`): eventual domination
    is `Filter.EventuallyLE` along `atTop`.
  * `bigmax h k = (range (k+1)).sup h` (`bigmax_eq_sup`).
  * "Countable family" is `Set.Countable` (`countable_set_bounded`, via
    `Set.Countable.exists_eq_range`), and "≤ ℵ₀" is `Cardinal.le_aleph0_iff_set_countable`.

  Findings. Both Rocq theorems are correct and non-vacuous. The cardinal-invariant reading
  of the header is now an actual theorem rather than an interpretation. The phrase "on the
  CReal convergence modulus" is interpretive: the objects are arbitrary `ℕ → ℕ`.
  No `Admitted` in the Rocq file.
-/
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace TDLean.Spectral.DominatingModulus

open Filter Cardinal

/-- Eventual domination `f ≤* g`. -/
def dominates (g f : ℕ → ℕ) : Prop := ∃ N, ∀ n, N ≤ n → f n ≤ g n

/-- Agreement with mathlib: eventual domination is `EventuallyLE` along `atTop`. -/
theorem dominates_iff_eventuallyLE (g f : ℕ → ℕ) : dominates g f ↔ f ≤ᶠ[atTop] g := by
  rw [EventuallyLE, eventually_atTop]; rfl

/-- The windowed maximum, transcribed. -/
def bigmax (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => h 0
  | k + 1 => max (bigmax h k) (h (k + 1))

theorem bigmax_eq_sup (h : ℕ → ℕ) (k : ℕ) : bigmax h k = (Finset.range (k + 1)).sup h := by
  induction k with
  | zero => simp [bigmax]
  | succ k ih =>
    rw [bigmax, ih, Finset.range_add_one (n := k + 1), Finset.sup_insert, max_comm]

/-- ORACLE: spectral-theory/DominatingModulus.v : bigmax_ge. -/
theorem bigmax_ge (h : ℕ → ℕ) (k i : ℕ) (hi : i ≤ k) : h i ≤ bigmax h k := by
  rw [bigmax_eq_sup]
  exact Finset.le_sup (f := h) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The diagonal modulus. -/
def diag (Fam : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := bigmax (fun i => Fam i n) n + 1

/-- ORACLE: spectral-theory/DominatingModulus.v : countable_family_bounded. -/
theorem countable_family_bounded (Fam : ℕ → ℕ → ℕ) : ∃ g, ∀ i, dominates g (Fam i) :=
  ⟨diag Fam, fun i => ⟨i, fun n hn => Nat.le_succ_of_le (bigmax_ge (fun j => Fam j n) n i hn)⟩⟩

/-- A family is dominating if every function is eventually dominated by a member. -/
def dominating (D : ℕ → ℕ → ℕ) : Prop := ∀ f, ∃ i, dominates (D i) f

/-- No function is dominated by something it strictly dominates eventually. -/
theorem not_dominates_succ (g : ℕ → ℕ) (d : ℕ → ℕ) (hd : dominates g d) :
    ¬ dominates d (fun n => g n + 1) := by
  rintro ⟨N1, h1⟩
  obtain ⟨N2, h2⟩ := hd
  have h1' : g (max N1 N2) + 1 ≤ d (max N1 N2) := h1 (max N1 N2) (le_max_left _ _)
  have h2' := h2 (max N1 N2) (le_max_right _ _)
  omega

/-- ORACLE: spectral-theory/DominatingModulus.v : no_countable_dominating. -/
theorem no_countable_dominating (D : ℕ → ℕ → ℕ) : ¬ dominating D := by
  intro hD
  obtain ⟨g, hg⟩ := countable_family_bounded D
  obtain ⟨i, hi⟩ := hD (fun n => g n + 1)
  exact not_dominates_succ g (D i) (hg i) hi

/-! ### The cardinal invariants themselves -/

/-- `F` is bounded: a single `g` eventually dominates every member. -/
def Bounded (F : Set (ℕ → ℕ)) : Prop := ∃ g, ∀ f ∈ F, dominates g f

/-- `D` is dominating (cofinal for `≤*`). -/
def Dominating (D : Set (ℕ → ℕ)) : Prop := ∀ f, ∃ d ∈ D, dominates d f

/-- Every countable set of functions is bounded. -/
theorem countable_set_bounded {F : Set (ℕ → ℕ)} (hF : F.Countable) : Bounded F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨Fam, rfl⟩ := hF.exists_eq_range hne
  obtain ⟨g, hg⟩ := countable_family_bounded Fam
  exact ⟨g, by rintro _ ⟨i, rfl⟩; exact hg i⟩

/-- A dominating set is unbounded. -/
theorem not_bounded_of_dominating {D : Set (ℕ → ℕ)} (hD : Dominating D) : ¬ Bounded D := by
  rintro ⟨g, hg⟩
  obtain ⟨d, hdD, hd⟩ := hD (fun n => g n + 1)
  exact not_dominates_succ g d (hg d hdD) hd

/-- The bounding number `𝔟`: least cardinality of an unbounded family. -/
noncomputable def bNum : Cardinal.{0} := sInf {κ | ∃ F : Set (ℕ → ℕ), ¬ Bounded F ∧ #F = κ}

/-- The dominating number `𝔡`: least cardinality of a dominating family. -/
noncomputable def dNum : Cardinal.{0} := sInf {κ | ∃ D : Set (ℕ → ℕ), Dominating D ∧ #D = κ}

theorem dominating_univ : Dominating Set.univ :=
  fun f => ⟨f, trivial, 0, fun _ _ => le_rfl⟩

/-- **`ℵ₀ < 𝔟`**, the header's claim, as an actual statement about a cardinal. -/
theorem aleph0_lt_bNum : ℵ₀ < bNum := by
  have hne : {κ | ∃ F : Set (ℕ → ℕ), ¬ Bounded F ∧ #F = κ}.Nonempty :=
    ⟨_, Set.univ, not_bounded_of_dominating dominating_univ, rfl⟩
  obtain ⟨F, hF, hcard⟩ := csInf_mem hne
  rw [bNum, ← hcard]
  by_contra hle
  exact hF (countable_set_bounded (le_aleph0_iff_set_countable.1 (not_lt.1 hle)))

/-- **`ℵ₀ < 𝔡`**. -/
theorem aleph0_lt_dNum : ℵ₀ < dNum := by
  have hne : {κ | ∃ D : Set (ℕ → ℕ), Dominating D ∧ #D = κ}.Nonempty :=
    ⟨_, Set.univ, dominating_univ, rfl⟩
  obtain ⟨D, hD, hcard⟩ := csInf_mem hne
  rw [dNum, ← hcard]
  by_contra hle
  exact not_bounded_of_dominating hD
    (countable_set_bounded (le_aleph0_iff_set_countable.1 (not_lt.1 hle)))

/-- **`𝔟 ≤ 𝔡`**: asserted in the Rocq header, not proved there. -/
theorem bNum_le_dNum : bNum ≤ dNum := by
  have hne : {κ | ∃ D : Set (ℕ → ℕ), Dominating D ∧ #D = κ}.Nonempty :=
    ⟨_, Set.univ, dominating_univ, rfl⟩
  obtain ⟨D, hD, hcard⟩ := csInf_mem hne
  rw [dNum, ← hcard]
  exact csInf_le' ⟨D, not_bounded_of_dominating hD, rfl⟩

end TDLean.Spectral.DominatingModulus
