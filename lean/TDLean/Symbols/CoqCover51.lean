/-
  TDLean.Symbols.CoqCover51 -- the unnamed results of `05-higher-symbols/SelfSimilarRays.v`
  and `05-higher-symbols/UniversalSearch_L10.v`.

  `SelfSimilarRays.v`: literal evaluations of `sim_step` and of `6ⁿ`, `7ⁿ` (TABLE), the
  recurrences and `6ⁿ < 7ⁿ` (COVERED by / PORTED next to `HigherCounts.simStep_iterate`,
  which is the closed form the file never proves). `equal_distribution` is
  `real_count n = real_count n` (reflexivity; the "REAL = IMAG = DIAG" it is named for is
  `simStep_iterate`). `prism_dim_after` is truncated subtraction.

  `UniversalSearch_L10.v`: `map_op` is `Prod.swap` on `ℕ × ℕ`, `search` is `map_op` again,
  `field_full n` reads `n mod 6`, and the "L10" positions are a table of the 3-element
  monoid `field_op`. `RH_in_closed_system` / `l10_all_on_critical_line` are a case check of
  a 3-valued tag map (`sym_to_spectral`) after replacing every `N` entry by `N ∘ N = I`; they
  say nothing about ζ. All TABLE, except `search_closes_N_sequence` (induction, PORTED).

  Tier: L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TDLean.Symbols.HigherCounts
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover51

open TDLean.Symbols.HigherCounts

/-! ## `SelfSimilarRays.v` -/

def distTotal (d : Dist) : ℕ := d.zero + d.real + d.imag + d.diag

/-- `pow` of the file, verbatim (it is `Nat.pow`, `powV_eq`). -/
def powV (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => b * powV b n

theorem powV_eq (b n : ℕ) : powV b n = b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powV, ih, Nat.pow_succ, Nat.mul_comm]

def liveN (n : ℕ) : ℕ := powV 6 n
def totalN (n : ℕ) : ℕ := powV 7 n
def zeroN (n : ℕ) : ℕ := totalN n - liveN n
def liveFormula (n : ℕ) : ℕ := powV 6 (n + 1)
def totalFormula (n : ℕ) : ℕ := powV 7 n
def prismDimAfter (start k : ℕ) : ℕ := if k ≤ start then start - k else 0
def realCount : ℕ → ℕ
  | 0 => 2
  | m + 1 => 2 * powV 6 m

/-- Literal evaluations: totals of the first two `sim_step` levels, `6ⁿ`, `7ⁿ`, the
  "zero" counts, `prism_dim_after 3 k`, `real_count`.
  ORACLE: 05-higher-symbols/SelfSimilarRays.v : level1_total level1_total_is_7sq level2_total level2_total_is_7cube live_formula_0 live_formula_1 live_formula_2 total_formula_0 total_formula_1 total_formula_2 n1_total n1_live n1_zero n2_total n2_live n2_zero n3_total n3_live n3_zero dim_after_0 dim_after_1 dim_after_2 dim_after_3 real_count_1 real_count_2 real_count_3 -/
theorem rays_literals :
    distTotal (simStep baseDist) = 49 ∧ distTotal (simStep baseDist) = 7 * 7 ∧
    distTotal (simStep (simStep baseDist)) = 343 ∧
    distTotal (simStep (simStep baseDist)) = 7 * 7 * 7 ∧
    liveFormula 0 = 6 ∧ liveFormula 1 = 36 ∧ liveFormula 2 = 216 ∧
    totalFormula 0 = 1 ∧ totalFormula 1 = 7 ∧ totalFormula 2 = 49 ∧
    totalN 1 = 7 ∧ liveN 1 = 6 ∧ zeroN 1 = 1 ∧ totalN 2 = 49 ∧ liveN 2 = 36 ∧ zeroN 2 = 13 ∧
    totalN 3 = 343 ∧ liveN 3 = 216 ∧ zeroN 3 = 127 ∧
    prismDimAfter 3 0 = 3 ∧ prismDimAfter 3 1 = 2 ∧ prismDimAfter 3 2 = 1 ∧
    prismDimAfter 3 3 = 0 ∧ realCount 1 = 2 ∧ realCount 2 = 12 ∧ realCount 3 = 72 := by
  decide

/-- The general identities: `pow b 0 = 1`, `pow b 1 = b`, the ×6 / ×7 recurrences,
  `6ⁿ ≥ 1`, `6ⁿ < 7ⁿ` for `n ≥ 1`, collapse of the prism, `3 · real_count n = 6ⁿ`, and
  `zero_n n + 3 · real_count n = 7ⁿ` (all `n ≥ 1`).
  ORACLE: 05-higher-symbols/SelfSimilarRays.v : pow_0 pow_1 live_grows_by_6 total_grows_by_7 pow6_pos live_lt_total prism_collapses_in_3 equal_distribution distribution_balanced critical_line_is_one_third master_equation N_self_similar_rays -/
theorem rays_identities :
    (∀ b, powV b 0 = 1) ∧ (∀ b, powV b 1 = b) ∧
    (∀ n, liveFormula (n + 1) = 6 * liveFormula n) ∧
    (∀ n, totalFormula (n + 1) = 7 * totalFormula n) ∧
    (∀ n, powV 6 n ≥ 1) ∧ (∀ n, n ≥ 1 → liveN n < totalN n) ∧
    (∀ k, k ≥ 3 → prismDimAfter 3 k = 0) ∧ (∀ n, realCount n = realCount n) ∧
    (∀ n, n ≥ 1 → 3 * realCount n = liveN n) ∧
    (∀ n, n ≥ 1 → realCount n * 3 = liveN n) ∧
    (∀ n, n ≥ 1 → zeroN n + 3 * realCount n = totalN n) ∧
    (∀ n, totalN (n + 1) = 7 * totalN n) ∧ (∀ n, liveN (n + 1) = 6 * liveN n) ∧
    (∀ n, n ≥ 1 → zeroN n + liveN n = totalN n) := by
  have lt : ∀ n, n ≥ 1 → 6 ^ n < 7 ^ n := fun n hn =>
    Nat.pow_lt_pow_left (by decide) (by omega)
  have bal : ∀ n, n ≥ 1 → 3 * realCount n = liveN n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [realCount, liveN, powV_eq, Nat.pow_succ]; ring
  have zl : ∀ n, n ≥ 1 → zeroN n + liveN n = totalN n := by
    intro n hn
    have := lt n hn
    simp only [zeroN, liveN, totalN, powV_eq] at *
    omega
  refine ⟨fun _ => rfl, fun b => by simp [powV], fun n => ?_, fun n => ?_, fun n => ?_, ?_,
    fun k hk => ?_, fun _ => rfl, bal, fun n hn => by rw [Nat.mul_comm]; exact bal n hn,
    fun n hn => by rw [bal n hn]; exact zl n hn, fun n => ?_, fun n => ?_, zl⟩
  · simp only [liveFormula, powV_eq, Nat.pow_succ]; ring
  · simp only [totalFormula, powV_eq, Nat.pow_succ]; ring
  · rw [powV_eq]; exact Nat.one_le_pow _ _ (by decide)
  · intro n hn; simp only [liveN, totalN, powV_eq]; exact lt n hn
  · simp only [prismDimAfter]; split <;> omega
  · simp only [totalN, powV_eq, Nat.pow_succ]; ring
  · simp only [liveN, powV_eq, Nat.pow_succ]; ring

/-! ## `UniversalSearch_L10.v` -/

inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

def fieldOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

def fieldFull (n : ℕ) : Sym3 :=
  if n % 3 = 0 then .F else if n % 2 = 0 then .I else .N

def fieldSearch : Sym3 → ℕ | .I => 2 | .N => 1 | .F => 0

inductive L10Pos | II | IN | IF | NI | NN | NF | FI | FN | FF | Obs
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum L10Pos :=
  ⟨L10Pos.enumList, fun x => List.mem_of_getElem? (L10Pos.enumList_getElem?_ctorIdx_eq x)⟩

def l10Value : L10Pos → Sym3
  | .II => fieldOp .I .I | .IN => fieldOp .I .N | .IF => fieldOp .I .F
  | .NI => fieldOp .N .I | .NN => fieldOp .N .N | .NF => fieldOp .N .F
  | .FI => fieldOp .F .I | .FN => fieldOp .F .N | .FF => fieldOp .F .F
  | .Obs => .I

def isResolved : Sym3 → Bool | .N => false | _ => true

def allPos : List L10Pos := [.II, .IN, .IF, .NI, .NN, .NF, .FI, .FN, .FF, .Obs]

def l10Closed : Bool := allPos.all (fun p => isResolved (l10Value p))

inductive Pert | N | I | F deriving DecidableEq

def applyPert (s : Sym3) : Pert → Sym3
  | .N => fieldOp s .N | .I => fieldOp s .I | .F => fieldOp s .F

def l10Perturbed (p : L10Pos) : Sym3 :=
  if isResolved (l10Value p) then l10Value p else applyPert (l10Value p) .N

def l10PerturbedClosed : Bool := allPos.all (fun p => isResolved (l10Perturbed p))

inductive CriticalPos | onLine | offLine deriving DecidableEq

def symToSpectral : Sym3 → CriticalPos | .I => .onLine | .F => .onLine | .N => .offLine

def searchFold (l : List Sym3) : Sym3 := l.foldl fieldOp .I

def countOpen : ℕ := (allPos.filter (fun p => !isResolved (l10Value p))).length
def countClosedAfter : ℕ := (allPos.filter (fun p => isResolved (l10Perturbed p))).length

/-- The search is `Prod.swap`: diagonal points are fixed and stay diagonal, every target has
  a source, searching undoes the map.
  ORACLE: 05-higher-symbols/UniversalSearch_L10.v : diagonal_is_search_resolution search_total search_correct search_unit_cost search_diagonal_fixed -/
theorem search_swap :
    (∀ p : ℕ × ℕ, p.1 = p.2 → p.swap = p) ∧ (∀ t : ℕ × ℕ, ∃ s : ℕ × ℕ, s.swap = t) ∧
    (∀ s : ℕ × ℕ, s.swap.swap = s) ∧ (∀ t : ℕ × ℕ, t.swap.swap = t) ∧
    (∀ p : ℕ × ℕ, p.1 = p.2 → p.swap.1 = p.swap.2) :=
  ⟨fun ⟨a, b⟩ h => by simp only [Prod.swap_prod_mk] at *; rw [h], fun t => ⟨t.swap, t.swap_swap⟩,
   Prod.swap_swap, Prod.swap_swap, fun ⟨a, b⟩ h => h.symm⟩

/-- `field_search` inverts `field_full`, periodically with period 6.
  ORACLE: 05-higher-symbols/UniversalSearch_L10.v : field_search_correct_I field_search_correct_N field_search_correct_F field_search_total field_search_periodic -/
theorem field_search_facts :
    fieldFull (fieldSearch .I) = .I ∧ fieldFull (fieldSearch .N) = .N ∧
    fieldFull (fieldSearch .F) = .F ∧ (∀ t, fieldFull (fieldSearch t) = t) ∧
    (∀ t k, fieldFull (fieldSearch t + 6 * k) = t) := by
  refine ⟨rfl, rfl, rfl, by decide, fun t k => ?_⟩
  have h3 : (fieldSearch t + 6 * k) % 3 = fieldSearch t % 3 := by omega
  have h2 : (fieldSearch t + 6 * k) % 2 = fieldSearch t % 2 := by omega
  have := (show ∀ t, fieldFull (fieldSearch t) = t by decide) t
  simp only [fieldFull] at this ⊢
  rw [h3, h2]; exact this

/-- The L10 table: two open (`N`) positions, closed after one `N`-perturbation, every
  perturbed entry tagged `onLine` (a case check on a 3-valued tag, not a statement about ζ).
  ORACLE: 05-higher-symbols/UniversalSearch_L10.v : l10_not_closed_yet open_positions resolved_positions pert_N_closes_N pert_closes_T_IN pert_closes_T_NI l10_perturbed_is_closed l10_all_on_critical_line RH_in_closed_system double_search_resolves one_search_closes_open exactly_two_open all_ten_closed_after minimal_perturbation -/
theorem l10_table :
    l10Closed = false ∧
    (isResolved (l10Value .IN) = false ∧ isResolved (l10Value .NI) = false) ∧
    (isResolved (l10Value .II) = true ∧ isResolved (l10Value .NN) = true ∧
      isResolved (l10Value .IF) = true ∧ isResolved (l10Value .NF) = true ∧
      isResolved (l10Value .FI) = true ∧ isResolved (l10Value .FN) = true ∧
      isResolved (l10Value .FF) = true ∧ isResolved (l10Value .Obs) = true) ∧
    applyPert .N .N = .I ∧ isResolved (applyPert (l10Value .IN) .N) = true ∧
    isResolved (applyPert (l10Value .NI) .N) = true ∧ l10PerturbedClosed = true ∧
    (∀ p, symToSpectral (l10Perturbed p) = .onLine) ∧
    (∀ p, isResolved (l10Perturbed p) = true ∧ symToSpectral (l10Perturbed p) = .onLine) ∧
    searchFold [.N, .N] = .I ∧
    (fieldOp (l10Value .IN) .N = .I ∧ fieldOp (l10Value .NI) .N = .I) ∧
    countOpen = 2 ∧ countClosedAfter = 10 ∧
    (countOpen = 2 ∧ countClosedAfter = 10 ∧ countClosedAfter - countOpen = 8) := by
  decide

/-- An even number `≥ 2` of `N`s folds to `I`.
  ORACLE: 05-higher-symbols/UniversalSearch_L10.v : search_closes_N_sequence -/
theorem search_closes_N_sequence' (n : ℕ) :
    searchFold (List.replicate (2 * n + 2) .N) = .I := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
    rw [this, List.replicate_add, searchFold, List.foldl_append]
    rw [searchFold] at ih
    rw [ih]; rfl

/-- The master conjunction.
  ORACLE: 05-higher-symbols/UniversalSearch_L10.v : UNIVERSAL_SEARCH_AND_L10_CLOSURE -/
theorem universal_search_l10 :
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧ (∀ t : ℕ × ℕ, ∃ s : ℕ × ℕ, s.swap = t) ∧
    (∀ n, fieldFull n = .I ∨ fieldFull n = .N ∨ fieldFull n = .F) ∧
    (∀ n, fieldFull n = fieldFull (n + 6)) ∧ (∀ t, fieldFull (fieldSearch t) = t) ∧
    countOpen = 2 ∧ (∀ p, isResolved (l10Perturbed p) = true) ∧
    (∀ p, symToSpectral (l10Perturbed p) = .onLine) ∧ countClosedAfter = 10 := by
  refine ⟨Prod.swap_swap, search_swap.2.1, fun n => ?_, fun n => ?_, by decide, by decide,
    by decide, by decide, by decide⟩
  · simp only [fieldFull]; split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · have h3 : (n + 6) % 3 = n % 3 := by omega
    have h2 : (n + 6) % 2 = n % 2 := by omega
    simp only [fieldFull, h3, h2]

end TDLean.Symbols.CoqCover51
