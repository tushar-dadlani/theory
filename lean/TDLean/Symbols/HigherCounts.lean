/-
  TDLean.Symbols.HigherCounts -- the arithmetic of `05-higher-symbols/`: the closed forms
  the files assert but never prove, three false `Admitted` lemmas that each make their
  file's context inconsistent, and the true statements behind them.

  ORACLE: 05-higher-symbols/SelfSimilarRays.v, 05-higher-symbols/RecursiveResolutionTower.v,
          05-higher-symbols/Layers.v, 05-higher-symbols/L6_InitVerification.v,
          05-higher-symbols/AxisSymbolCounts.v, 05-higher-symbols/n_to_m_symbols.v,
          05-higher-symbols/ExtraTurnLevel.v, 05-higher-symbols/PredicateExtractTower.v

  WHAT THE ROCQ FILES PROVE, AND WHAT IS HERE.
  * `SelfSimilarRays.v`: `sim_step (z, r, i, d) = (7z + L, 2L, 2L, 2L)` with `L = r + i + d`,
    from `(1, 2, 2, 2)`. The file proves facts about the formulas `6ⁿ`, `7ⁿ` but never that
    iterating `sim_step` produces them; its banner's `6·3^(N−1)` and `3^N` are wrong.
    `simStep_iterate` is the closed form (absent in Rocq); `banner_live_false` the refutation.
    The base distribution `(1, 2, 2, 2)` is the fibre count of `F₂³ \ {0} → F₂²`
    (`base_dist_fibres`, absent in Rocq).
  * `RecursiveResolutionTower.v:254 sqrt2_convergent_3` (Admitted) states `7·7 − 2·5·5 =
    (1 − 1) + 1` in ℕ, i.e. `0 = 1`: **false**, so the file's context is inconsistent
    (`sqrt2_convergent_3_false`). The intended statement is Pell's identity for the √2
    convergents, `pₙ² − 2qₙ² = (−1)ⁿ⁺¹` (`sqrt2_pell`, absent in Rocq). `euclid_gcd_correct`
    is confirmed as `Nat.gcd` (`euclidGcd_eq_gcd`).
  * `Layers.v:159 uniqueness_of_hopf_coord` (Admitted): a symmetric `f : [0,1] → [0,1]`
    with `f n + f (1 − n) = 1` is the identity. **False** (`f ≡ ½`), so the file's context is
    inconsistent; the in-file note "true with continuity" is also false: the continuous,
    strictly increasing `½ + 4(n − ½)³`, with `f 0 = 0`, `f 1 = 1`, is a counterexample
    (`hopf_uniqueness_false`).
  * `L6_InitVerification.v:266 Axiom founding_axioms_unprovable`: **inconsistent**, refuted
    by `proof := well_formed` at an explicit well-formed file (`founding_axioms_inconsistent`).
  * `AxisSymbolCounts.v`: the counts `3, 2, 5` are literals; the content its projection
    lemmas stop short of is `Sym90 ⊕ Sym45 ≃ Sym0` (`axis_equiv`), so `5 = 3 + 2` as a
    cardinality. `diagonal_mutual_inverse` is misnamed: `fwd` is the identity of `div_45`.
  * `n_to_m_symbols.v`: its "KEY THEOREM" (comment, never stated) that the leaf residues of
    the halving tree sum to `N mod 3` is **false** (`N = 4`); true mod 3 (`leafSum_mod_three`).
  * `ExtraTurnLevel.v`: `rot_id` is not a unit for `compose_rot` (angles are unreduced `nat`),
    `rot_id_not_unit`.
  * `PredicateExtractTower.v`: the "curvature" of `1/(n+1)` is its second difference
    `2/((n+1)(n+2)(n+3)) > 0` (`second_difference`, confirmed).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Ring.Abs
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.HigherCounts

/-! ## `SelfSimilarRays.v` -/

/-- ORACLE: 05-higher-symbols/SelfSimilarRays.v : Distribution -/
structure Dist where
  zero : ℕ
  real : ℕ
  imag : ℕ
  diag : ℕ
  deriving DecidableEq

/-- ORACLE: 05-higher-symbols/SelfSimilarRays.v : live -/
def Dist.live (d : Dist) : ℕ := d.real + d.imag + d.diag

/-- ORACLE: 05-higher-symbols/SelfSimilarRays.v : sim_step -/
def simStep (d : Dist) : Dist := ⟨7 * d.zero + d.live, 2 * d.live, 2 * d.live, 2 * d.live⟩

/-- ORACLE: 05-higher-symbols/SelfSimilarRays.v : base_dist -/
def baseDist : Dist := ⟨1, 2, 2, 2⟩

/-- **The closed form of the iteration** (absent in Rocq, which proves identities between
  the formulas `6ⁿ`, `7ⁿ` but never connects them to `sim_step`): after `n` steps the
  distribution is `(7ⁿ⁺¹ − 6ⁿ⁺¹, 2·6ⁿ, 2·6ⁿ, 2·6ⁿ)`; live `= 6ⁿ⁺¹`, total `= 7ⁿ⁺¹`.
  ORACLE: 05-higher-symbols/SelfSimilarRays.v : live_recurrence, total_recurrence,
  live_lt_total, master_equation, N_self_similar_rays, level1_values, level2_total -/
theorem simStep_iterate (n : ℕ) :
    (simStep^[n] baseDist).zero + 6 ^ (n + 1) = 7 ^ (n + 1) ∧
    (simStep^[n] baseDist).real = 2 * 6 ^ n ∧ (simStep^[n] baseDist).imag = 2 * 6 ^ n ∧
    (simStep^[n] baseDist).diag = 2 * 6 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    simp only [simStep, Dist.live, h1, h2, h3]
    refine ⟨?_, by ring, by ring, by ring⟩
    have : 7 ^ (n + 2) = 7 * 7 ^ (n + 1) := by ring
    rw [this, ← h0]; ring

/-- The banner's "non-absorbed rays at level N = 6 × 3^(N−1)" is false already at
  `N = 1`: `sim_step` gives 36 live cells, not 6.
  ORACLE: 05-higher-symbols/SelfSimilarRays.v : level1_values -/
theorem banner_live_false : (simStep baseDist).live = 36 ∧ (simStep baseDist).live ≠ 6 * 3 ^ 0 := by
  decide

/-- **The base distribution `(1, 2, 2, 2)` is a fibre count** (absent in Rocq, whose
  `prism` is never applied to the Fano points): dropping the last coordinate maps the seven
  nonzero vectors of `F₂³` onto `F₂²` with one vector over `0` and two over each other point.
  ORACLE: 05-higher-symbols/SelfSimilarRays.v : base_dist, base_total -/
theorem base_dist_fibres (w : Fin 2 → Bool) :
    (Finset.univ.filter (fun v : Fin 3 → Bool =>
        v ≠ (fun _ => false) ∧ (fun i : Fin 2 => v i.castSucc) = w)).card =
      if w = (fun _ => false) then 1 else 2 := by
  revert w; decide

/-! ## `RecursiveResolutionTower.v` -/

/-- `sqrt2_convergent_3` (Admitted) is `0 = 1` in ℕ: `7·7 − 2·5·5` truncates to `0`.
  An Admitted closed falsehood, so the file's context proves `False`.
  ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : sqrt2_convergent_3 -/
theorem sqrt2_convergent_3_false : ¬ (7 * 7 - 2 * 5 * 5 = (1 - 1) + 1 : Prop) := by decide

/-- The √2 convergents `1/1, 3/2, 7/5, 17/12, …`: `(p, q) ↦ (p + 2q, p + q)`. -/
def conv : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => ((conv n).1 + 2 * (conv n).2, (conv n).1 + (conv n).2)

/-- **Pell's identity for the √2 convergents** (absent in Rocq, whose `convergent` returns
  the tail's convergent and whose three instances include the false one above):
  `pₙ² − 2qₙ² = (−1)ⁿ⁺¹`.
  ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : sqrt2_convergent_1,
  sqrt2_convergent_2, approx_sqrt2_level2, convergent -/
theorem sqrt2_pell (n : ℕ) : (conv n).1 ^ 2 - 2 * (conv n).2 ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [conv]
    rw [pow_succ (-1 : ℤ) (n + 1), ← ih]; ring

/-- ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : euclid_gcd -/
def euclidGcd (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | f + 1 => match b with
    | 0 => a
    | b' + 1 => euclidGcd (b' + 1) (a % (b' + 1)) f

/-- ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : euclid_gcd_correct -/
theorem euclidGcd_eq_gcd : ∀ fuel a b, b ≤ fuel → euclidGcd a b fuel = Nat.gcd a b
  | 0, a, b, h => by obtain rfl : b = 0 := by omega
                     simp [euclidGcd]
  | f + 1, a, 0, _ => by simp [euclidGcd]
  | f + 1, a, b' + 1, h => by
    simp only [euclidGcd]
    have hm := Nat.mod_lt a (Nat.zero_lt_succ b')
    simp only [Nat.succ_eq_add_one] at hm
    rw [euclidGcd_eq_gcd f _ _ (by omega),
      Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-! ## `Layers.v` -/

/-- The cubic counterexample `½ + 4(n − ½)³`. -/
noncomputable def hopfCubic (n : ℝ) : ℝ := 1 / 2 + 4 * (n - 1 / 2) ^ 3

/-- **`uniqueness_of_hopf_coord` (Admitted) is false, and so is the "true with continuity"
  repair**: `½ + 4(n − ½)³` is continuous, strictly increasing, fixes `0` and `1`, maps
  `[0,1]` into `[0,1]`, satisfies `f n + f (1 − n) = 1`, and is not the identity
  (`f ¼ = 7/16`). The Admitted statement makes `Layers.v` inconsistent.
  ORACLE: 05-higher-symbols/Layers.v : uniqueness_of_hopf_coord -/
theorem hopf_uniqueness_false :
    Continuous hopfCubic ∧ StrictMono hopfCubic ∧ hopfCubic 0 = 0 ∧ hopfCubic 1 = 1 ∧
    (∀ n, 0 ≤ n → n ≤ 1 → 0 ≤ hopfCubic n ∧ hopfCubic n ≤ 1) ∧
    (∀ n, hopfCubic n + hopfCubic (1 - n) = 1) ∧ hopfCubic (1 / 4) = 7 / 16 := by
  refine ⟨by unfold hopfCubic; fun_prop, ?_, by norm_num [hopfCubic], by norm_num [hopfCubic],
    fun n h0 h1 => ?_, fun n => by unfold hopfCubic; ring, by norm_num [hopfCubic]⟩
  · intro a b hab
    unfold hopfCubic
    have : (a - 1 / 2) ^ 3 < (b - 1 / 2) ^ 3 := Odd.strictMono_pow (by decide) (by linarith)
    linarith
  · unfold hopfCubic
    have h2 : (n - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : -(1 / 8) ≤ (n - 1 / 2) ^ 3 ∧ (n - 1 / 2) ^ 3 ≤ 1 / 8 := by
      constructor <;> nlinarith [sq_nonneg (n - 1 / 2)]
    constructor <;> linarith [h3.1, h3.2]

/-- The literal Admitted statement, refuted (`f ≡ ½`, `n = 0`).
  ORACLE: 05-higher-symbols/Layers.v : uniqueness_of_hopf_coord -/
theorem uniqueness_of_hopf_coord_false :
    ¬ ∀ f : ℝ → ℝ, (∀ n, 0 ≤ n ∧ n ≤ 1 → 0 ≤ f n ∧ f n ≤ 1) →
      (∀ n, 0 ≤ n ∧ n ≤ 1 → f n + f (1 - n) = 1) → ∀ n, 0 ≤ n ∧ n ≤ 1 → f n = n := by
  intro h
  have := h (fun _ => 1 / 2) (fun _ _ => by norm_num) (fun _ _ => by norm_num) 0 (by norm_num)
  norm_num at this

/-! ## `L6_InitVerification.v` -/

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : Company -/
structure Company where
  id : ℕ
  axiomCount : ℕ
  unknownKernel : Bool

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : Product -/
structure Product where
  id : ℕ
  companyRef : ℕ
  axiomCount : ℕ
  unknownKernel : Bool

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : Employee -/
structure Employee where
  id : ℕ
  companyRef : ℕ

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : Technology -/
structure Technology where
  id : ℕ
  companyRef : ℕ
  productRef : ℕ
  unknownKernel : Bool

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : InitFile -/
structure InitFile where
  company : Company
  product : Product
  employee : Employee
  technology : Technology

/-- ORACLE: 05-higher-symbols/L6_InitVerification.v : well_formed (with
  references_consistent, ids_distinct, kernel_honest, company_axioms_sufficient inlined) -/
def WellFormed (i : InitFile) : Prop :=
  (i.product.companyRef = i.company.id ∧ i.employee.companyRef = i.company.id ∧
    i.technology.companyRef = i.company.id ∧ i.technology.productRef = i.product.id) ∧
  (i.company.id ≠ i.product.id ∧ i.company.id ≠ i.employee.id ∧
    i.company.id ≠ i.technology.id ∧ i.product.id ≠ i.employee.id ∧
    i.product.id ≠ i.technology.id ∧ i.employee.id ≠ i.technology.id) ∧
  (i.company.unknownKernel = true ∧ i.product.unknownKernel = true ∧
    i.technology.unknownKernel = true) ∧
  2 ≤ i.company.axiomCount

/-- **`Axiom founding_axioms_unprovable` is inconsistent**: take `proof := well_formed` at the
  well-formed file with ids `0, 1, 2, 3`. (Its `Admitted` `well_formed_decidable` is a
  decidable conjunction of `ℕ`/`Bool` equalities, and needs no admit.)
  ORACLE: 05-higher-symbols/L6_InitVerification.v : founding_axioms_unprovable,
  well_formed_decidable -/
theorem founding_axioms_inconsistent :
    ¬ ∀ i : InitFile, WellFormed i →
      ¬ ∃ proof : InitFile → Prop, proof i ∧ ∀ j, proof j → WellFormed j := by
  intro h
  let i0 : InitFile := ⟨⟨0, 2, true⟩, ⟨1, 0, 0, true⟩, ⟨2, 0⟩, ⟨3, 0, 1, true⟩⟩
  have hw : WellFormed i0 := by unfold WellFormed; decide
  exact h i0 hw ⟨WellFormed, hw, fun _ h => h⟩

/-! ## `AxisSymbolCounts.v` -/

/-- ORACLE: 05-higher-symbols/AxisSymbolCounts.v : Sym90 -/
inductive Sym90 | I | N | F deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym90 :=
  ⟨Sym90.enumList, fun x => List.mem_of_getElem? (Sym90.enumList_getElem?_ctorIdx_eq x)⟩
/-- ORACLE: 05-higher-symbols/AxisSymbolCounts.v : Sym45 -/
inductive Sym45 | fwd | inv deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym45 :=
  ⟨Sym45.enumList, fun x => List.mem_of_getElem? (Sym45.enumList_getElem?_ctorIdx_eq x)⟩
/-- ORACLE: 05-higher-symbols/AxisSymbolCounts.v : Sym0 -/
inductive Sym0 | zero | one | plus | minus | times deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym0 :=
  ⟨Sym0.enumList, fun x => List.mem_of_getElem? (Sym0.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: 05-higher-symbols/AxisSymbolCounts.v : proj_90_to_0, proj_45_to_0 -/
def proj : Sym90 ⊕ Sym45 → Sym0
  | .inl .I => .one | .inl .N => .minus | .inl .F => .zero
  | .inr .fwd => .plus | .inr .inv => .times

/-- **The count `5 = 3 + 2` as a cardinality** (absent in Rocq, whose `count_0 := 5` is a
  literal and whose projection lemmas prove injectivity, disjointness and covering
  separately): the two projections assemble to a bijection `Sym90 ⊕ Sym45 ≃ Sym0`.
  ORACLE: 05-higher-symbols/AxisSymbolCounts.v : proj_90_injective, proj_45_injective,
  proj_images_disjoint, sym0_partition, total_symbol_count -/
theorem axis_equiv : Function.Bijective proj ∧
    Fintype.card Sym0 = Fintype.card Sym90 + Fintype.card Sym45 := by
  refine ⟨⟨fun a b h => ?_, fun s => ?_⟩, by decide⟩
  · rcases a with a | a <;> rcases b with b | b <;> cases a <;> cases b <;>
      first | rfl | exact absurd h (by decide)
  · cases s
    exacts [⟨.inl .F, rfl⟩, ⟨.inl .I, rfl⟩, ⟨.inr .fwd, rfl⟩, ⟨.inl .N, rfl⟩, ⟨.inr .inv, rfl⟩]

/-- ORACLE: 05-higher-symbols/AxisSymbolCounts.v : div_45 -/
def div45 : Sym45 → Sym45 → Sym45
  | .fwd, .fwd => .fwd | .inv, .inv => .fwd | .fwd, .inv => .inv | .inv, .fwd => .inv

/-- `div_45` is `ℤ/2` with `fwd` the identity: `fwd` and `inv` are not "mutual inverses"
  (`fwd · inv = inv`); `inv` is its own inverse.
  ORACLE: 05-higher-symbols/AxisSymbolCounts.v : diagonal_mutual_inverse,
  diagonal_period_two -/
theorem div45_identity : (∀ x, div45 .fwd x = x ∧ div45 x .fwd = x) ∧
    div45 .inv .inv = .fwd ∧ div45 .fwd .inv ≠ .fwd := by
  decide

/-! ## `n_to_m_symbols.v` -- the halving tree -/

/-- The residue at a leaf of size `≤ 3` (`3 ↦ 0`, `2 ↦ 2`, `1 ↦ 1`); a node of size `n > 3`
  splits into `n / 2` and `n − n / 2`, as in the file's PART 4 comment. -/
def leafSum (n : ℕ) : ℕ :=
  if n ≤ 3 then (if n = 3 then 0 else n) else leafSum (n / 2) + leafSum (n - n / 2)
termination_by n
decreasing_by all_goals omega

/-- **The "KEY THEOREM" of `n_to_m_symbols.v` (stated only in a comment) is false**: the
  leaf residues of `4 = 2 + 2` sum to `4`, not `4 mod 3 = 1`.
  ORACLE: 05-higher-symbols/n_to_m_symbols.v : split_preserves_residue -/
theorem leafSum_four : leafSum 4 = 4 ∧ leafSum 4 ≠ 4 % 3 := by
  have h2 : leafSum 2 = 2 := by rw [leafSum]; simp
  have : leafSum 4 = 4 := by rw [leafSum]; simp [h2]
  exact ⟨this, by rw [this]; decide⟩

/-- The true statement: the leaf residues sum to `N` modulo 3.
  ORACLE: 05-higher-symbols/n_to_m_symbols.v : triadic_decomp, residue_correction,
  core_residue_reconstruct -/
theorem leafSum_mod_three (n : ℕ) : leafSum n % 3 = n % 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [leafSum]
    split_ifs with h h3
    · subst h3; rfl
    · rfl
    · rw [Nat.add_mod, ih _ (by omega), ih _ (by omega), ← Nat.add_mod]
      congr 1; omega

/-! ## `ExtraTurnLevel.v` -/

/-- ORACLE: 05-higher-symbols/ExtraTurnLevel.v : TRot -/
structure TRot where
  angle : ℕ
  level : Bool
  deriving DecidableEq

/-- ORACLE: 05-higher-symbols/ExtraTurnLevel.v : compose_rot (levels: XOR) -/
def composeRot (r s : TRot) : TRot := ⟨(r.angle + s.angle) % 360, xor r.level s.level⟩

/-- `rot_id` is not a unit for `compose_rot`: angles are unreduced naturals, and
  `rot_id ∘ (360°, I) = (0°, I)`. So the Rocq structure is not the group `ℤ/360 × ℤ/2` it
  describes (which, being disconnected, would not be `Spin(2) ≅ S¹` either).
  ORACLE: 05-higher-symbols/ExtraTurnLevel.v : rot_id, extra_level_summary -/
theorem rot_id_not_unit : composeRot ⟨0, false⟩ ⟨360, false⟩ ≠ ⟨360, false⟩ := by decide

/-! ## `PredicateExtractTower.v` -/

/-- The second difference of `1/(n+1)` is `2/((n+1)(n+2)(n+3)) > 0`.
  ORACLE: 05-higher-symbols/PredicateExtractTower.v : curvature_positive,
  tangent_negative -/
theorem second_difference (n : ℕ) :
    (1 : ℝ) / (n + 1) - 2 / (n + 2) + 1 / (n + 3) = 2 / ((n + 1) * (n + 2) * (n + 3)) ∧
    0 < (2 : ℝ) / ((n + 1) * (n + 2) * (n + 3)) ∧ (1 : ℝ) / (n + 2) < 1 / (n + 1) := by
  refine ⟨by field_simp; ring, by positivity, ?_⟩
  apply one_div_lt_one_div_of_lt (by positivity); linarith

end TDLean.Symbols.HigherCounts
