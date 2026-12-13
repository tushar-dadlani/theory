/-
  TDLean.Foundations.CoqCover5 -- the unnamed results of `00-foundations/{PairInvariant,
  holonomy_axiom_reduction, holonomy_conjecture, foldcollapse, PoleCollapse}.v`
  (Phase 2: every Coq result accounted for). Dispositions:
  `docs/migration/dispositions/00-foundations.tsv`. Tier L1 or below.
-/
import TDLean.Foundations.Diagonal
import TDLean.Foundations.Tables
import TDLean.Synthesis.Cores

set_option linter.style.longLine false

namespace TDLean.Foundations.CoqCover5

/-! ### `00-foundations/PairInvariant.v`

Strata depths `0, 1/2, 1/3, 1` against `F_gap n = 1/(n+1)` (`Synthesis.Cores.fGap`). -/
namespace PairInvariant

open TDLean.Synthesis.Cores

inductive Stratum | wholeS3 | cliffordT | gaugeCirc | discPoint
  deriving DecidableEq, Repr

open Stratum

noncomputable def depth : Stratum → ℝ
  | wholeS3 => 0
  | cliffordT => 1 / 2
  | gaugeCirc => 1 / 3
  | discPoint => 1

/-- ORACLE: 00-foundations/PairInvariant.v : frac_bound -/
theorem frac_bound (n : ℕ) (hn : 3 ≤ n) : fGap n ≤ 1 / 4 := by
  unfold fGap
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- ORACLE: 00-foundations/PairInvariant.v : gap1_val gap2_val gap3_val gap1_matches_clifford gap2_matches_gauge -/
theorem gap_vals : fGap 1 = 1 / 2 ∧ fGap 2 = 1 / 3 ∧ fGap 3 = 1 / 4 ∧
    fGap 1 = depth cliffordT ∧ fGap 2 = depth gaugeCirc := by
  simp only [fGap, depth]; norm_num

/-- For `n ≥ 3`, `F_gap n` lies in `(0, 1/3)` and equals no stratum depth.
ORACLE: 00-foundations/PairInvariant.v : gap_ge3_matches_nothing simultaneity events_frozen -/
theorem ge3_empty_zone (n : ℕ) (hn : 3 ≤ n) :
    (0 < fGap n ∧ fGap n < 1 / 3) ∧ ∀ s, fGap n ≠ depth s := by
  have h1 := frac_bound n hn; have h0 := fGap_pos n
  refine ⟨⟨h0, by linarith⟩, fun s => ?_⟩
  cases s <;> simp only [depth] <;> intro h <;> linarith

/-- The depths avoid `(0, 1/3)`; `gaugeCirc` is the only stratum at `1/3`; the zone is the pair
of bounds `0 < r`, `r < 1/3`, which are independent.
ORACLE: 00-foundations/PairInvariant.v : no_stratum_in_empty_zone gaugecirc_is_lower_boundary boundary_stratum_unique empty_zone_is_a_pair pair_bounds_independent -/
theorem depth_table :
    (∀ s, ¬ (0 < depth s ∧ depth s < 1 / 3)) ∧
    (∀ s, depth s < 1 / 3 → depth s = 0) ∧ (∀ s, 0 < depth s → depth s ≥ 1 / 3) ∧
    (∀ s, depth s = 1 / 3 ↔ s = gaugeCirc) ∧
    (∀ r : ℝ, (0 < r ∧ r < 1 / 3) ↔ (r > 0 ∧ r < depth gaugeCirc)) ∧
    (∃ r : ℝ, r > 0 ∧ ¬ r < depth gaugeCirc) ∧ (∃ r : ℝ, r < depth gaugeCirc ∧ ¬ r > 0) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun r => by simp [depth],
    ⟨1, by norm_num [depth]⟩, ⟨-1, by norm_num [depth]⟩⟩ <;> cases s <;> norm_num [depth] <;> decide

/-- ORACLE: 00-foundations/PairInvariant.v : limit_not_stratum discrete_godel_invariant -/
theorem discrete_godel_invariant (n : ℕ) (hn : 3 ≤ n) :
    Filter.Tendsto fGap Filter.atTop (nhds 0) ∧ (∀ m, fGap m ≠ 0) ∧
    (fGap n < 1 / 3 ↔ 3 ≤ n) ∧
    ∀ m, n ≤ m → (0 < fGap m ∧ fGap m < 1 / 3) ∧ ∀ s, fGap m ≠ depth s :=
  ⟨fGap_tendsto, fun m => (fGap_pos m).ne', fGap_lt_third_iff n,
    fun m hm => ge3_empty_zone m (le_trans hn hm)⟩

end PairInvariant

/-! ### `00-foundations/holonomy_axiom_reduction.v`, `holonomy_conjecture.v`

`Contr (Hom A B)` is `Unique (A → B)`; by `Diagonal.unique_fun_iff` it holds iff `A` is empty or
`B` is a point. The concrete instances (`Empty_set`, `unit`) and the generic consequence
("a contractible type has all points equal") are below. -/
namespace Holonomy

open TDLean.Foundations.Diagonal

/-- Maps out of the empty type: unique, hence all equal.
ORACLE: 00-foundations/holonomy_axiom_reduction.v : empty_ortho_anything empty_ortho_prop empty_Contr empty_ortho_full transp_unique -/
theorem empty_ortho (X : Type*) : Nonempty (Unique (Empty → X)) ∧ ∀ f g : Empty → X, f = g :=
  ⟨unique_fun_iff.2 (Or.inl inferInstance), fun _ _ => funext fun e => e.elim⟩

/-- Maps `unit → unit`: unique, hence all equal.
ORACLE: 00-foundations/holonomy_axiom_reduction.v : unit_unit_contr witness_minimal_unique witness_invariant_min -/
theorem unit_ortho : Nonempty (Unique (Unit → Unit)) ∧ ∀ f g : Unit → Unit, f = g :=
  ⟨unique_fun_iff.2 (Or.inr ⟨inferInstance⟩), fun _ _ => funext fun _ => rfl⟩

/-- A contractible type (a centre every point equals) has all points equal.
ORACLE: 00-foundations/holonomy_axiom_reduction.v : flat_unique -/
theorem contr_all_eq {α : Sort*} (c : α) (h : ∀ x, c = x) (p q : α) : p = q :=
  (h p).symm.trans (h q)

/-- The same, for the section-variable versions of `holonomy_conjecture.v` (each assumes a
`Contr` hypothesis and concludes that any two of its points are equal).
ORACLE: 00-foundations/holonomy_conjecture.v : transp_infgpd_unique witness_is_invariant flat_maps_agree witness_is_corner -/
theorem contr_all_eq' {α : Sort*} (c : α) (h : ∀ x, c = x) (p q : α) : p = q :=
  contr_all_eq c h p q

/-- The axiom `ReflexiveType` is realised by `Unit` (`Diagonal.reflexiveType_unit`), so the
"self-similar infinity-groupoid" is a point and `MainConjecture_min` holds with no axiom.
ORACLE: 00-foundations/holonomy_axiom_reduction.v : infgpd_self_similar_min main_conjecture_min -/
theorem main_conjecture_min :
    (∃ (t : Unit → (Unit → Unit)) (fr : (Unit → Unit) → Unit),
        (∀ x, fr (t x) = x) ∧ ∀ f, t (fr f) = f) ∧
      (∃ n : ℤ, n = 1) ∧ Nonempty (Unique (Empty → Unit)) :=
  ⟨⟨reflexiveType_unit.toEndo, reflexiveType_unit.fromEndo, reflexiveType_unit.retract,
    reflexiveType_unit.section_⟩, ⟨1, rfl⟩, (empty_ortho Unit).1⟩

/-- The "winding number" facts: `n = 1 → n * n = n`, `n = 1 → n ≠ 0`, `0 ≠ 1`.
ORACLE: 00-foundations/holonomy_axiom_reduction.v : unit_winding unit_fixed_point zero_not_unit -/
theorem winding (n : ℤ) (h : n = 1) : n * n = n ∧ n ≠ 0 ∧ (0 : ℤ) ≠ 1 := by subst h; decide

/-- ORACLE: 00-foundations/holonomy_conjecture.v : unit_winding_exists unit_winding_fixed_point unit_winding_nonzero zero_not_normalized -/
theorem winding' : (∃ n : ℤ, n = 1) ∧ ∀ n : ℤ, n = 1 → n * n = n ∧ n ≠ 0 ∧ (0 : ℤ) ≠ 1 :=
  ⟨⟨1, rfl⟩, winding⟩

end Holonomy

/-! ### `00-foundations/foldcollapse.v`

`Helix6 = Sym2 × Sym3` with `helix_op` componentwise `the_law2` (NOR) × `the_law3`
(`Tables.law2`, `Tables.law3`). Since `the_law3` is `ℤ/3` with identity `C` (not `A`) and NOR
is not even associative, every Admitted "fold" lemma fails; each has a closed counterexample. -/
namespace FoldCollapse

open TDLean.Foundations.Tables

abbrev Helix6 := Sym2 × Sym3

def bitOf : Sym2 → ℕ | .Zero => 0 | .One => 1
def tritOf : Sym3 → ℕ | .A => 0 | .B => 1 | .C => 2

def pos (h : Helix6) : ℕ := 3 * bitOf h.1 + tritOf h.2
def op (h1 h2 : Helix6) : Helix6 := (law2 h1.1 h2.1, law3 h1.2 h2.2)
def gap (h : Helix6) : ℕ := 5 - pos h

def identity : Helix6 := (.Zero, .A)
def generator : Helix6 := (.One, .B)
def terminal : Helix6 := (.One, .C)

def power (h : Helix6) : ℕ → Helix6
  | 0 => identity
  | n + 1 => op h (power h n)

def all6 : List Helix6 :=
  [(.Zero, .A), (.Zero, .B), (.Zero, .C), (.One, .A), (.One, .B), (.One, .C)]

def inv : Helix6 → Helix6
  | (.Zero, .A) => (.Zero, .A) | (.Zero, .B) => (.One, .C) | (.Zero, .C) => (.One, .B)
  | (.One, .A) => (.One, .A) | (.One, .B) => (.Zero, .C) | (.One, .C) => (.Zero, .B)

/-- The true finite facts. ORACLE: 00-foundations/foldcollapse.v : gap_one_is_unique terminal_folds_to_identity all_positions_covered all_helix6_has_six_elements helix_op_closed helix_inv_symmetric -/
theorem table :
    (∀ h : Helix6, gap h = 1 ↔ h.1 = .One ∧ h.2 = .B) ∧
    (pos terminal + 1) % 6 = pos identity % 6 ∧
    all6.map pos = [0, 1, 2, 3, 4, 5] ∧ all6.length = 6 ∧
    (∀ h1 h2 : Helix6, pos (op h1 h2) ≤ 5) ∧ (∀ h : Helix6, inv (inv h) = h) := by
  refine ⟨fun ⟨a, b⟩ => ?_, rfl, rfl, rfl, fun ⟨a, b⟩ ⟨c, d⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> cases c <;> cases d <;> decide
  · cases a <;> cases b <;> rfl

/-- `gap h = 1` forces `h = (One, B)`, and `(One, B) ∘ (Zero, C) = (Zero, B) ≠ terminal`.
ORACLE: 00-foundations/foldcollapse.v : gap_one_closes_to_terminal -/
theorem gap_one_closes_to_terminal_false :
    ¬ ∀ h : Helix6, gap h = 1 → op h (.Zero, .C) = terminal := fun h => by
  have := h (.One, .B) (by decide); revert this; decide

/-- `terminal ∘ generator = (Zero, B) ≠ identity`.
ORACLE: 00-foundations/foldcollapse.v : helix_op_terminal_wraps generator_is_terminal_inverse master_fold_theorem -/
theorem helix_op_terminal_wraps_false : op terminal generator ≠ identity := by decide

/-- `generator¹ = (Zero, C)`, at position 2, not 4.
ORACLE: 00-foundations/foldcollapse.v : generator_visits_all_positions -/
theorem generator_visits_all_positions_false : pos (power generator 1) ≠ 4 := by decide

/-- `(Zero, A) ∘ (Zero, A) = (One, B)`: position 4, not `0 + 0`.
ORACLE: 00-foundations/foldcollapse.v : fold_isomorphism -/
theorem fold_isomorphism_false :
    ¬ ∀ h1 h2 : Helix6, pos (op h1 h2) % 6 = (pos h1 + pos h2) % 6 := fun h => by
  have := h identity identity; revert this; decide

/-- `identity ∘ inv identity = (One, B) ≠ identity`: `helix_identity` is not an identity.
ORACLE: 00-foundations/foldcollapse.v : helix_inv_correct -/
theorem helix_inv_correct_false : op identity (inv identity) ≠ identity := by decide

end FoldCollapse

/-! ### `00-foundations/PoleCollapse.v`

Gradient descent on `loss r = r²` (`Tables.gdIterate`) and the Fubini–Study vs. Poincaré
conformal factors. -/
namespace PoleCollapse

open TDLean.Foundations.Tables

def loss (r : ℝ) : ℝ := r * r
def gdStep (η r : ℝ) : ℝ := r - η * (2 * r)

/-- ORACLE: 00-foundations/PoleCollapse.v : loss_nonneg loss_zero_iff pole_is_global_min -/
theorem loss_facts (r : ℝ) : 0 ≤ loss r ∧ (loss r = 0 ↔ r = 0) ∧ loss 0 ≤ loss r :=
  ⟨mul_self_nonneg r, mul_self_eq_zero, by simp [loss, mul_self_nonneg]⟩

/-- ORACLE: 00-foundations/PoleCollapse.v : gd_strictly_decreases_r gd_step_nonneg -/
theorem gd_step_facts (r η : ℝ) (hr : 0 ≤ r) (h0 : 0 < η) (h1 : η < 1 / 2) :
    0 ≤ gdStep η r ∧ (0 < r → gdStep η r < r) := by
  unfold gdStep
  exact ⟨by nlinarith, fun h => by nlinarith⟩

/-- ORACLE: 00-foundations/PoleCollapse.v : gd_iterate_nonneg -/
theorem gd_iterate_nonneg (η r : ℝ) (n : ℕ) (hr : 0 ≤ r) (h0 : 0 < η) (h1 : η < 1 / 2) :
    0 ≤ gdIterate η r n := by
  rw [gdIterate_eq]; exact mul_nonneg (pow_nonneg (by linarith) n) hr

noncomputable def FS (r : ℝ) : ℝ := ((1 + r * r) * (1 + r * r))⁻¹
noncomputable def PD (r : ℝ) : ℝ := 4 / ((1 - r * r) * (1 - r * r))
noncomputable def hypLine (r : ℝ) : ℝ := 2 / (1 - r * r)

/-- ORACLE: 00-foundations/PoleCollapse.v : at_pole_FS at_pole_PD ratio_at_pole PD_denominator_zero_at_equator FS_at_equator -/
theorem factors :
    FS 0 = 1 ∧ PD 0 = 4 ∧ PD 0 = 4 * FS 0 ∧
    (∀ r : ℝ, r * r = 1 → (1 - r * r) * (1 - r * r) = 0 ∧ FS r = 4⁻¹) := by
  refine ⟨by simp [FS], by simp [PD], by simp [FS, PD], fun r h => ⟨by rw [h]; ring, ?_⟩⟩
  rw [FS, h]; norm_num

/-- ORACLE: 00-foundations/PoleCollapse.v : hyp_line_element_positive -/
theorem hypLine_pos (r : ℝ) (h1 : -1 < r) (h2 : r < 1) : hypLine r > 0 := by
  unfold hypLine; apply div_pos two_pos; nlinarith

/-- ORACLE: 00-foundations/PoleCollapse.v : hyperbolic_blowup -/
theorem hyperbolic_blowup (M : ℝ) (hM : M > 0) : ∃ r, (0 < r ∧ r < 1) ∧ hypLine r > M := by
  -- `r = 1 - ε`, `ε = 1/(M+2)`: `1 - r² = ε(2 - ε) < 2ε`, so `2/(1-r²) > 1/ε > M`.
  have hM2 : (0 : ℝ) < M + 2 := by linarith
  set ε := 1 / (M + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : M * ε = 1 - 2 * ε := by rw [hε]; field_simp; ring
  have hε1 : ε < 1 / 2 := by nlinarith
  refine ⟨1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hd : 1 - (1 - ε) * (1 - ε) = ε * (2 - ε) := by ring
  have hpos : 0 < ε * (2 - ε) := by nlinarith
  unfold hypLine; rw [hd, gt_iff_lt, lt_div_iff₀ hpos]
  nlinarith

/-- Part (a) of the master theorem: each iterate is nonnegative and below the previous one.
Parts (b)–(d) are `factors`, `hyperbolic_blowup`.
ORACLE: 00-foundations/PoleCollapse.v : LEARNING_CANNOT_RECOVER_POINCARE_DISK -/
theorem learning_cannot_recover (η r : ℝ) (n : ℕ) (hr : 0 ≤ r) (h0 : 0 < η) (h1 : η < 1 / 2) :
    0 ≤ gdIterate η r (n + 1) ∧ gdIterate η r (n + 1) ≤ gdIterate η r n := by
  refine ⟨gd_iterate_nonneg η r _ hr h0 h1, ?_⟩
  have := gd_iterate_nonneg η r n hr h0 h1
  rw [gdIterate]; nlinarith

end PoleCollapse

end TDLean.Foundations.CoqCover5
