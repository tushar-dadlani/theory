/-
  TDLean.Foundations.Tables -- the concrete (computable or elementary-real) content of
  `00-foundations/`, with the false Admitted lemmas refuted.

  * `foldcollapse.v`: `the_law3` is `ℤ/3` with identity **C** (not A, as the file assumes), so all
    seven Admitted "group" lemmas fail; the first, `gap_close_step`, is refuted by evaluation.
  * `collapse.v:113 collapse_breaks_oscillation` (Admitted) is false at `seed = One`; the fact the
    file's comment states, `NOR(c, c) = ¬c`, is proved.
  * `closed_info_system.v:61 kernel_is_generated` (Admitted) is false (`e = []`).
  * `WitnessLemma.v:450, :461`: both Admitted lemmas are true (`omega`); so is
    `shift_delta_uniform`, which rested on them.
  * `PoleCollapse.v`: the gradient iteration has the closed form `(1 − 2η)ⁿ r` and tends to `0`
    for `0 < η < 1` (the file proves only monotonicity, for `η < 1/2`).
  * Golden ratio: `GodelianSpace.v:231, :239` (confirmed), `UnitProperties.v:328 Axiom
    hodge_coord_is_fixed` (provable), `active_region_polynomial.v:63 phi_exponent_lt_1`.
  * `GodelianSpace2.v`: the "Hopf fibration" it names; here the Hopf map sends `S³` to `S²`.
  * `cas_core.v:59 Axiom collision_resistant` asserts an **injective** hash; no map from an
    infinite type to the finite SHA-256 range is injective.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Foundations.Tables

/-! ## `foldcollapse.v` -/

/-- ORACLE: 00-foundations/foldcollapse.v : Sym3 -/
inductive Sym3 | A | B | C
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: 00-foundations/foldcollapse.v : the_law3, verbatim. -/
def law3 : Sym3 → Sym3 → Sym3
  | .A, .A => .B | .A, .B => .C | .A, .C => .A
  | .B, .A => .C | .B, .B => .A | .B, .C => .B
  | .C, .A => .A | .C, .B => .B | .C, .C => .C

/-- The labelling `C ↦ 0, A ↦ 1, B ↦ 2`. -/
def toZ3 : Sym3 → ZMod 3
  | .C => 0 | .A => 1 | .B => 2

/-- `the_law3` is addition in `ℤ/3` -- with identity `C`. ORACLE: 00-foundations/foldcollapse.v :
  helix_op_closed -/
theorem law3_eq_add (a b : Sym3) : toZ3 (law3 a b) = toZ3 a + toZ3 b := by
  cases a <;> cases b <;> decide

/-- `C` is the identity of `the_law3`; `A` is not (`biology/double_helix.v:128 law3_identity`
  and `foldcollapse.v:154, :378` assume it is). -/
theorem law3_identity_C (a : Sym3) : law3 .C a = a ∧ law3 a .C = a := by cases a <;> decide

theorem law3_A_not_identity : law3 .A .A ≠ .A := by decide

/-- ORACLE: 00-foundations/foldcollapse.v : Sym2 -/
inductive Sym2 | Zero | One
  deriving DecidableEq, Repr

/-- ORACLE: 00-foundations/foldcollapse.v : the_law2 (NOR), verbatim; also `collapse.v : the_law`. -/
def law2 : Sym2 → Sym2 → Sym2
  | .Zero, .Zero => .One | .One, .One => .Zero
  | .Zero, .One => .Zero | .One, .Zero => .Zero

/-- ORACLE: 00-foundations/foldcollapse.v : gap_close_step -- false: the left side evaluates to
  `(Zero, B)`, not `(One, C)`. The Admitted lemma makes `foldcollapse.v` prove `False`. -/
theorem gap_close_step_false : (law2 .One .Zero, law3 .B .C) ≠ (.One, .C) := by decide

/-- `the_law2` (NOR) is not associative, so `helix_op` is not a monoid. -/
theorem law2_not_assoc : law2 (law2 .Zero .Zero) .One ≠ law2 .Zero (law2 .Zero .One) := by
  decide

/-! ## `collapse.v` -/

/-- ORACLE: 00-foundations/collapse.v : swap -/
def swap : Sym2 → Sym2 | .Zero => .One | .One => .Zero

/-- ORACLE: 00-foundations/collapse.v : relational_info_bit -/
def infoBit (c s : Sym2) : ℕ := match law2 c s with | .One => 1 | .Zero => 0

/-- Absent-in-Coq (stated only in the comment at `collapse.v:62`): `NOR(c, c) = ¬c`.
  ORACLE: 00-foundations/collapse.v : every_context_is_fixed_point -/
theorem law2_self (c : Sym2) : law2 c c = swap c := by cases c <;> rfl

/-- ORACLE: 00-foundations/collapse.v : collapse_breaks_oscillation -- false at
  `seed = One, stuck = Zero` (`info_bit(One, One) = 0`). -/
theorem collapse_breaks_oscillation_false :
    ¬ ∀ stuck seed : Sym2, seed ≠ stuck → infoBit seed seed = 1 ∧ infoBit seed stuck = 0 :=
  fun h => absurd (h .Zero .One (by decide)).1 (by decide)

/-- The true version: a new seed always gives bit `0` against the old context, and
  `info_bit(s, s) = 1 ↔ s = Zero`. -/
theorem collapse_breaks_oscillation_true (seed stuck : Sym2) (h : seed ≠ stuck) :
    infoBit seed stuck = 0 ∧ (infoBit seed seed = 1 ↔ seed = .Zero) := by
  cases seed <;> cases stuck <;> simp_all [infoBit, law2]

/-! ## `closed_info_system.v` -/

/-- ORACLE: 00-foundations/closed_info_system.v : kernel_is_generated -- false: with full domain
  and kernel, the empty example is in the kernel and is no `s :: e'`. -/
theorem kernel_is_generated_false {Sym : Type*} [Inhabited Sym] :
    ¬ ∀ (dom ker : List Sym → Prop) (_ : ∀ e, ker e → dom e) (e : List Sym), ker e →
      ∃ (s : Sym) (e' : List Sym), dom [s] → dom e' → [s] ++ e' = e := fun h => by
  obtain ⟨s, e', h'⟩ := h (fun _ => True) (fun _ => True) (fun _ _ => trivial) [] trivial
  exact List.cons_ne_nil _ _ (h' trivial trivial)

/-! ## `WitnessLemma.v` -/

/-- ORACLE: 00-foundations/WitnessLemma.v : dr_plus_M5 -- Admitted in Rocq, true. -/
theorem dr_plus_M5 (dr : ℕ) (h : dr < 5) : (dr + 5) % 5 = dr := by omega

/-- ORACLE: 00-foundations/WitnessLemma.v : mod_shift_delta_lemma, shift_delta_uniform --
  Admitted in Rocq, true. -/
theorem mod_shift_delta (k d : ℕ) : ((k + d) % 5 + 5 - k % 5) % 5 = d % 5 := by omega

/-- ORACLE: 00-foundations/WitnessLemma.v : bridge_hom -- `(r, c) ↦ r + c` into `ℤ/5` is
  additive (the "spectral colour" is a group homomorphism). -/
theorem bridge_hom (r c r' c' : ℕ) :
    (((r + r') + (c + c') : ℕ) : ZMod 5) = ((r + c : ℕ) : ZMod 5) + ((r' + c' : ℕ) : ZMod 5) := by
  push_cast; ring

/-! ## `PoleCollapse.v` -/

/-- ORACLE: 00-foundations/PoleCollapse.v : gd_iterate (with `loss_grad r = 2r`), verbatim. -/
def gdIterate (η r : ℝ) : ℕ → ℝ
  | 0 => r
  | n + 1 => gdIterate η r n - η * (2 * gdIterate η r n)

/-- Absent-in-Coq: the closed form. ORACLE: 00-foundations/PoleCollapse.v : gd_iterate_monotone -/
theorem gdIterate_eq (η r : ℝ) (n : ℕ) : gdIterate η r n = (1 - 2 * η) ^ n * r := by
  induction n with
  | zero => simp [gdIterate]
  | succ n ih => rw [gdIterate, ih, pow_succ]; ring

/-- Absent-in-Coq (the banner's "gradient flow converges to the pole", proved for `loss = r²`):
  for `0 < η < 1` the iterates tend to `0`. ORACLE: 00-foundations/PoleCollapse.v : POLE_COLLAPSE -/
theorem gdIterate_tendsto (η r : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Filter.Tendsto (gdIterate η r) Filter.atTop (nhds 0) := by
  have habs : |1 - 2 * η| < 1 := by rw [abs_lt]; constructor <;> linarith
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const r
  rw [zero_mul] at this
  exact this.congr fun n => (gdIterate_eq η r n).symm

/-! ## The golden ratio -/

open Real in
/-- ORACLE: 00-foundations/GodelianSpace.v : phi_self_similar -/
theorem phi_self_similar : goldenRatio * goldenRatio = goldenRatio + 1 := by
  rw [← sq, goldenRatio_sq]

open Real in
/-- ORACLE: 00-foundations/GodelianSpace.v : phi_times_phi_conj_eq_1 -- with the file's
  `phi_conj = (√5 − 1)/2 = φ − 1 = −ψ`. -/
theorem phi_times_phi_conj : goldenRatio * (goldenRatio - 1) = 1 := by
  have := goldenRatio_sq; nlinarith

open Real in
/-- ORACLE: 01-symbol-point/UnitProperties.v : hodge_coord_is_fixed -- an `Axiom` there;
  `φ − 1` is the fixed point of `x ↦ 1/(1 + x)`. -/
theorem hodge_coord_is_fixed : 1 / (1 + (goldenRatio - 1)) = goldenRatio - 1 := by
  rw [add_sub_cancel, one_div, inv_goldenRatio, ← one_sub_goldenConj]; ring

open Real in
/-- ORACLE: 00-foundations/active_region_polynomial.v : phi_exponent_lt_1 -- `log₂ φ < 1`. -/
theorem phi_exponent_lt_one : Real.log goldenRatio / Real.log 2 < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_one h2]
  exact Real.log_lt_log goldenRatio_pos goldenRatio_lt_two

/-! ## `GodelianSpace2.v`: the Hopf map -/

/-- Absent-in-Coq (`GodelianSpace2.v` names the "Hopf fibration" but defines only `2s − 1`): the
  Hopf map `(z, w) ↦ (2 z w̄, |z|² − |w|²)` satisfies `|2 z w̄|² + (|z|² − |w|²)² = (|z|² + |w|²)²`,
  so it sends `S³` to `S²`. ORACLE: 00-foundations/GodelianSpace2.v : s3_coord_in_01 -/
theorem hopf_map_mem_sphere (z w : ℂ) :
    Complex.normSq (2 * z * (starRingEnd ℂ) w) + (Complex.normSq z - Complex.normSq w) ^ 2 =
      (Complex.normSq z + Complex.normSq w) ^ 2 := by
  simp only [map_mul, Complex.normSq_conj]
  rw [show Complex.normSq 2 = 4 by norm_num [Complex.normSq_apply]]
  ring

/-! ## `cas_core.v` -/

/-- ORACLE: 00-foundations/cas_core.v : collision_resistant -- the axiom says the hash is
  injective; no map from an infinite data type to a finite digest type (SHA-256: `2²⁵⁶` values)
  is. The axiom is consistent only because the file's `Hash` is `ℕ`. -/
theorem not_injective_of_finite_hash {Data Digest : Type*} [Infinite Data] [Finite Digest]
    (H : Data → Digest) : ¬ Function.Injective H :=
  fun h => haveI := Finite.of_injective H h; not_finite Data

/-- ORACLE: 00-foundations/cas_core.v : identity_binding -- needs no axiom: equal functions on
  equal inputs give equal outputs. -/
theorem identity_binding {X Y : Type*} {F₁ F₂ : X → Y} {x₁ x₂ : X} (hF : F₁ = F₂)
    (hx : x₁ = x₂) : F₁ x₁ = F₂ x₂ := hF ▸ hx ▸ rfl

end TDLean.Foundations.Tables
