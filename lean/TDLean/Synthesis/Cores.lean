/-
  TDLean.Synthesis.Cores -- what the remaining `06-synthesis/` files honestly contain.

  Most of `06-synthesis/` is conjunctions of literals, record fields re-projected, excluded middle,
  or axioms re-exported (see `docs/migration/wave_synthesis_ladder.md`). The mathematical
  statements that are there, or that the files are about but never state, are collected here,
  together with refutations of the false ones.

  * `GapSynthesis.v`: separation mod `q` is `q ∤ (a - b)` (confirmed), and the claim of its
    Part 3 that a fresh separating prime always exists, never stated in Rocq
    (`exists_prime_separating`, absent-in-Coq).
  * `F_gap n = 1/(n+1)` (`CoreTheory.v`, `HardProblems.v`, `MathAsEffect.v`, `SelfCollapse.v`,
    `PairInvariant.v`): positive, strictly decreasing, tends to `0`; `< 1/3 ↔ n ≥ 3`.
  * `GeneratorAttractor.v:92, :98, :132` are false: the walk is `s ↦ s·(-1)ⁿ` (`walk_eq`).
  * `samesamebutdifferent.v:33 swap_preserves_law` is false: NOR is not swap-equivariant; the
    true law is De Morgan (`swap_nor`).
  * `tautology.v:117 metric` violates the triangle inequality (`metric_triangle_false`).
  * `SymbolicUniverse.v`: `sym_OR = sym_XOR` (and `sym_OR I I = N`), `tint_add` is not
    associative and `TZero` is absorbing, not neutral.
  * `InterpretationTheorem.v`: the transfer theorem the file announces but never states
    (`Interp.map_op`).
  * `HardScienceProblems.v`/`HardProblems.v`: `x ↦ c - x` is an involution with unique fixed point
    `c/2`, intertwined with `x ↦ 1 - x` by scaling.
  * `millennium_status.v:32`: the fixed line of `s ↦ 2c - s̄` is `Re s = c`.
  * `Evolution.v:97 correction_decreases_error` proves `False` (at `pairs = []`); the honest
    termination argument is `strict_descent_reaches_zero`.
-/
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Synthesis.Cores

/-! ## `GapSynthesis.v` -/

/-- ORACLE: 06-synthesis/GapSynthesis.v : separates_iff_not_divides -- verbatim (the hypothesis
  `q > 1` is not needed). -/
theorem separates_iff_not_divides (q a b : ℕ) (hab : b ≤ a) :
    a % q ≠ b % q ↔ (a - b) % q ≠ 0 := by
  rw [Ne, Ne, ← Nat.dvd_iff_mod_eq_zero,
    ← TDLean.NumberTheory.ZModChoiceFree.modEq_iff_dvd_sub hab]
  exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- ORACLE: 06-synthesis/GapSynthesis.v : useful_prime_separates -- a modulus larger than the
  difference of two distinct numbers separates them. -/
theorem separates_of_lt {q a b : ℕ} (hne : a ≠ b) (ha : a < b + q) (hb : b < a + q) :
    a % q ≠ b % q := by
  intro h
  rcases le_total b a with hab | hab
  · have hd : q ∣ a - b := (TDLean.NumberTheory.ZModChoiceFree.modEq_iff_dvd_sub hab).1 h.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : q ∣ b - a := (TDLean.NumberTheory.ZModChoiceFree.modEq_iff_dvd_sub hab).1 h
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- Absent-in-Coq: `GapSynthesis.v:38` asserts in prose that "such a prime always exists": for any
  finite list of distinct pairs and any finite set of used primes there is a fresh prime
  separating every pair. ORACLE: 06-synthesis/GapSynthesis.v : GAP_SYNTHESIS_IS_CRT -/
theorem exists_prime_separating (G : List (ℕ × ℕ)) (S : Finset ℕ)
    (hG : ∀ p ∈ G, p.1 ≠ p.2) :
    ∃ q, q.Prime ∧ q ∉ S ∧ ∀ p ∈ G, p.1 % q ≠ p.2 % q := by
  obtain ⟨q, hq, hqp⟩ :=
    Nat.exists_infinite_primes ((G.map fun p => p.1 + p.2).sum + S.sum id + 1)
  refine ⟨q, hqp, fun hS => ?_, fun p hp => ?_⟩
  · have : q ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hS
    omega
  · have h1 : p.1 + p.2 ≤ (G.map fun p => p.1 + p.2).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact separates_of_lt (hG p hp) (by omega) (by omega)

/-! ## `F_gap n = 1/(n+1)` -/

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap -/
noncomputable def fGap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- ORACLE: 06-synthesis/HardProblems.v : F_gap_positive -/
theorem fGap_pos (n : ℕ) : 0 < fGap n := by unfold fGap; positivity

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_strictly_decreasing; 06-synthesis/HardProblems.v :
  F_gap_decreasing -/
theorem fGap_strictAnti : StrictAnti fGap := fun m n h => by
  unfold fGap
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (m : ℝ) < n := by exact_mod_cast h
  linarith

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_limit_unreachable; 06-synthesis/MathAsEffect.v :
  effect_cannot_see_cause; 00-foundations/SelfCollapse.v : formal_anti_collapse -/
theorem fGap_tendsto : Filter.Tendsto fGap Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- ORACLE: 00-foundations/PairInvariant.v : event_A_implies_ge3, three_way_equivalence -- the
  "cause zone" `(0, 1/3)` is entered exactly from `n = 3` on. -/
theorem fGap_lt_third_iff (n : ℕ) : fGap n < 1 / 3 ↔ 3 ≤ n := by
  unfold fGap
  rw [one_div_lt_one_div (by positivity) (by norm_num)]
  constructor
  · intro h
    have : (2 : ℝ) < n := by linarith
    have : 2 < n := by exact_mod_cast this
    omega
  · intro h
    have : (3 : ℝ) ≤ n := by exact_mod_cast h
    linarith

/-! ## `GeneratorAttractor.v` -/

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : Sym3 -- `I = 1`, `N = -1`, `F = 0`. -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : field_op, verbatim. -/
def fieldOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : attractor_walk, verbatim. -/
def walk (s : Sym3) : ℕ → Sym3
  | 0 => s
  | n + 1 => fieldOp (walk s n) .N

/-- The walk multiplies by `N` once per step: it alternates with period 2. -/
theorem walk_add_two (s : Sym3) (n : ℕ) : walk s (n + 2) = walk s n := by
  cases h : walk s n <;> simp [walk, h, fieldOp]

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : attractor_walk_N_resolves -- false:
  `walk N 2 = N`. The true statement is `walk N 1 = I`. -/
theorem attractor_walk_N_resolves_false : walk .N 2 ≠ .I := by decide

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : attractor_walk_I_stable -- false at `n = 1`. -/
theorem attractor_walk_I_stable_false : ¬ ∀ n, walk .I n = .I := fun h => by
  have := h 1; revert this; decide

/-- The corrected statements: `walk s n = s · (-1)ⁿ`. ORACLE: 06-synthesis/GeneratorAttractor.v :
  master_convergence -/
theorem walk_eq (s : Sym3) (n : ℕ) :
    walk s n = if n % 2 = 0 then s else fieldOp s .N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [walk_add_two, ih n (by omega)]
      simp [Nat.add_mod_right]

/-! ## `samesamebutdifferent.v` -/

/-- ORACLE: 06-synthesis/samesamebutdifferent.v : Sym2 -/
inductive Sym2 | Zero | One
  deriving DecidableEq, Repr

/-- ORACLE: 06-synthesis/samesamebutdifferent.v : the_law -- NOR, reading `Zero` as false. -/
def theLaw : Sym2 → Sym2 → Sym2
  | .Zero, .Zero => .One
  | .One, .One => .Zero
  | .Zero, .One => .Zero
  | .One, .Zero => .Zero

/-- ORACLE: 06-synthesis/samesamebutdifferent.v : swap -/
def swap : Sym2 → Sym2
  | .Zero => .One
  | .One => .Zero

/-- `the_law` is NOR. -/
theorem theLaw_eq_nor (a b : Sym2) :
    theLaw a b = if a = .One ∨ b = .One then .Zero else .One := by
  cases a <;> cases b <;> decide

/-- ORACLE: 06-synthesis/samesamebutdifferent.v : swap_preserves_law -- false at `(Zero, One)`;
  the Admitted lemma makes the file prove `False`. -/
theorem swap_preserves_law_false : swap (theLaw .Zero .One) ≠ theLaw (swap .Zero) (swap .One) := by
  decide

/-- The true law (De Morgan): swapping the inputs of NOR gives the swap of OR's dual, i.e.
  `swap (a NOR b) = (swap a) NAND (swap b)`. -/
theorem swap_nor (a b : Sym2) :
    swap (theLaw a b) = (if swap a = .One ∧ swap b = .One then .Zero else .One) := by
  cases a <;> cases b <;> decide

/-- ORACLE: 06-synthesis/samesamebutdifferent.v : symbols_are_interchangeable -/
theorem theLaw_self (a : Sym2) : theLaw a a = swap a := by cases a <;> rfl

/-! ## `tautology.v` -/

/-- ORACLE: 06-synthesis/tautology.v : Term -/
inductive Term | atom | compose (l r : Term)
  deriving DecidableEq

/-- ORACLE: 06-synthesis/tautology.v : depth -/
def Term.depth : Term → ℕ
  | .atom => 0
  | .compose l r => 1 + max l.depth r.depth

/-- ORACLE: 06-synthesis/tautology.v : metric, verbatim. -/
def metric : Term → Term → ℕ
  | .atom, .atom => 0
  | .atom, b@(.compose _ _) => 1 + b.depth
  | a@(.compose _ _), .atom => 1 + a.depth
  | .compose a1 a2, .compose b1 b2 => metric a1 b1 + metric a2 b2

/-- ORACLE: 06-synthesis/tautology.v : metric -- the "metric tensor" is not a metric: with
  `t₁ = atom·atom`, `t₂ = t₁·t₁`, `t₃ = t₂·t₂`, `d(t₂, t₃) = 8 > 7 = d(t₂, atom) + d(atom, t₃)`. -/
theorem metric_triangle_false :
    ∃ x y z : Term, metric x z > metric x y + metric y z :=
  let t1 := Term.compose .atom .atom
  let t2 := Term.compose t1 t1
  ⟨t2, .atom, .compose t2 t2, by decide⟩

/-- ORACLE: 06-synthesis/tautology.v : L5_identity, L5_symmetry -- what is true: distance zero
  iff equal, and symmetry (the comment at `:145` is never proved in Rocq). -/
theorem metric_eq_zero_iff : ∀ a b : Term, metric a b = 0 ↔ a = b
  | .atom, .atom => by simp [metric]
  | .atom, .compose _ _ => by simp [metric]
  | .compose _ _, .atom => by simp [metric]
  | .compose a1 a2, .compose b1 b2 => by
    simp only [metric, Nat.add_eq_zero_iff, metric_eq_zero_iff a1 b1, metric_eq_zero_iff a2 b2,
      Term.compose.injEq]

/-! ## `SymbolicUniverse.v` -/

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : triadic_op (= `fieldOp` above, = `SignType` ×) -/
def sNOT (s : Sym3) : Sym3 := fieldOp .N s
/-- ORACLE: 06-synthesis/SymbolicUniverse.v : sym_OR, verbatim. -/
def sOR (a b : Sym3) : Sym3 := sNOT (fieldOp (sNOT a) (sNOT b))
/-- ORACLE: 06-synthesis/SymbolicUniverse.v : sym_XOR, verbatim. -/
def sXOR (a b : Sym3) : Sym3 := fieldOp a (sNOT b)

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : OR_table -- "OR" and "XOR" are the same operation
  (the table is commutative and associative, so both are `N·a·b`), and `OR(I, I) = N`: the
  banner's "all four classical gates are derived" is false. -/
theorem sOR_eq_sXOR : sOR = sXOR := by
  funext a b; cases a <;> cases b <;> rfl

theorem sOR_I_I : sOR .I .I = .N := rfl

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : TInt -/
inductive TInt | pos (n : ℕ) | neg (n : ℕ) | omega
  deriving DecidableEq

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : tint_add, verbatim. -/
def tintAdd : TInt → TInt → TInt
  | .omega, _ => .omega
  | _, .omega => .omega
  | .pos m, .pos n => .pos (m + n)
  | .neg m, .neg n => .neg (m + n)
  | .pos m, .neg n => if m = n then .omega else if m < n then .neg (n - m) else .pos (m - n)
  | .neg m, .pos n => if m = n then .omega else if m < n then .pos (n - m) else .neg (m - n)

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : tint_add -- not associative:
  `(1 + 1) + (-1) = 1` but `1 + (1 + (-1)) = Ω`. So "int = I + N" is not the integers. -/
theorem tintAdd_not_assoc :
    tintAdd (tintAdd (.pos 1) (.pos 1)) (.neg 1) ≠
      tintAdd (.pos 1) (tintAdd (.pos 1) (.neg 1)) := by
  decide

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : TZero -- the "zero" is absorbing, not neutral. -/
theorem tZero_absorbing : tintAdd (.pos 3) .omega = .omega := rfl

/-! ## `InterpretationTheorem.v` -/

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : Interp, verbatim. -/
structure Interp (D : Type*) (op : D → D → D) where
  I : D
  N : D
  F : D
  distinct_IN : I ≠ N
  distinct_NF : N ≠ F
  distinct_IF : I ≠ F
  I_identity : ∀ x, op I x = x ∧ op x I = x
  N_inverse : op N N = I
  F_absorbing : ∀ x, op F x = F ∧ op x F = F

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : interp_map -/
def Interp.map {D : Type*} {op : D → D → D} (φ : Interp D op) : Sym3 → D
  | .I => φ.I
  | .N => φ.N
  | .F => φ.F

/-- Absent-in-Coq: the transfer theorem `InterpretationTheorem.v` announces (`:26-31`) but never
  states -- every interpretation is a homomorphism, so every table identity holds in it.
  ORACLE: 06-synthesis/InterpretationTheorem.v : master_interpretation_theorem -/
theorem Interp.map_op {D : Type*} {op : D → D → D} (φ : Interp D op) (a b : Sym3) :
    φ.map (fieldOp a b) = op (φ.map a) (φ.map b) := by
  cases a <;> cases b <;>
    simp only [fieldOp, Interp.map, φ.N_inverse, (φ.I_identity _).1, (φ.I_identity _).2,
      (φ.F_absorbing _).1, (φ.F_absorbing _).2]

/-- `ℤ` with `*` and `1, -1, 0` is an interpretation (the file defines `Interp` but never builds
  one; its "Boolean interpretation" sends both `I` and `F` to `true` and is not one). -/
def intInterp : Interp ℤ (· * ·) where
  I := 1
  N := -1
  F := 0
  distinct_IN := by decide
  distinct_NF := by decide
  distinct_IF := by decide
  I_identity x := ⟨one_mul x, mul_one x⟩
  N_inverse := by decide
  F_absorbing x := ⟨zero_mul x, mul_zero x⟩

/-! ## Affine involutions (`HardScienceProblems.v`, `HardProblems.v`, `ProofOrder.v`) -/

/-- ORACLE: 06-synthesis/HardScienceProblems.v : hsp_native_is_involution -/
theorem affine_involutive (c : ℝ) : Function.Involutive fun x : ℝ => c - x :=
  fun x => sub_sub_cancel c x

/-- ORACLE: 06-synthesis/HardScienceProblems.v : hsp_native_unique_fixed_point;
  06-synthesis/HardProblems.v : dual_unique_fixed_point (`c = 1`); 00-foundations/ProofOrder.v :
  fixed_point_unique -/
theorem affine_fixed_iff (c x : ℝ) : c - x = x ↔ x = c / 2 := by
  constructor <;> intro h <;> linarith

/-- ORACLE: 06-synthesis/HardScienceProblems.v : hsp_lens_intertwines -- scaling by `c`
  conjugates `x ↦ 1 - x` to `x ↦ c - x`. -/
theorem affine_semiconj (c : ℝ) :
    Function.Semiconj (fun x : ℝ => c * x) (fun x => 1 - x) (fun x => c - x) :=
  fun x => by ring

/-- ORACLE: 06-synthesis/millennium_status.v : fixed_line_at_center -- the fixed line of the
  reflection `s ↦ 2c - s̄` is `Re s = c`. -/
theorem reflect_re_eq_iff (c : ℝ) (s : ℂ) :
    (2 * (c : ℂ) - (starRingEnd ℂ) s).re = s.re ↔ s.re = c := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
    Complex.ofReal_im]
  norm_num
  constructor <;> intro h <;> linarith

/-! ## `Evolution.v` -/

/-- ORACLE: 06-synthesis/Evolution.v : Grid, Mask -- verbatim shapes. -/
abbrev Grid (r c : ℕ) := Fin r → Fin c → Fin 10
abbrev Mask (r c : ℕ) := Fin r → Fin c → Bool

/-- ORACLE: 06-synthesis/Evolution.v : combined_error_kernel -- on the empty list it is the empty
  mask (only that clause matters below). -/
def combinedErrorKernel {r c : ℕ} (ek : (Grid r c → Grid r c) → Grid r c → Grid r c → Mask r c)
    (inv : Grid r c → Grid r c) : List (Grid r c × Grid r c) → Mask r c
  | [] => fun _ _ => false
  | (i, o) :: rest => fun a b => ek inv i o a b || combinedErrorKernel ek inv rest a b

/-- ORACLE: 06-synthesis/Evolution.v : correction_decreases_error -- whatever `mask_count` is,
  the axiom is false (at `pairs = []` both premises hold and the conclusion is `n < n`), so
  `Evolution.v` and `Bridge.v`, which imports it, prove `False`. -/
theorem correction_decreases_error_false {r c : ℕ}
    (ek : (Grid r c → Grid r c) → Grid r c → Grid r c → Mask r c)
    (count : Mask r c → ℕ)
    (evolve : (Grid r c → Grid r c) → List (Grid r c × Grid r c) → (Grid r c → Grid r c) →
      Mask r c → (Grid r c → Grid r c)) :
    ¬ ∀ (inv : Grid r c → Grid r c) (pairs : List (Grid r c × Grid r c))
        (correction : Grid r c → Grid r c) (expanded : Mask r c),
        (∀ gi go a b, (gi, go) ∈ pairs → expanded a b = true → correction gi a b = go a b) →
        (∀ a b, combinedErrorKernel ek inv pairs a b = true → expanded a b = true) →
        count (combinedErrorKernel ek (evolve inv pairs correction expanded) pairs) <
          count (combinedErrorKernel ek inv pairs) := fun h =>
  lt_irrefl _ (h id [] id (fun _ _ => false) (fun _ _ _ _ h => by simp at h)
    (fun _ _ h => by simp [combinedErrorKernel] at h))

/-- The honest termination argument behind `Evolution.v : convergence`: a natural-number
  measure that strictly decreases while nonzero hits `0` within `f 0` steps. -/
theorem strict_descent_reaches_zero (f : ℕ → ℕ) (h : ∀ n, f n ≠ 0 → f (n + 1) < f n) :
    ∃ n ≤ f 0, f n = 0 := by
  by_contra hne
  push_neg at hne
  have key : ∀ n, n ≤ f 0 → f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      have := h n (hne n (by omega))
      have := ih (by omega)
      omega
  have := key (f 0) le_rfl
  exact hne (f 0) le_rfl (by omega)

end TDLean.Synthesis.Cores
