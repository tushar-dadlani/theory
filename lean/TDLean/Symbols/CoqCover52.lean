/-
  TDLean.Symbols.CoqCover52 -- the unnamed results of `05-higher-symbols/Layers2.v`.

  What the file is. Real arithmetic on `S³ ⊂ ℝ⁴` (`hopf_coord p = |z₁|²`, the swap
  `z₁ ↔ z₂`), the involution `s ↦ 1 − s` and its fixed point `½`, `2π/2 = π`, `1/3 < ½`,
  the golden-ratio conjugate `φ = (√5 − 1)/2`, and a "Gödel gap" `1 − c` for a free
  `completeness_lvl : FormalSystem → ℝ` constrained to `(0, 1)` by an axiom.

  Verdicts. Everything except layer 0 is PORTED here with the same statements: the S³
  layers over a verbatim `S3` structure; layer 6 for an arbitrary `c : F → ℝ` with
  `0 < c < 1` (the file's `Axiom completeness_bounds` as a hypothesis; it is satisfiable,
  e.g. `c ≡ ½`, and `Axiom godel_barrier` is the second half of it). Layer 0
  (`layer0_S3_unique`) restates `Axiom poincare_perelman` about opaque `Parameter`s and
  is NOT-PORTED; `godelian_space_v2` is ported with that conjunct taken as a hypothesis
  (it is the hypothesis). Overclaims: the names "RH", "BSD", "Yang–Mills", "Hodge" are
  labels on `½`, `π`, `2π`, `1/3`, `φ`; nothing about those problems is stated.

  Tier: L1 (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TDLean.Symbols.CoqCover52

/-- `S3` of the file, verbatim. -/
structure S3 where
  z1r : ℝ
  z1i : ℝ
  z2r : ℝ
  z2i : ℝ
  unit : z1r ^ 2 + z1i ^ 2 + z2r ^ 2 + z2i ^ 2 = 1

def hopf (p : S3) : ℝ := p.z1r ^ 2 + p.z1i ^ 2
def mod2 (p : S3) : ℝ := p.z2r ^ 2 + p.z2i ^ 2

def swap (p : S3) : S3 := ⟨p.z2r, p.z2i, p.z1r, p.z1i, by linarith [p.unit]⟩

def north : S3 := ⟨1, 0, 0, 0, by norm_num⟩
def south : S3 := ⟨0, 0, 1, 0, by norm_num⟩

def Clifford (p : S3) : Prop := hopf p = 1 / 2
def Inner (p : S3) : Prop := hopf p < 1 / 2
def Outer (p : S3) : Prop := hopf p > 1 / 2
def DiagonalCircle (p : S3) : Prop := p.z1r = p.z2r ∧ p.z1i = p.z2i

theorem hopf_plus_mod2' (p : S3) : hopf p + mod2 p = 1 := by
  unfold hopf mod2; linarith [p.unit]

theorem hopf_in_01' (p : S3) : 0 ≤ hopf p ∧ hopf p ≤ 1 := by
  unfold hopf
  constructor
  · positivity
  · nlinarith [p.unit, sq_nonneg p.z2r, sq_nonneg p.z2i]

theorem swap_complement' (p : S3) : hopf (swap p) = 1 - hopf p := by
  unfold hopf swap; simp only; linarith [p.unit]

/-- Layer 1: the Hopf coordinate, its swap symmetry and the poles; any `g` with
  `g n + g (1 − n) = 1` on `[0, 1]` has `g 0 = 0` when `g 1 = 1`, and `g ½ = ½`.
  ORACLE: 05-higher-symbols/Layers2.v : hopf_plus_mod2 hopf_in_01 swap_complement swap_fixed_unique hopf_north hopf_south swap_north_south boundary_from_symmetry sym_forces_equator layer1_hopf_canonical -/
theorem layer1 :
    (∀ p, hopf p + mod2 p = 1) ∧ (∀ p, 0 ≤ hopf p ∧ hopf p ≤ 1) ∧
    (∀ p, hopf (swap p) = 1 - hopf p) ∧
    (∀ p, hopf p = hopf (swap p) ↔ hopf p = 1 / 2) ∧
    hopf north = 1 ∧ hopf south = 0 ∧ hopf (swap north) = hopf south ∧
    (∀ g : ℝ → ℝ, (∀ n, 0 ≤ n ∧ n ≤ 1 → g n + g (1 - n) = 1) → g 1 = 1 → g 0 = 0) ∧
    (∀ g : ℝ → ℝ, (∀ n, 0 ≤ n ∧ n ≤ 1 → g n + g (1 - n) = 1) → g (1 / 2) = 1 / 2) ∧
    (∀ p, hopf p = 1 / 2 ↔ hopf (swap p) = hopf p) := by
  have hn : hopf north = 1 := by simp [hopf, north]
  have hs : hopf south = 0 := by simp [hopf, south]
  refine ⟨hopf_plus_mod2', hopf_in_01', swap_complement', fun p => ?_, hn, hs, ?_,
    fun g h h1 => ?_, fun g h => ?_, fun p => ?_⟩
  · rw [swap_complement']; constructor <;> intro h <;> linarith
  · rw [swap_complement', hn, hs]; norm_num
  · have := h 0 (by norm_num); simp only [sub_zero] at this; linarith
  · have := h (1 / 2) (by norm_num); norm_num at this ⊢; linarith
  · rw [swap_complement']; constructor <;> intro h <;> linarith

/-- Layer 2: the Clifford torus `hopf = ½` contains the diagonal circle, is swap-invariant,
  and separates the two solid tori, which the swap exchanges.
  ORACLE: 05-higher-symbols/Layers2.v : diagonal_in_clifford clifford_swap_invariant S3_partition swap_exchanges_tori solid_tori_symmetric layer2_strata -/
theorem layer2 :
    (∀ p, DiagonalCircle p → Clifford p) ∧ (∀ p, Clifford p → Clifford (swap p)) ∧
    (∀ p, Inner p ∨ Clifford p ∨ Outer p) ∧ (∀ p, Inner p ↔ Outer (swap p)) ∧
    (∀ p, Clifford p → hopf p = 1 / 2) := by
  refine ⟨fun p ⟨hr, hi⟩ => ?_, fun p h => ?_, fun p => ?_, fun p => ?_, fun p h => h⟩
  · have := p.unit; unfold Clifford hopf; rw [hr, hi] at this ⊢; linarith
  · unfold Clifford at *; rw [swap_complement', h]; norm_num
  · unfold Inner Clifford Outer
    rcases lt_trichotomy (hopf p) (1 / 2) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · unfold Inner Outer; rw [swap_complement']; constructor <;> intro h <;> linarith

def rhSym (s : ℝ) : ℝ := 1 - s
def hopfInv (n : ℝ) : ℝ := 1 - n

/-- Layer 3: the two involutions are the same function `s ↦ 1 − s`, with unique fixed
  point `½`.
  ORACLE: 05-higher-symbols/Layers2.v : RH_sym_is_hopf_inv RH_fixed_point RH_coord_fixed RH_coord_unique clifford_at_RH layer3_RH_forces_clifford -/
theorem layer3 :
    rhSym = hopfInv ∧ (∀ s, rhSym s = s ↔ s = 1 / 2) ∧ rhSym (1 / 2) = 1 / 2 ∧
    (∀ s, rhSym s = s → s = 1 / 2) ∧ (∀ p, Clifford p → hopf p = 1 / 2) ∧
    (∀ p, Clifford p ↔ hopf p = 1 / 2) := by
  refine ⟨rfl, fun s => ?_, by norm_num [rhSym], fun s h => ?_, fun p h => h,
    fun p => Iff.rfl⟩
  · unfold rhSym; constructor <;> intro h <;> linarith
  · unfold rhSym at h; linarith

/-- Layer 4: `2π / 2 = π`, and the ratio `2π / π = 2`.
  ORACLE: 05-higher-symbols/Layers2.v : S1_period_eq invol_is_pi RH_cross_pi BSD_cross_2pi BSD_double_RH BSD_RH_ratio layer4_crossings -/
theorem layer4 :
    (2 * Real.pi) / 2 = Real.pi ∧ 2 * Real.pi = 2 * ((2 * Real.pi) / 2) ∧
    (2 * Real.pi) / ((2 * Real.pi) / 2) = 2 := by
  have := Real.pi_pos
  refine ⟨by ring, by ring, ?_⟩
  field_simp

noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

theorem sqrt5_facts : Real.sqrt 5 * Real.sqrt 5 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  refine ⟨Real.mul_self_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Layer 5: `1/N ∈ (0, 1)` for `N ≥ 2`, `√5 ∈ (2, 3)`, `φ = (√5 − 1)/2` satisfies
  `φ² + φ = 1`, `½ < φ < 1`, and `1/3 < ½ < φ < 1`.
  ORACLE: 05-higher-symbols/Layers2.v : YM_SU3 YM_SU2 YM_in_01 sqrt5_sq sqrt5_gt2 sqrt5_lt3 phi_in_01 phi_quadratic phi_fixed_point phi_gt_half phi_between_RH_PvsNP millennium_order layer5_YM_Hodge -/
theorem layer5 :
    (1 : ℝ) / (3 : ℕ) = 1 / 3 ∧ (1 : ℝ) / (2 : ℕ) = 1 / 2 ∧
    (∀ N : ℕ, N ≥ 2 → 0 < (1 : ℝ) / N ∧ (1 : ℝ) / N < 1) ∧
    Real.sqrt 5 * Real.sqrt 5 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧
    (0 < phi ∧ phi < 1) ∧ phi * phi + phi = 1 ∧ phi * (1 + phi) = 1 ∧ phi > 1 / 2 ∧
    (1 / 2 < phi ∧ phi < 1) ∧
    ((1 : ℝ) / (3 : ℕ) < 1 / 2 ∧ (1 : ℝ) / 2 = 1 / 2 ∧ 1 / 2 < phi ∧ phi < 1) := by
  obtain ⟨h5, h2, h3⟩ := sqrt5_facts
  have hq : phi * phi + phi = 1 := by unfold phi; nlinarith
  have hlo : phi > 1 / 2 := by unfold phi; linarith
  have hhi : phi < 1 := by unfold phi; linarith
  refine ⟨by norm_num, by norm_num, fun N hN => ?_, h5, h2, h3, ⟨by linarith, hhi⟩, hq,
    by linarith, hlo, ⟨hlo, hhi⟩, ⟨by norm_num, rfl, hlo, hhi⟩⟩
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

section Layer6

variable {F : Type} (c : F → ℝ)

noncomputable def gap (x : F) : ℝ := 1 - c x
noncomputable def distCl (n : ℝ) : ℝ := |n - 1 / 2|

/-- Layer 6 for any `c : F → ℝ` with values in `(0, 1)` (the file's `completeness_bounds`;
  `godel_barrier` is its second half): the gap `1 − c` is positive, `c = ½` iff the
  distance to `½` is `0`, `gap + dist = ½` above `½`, `gap > dist` below `½`,
  `gap = dist ↔ c = ¾`, and a smaller gap means a larger `c`.
  ORACLE: 05-higher-symbols/Layers2.v : gap_positive on_clifford_wall master_equation below_wall_gap_dominates RH_wall_balance gap_measures_blindness layer6_formal_geometry -/
theorem layer6 (hb : ∀ x, 0 < c x ∧ c x < 1) :
    (∀ x, gap c x > 0) ∧ (∀ x, c x = 1 / 2 ↔ distCl (c x) = 0) ∧
    (∀ x, c x ≥ 1 / 2 → gap c x + distCl (c x) = 1 / 2) ∧
    (∀ x, c x < 1 / 2 → gap c x > distCl (c x)) ∧
    (∀ x, gap c x = distCl (c x) ↔ c x = 3 / 4) ∧
    (∀ x y, gap c x < gap c y → c x > c y) := by
  unfold gap distCl
  refine ⟨fun x => by linarith [hb x], fun x => ?_, fun x h => ?_, fun x h => ?_,
    fun x => ?_, fun x y h => by linarith⟩
  · rw [abs_eq_zero, sub_eq_zero]
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; linarith
  · rcases le_or_gt (1 / 2) (c x) with h | h
    · rw [abs_of_nonneg (by linarith)]; constructor <;> intro h' <;> linarith
    · rw [abs_of_neg (by linarith)]; constructor <;> intro h' <;> linarith

end Layer6

/-- The master conjunction, with the Poincaré conjunct (an `Axiom` over opaque `Parameter`s
  in Rocq) taken as the hypothesis it is, and layer 6 for any `c` valued in `(0, 1)`.
  ORACLE: 05-higher-symbols/Layers2.v : godelian_space_v2 -/
theorem godelian_space_v2' {M F : Type} (closed simply homeo : M → Prop)
    (perelman : ∀ m, closed m → simply m → homeo m) (c : F → ℝ)
    (hb : ∀ x, 0 < c x ∧ c x < 1) :
    (∀ m, closed m → simply m → homeo m) ∧ (∀ p, 0 ≤ hopf p ∧ hopf p ≤ 1) ∧
    (∀ p, hopf (swap p) = 1 - hopf p) ∧ hopf north = 1 ∧ hopf south = 0 ∧
    (∀ p, Inner p ∨ Clifford p ∨ Outer p) ∧ (∀ p, Inner p ↔ Outer (swap p)) ∧
    rhSym = hopfInv ∧ (∀ s, rhSym s = s ↔ s = 1 / 2) ∧
    (2 * Real.pi) / 2 = Real.pi ∧ 2 * Real.pi = 2 * ((2 * Real.pi) / 2) ∧
    (1 : ℝ) / (3 : ℕ) = 1 / 3 ∧ phi * (1 + phi) = 1 ∧ phi > 1 / 2 ∧
    (∀ x, gap c x > 0) ∧ (∀ x, c x ≥ 1 / 2 → gap c x + distCl (c x) = 1 / 2) := by
  obtain ⟨_, l1b, l1c, _, l1n, l1s, _⟩ := layer1
  obtain ⟨_, _, l2p, l2x, _⟩ := layer2
  obtain ⟨l3a, l3b, _⟩ := layer3
  obtain ⟨l4a, l4b, _⟩ := layer4
  obtain ⟨l5a, _, _, _, _, _, _, _, l5f, l5g, _⟩ := layer5
  obtain ⟨l6a, _, l6c, _⟩ := layer6 c hb
  exact ⟨perelman, l1b, l1c, l1n, l1s, l2p, l2x, l3a, l3b, l4a, l4b, l5a, l5f, l5g, l6a, l6c⟩

end TDLean.Symbols.CoqCover52
