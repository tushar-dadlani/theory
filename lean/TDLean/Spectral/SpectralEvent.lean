/-
  TDLean.Spectral.SpectralEvent

  ORACLE: spectral-theory/SpectralEvent.v

  What is transcribed. Colors are naturals `0..9` with "eigenvalue" `k ↦ k`; an
  `EventSystem` is a grid `ℕ → ℕ → ℕ` with dimensions, colors `< 10` inside and `0` outside;
  `hilbert_dim = rows · cols · 10`; `tensor_index i c = 10 i + c`; 4-adjacency `adjacent`;
  `n_neighbors`; a 4-element `RecursionLevel` order with `level_max`; and
  `iff_fixed_point n := True` with six "millennium" names defined from it.

  All 26 Coq results are transcribed. What they actually say:
    * `adjacent_sym`, `axiom5_first_order`, `tensor_decompose`, `axiom8_gauge_equivariance`,
      `neighbors_bounded`, `level_max_upper_bound`, `coupling_level_monotone`: genuine (small)
      combinatorial facts.
    * `axiom1_dimension` (`∃ d, d = 2 ∧ d > 0`), `axiom2_regularity` (`c < 10 → c < 10`),
      `axiom3_finiteness`, `hilbert_finite` (`n < n + 1`), `white_is_maximal`,
      `d_color_kernel_black`, `black_is_kernel`: TRIVIAL — true independently of any grid or
      operator; they do not express the NCG axioms their names cite (spectral dimension,
      regularity, finiteness of a spectral triple).
    * `axiom6_orientability`, `axiom7_poincare_duality`: positivity of a product; no
      orientation / pairing is constructed.
    * `all_axioms_derived`: checks only 4 of the 8 bundle fields (and two are `rfl`);
      `all_axioms_derived_full` here proves all 8 bundle propositions.
    * `poincare_level3`, `base_tower_converges`, `tower_structure`: `True`. FINDING: the
      definitions `p_vs_np`, `riemann_hypothesis`, `yang_mills_mass_gap`, `navier_stokes`,
      `hodge`, `bsd` are all definitionally `True`, hence *provable*
      (`millennium_defs_trivial`). They are NOT the millennium problems; in particular
      `riemann_hypothesis` here has nothing to do with `ζ`.

  Honest versions / mathlib identifications (what the names gesture at):
    * `gridLaplacian rows cols`: the 4-adjacency graph Laplacian `A − Deg` on
      `Fin rows × Fin cols`, and `gridLaplacian_isHermitian` (`Matrix.IsHermitian`) — the
      honest "Axiom 4: reality". `dColor := diagonal (k ↦ k)` on `Fin 10`;
      `diracG := L ⊗ₖ 1 + 1 ⊗ₖ D_color` (Kronecker sum) and `diracG_isHermitian`.
    * `tensor_index_eq_finProdFinEquiv`: `tensor_index` is mathlib's
      `finProdFinEquiv : Fin m × Fin 10 ≃ Fin (m · 10)` — the honest "Axiom 8".
-/
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Real.Star
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TDLean.Spectral.SpectralEvent

/-! ## I. Colors -/

def n_colors : ℕ := 10
abbrev Color := ℕ
def color_eigenvalue (c : Color) : ℕ := c
def black : Color := 0
def white : Color := 9

/-- ORACLE: spectral-theory/SpectralEvent.v : black_is_kernel. Definitional (`0 = 0`). -/
theorem black_is_kernel : color_eigenvalue black = 0 := rfl

/-- ORACLE: spectral-theory/SpectralEvent.v : white_is_maximal. `c < 10 → c ≤ 9`. -/
theorem white_is_maximal (c : Color) (hc : c < n_colors) :
    color_eigenvalue c ≤ color_eigenvalue white := by
  change c ≤ 9
  exact Nat.le_of_lt_succ hc

/-! ## II. Event systems -/

abbrev Grid := ℕ → ℕ → Color

structure EventSystem where
  es_grid : Grid
  es_rows : ℕ
  es_cols : ℕ
  es_valid : ∀ r c, r < es_rows → c < es_cols → es_grid r c < n_colors
  es_boundary : ∀ r c, r ≥ es_rows ∨ c ≥ es_cols → es_grid r c = 0

def n_events (es : EventSystem) : ℕ := es.es_rows * es.es_cols
def perturbation (es : EventSystem) (r c : ℕ) : ℕ := color_eigenvalue (es.es_grid r c)

def zero_grid : Grid := fun _ _ => black

def unit_perturb (r0 c0 : ℕ) (k : Color) : Grid :=
  fun r c => if r = r0 ∧ c = c0 then k else black

/-- ORACLE: spectral-theory/SpectralEvent.v : zero_grid_color_bound. -/
theorem zero_grid_color_bound (r c : ℕ) (_hr : r < 1) (_hc : c < 1) : zero_grid r c < n_colors := by
  simp [zero_grid, black, n_colors]

/-- ORACLE: spectral-theory/SpectralEvent.v : zero_grid_boundary. -/
theorem zero_grid_boundary (r c : ℕ) (_h : r ≥ 1 ∨ c ≥ 1) : zero_grid r c = 0 := rfl

def hilbert_dim (es : EventSystem) : ℕ := n_events es * n_colors

/-- ORACLE: spectral-theory/SpectralEvent.v : hilbert_finite. Trivial: `n < n + 1`. -/
theorem hilbert_finite (es : EventSystem) : hilbert_dim es < hilbert_dim es + 1 :=
  Nat.lt_succ_self _

def tensor_index (i c : ℕ) : ℕ := i * n_colors + c

/-- ORACLE: spectral-theory/SpectralEvent.v : tensor_decompose. -/
theorem tensor_decompose (i c : ℕ) (hc : c < n_colors) :
    tensor_index i c / n_colors = i ∧ tensor_index i c % n_colors = c := by
  simp only [tensor_index, n_colors] at *; omega

/-- `tensor_index` is mathlib's `finProdFinEquiv` (the honest tensor-index identification). -/
theorem tensor_index_eq_finProdFinEquiv {m : ℕ} (i : Fin m) (c : Fin 10) :
    ((finProdFinEquiv (i, c) : Fin (m * 10)) : ℕ) = tensor_index i c := by
  simp only [finProdFinEquiv, tensor_index, n_colors, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-! ## V. Adjacency, `D_color` -/

def adjacent (r1 c1 r2 c2 : ℕ) : Bool :=
  (r1 == r2 && (c1 == c2 + 1 || c1 + 1 == c2)) || (c1 == c2 && (r1 == r2 + 1 || r1 + 1 == r2))

theorem adjacent_iff (r1 c1 r2 c2 : ℕ) :
    adjacent r1 c1 r2 c2 = true ↔
      (r1 = r2 ∧ (c1 = c2 + 1 ∨ c2 = c1 + 1)) ∨ (c1 = c2 ∧ (r1 = r2 + 1 ∨ r2 = r1 + 1)) := by
  simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega

/-- ORACLE: spectral-theory/SpectralEvent.v : adjacent_sym. -/
theorem adjacent_sym (r1 c1 r2 c2 : ℕ) : adjacent r1 c1 r2 c2 = adjacent r2 c2 r1 c1 := by
  apply Bool.eq_iff_iff.2
  rw [adjacent_iff, adjacent_iff]; omega

def d_color (k : Color) : ℕ := color_eigenvalue k

/-- ORACLE: spectral-theory/SpectralEvent.v : d_color_kernel_black. Definitional. -/
theorem d_color_kernel_black : d_color black = 0 := rfl

/-- ORACLE: spectral-theory/SpectralEvent.v : d_color_nonzero. -/
theorem d_color_nonzero (k : ℕ) (hpos : 0 < k) (_hlt : k < n_colors) : 0 < d_color k := hpos

def n_neighbors (r c rows cols : ℕ) : ℕ :=
  (if 0 < r then 1 else 0) + (if r + 1 < rows then 1 else 0) +
  (if 0 < c then 1 else 0) + (if c + 1 < cols then 1 else 0)

/-- ORACLE: spectral-theory/SpectralEvent.v : neighbors_bounded. -/
theorem neighbors_bounded (r c rows cols : ℕ) : n_neighbors r c rows cols ≤ 4 := by
  unfold n_neighbors; split_ifs <;> omega

/-! ## VI. The "derived axioms" -/

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom1_dimension.
  TRIVIAL: `∃ d, d = 2 ∧ d > 0`, independent of `es`; no spectral dimension is computed. -/
theorem axiom1_dimension (es : EventSystem) (_hr : es.es_rows > 0) (_hc : es.es_cols > 0) :
    ∃ d : ℕ, d = 2 ∧ d > 0 := ⟨2, rfl, by norm_num⟩

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom2_regularity.
  TAUTOLOGY: `c < 10 → c < 10` (`d_color` is the identity). -/
theorem axiom2_regularity (_es : EventSystem) (c : ℕ) (hc : c < n_colors) :
    d_color c < n_colors := hc

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom3_finiteness. TRIVIAL (`∃ x, x = a ∧ x = a`). -/
theorem axiom3_finiteness (es : EventSystem) :
    ∃ dim, dim = hilbert_dim es ∧ dim = n_events es * n_colors := ⟨_, rfl, rfl⟩

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom4_reality. Only adjacency symmetry; the
  operator statement is `gridLaplacian_isHermitian` / `diracG_isHermitian` below. -/
theorem axiom4_reality (r1 c1 r2 c2 : ℕ) : adjacent r1 c1 r2 c2 = adjacent r2 c2 r1 c1 :=
  adjacent_sym r1 c1 r2 c2

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom5_first_order. -/
theorem axiom5_first_order (_es : EventSystem) (r1 c1 r2 c2 : ℕ)
    (h : adjacent r1 c1 r2 c2 = true) :
    (r1 = r2 ∧ (c1 = c2 + 1 ∨ c2 = c1 + 1)) ∨ (c1 = c2 ∧ (r1 = r2 + 1 ∨ r2 = r1 + 1)) :=
  (adjacent_iff _ _ _ _).1 h

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom6_orientability.
  Only `rows · cols > 0`; no orientation is constructed. -/
theorem axiom6_orientability (es : EventSystem) (hr : es.es_rows > 0) (hc : es.es_cols > 0) :
    n_events es > 0 := Nat.mul_pos hr hc

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom7_poincare_duality.
  Only `hilbert_dim > 0`; no pairing is constructed. -/
theorem axiom7_poincare_duality (es : EventSystem) (hr : es.es_rows > 0)
    (hc : es.es_cols > 0) : hilbert_dim es > 0 :=
  Nat.mul_pos (Nat.mul_pos hr hc) (by decide)

/-- ORACLE: spectral-theory/SpectralEvent.v : axiom8_gauge_equivariance.
  The div/mod decomposition `k = 10 i + c`; mathlib form: `tensor_index_eq_finProdFinEquiv`. -/
theorem axiom8_gauge_equivariance (es : EventSystem) (k : ℕ) (hk : k < hilbert_dim es) :
    ∃ i c, i < n_events es ∧ c < n_colors ∧ k = tensor_index i c := by
  refine ⟨k / n_colors, k % n_colors, ?_, ?_, ?_⟩
  · simp only [hilbert_dim, n_colors] at *; omega
  · simp only [n_colors]; omega
  · simp only [tensor_index, n_colors]; omega

/-! ## VII–X. Flow, levels, transport -/

def same_dimensions (es1 es2 : EventSystem) : Prop :=
  es1.es_rows = es2.es_rows ∧ es1.es_cols = es2.es_cols

/-- ORACLE: spectral-theory/SpectralEvent.v : spectral_flow_well_defined. -/
theorem spectral_flow_well_defined (es1 es2 : EventSystem) (h : same_dimensions es1 es2) :
    hilbert_dim es1 = hilbert_dim es2 := by
  simp [hilbert_dim, n_events, h.1, h.2]

inductive RecursionLevel | Causal | Quantum | Lorentzian | Formal
  deriving DecidableEq

open RecursionLevel

def level_le : RecursionLevel → RecursionLevel → Prop
  | Causal, _ => True
  | Quantum, Causal => False
  | Quantum, _ => True
  | Lorentzian, Causal => False
  | Lorentzian, Quantum => False
  | Lorentzian, _ => True
  | Formal, Formal => True
  | Formal, _ => False

def level_max : RecursionLevel → RecursionLevel → RecursionLevel
  | Formal, _ => Formal
  | _, Formal => Formal
  | Lorentzian, _ => Lorentzian
  | _, Lorentzian => Lorentzian
  | Quantum, _ => Quantum
  | _, Quantum => Quantum
  | Causal, Causal => Causal

/-- ORACLE: spectral-theory/SpectralEvent.v : level_max_upper_bound. -/
theorem level_max_upper_bound (l1 l2 : RecursionLevel) :
    level_le l1 (level_max l1 l2) ∧ level_le l2 (level_max l1 l2) := by
  cases l1 <;> cases l2 <;> simp [level_le, level_max]

/-- ORACLE: spectral-theory/SpectralEvent.v : transport_well_defined. -/
theorem transport_well_defined (es1 es2 es3 : EventSystem) (_h12 : same_dimensions es1 es2)
    (h13 : same_dimensions es1 es3) : hilbert_dim es3 = hilbert_dim es1 :=
  (spectral_flow_well_defined es1 es3 h13).symm

/-- ORACLE: spectral-theory/SpectralEvent.v : coupling_level_monotone. -/
theorem coupling_level_monotone (l1 l2 : RecursionLevel) : level_le l1 (level_max l1 l2) :=
  (level_max_upper_bound l1 l2).1

/-! ## XI. The axiom bundle -/

structure AxiomBundle where
  ab_dim : ℕ
  ab_regular : Prop
  ab_finite : ℕ
  ab_real : Prop
  ab_first_order : Prop
  ab_orientable : Prop
  ab_poincare : Prop
  ab_gauge : Prop

def derive_axioms (es : EventSystem) (_hr : es.es_rows > 0) (_hc : es.es_cols > 0) :
    AxiomBundle where
  ab_dim := 2
  ab_regular := ∀ c, c < n_colors → d_color c < n_colors
  ab_finite := hilbert_dim es
  ab_real := ∀ r1 c1 r2 c2, adjacent r1 c1 r2 c2 = adjacent r2 c2 r1 c1
  ab_first_order := ∀ r1 c1 r2 c2, adjacent r1 c1 r2 c2 = true →
    (r1 = r2 ∧ (c1 = c2 + 1 ∨ c2 = c1 + 1)) ∨ (c1 = c2 ∧ (r1 = r2 + 1 ∨ r2 = r1 + 1))
  ab_orientable := n_events es > 0
  ab_poincare := hilbert_dim es > 0
  ab_gauge := ∀ k, k < hilbert_dim es →
    ∃ i c, i < n_events es ∧ c < n_colors ∧ k = tensor_index i c

/-- ORACLE: spectral-theory/SpectralEvent.v : all_axioms_derived.
  Checks only 4 of 8 fields (see `all_axioms_derived_full`). -/
theorem all_axioms_derived (es : EventSystem) (hr : es.es_rows > 0) (hc : es.es_cols > 0) :
    let bundle := derive_axioms es hr hc
    bundle.ab_dim = 2 ∧ bundle.ab_finite = hilbert_dim es ∧ bundle.ab_orientable ∧
      bundle.ab_poincare :=
  ⟨rfl, rfl, axiom6_orientability es hr hc, axiom7_poincare_duality es hr hc⟩

/-- All eight bundle propositions hold. -/
theorem all_axioms_derived_full (es : EventSystem) (hr : es.es_rows > 0) (hc : es.es_cols > 0) :
    let b := derive_axioms es hr hc
    b.ab_dim = 2 ∧ b.ab_regular ∧ b.ab_finite = hilbert_dim es ∧ b.ab_real ∧
      b.ab_first_order ∧ b.ab_orientable ∧ b.ab_poincare ∧ b.ab_gauge :=
  ⟨rfl, axiom2_regularity es, rfl, adjacent_sym, axiom5_first_order es,
    axiom6_orientability es hr hc, axiom7_poincare_duality es hr hc,
    axiom8_gauge_equivariance es⟩

/-! ## XII. The "millennium tower" -/

abbrev TowerLevel := ℕ

/-- Defined as `True` (Coq: "Placeholder"). -/
def iff_fixed_point (_n : TowerLevel) : Prop := True

/-- ORACLE: spectral-theory/SpectralEvent.v : poincare_level3. It is `True`; not Poincaré. -/
theorem poincare_level3 : iff_fixed_point 3 := trivial

/-- ORACLE: spectral-theory/SpectralEvent.v : base_tower_converges. `True`. -/
theorem base_tower_converges (n : ℕ) (_h : n ≤ 4) : iff_fixed_point n := trivial

def p_vs_np : Prop := iff_fixed_point 5
def riemann_hypothesis : Prop := iff_fixed_point 6
def yang_mills_mass_gap : Prop := iff_fixed_point 7
def navier_stokes : Prop := iff_fixed_point 8
def hodge : Prop := iff_fixed_point 9
def bsd : Prop := iff_fixed_point 10

/-- ORACLE: spectral-theory/SpectralEvent.v : tower_structure. `True`. -/
theorem tower_structure (n : ℕ) (h : n ≤ 4) : iff_fixed_point n := base_tower_converges n h

/-- FINDING: the six "millennium" propositions of this file are all definitionally `True`,
  hence provable. They are placeholders, not the millennium problems (`riemann_hypothesis`
  here does not mention `ζ`). -/
theorem millennium_defs_trivial :
    p_vs_np ∧ riemann_hypothesis ∧ yang_mills_mass_gap ∧ navier_stokes ∧ hodge ∧ bsd :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## Honest operators: the grid Laplacian and the Kronecker-sum Dirac operator -/

open Matrix

/-- 4-adjacency matrix on the `rows × cols` grid. -/
def adjMat (rows cols : ℕ) : Matrix (Fin rows × Fin cols) (Fin rows × Fin cols) ℝ :=
  fun i j => if adjacent i.1 i.2 j.1 j.2 then 1 else 0

/-- Graph Laplacian `(L v)_i = Σ_{j ∼ i} (v_j − v_i)`, i.e. `A − Deg`. -/
def gridLaplacian (rows cols : ℕ) : Matrix (Fin rows × Fin cols) (Fin rows × Fin cols) ℝ :=
  adjMat rows cols - diagonal fun i => ∑ j, adjMat rows cols i j

theorem adjMat_isHermitian (rows cols : ℕ) : (adjMat rows cols).IsHermitian := by
  ext i j
  simp [adjMat, conjTranspose_apply, adjacent_sym]

/-- Honest "Axiom 4": the grid Laplacian is self-adjoint. -/
theorem gridLaplacian_isHermitian (rows cols : ℕ) : (gridLaplacian rows cols).IsHermitian :=
  (adjMat_isHermitian rows cols).sub (isHermitian_diagonal _)

/-- `D_color = diag(0, 1, …, 9)`. -/
def dColor : Matrix (Fin 10) (Fin 10) ℝ := diagonal fun k => (k : ℝ)

/-- `D_G = L ⊗ 1 + 1 ⊗ D_color`. -/
def diracG (rows cols : ℕ) :
    Matrix ((Fin rows × Fin cols) × Fin 10) ((Fin rows × Fin cols) × Fin 10) ℝ :=
  kroneckerMap (· * ·) (gridLaplacian rows cols) 1 + kroneckerMap (· * ·) 1 dColor

/-- The Kronecker-sum Dirac operator is self-adjoint. -/
theorem diracG_isHermitian (rows cols : ℕ) : (diracG rows cols).IsHermitian := by
  have hk : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (B : Matrix n n ℝ),
      A.IsHermitian → B.IsHermitian → (kroneckerMap (· * ·) A B).IsHermitian := by
    intro m n _ _ A B hA hB
    unfold IsHermitian
    rw [conjTranspose_kronecker, hA.eq, hB.eq]
  exact (hk _ _ (gridLaplacian_isHermitian rows cols) isHermitian_one).add
    (hk _ _ isHermitian_one (isHermitian_diagonal _))

end TDLean.Spectral.SpectralEvent
