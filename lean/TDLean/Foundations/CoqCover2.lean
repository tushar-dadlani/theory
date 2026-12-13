/-
  TDLean.Foundations.CoqCover2 -- the unnamed results of `00-foundations/GodelianSpace.v` and
  `00-foundations/GodelianSpace2.v`.

  Honest summary. Both files assign each Millennium problem a real number by a literal table
  (`Poincaré ↦ 0`, `RH, BSD ↦ 1/2`, `Hodge ↦ φ − 1`, `P vs NP ↦ 1`, ...) and then prove facts
  about the table: the order of the literals, that `1 − s = s ↔ s = 1/2`, that `|x − y|` is a
  (pseudo)metric. "RH is the unique fixed point of the involution" is `1/2` being the fixed
  point of `s ↦ 1 − s`; "BSD = 2 × RH" is `2π = 2 · π` for two literals. The formal-system
  part (`consistent`, `godel_bound`, the `k`-SAT constants) is a list of `Parameter`s/`Axiom`s;
  results derived from them are ported with the axioms asat hypotheses.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace TDLean.Foundations.CoqCover2

open Real

/-- `φ − 1`, the Coq `phi_conj`. -/
noncomputable def phiConj : ℝ := (√5 - 1) / 2
/-- The Coq `phi`. -/
noncomputable def phi : ℝ := (√5 + 1) / 2

/-- ORACLE: 00-foundations/GodelianSpace.v : sqrt5_gt_2 sqrt5_lt_3 sqrt5_sq -/
theorem sqrt5_bounds : 2 < √5 ∧ √5 < 3 ∧ √5 * √5 = 5 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- ORACLE: 00-foundations/GodelianSpace2.v : sqrt5_gt_2 sqrt5_lt_3 sqrt5_sq -/
theorem sqrt5_bounds' : 2 < √5 ∧ √5 < 3 ∧ √5 * √5 = 5 := sqrt5_bounds

/-- ORACLE: 00-foundations/GodelianSpace.v : phi_conj_recip phi_conj_plus_1_eq_phi -/
theorem phiConj_facts : phiConj * phi = 1 ∧ phiConj + 1 = phi := by
  have h := sqrt5_bounds.2.2
  constructor
  · unfold phiConj phi; linear_combination h / 4
  · unfold phiConj phi; ring

/-! ## `GodelianSpace.v` -/
namespace GodelianSpace

/-- The Coq `GPoint`: a point of `[0, 1]`. -/
def GPoint := { r : ℝ // 0 ≤ r ∧ r ≤ 1 }

noncomputable def gdist (p q : GPoint) : ℝ := |p.1 - q.1|

/-- `gdist` is the usual metric on `[0,1]`.
ORACLE: 00-foundations/GodelianSpace.v : gdist_nonneg gdist_sym gdist_zero_clean gdist_triangle -/
theorem gdist_metric :
    (∀ p q, 0 ≤ gdist p q) ∧ (∀ p q, gdist p q = gdist q p) ∧
    (∀ p q, gdist p q = 0 ↔ p.1 = q.1) ∧ (∀ p q r, gdist p r ≤ gdist p q + gdist q r) :=
  ⟨fun _ _ => abs_nonneg _, fun _ _ => abs_sub_comm _ _,
    fun _ _ => by unfold gdist; rw [abs_eq_zero, sub_eq_zero],
    fun _ _ _ => abs_sub_le _ _ _⟩

/-- The completeness gap `δ = 1 − c` under the file's axioms `coord_in_01`, `godel_bound`
(stated asat hypotheses on an arbitrary `c`).
ORACLE: 00-foundations/GodelianSpace.v : delta_nonneg delta_positive_for_consistent -/
theorem delta_facts {Sys : Type*} (c : Sys → ℝ) (coord_in_01 : ∀ F, 0 ≤ c F ∧ c F ≤ 1)
    (good : Sys → Prop) (godel_bound : ∀ F, good F → c F < 1) (F : Sys) :
    0 ≤ 1 - c F ∧ (good F → 0 < 1 - c F) :=
  ⟨by linarith [(coord_in_01 F).2], fun h => by linarith [godel_bound F h]⟩

inductive MP | Poincare | NavierStokes | YangMills | Riemann | BSD | Hodge | PvsNP
  deriving DecidableEq

noncomputable def coord : MP → ℝ
  | .Poincare => 0 | .NavierStokes => 1 / 6 | .YangMills => 1 / 3 | .Riemann => 1 / 2
  | .BSD => 1 / 2 | .Hodge => phiConj | .PvsNP => 1

def symmetryForced : MP → Prop
  | .Riemann | .BSD | .Hodge => True
  | _ => False

def complexityForced : MP → Prop
  | .Poincare | .NavierStokes | .YangMills | .PvsNP => True
  | _ => False

noncomputable def crossing : MP → ℝ
  | .Poincare => 0 | .NavierStokes => -5 / 3 | .YangMills => 1 / 3 | .Riemann => π
  | .BSD => 2 * π | .Hodge => phi | .PvsNP => 0

theorem phiConj_bounds : 1 / 2 < phiConj ∧ phiConj < 1 := by
  obtain ⟨h2, h3, _⟩ := sqrt5_bounds; unfold phiConj; constructor <;> linarith

/-- The coordinate table, its range and its strict order (literals and `2 < √5 < 3`).
ORACLE: 00-foundations/GodelianSpace.v : millennium_coord_in_01 RH_BSD_same_coord PvsNP_at_boundary Poincare_at_origin YangMills_is_1_over_3 Hodge_coord_in_range coordinate_strict_order symmetry_forces_half -/
theorem coord_table :
    (∀ p, 0 ≤ coord p ∧ coord p ≤ 1) ∧ coord .Riemann = coord .BSD ∧ coord .PvsNP = 1 ∧
    coord .Poincare = 0 ∧ coord .YangMills = 1 / 3 ∧ (1 / 2 < coord .Hodge ∧ coord .Hodge < 1) ∧
    (coord .Poincare < coord .NavierStokes ∧ coord .NavierStokes < coord .YangMills ∧
      coord .YangMills < coord .Riemann ∧ coord .Riemann = coord .BSD ∧
      coord .BSD < coord .Hodge ∧ coord .Hodge < coord .PvsNP) ∧
    (∀ p, p = .Riemann ∨ p = .BSD → coord p = 1 / 2) := by
  obtain ⟨hl, hu⟩ := phiConj_bounds
  refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, ⟨hl, hu⟩, ?_, ?_⟩
  · cases p <;> simp only [coord] <;> constructor <;> linarith
  · refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩ <;> simp only [coord] <;> linarith
  · rintro p (rfl | rfl) <;> rfl

/-- The two "regimes" partition the seven constructors (a table).
ORACLE: 00-foundations/GodelianSpace.v : regimes_partition regimes_cover_all regimes_disjoint -/
theorem regimes (p : MP) :
    ((symmetryForced p ∧ ¬ complexityForced p) ∨ (complexityForced p ∧ ¬ symmetryForced p)) ∧
    (symmetryForced p ∨ complexityForced p) ∧ ¬ (symmetryForced p ∧ complexityForced p) := by
  cases p <;> simp [symmetryForced, complexityForced]

/-- The crossing-coefficient literals. "BSD = 2 × RH" is `2π = 2 · π`.
ORACLE: 00-foundations/GodelianSpace.v : kolmogorov_exponent_from_d3 YangMills_crossing RH_crossing BSD_crossing Hodge_crossing BSD_is_double_RH -/
theorem crossing_table :
    -(3 + 2) / 3 = (-5 / 3 : ℝ) ∧ crossing .YangMills = 1 / 3 ∧ crossing .Riemann = π ∧
    crossing .BSD = 2 * π ∧ crossing .Hodge = phi ∧ crossing .BSD = 2 * crossing .Riemann :=
  ⟨by norm_num, rfl, rfl, rfl, rfl, rfl⟩

/-- Under the file's axioms on the `k`-SAT thresholds and `G` (hypotheses here).
ORACLE: 00-foundations/GodelianSpace.v : ksat_ratio_in_01 hard_core_in_01 -/
theorem ksat_facts (afr asat : ℕ → ℝ) (G : ℝ) (hsat : ∀ k, 0 < asat k) (hlt : ∀ k, afr k < asat k)
    (hfr : ∀ k, 0 < afr k) (hG : 0 < G ∧ G < 1) :
    (∀ k, 0 < afr k / asat k ∧ afr k / asat k < 1) ∧ (0 < 1 - G ∧ 1 - G < 1) :=
  ⟨fun k => ⟨div_pos (hfr k) (hsat k), (div_lt_one (hsat k)).2 (hlt k)⟩,
    by constructor <;> linarith [hG.1, hG.2]⟩

/-- The master structure theorem, with the `G`/`k`-SAT axioms asat hypotheses.
ORACLE: 00-foundations/GodelianSpace.v : godelian_space_structure -/
theorem godelian_space_structure (afr asat : ℕ → ℝ) (G : ℝ) (hsat : ∀ k, 0 < asat k)
    (hlt : ∀ k, afr k < asat k) (hfr : ∀ k, 0 < afr k) (hG : 0 < G ∧ G < 1) :
    (∀ p q, 0 ≤ gdist p q) ∧ (∀ p q, gdist p q = gdist q p) ∧
    (∀ p q r, gdist p r ≤ gdist p q + gdist q r) ∧ (∀ p, 0 ≤ coord p ∧ coord p ≤ 1) ∧
    (∀ p, symmetryForced p ∨ complexityForced p) ∧
    (∀ p, ¬ (symmetryForced p ∧ complexityForced p)) ∧
    coord .Riemann = coord .BSD ∧ coord .PvsNP = 1 ∧ coord .Poincare = 0 ∧
    phi * phi = phi + 1 ∧ phi * phiConj = 1 ∧ (0 < G ∧ G < 1) ∧
    (∀ k, 0 < afr k / asat k ∧ afr k / asat k < 1) ∧ (0 < 1 - G ∧ 1 - G < 1) := by
  have hk := ksat_facts afr asat G hsat hlt hfr hG
  have h5 := sqrt5_bounds.2.2
  refine ⟨gdist_metric.1, gdist_metric.2.1, gdist_metric.2.2.2, coord_table.1,
    fun p => (regimes p).2.1, fun p => (regimes p).2.2, rfl, rfl, rfl, ?_, ?_, hG, hk.1, hk.2⟩
  · unfold phi; linear_combination h5 / 4
  · unfold phi phiConj; linear_combination h5 / 4

end GodelianSpace

/-! ## `GodelianSpace2.v` -/
namespace GodelianSpace2

/-- The Coq `S3Point`: `(z₁, z₂) ∈ ℂ²` with `|z₁|² + |z₂|² = 1`, in real coordinates. -/
structure S3Point where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1

def s3coord (p : S3Point) : ℝ := p.a ^ 2 + p.b ^ 2
def hopfThird (p : S3Point) : ℝ := s3coord p - (1 - s3coord p)
def onEquator (p : S3Point) : Prop := hopfThird p = 0
def onClifford (p : S3Point) : Prop := s3coord p = 1 / 2
def invol (s : ℝ) : ℝ := 1 - s
def innerT (s : ℝ) : Prop := 0 ≤ s ∧ s < 1 / 2
def outerT (s : ℝ) : Prop := 1 / 2 < s ∧ s ≤ 1

/-- The involution `s ↦ 1 − s` of `[0,1]` and its unique fixed point `1/2`; the Clifford torus
is `|z₁|² = 1/2`, the preimage of the Hopf equator.
ORACLE: 00-foundations/GodelianSpace2.v : equator_iff_half involution_in_01 involution_involution involution_fixed_point_unique clifford_torus_is_fixed_set s3_partitioned_by_clifford solid_tori_symmetric -/
theorem involution_facts :
    (∀ p, onEquator p ↔ s3coord p = 1 / 2) ∧
    (∀ s, 0 ≤ s ∧ s ≤ 1 → 0 ≤ invol s ∧ invol s ≤ 1) ∧ (∀ s, invol (invol s) = s) ∧
    (∀ s, invol s = s ↔ s = 1 / 2) ∧ (∀ p, onClifford p ↔ invol (s3coord p) = s3coord p) ∧
    (∀ s, 0 ≤ s ∧ s ≤ 1 → innerT s ∨ s = 1 / 2 ∨ outerT s) ∧
    (∀ s, innerT s ↔ outerT (invol s)) := by
  have hfix : ∀ s : ℝ, invol s = s ↔ s = 1 / 2 := fun s => by
    unfold invol; constructor <;> intro h <;> linarith
  refine ⟨fun p => ?_, fun s hs => ?_, fun s => ?_, hfix, fun p => (hfix _).symm, fun s hs => ?_,
    fun s => ?_⟩
  · unfold onEquator hopfThird; constructor <;> intro h <;> linarith
  · unfold invol; constructor <;> linarith [hs.1, hs.2]
  · unfold invol; ring
  · rcases lt_trichotomy s (1 / 2) with h | h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, hs.2⟩)
  · unfold innerT outerT invol; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

inductive Stratum | WholeS3 | CliffordTorus | GaugeCircle | HodgeTorus | Discrete | gen (n : ℝ)

noncomputable def depth : Stratum → ℝ
  | .WholeS3 => 0 | .GaugeCircle => 1 / 3 | .CliffordTorus => 1 / 2 | .HodgeTorus => phiConj
  | .Discrete => 1 | .gen n => n

noncomputable def ndist (s t : Stratum) : ℝ := |depth s - depth t|
def nests (i o : Stratum) : Prop := depth o < depth i

inductive MP | Poincare | NavierStokes | YangMills | Riemann | BSD | Hodge | PvsNP
  deriving DecidableEq

noncomputable def mstratum : MP → Stratum
  | .Poincare => .WholeS3 | .NavierStokes => .gen (1 / 6) | .YangMills => .GaugeCircle
  | .Riemann => .CliffordTorus | .BSD => .CliffordTorus | .Hodge => .HodgeTorus
  | .PvsNP => .Discrete

noncomputable def coord (p : MP) : ℝ := depth (mstratum p)

def mdim : Stratum → ℕ
  | .WholeS3 => 3 | .GaugeCircle => 1 | .CliffordTorus => 2 | .HodgeTorus => 2
  | .Discrete => 0 | .gen _ => 3

noncomputable def crossing : MP → ℝ
  | .Poincare => 0 | .NavierStokes => -5 / 3 | .YangMills => 1 / 3 | .Riemann => π
  | .BSD => 2 * π | .Hodge => phi | .PvsNP => 0

/-- `ndist` is a pseudometric (it identifies `gen (1/2)` with `CliffordTorus`).
ORACLE: 00-foundations/GodelianSpace2.v : nesting_dist_nonneg nesting_dist_sym nesting_dist_triangle -/
theorem ndist_pseudometric :
    (∀ s t, 0 ≤ ndist s t) ∧ (∀ s t, ndist s t = ndist t s) ∧
    (∀ s t u, ndist s u ≤ ndist s t + ndist t u) :=
  ⟨fun _ _ => abs_nonneg _, fun _ _ => abs_sub_comm _ _, fun _ _ _ => abs_sub_le _ _ _⟩

/-- ORACLE: 00-foundations/GodelianSpace2.v : stratum_depth_in_01 -/
theorem stratum_depth_in_01 (s : Stratum)
    (h : match s with | .gen n => 0 ≤ n ∧ n ≤ 1 | _ => True) : 0 ≤ depth s ∧ depth s ≤ 1 := by
  obtain ⟨hl, hu⟩ := GodelianSpace.phiConj_bounds
  cases s <;> simp only [depth] at h ⊢
  all_goals first | exact h | (constructor <;> linarith)

/-- The literal tables of the "nesting": every claim is an inequality between the literals
`0 < 1/6 < 1/3 < 1/2 < φ − 1 < 1`, or a constructor equation.
ORACLE: 00-foundations/GodelianSpace2.v : nesting_chain poincare_at_origin yangmills_at_third RH_at_half BSD_at_half RH_BSD_same_stratum RH_BSD_same_coord hodge_coord PvsNP_at_boundary millennium_coord_in_01 RH_wall_is_clifford_torus RH_wall_is_involution_fixed_set millennium_nesting_order dimension_vs_difficulty RH_coefficient_is_circle_period BSD_coefficient_is_full_period elliptic_is_double_half -/
theorem nesting_tables :
    (nests .GaugeCircle .WholeS3 ∧ nests .CliffordTorus .WholeS3 ∧
      nests .CliffordTorus .GaugeCircle ∧ nests .HodgeTorus .CliffordTorus ∧
      nests .Discrete .HodgeTorus) ∧
    coord .Poincare = 0 ∧ coord .YangMills = 1 / 3 ∧ coord .Riemann = 1 / 2 ∧
    coord .BSD = 1 / 2 ∧ mstratum .Riemann = mstratum .BSD ∧ coord .Riemann = coord .BSD ∧
    coord .Hodge = phiConj ∧ coord .PvsNP = 1 ∧ (∀ p, 0 ≤ coord p ∧ coord p ≤ 1) ∧
    (coord .Riemann = 1 / 2 ∧ depth .CliffordTorus = 1 / 2 ∧ mstratum .Riemann = .CliffordTorus) ∧
    invol (coord .Riemann) = coord .Riemann ∧
    (nests (mstratum .NavierStokes) .WholeS3 ∧ nests (mstratum .YangMills) .WholeS3 ∧
      nests (mstratum .Riemann) .WholeS3 ∧ nests (mstratum .Hodge) .WholeS3 ∧
      nests (mstratum .PvsNP) .WholeS3 ∧ nests (mstratum .YangMills) (mstratum .NavierStokes) ∧
      nests (mstratum .Riemann) (mstratum .YangMills) ∧
      nests (mstratum .Hodge) (mstratum .Riemann) ∧ nests (mstratum .PvsNP) (mstratum .Hodge)) ∧
    (mdim (mstratum .Poincare) = 3 ∧ mdim (mstratum .NavierStokes) = 3 ∧
      mdim (mstratum .YangMills) = 1 ∧ mdim (mstratum .Riemann) = 2 ∧
      mdim (mstratum .BSD) = 2 ∧ mdim (mstratum .Hodge) = 2 ∧ mdim (mstratum .PvsNP) = 0) ∧
    crossing .Riemann = π ∧ crossing .BSD = 2 * π ∧ crossing .BSD = 2 * crossing .Riemann := by
  obtain ⟨hl, hu⟩ := GodelianSpace.phiConj_bounds
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun p => by cases p <;> simp only [coord, mstratum, depth] <;> constructor <;> linarith,
    ⟨rfl, rfl, rfl⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl⟩
  all_goals simp only [nests, coord, mstratum, depth, invol]
  all_goals first | linarith | norm_num

/-- "RH is the unique fixed point" and "only RH, BSD on the Clifford torus": the literal `1/2`
occurs exactly at `Riemann` and `BSD`.
ORACLE: 00-foundations/GodelianSpace2.v : RH_is_unique_fixed_point only_RH_BSD_on_clifford all_problems_nest_inside_poincare PvsNP_deepest -/
theorem coord_half_iff :
    (∀ p, invol (coord p) = coord p → coord p = 1 / 2) ∧
    (∀ p, coord p = 1 / 2 ↔ p = .Riemann ∨ p = .BSD) ∧
    (∀ p, p ≠ .Poincare → nests (mstratum p) .WholeS3) ∧
    (∀ p, p ≠ .PvsNP → nests .Discrete (mstratum p)) := by
  obtain ⟨hl, hu⟩ := GodelianSpace.phiConj_bounds
  refine ⟨fun p => (involution_facts.2.2.2.1 _).1, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · cases p
    all_goals simp only [coord, mstratum, depth]
    all_goals constructor
    all_goals intro h
    all_goals first | trivial | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl trivial |
      exact Or.inr trivial | rfl | exact absurd h (by decide) | (exfalso; linarith) |
      (norm_num at h)
  · cases p <;> simp only [nests, mstratum, depth] <;>
      first | exact absurd rfl hp | linarith | norm_num
  · cases p <;> simp only [nests, mstratum, depth] <;>
      first | exact absurd rfl hp | linarith | norm_num

/-- The master theorem of the file (no axioms are used by it).
ORACLE: 00-foundations/GodelianSpace2.v : godelian_space_is_S3_nesting -/
theorem godelian_space_is_S3_nesting :
    (∀ s t, 0 ≤ ndist s t) ∧ (∀ s t, ndist s t = ndist t s) ∧
    (∀ s t u, ndist s u ≤ ndist s t + ndist t u) ∧ (∀ s, invol s = s ↔ s = 1 / 2) ∧
    invol (coord .Riemann) = coord .Riemann ∧ (∀ p, coord p = 1 / 2 ↔ p = .Riemann ∨ p = .BSD) ∧
    (∀ p, p ≠ .Poincare → nests (mstratum p) .WholeS3) ∧ mdim (mstratum .PvsNP) = 0 ∧
    nests (mstratum .Riemann) .WholeS3 ∧ mstratum .Riemann = .CliffordTorus ∧
    crossing .BSD = 2 * crossing .Riemann :=
  ⟨ndist_pseudometric.1, ndist_pseudometric.2.1, ndist_pseudometric.2.2,
    involution_facts.2.2.2.1, nesting_tables.2.2.2.2.2.2.2.2.2.2.2.1, coord_half_iff.2.1,
    coord_half_iff.2.2.1, rfl, coord_half_iff.2.2.1 .Riemann (by decide), rfl, rfl⟩

/-- Under the file's axioms (hypotheses here); identical to the `GodelianSpace.v` versions.
ORACLE: 00-foundations/GodelianSpace2.v : delta_positive_for_consistent ksat_ratio_in_01 hard_core_in_01 -/
theorem axiom_consequences {Sys : Type*} (c : Sys → ℝ) (good : Sys → Prop)
    (godel_bound : ∀ F, good F → c F < 1) (afr asat : ℕ → ℝ) (G : ℝ) (hsat : ∀ k, 0 < asat k)
    (hlt : ∀ k, afr k < asat k) (hfr : ∀ k, 0 < afr k) (hG : 0 < G ∧ G < 1) :
    (∀ F, good F → 0 < 1 - c F) ∧ (∀ k, 0 < afr k / asat k ∧ afr k / asat k < 1) ∧
      (0 < 1 - G ∧ 1 - G < 1) :=
  ⟨fun F h => by linarith [godel_bound F h], GodelianSpace.ksat_facts afr asat G hsat hlt hfr hG⟩

end GodelianSpace2

end TDLean.Foundations.CoqCover2
