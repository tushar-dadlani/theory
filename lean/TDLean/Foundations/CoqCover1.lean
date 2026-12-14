/-
  TDLean.Foundations.CoqCover1 -- the unnamed results of `00-foundations/WitnessLemma.v` and
  `00-foundations/StreamReduction.v`, ported verbatim (definitions included).

  Honest summary. `WitnessLemma.v` is arithmetic in `ℤ/5` (`field_eq r c = (r + c) mod 5`) and
  `ℤ/7` plus `gcd` facts about `2, 3, 5, 7`; its "Robinson counting" is `30 ∤ n + 1` for
  `n < 29`, its "critical line Re(s) = 1/2" is the residue `2` of `ℤ/5`, and its "diagonal
  solver" ignores its training data. `StreamReduction.v` is `a = (a / b) * b + a % b`, the
  parity of `2r + i`, and a 5-element non-associative magma. All true; nothing here is about
  zeta, Robinson arithmetic, or streams.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Foundations.CoqCover1

/-! ## `WitnessLemma.v` -/
namespace WitnessLemma

def M2 : ℕ := 2
def M3 : ℕ := 3
def M5 : ℕ := 5
def M7 : ℕ := 7
def CUBE_PERIOD : ℕ := 210

structure Cube where
  c2 : ℕ
  c3 : ℕ
  c5 : ℕ
  c7 : ℕ

def cubeValid (c : Cube) : Prop := c.c2 < M2 ∧ c.c3 < M3 ∧ c.c5 < M5 ∧ c.c7 < M7
def balance : Cube := ⟨1, 1, 1, 1⟩
def fieldEq (r c : ℕ) : ℕ := (r + c) % M5
def midpoint5 (a c : ℕ) : ℕ := (a + c) * 3 % M5
def criticalColor : ℕ := 2
def colorWitness (r c k : ℕ) : Prop := fieldEq r c = k
def absorb (k c : ℕ) : ℕ := fieldEq k c
def tower (k : ℕ) : List ℕ → ℕ
  | [] => k
  | c' :: rest => tower (absorb k c') rest
def curvEq (r c : ℕ) : ℕ := r * c % M7
def cellCube (r c : ℕ) : Cube := ⟨r % M2, c % M3, fieldEq r c, curvEq r c⟩
structure Plane where
  p2 : ℕ
  p3 : ℕ
  p5 : ℕ
def flatten (c : Cube) : Plane := ⟨c.c2, c.c3, c.c5⟩
inductive Sphere | point (p : Plane) | pole0 | poleI
def onCriticalLine : Sphere → Prop
  | .point p => p.p5 = criticalColor
  | _ => False
def spectralSet (k r c : ℕ) : Prop := fieldEq r c = k
abbrev Grid := ℕ → ℕ → ℕ
abbrev Transform := ℕ → ℕ → ℕ → ℕ
def gridValid (g : Grid) : Prop := ∀ r c, r < M2 → c < M3 → g r c < M5
def canonicalGrid : Grid := fieldEq
def applyT (T : Transform) (gen : Grid) : Grid := fun r c => T (gen r c) r c
def T_id : Transform := fun k _ _ => k
def T_diag : Transform := fun _ r c => fieldEq r c
def T_shift (d : ℕ) : Transform := fun k _ _ => (k + d) % M5
def T_absorb : Transform := fun k r c => absorb k (fieldEq r c)
structure TrainPair where
  gen : Grid
  att : Grid
def diagonalSolver : List TrainPair → Grid → Grid := fun _ gen => applyT T_diag gen

/-- The literal facts of the file, by evaluation.
ORACLE: 00-foundations/WitnessLemma.v : cube_period_correct coprime_2_3 coprime_2_5 coprime_2_7 coprime_3_5 coprime_3_7 coprime_5_7 cube_axes_orthonormal balance_valid euclid_betweenness critical_equidistant critical_line_nonempty balance_flattens equator_equidistant -/
theorem witness_tables :
    M2 * M3 * M5 * M7 = CUBE_PERIOD ∧
    (Nat.gcd M2 M3 = 1 ∧ Nat.gcd M2 M5 = 1 ∧ Nat.gcd M2 M7 = 1 ∧
      Nat.gcd M3 M5 = 1 ∧ Nat.gcd M3 M7 = 1 ∧ Nat.gcd M5 M7 = 1) ∧
    cubeValid balance ∧ midpoint5 0 4 = 2 ∧ criticalColor = midpoint5 0 (M5 - 1) ∧
    onCriticalLine (.point (flatten (cellCube 0 2))) ∧ (flatten balance).p5 = 1 ∧
    (criticalColor = 2 ∧ M5 - 1 - criticalColor = 2 ∧ criticalColor = M5 - 1 - criticalColor) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold cubeValid balance M2 M3 M5 M7; decide

/-- ORACLE: 00-foundations/WitnessLemma.v : field_eq_bound absorb_valid -/
theorem fieldEq_lt (r c : ℕ) : fieldEq r c < M5 := Nat.mod_lt _ (by decide)

/-- "Robinson counting": `30 ∤ n + 1` below `29`.
ORACLE: 00-foundations/WitnessLemma.v : robinson_in_bridge -/
theorem robinson_in_bridge (n : ℕ) (hn : n < M2 * M3 * M5 - 1) :
    (n + 1) % M2 ≠ 0 ∨ (n + 1) % M3 ≠ 0 ∨ (n + 1) % M5 ≠ 0 := by
  unfold M2 M3 M5 at *
  rcases Nat.decEq ((n + 1) % 2) 0 with h2 | h2
  · exact Or.inl h2
  rcases Nat.decEq ((n + 1) % 3) 0 with h3 | h3
  · exact Or.inr (Or.inl h3)
  exact Or.inr (Or.inr fun h5 => (show False by omega).elim)

/-- ORACLE: 00-foundations/WitnessLemma.v : color_is_witness spectral_partition -/
theorem color_is_witness (r c : ℕ) : ∃! k, k < M5 ∧ colorWitness r c k :=
  ⟨fieldEq r c, ⟨fieldEq_lt r c, rfl⟩, fun _ h => h.2.symm⟩

/-- ORACLE: 00-foundations/WitnessLemma.v : tower_valid -/
theorem tower_valid (k : ℕ) (cs : List ℕ) (hk : k < M5) : tower k cs < M5 := by
  induction cs generalizing k with
  | nil => exact hk
  | cons a rest ih => exact ih _ (fieldEq_lt k a)

/-- ORACLE: 00-foundations/WitnessLemma.v : absorb_fixed -/
theorem absorb_fixed (k : ℕ) (hk : k < M5) : absorb k 0 = k := by
  simp only [absorb, fieldEq, Nat.add_zero]; exact Nat.mod_eq_of_lt hk

/-- ORACLE: 00-foundations/WitnessLemma.v : curv_valid cell_cube_valid cube_self_witnesses -/
theorem cube_self_witnesses (r c : ℕ) :
    (cellCube r c).c5 = fieldEq r c ∧ (cellCube r c).c7 = curvEq r c ∧ cubeValid (cellCube r c) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [cubeValid, cellCube, fieldEq, curvEq, M2, M3, M5, M7]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- ORACLE: 00-foundations/WitnessLemma.v : bridge_scale -/
theorem bridge_scale (n r c : ℕ) : fieldEq (n * r) (n * c) = n * fieldEq r c % M5 := by
  simp only [fieldEq, M5, ← Nat.mul_add, Nat.mul_mod n (r + c)]
  rw [Nat.mul_mod]; simp

/-- ORACLE: 00-foundations/WitnessLemma.v : field_period -/
theorem field_period (r c : ℕ) : fieldEq (r + M5) c = fieldEq r c := by
  simp only [fieldEq, M5]; omega

/-- ORACLE: 00-foundations/WitnessLemma.v : spectral_sets_nonempty -/
theorem spectral_sets_nonempty (k : ℕ) (hk : k < M5) : ∃ r c, spectralSet k r c :=
  ⟨k, 0, by simp only [spectralSet, fieldEq, Nat.add_zero]; exact Nat.mod_eq_of_lt hk⟩

/-- ORACLE: 00-foundations/WitnessLemma.v : critical_spectral_set_is_equator -/
theorem critical_spectral_set_is_equator (r c : ℕ) :
    spectralSet criticalColor r c ↔ onCriticalLine (.point (flatten (cellCube r c))) := Iff.rfl

/-- ORACLE: 00-foundations/WitnessLemma.v : canonical_valid -/
theorem canonical_valid : gridValid canonicalGrid := fun r c _ _ => fieldEq_lt r c

/-- ORACLE: 00-foundations/WitnessLemma.v : T_diag_gives_canonical diagonal_solver_correct T_id_identity -/
theorem T_diag_gives_canonical (train : List TrainPair) (gen : Grid) :
    applyT T_diag gen = canonicalGrid ∧ diagonalSolver train gen = canonicalGrid ∧
      applyT T_id gen = gen := ⟨rfl, rfl, rfl⟩

/-- ORACLE: 00-foundations/WitnessLemma.v : T_absorb_canonical -/
theorem T_absorb_canonical (r c : ℕ) :
    applyT T_absorb canonicalGrid r c = 2 * fieldEq r c % M5 := by
  simp only [applyT, T_absorb, canonicalGrid, absorb, fieldEq, M5]; omega

/-- ORACLE: 00-foundations/WitnessLemma.v : T_shift_valid -/
theorem T_shift_valid (d : ℕ) (gen : Grid) (_ : gridValid gen) : gridValid (applyT (T_shift d) gen) :=
  fun _ _ _ _ => Nat.mod_lt _ (by decide)

/-- ORACLE: 00-foundations/WitnessLemma.v : add_mod5 -/
theorem add_mod5 (a b : ℕ) : (a + b) % M5 = (a % M5 + b % M5) % M5 := Nat.add_mod a b M5

/-- ORACLE: 00-foundations/WitnessLemma.v : solver_valid -/
theorem solver_valid (T : Transform) (gen : Grid)
    (hT : ∀ k r c, k < M5 → r < M2 → c < M3 → T k r c < M5) (hg : gridValid gen) :
    gridValid (applyT T gen) := fun r c hr hc => hT _ r c (hg r c hr hc) hr hc

/-- The nine-part master theorem.
ORACLE: 00-foundations/WitnessLemma.v : WITNESS_LEMMA_MASTER -/
theorem WITNESS_LEMMA_MASTER :
    (Nat.gcd M2 M3 = 1 ∧ Nat.gcd M2 M5 = 1 ∧ Nat.gcd M2 M7 = 1 ∧
      Nat.gcd M3 M5 = 1 ∧ Nat.gcd M3 M7 = 1 ∧ Nat.gcd M5 M7 = 1) ∧
    (∀ n, n < M2 * M3 * M5 - 1 → (n + 1) % M2 ≠ 0 ∨ (n + 1) % M3 ≠ 0 ∨ (n + 1) % M5 ≠ 0) ∧
    midpoint5 0 4 = 2 ∧
    (∀ r c, ∃! k, k < M5 ∧ colorWitness r c k) ∧
    (∀ r c, (cellCube r c).c5 = fieldEq r c ∧ (cellCube r c).c7 = curvEq r c ∧
      cubeValid (cellCube r c)) ∧
    criticalColor = M5 - 1 - criticalColor ∧
    (∀ k, k < M5 → ∃ r c, spectralSet k r c) ∧
    (∀ r1 r2 c1 c2, fieldEq (r1 + r2) (c1 + c2) = (fieldEq r1 c1 + fieldEq r2 c2) % M5) ∧
    (∀ train gen, diagonalSolver train gen = canonicalGrid) :=
  ⟨witness_tables.2.1, robinson_in_bridge, rfl, color_is_witness, cube_self_witnesses, rfl,
    spectral_sets_nonempty, fun r1 r2 c1 c2 => by simp only [fieldEq, M5]; omega,
    fun t g => (T_diag_gives_canonical t g).2.1⟩

end WitnessLemma

/-! ## `StreamReduction.v` -/
namespace StreamReduction

inductive Sym3 | I | F | N
  deriving DecidableEq

def axis : Sym3 → ℕ | .I => 0 | .F => 1 | .N => 2

structure Triple where
  vI : ℕ
  vF : ℕ
  vN : ℕ

def project (t : Triple) : Sym3 → ℕ | .I => t.vI | .F => t.vF | .N => t.vN

structure RStream where
  num : Triple
  den : Triple

def answer (s : RStream) : ℕ := s.num.vF % s.den.vF
def quotient (s : RStream) : ℕ := s.num.vF / s.den.vF
def encodeSymbol (rank ib : ℕ) : ℕ := 2 * rank + ib
def decodeRank (pos : ℕ) : ℕ := pos / 2
def decodeInfo (pos : ℕ) : ℕ := pos % 2
def halfstep (rank ib : ℕ) : RStream := ⟨⟨ib, encodeSymbol rank ib, 0⟩, ⟨1, 2, 1⟩⟩

inductive Sym5 | Y | O | M | H | X
  deriving DecidableEq

/-- `compose5`, verbatim (first-match order). -/
def compose5 : Sym5 → Sym5 → Sym5
  | .Y, .Y => .Y | .O, .O => .O | .M, .M => .M | .H, .H => .H | .X, .X => .X
  | .M, _ => .M | _, .M => .M
  | .H, .Y => .H | .Y, .H => .H
  | .H, .O => .M | .O, .H => .Y
  | .O, .Y => .O | .Y, .O => .O
  | .X, .Y => .X | .Y, .X => .X
  | .X, .H => .O | .H, .X => .M
  | .X, .O => .H | .O, .X => .M

def pow2 : ℕ → ℕ | 0 => 1 | k + 1 => 2 * pow2 k

def reduce (value modulus : ℕ) : RStream :=
  ⟨⟨value, value, modulus - value % modulus⟩, ⟨1, modulus, modulus - 1⟩⟩

def observerDenom (n : ℕ) : ℕ := n + 1

inductive Phase | I | N

structure InfoAtom where
  rank : ℕ
  phase : Phase

def encodeAtom (a : InfoAtom) : ℕ :=
  match a.phase with | .I => 2 * a.rank | .N => 2 * a.rank + 1
def atomClosed (a : InfoAtom) : Bool := match a.phase with | .I => true | .N => false
def closeAtom (a : InfoAtom) : InfoAtom := ⟨a.rank, .I⟩

/-- Finite tables: `compose5` facts, `pow2 5 - 1 = 31`, `axis F = 1`.
ORACLE: 00-foundations/StreamReduction.v : sym3_exhaustive fixed_point_is_diagonal idempotents M_absorbs M_absorbs_right compose5_closed nonassoc_witness nonassoc_lhs nonassoc_rhs solving_path stream_count -/
theorem stream_tables :
    (∀ s : Sym3, s = .I ∨ s = .F ∨ s = .N) ∧ axis .F = 1 ∧
    (compose5 .Y .Y = .Y ∧ compose5 .O .O = .O ∧ compose5 .M .M = .M ∧ compose5 .H .H = .H ∧
      compose5 .X .X = .X) ∧
    (∀ s, compose5 .M s = .M) ∧ (∀ s, compose5 s .M = .M) ∧
    (∀ a b, compose5 a b = .Y ∨ compose5 a b = .O ∨ compose5 a b = .M ∨ compose5 a b = .H ∨
      compose5 a b = .X) ∧
    compose5 (compose5 .X .H) .O ≠ compose5 .X (compose5 .H .O) ∧
    compose5 (compose5 .X .H) .O = .O ∧ compose5 .X (compose5 .H .O) = .M ∧
    compose5 .H .O = .M ∧ pow2 5 - 1 = 31 := by
  refine ⟨fun s => by cases s <;> simp, rfl, by decide, fun s => by cases s <;> rfl,
    fun s => by cases s <;> rfl, fun a b => by cases a <;> cases b <;> simp [compose5],
    by decide, rfl, rfl, rfl, rfl⟩

/-- ORACLE: 00-foundations/StreamReduction.v : project_F -/
theorem project_F (t : Triple) : project t .F = t.vF := rfl

/-- ORACLE: 00-foundations/StreamReduction.v : div_mod_reconstruction -/
theorem div_mod_reconstruction (a b : ℕ) (_ : b > 0) : a / b * b + a % b = a := Nat.div_add_mod' a b

/-- ORACLE: 00-foundations/StreamReduction.v : stream_reconstruction -/
theorem stream_reconstruction (s : RStream) (_ : s.den.vF > 0) :
    quotient s * s.den.vF + answer s = s.num.vF := Nat.div_add_mod' _ _

/-- ORACLE: 00-foundations/StreamReduction.v : answer_in_range -/
theorem answer_in_range (s : RStream) (h : s.den.vF > 0) : answer s < s.den.vF := Nat.mod_lt _ h

/-- ORACLE: 00-foundations/StreamReduction.v : encode_mod_2 encode_div_2 encode_decode_rank encode_decode_info halfstep_extracts_info halfstep_extracts_rank halfstep_roundtrip -/
theorem halfstep_roundtrip (rank ib : ℕ) (h : ib ≤ 1) :
    (2 * rank + ib) % 2 = ib ∧ (2 * rank + ib) / 2 = rank ∧
    decodeRank (encodeSymbol rank ib) = rank ∧ decodeInfo (encodeSymbol rank ib) = ib ∧
    quotient (halfstep rank ib) = rank ∧ answer (halfstep rank ib) = ib := by
  simp only [decodeRank, decodeInfo, encodeSymbol, quotient, answer, halfstep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- ORACLE: 00-foundations/StreamReduction.v : reduce_answer reduction_level_invariant reduce_mod_1 reduce_small -/
theorem reduce_answer (v m : ℕ) :
    answer (reduce v m) = v % m ∧ answer (reduce v 1) = 0 ∧ (v < m → answer (reduce v m) = v) :=
  ⟨rfl, Nat.mod_one v, Nat.mod_eq_of_lt⟩

/-- ORACLE: 00-foundations/StreamReduction.v : observer_descends observer_never_vanishes -/
theorem observer_descends (n : ℕ) : observerDenom (n + 1) > observerDenom n ∧ observerDenom n ≥ 1 := by
  simp only [observerDenom]; exact ⟨by omega, by omega⟩

/-- ORACLE: 00-foundations/StreamReduction.v : close_makes_closed -/
theorem close_makes_closed (a : InfoAtom) : atomClosed (closeAtom a) = true := rfl

/-- ORACLE: 00-foundations/StreamReduction.v : closed_is_even gap_is_odd parity_separates_phases -/
theorem parity_separates_phases (a : InfoAtom) :
    (atomClosed a = true ↔ encodeAtom a % 2 = 0) ∧ (atomClosed a = false ↔ encodeAtom a % 2 = 1) := by
  obtain ⟨r, p⟩ := a
  cases p <;> simp only [atomClosed, encodeAtom] <;> constructor <;> constructor <;> intro h <;>
    first | omega | simp_all

/-- ORACLE: 00-foundations/StreamReduction.v : STREAM_REDUCTION_MASTER -/
theorem STREAM_REDUCTION_MASTER :
    pow2 5 - 1 = 31 ∧ (∀ v m, m > 0 → answer (reduce v m) = v % m) ∧
    (∀ a b, b > 0 → a / b * b + a % b = a) ∧
    (∀ s : RStream, s.den.vF > 0 → answer s < s.den.vF) ∧
    (∀ rank ib, ib ≤ 1 → answer (halfstep rank ib) = ib) ∧
    (∀ (_n : ℕ) (v m : ℕ), m > 0 → answer (reduce v m) = v % m) ∧
    (∀ a : InfoAtom, (atomClosed a = true ↔ encodeAtom a % 2 = 0) ∧
      (atomClosed a = false ↔ encodeAtom a % 2 = 1)) ∧
    (compose5 .Y .Y = .Y ∧ compose5 .O .O = .O ∧ compose5 .M .M = .M ∧ compose5 .H .H = .H ∧
      compose5 .X .X = .X) ∧
    compose5 .H .O = .M :=
  ⟨rfl, fun _ _ _ => rfl, div_mod_reconstruction, answer_in_range,
    fun r i h => (halfstep_roundtrip r i h).2.2.2.2.2, fun _ _ _ _ => rfl,
    parity_separates_phases, stream_tables.2.2.1, rfl⟩

end StreamReduction

end TDLean.Foundations.CoqCover1
