/-
  TDLean.Physics.Tables -- `physics/three_types_particle.v`, `physics/four_fundamental_forces.v`,
  `physics/su3_gauge_field.v`: composition tables under particle-physics names, and the one
  physical identification made (SU(3) = Aut(Fano)), which is false.

  ORACLE: physics/three_types_particle.v, physics/four_fundamental_forces.v,
          physics/su3_gauge_field.v

  WHAT THE ROCQ FILES DO. All three import a symbol table from `05-higher-symbols/`
  (`SevenSymbolBridge.sym7_compose`, `OddTower.field3`, `OddTower.metric5`) and check entries
  by `reflexivity`. No field, Lagrangian, gauge group, representation or spectrum is defined.
  `has_mass_gap (fun _ => 1) 1` is proved twice, each time for the constant spectrum `1`,
  independently of every hypothesis in scope.

  FINDINGS.
  * `su3_gauge_field.v:1` "SU(3) = the automorphism group of the Fano plane" is **false**:
    the Fano plane has 7 points, so its automorphism group is a subgroup of `S₇` (it is
    `GL(3, 𝔽₂)`, of order 168), while `SU(3)` is infinite (`su3_infinite`,
    `su3_not_finite_perm`). `gl3_f2_card` records the order 168.
  * `four_fundamental_forces.v:13 level3_no_force` (associativity of `field3`) is confirmed;
    the reason is that `field3` IS multiplication on `{1, -1, 0}` (`field3_eq_mul`), which Rocq
    never states. `force_is_curvature`, `gravity_absorbs` are table lookups (confirmed).
  * `three_types_particle.v`: the table is `GHS.compose7` (`SevenSymbolBridge.sym7_compose`
    is the same table verbatim); `three_particle_types` and `annihilation` are lookups.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Field.ZMod
import TDLean.Packages.GHS
import TDLean.Core.ListDecide

namespace TDLean.Physics.Tables

open TDLean.Packages.GHS (Sym7 compose7)

/-! ## `three_types_particle.v` -/

/-- **The "three particle types" and "annihilation" are seven lookups** in `compose7`
  (`SevenSymbolBridge.sym7_compose`, identical to `GHS.compose7`). `N_in` squares to
  `I_in`, `Map` squares to `I_in`, and `Map` sends each `_in` letter to its `_out` letter.
  ORACLE: physics/three_types_particle.v : three_particle_types, annihilation -/
theorem three_particle_types_annihilation :
    compose7 .Nin .Nin = .Iin ∧ compose7 .Map .Map = .Iin ∧ compose7 .Nout .Nout = .Iout ∧
    compose7 .Map .Iin = .Iout ∧ compose7 .Map .Nin = .Nout ∧ compose7 .Map .Fin = .Fout := by
  decide

/-- `Map` is not an involution of the table in the group sense: `I_in` is not a two-sided
  identity (`compose7 .Iin .Map = .Iin ≠ .Map`), so "`Map ∘ Map = I_in`" (the "boson
  involution") is a statement about a magma without identity.
  ORACLE: physics/three_types_particle.v : three_particle_types -/
theorem iin_not_identity : compose7 .Iin .Map ≠ .Map := by decide

/-! ## `four_fundamental_forces.v` (tables of `05-higher-symbols/OddTower.v`) -/

/-- `OddTower.v:87 Sym3`. -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype

/-- `OddTower.v:89 field3`, verbatim (first match wins). -/
def field3 : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- The values `I ↦ 1`, `N ↦ -1`, `F ↦ 0`. -/
def toInt : Sym3 → ℤ
  | .I => 1
  | .N => -1
  | .F => 0

/-- **`field3` is multiplication on `{1, -1, 0} ⊂ ℤ`** (and `toInt` is injective), the reason
  level 3 is associative. Rocq checks associativity case by case and never names the monoid.
  ORACLE: physics/four_fundamental_forces.v : level3_no_force -/
theorem field3_eq_mul (a b : Sym3) : toInt (field3 a b) = toInt a * toInt b := by
  cases a <;> cases b <;> rfl

theorem toInt_injective : Function.Injective toInt := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **Associativity of `field3`** ("level 3 = flat = no force"), confirmed; it follows from
  `field3_eq_mul`.
  ORACLE: physics/four_fundamental_forces.v : level3_no_force -/
theorem level3_assoc (a b c : Sym3) : field3 (field3 a b) c = field3 a (field3 b c) :=
  toInt_injective (by simp only [field3_eq_mul, Int.mul_assoc])

/-- `OddTower.v:124 Sym5`. -/
inductive Sym5 | Y | O | M | H | X
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym5 :=
  ⟨Sym5.enumList, fun x => List.mem_of_getElem? (Sym5.enumList_getElem?_ctorIdx_eq x)⟩

/-- `OddTower.v:126 metric5`, verbatim (first match wins). -/
def metric5 : Sym5 → Sym5 → Sym5
  | .Y, .Y => .Y | .O, .O => .O | .M, .M => .M | .H, .H => .H | .X, .X => .X
  | .M, _ => .M | _, .M => .M
  | .H, .Y => .H | .Y, .H => .H | .H, .O => .M | .O, .H => .Y
  | .O, .Y => .O | .Y, .O => .O
  | .X, .Y => .X | .Y, .X => .X | .X, .H => .O | .H, .X => .M | .X, .O => .H | .O, .X => .M

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- **`metric5` is not associative at `(X, H, O)`, and `M` is absorbing** (confirmed; both are
  table lookups).
  ORACLE: physics/four_fundamental_forces.v : force_is_curvature, gravity_absorbs -/
theorem metric5_facts :
    metric5 (metric5 .X .H) .O ≠ metric5 .X (metric5 .H .O) ∧
    ∀ s, metric5 .M s = .M ∧ metric5 s .M = .M := by
  decide

end

/-! ## `su3_gauge_field.v` -/

/-- The diagonal unitary `diag(e^{it}, e^{-it}, 1)`. -/
noncomputable def rot (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp (t * Complex.I), Complex.exp (-(t * Complex.I)), 1]

theorem exp_mul_exp_neg (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem rot_mem (t : ℝ) : rot t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hs : star (Complex.exp (t * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hs' : star (Complex.exp (-(t * Complex.I))) = Complex.exp (t * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [rot, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simp only [Pi.star_apply, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      rw [hs, exp_mul_exp_neg]
    · simp only [Pi.star_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [hs', mul_comm, exp_mul_exp_neg]
    · simp
  · rw [rot, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one]
    exact exp_mul_exp_neg _

theorem rot_injOn : Set.InjOn rot (Set.Icc 0 Real.pi) := by
  intro s hs t ht h
  have h00 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
    have := congrFun (congrFun h 0) 0
    simpa [rot] using this
  have hre := congrArg Complex.re h00
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
  exact Real.injOn_cos hs ht hre

/-- **`SU(3)` is infinite**: `t ↦ diag(e^{it}, e^{-it}, 1)` is injective on `[0, π]`.
  ORACLE: physics/su3_gauge_field.v : su3_color_is_fano_axis -/
theorem su3_infinite :
    (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)).Infinite := by
  refine Set.Infinite.mono ?_ ((Set.Icc_infinite Real.pi_pos).image rot_injOn)
  rintro _ ⟨t, -, rfl⟩
  exact rot_mem t

/-- **"SU(3) = the automorphism group of the Fano plane" is false.** Automorphisms of a
  7-point plane are permutations of its points; `SU(3)` does not even inject into
  `Equiv.Perm (Fin 7)` (a finite type), let alone biject with a subgroup of it.
  ORACLE: physics/su3_gauge_field.v : su3_color_is_fano_axis, su3_gauge_invariant -/
theorem su3_not_finite_perm :
    ¬ ∃ f : Matrix.specialUnitaryGroup (Fin 3) ℂ → Equiv.Perm (Fin 7), Function.Injective f := by
  rintro ⟨f, hf⟩
  have : Finite (Matrix.specialUnitaryGroup (Fin 3) ℂ) := Finite.of_injective f hf
  exact su3_infinite (Set.toFinite _)

/-- **The honest group: `|GL(3, 𝔽₂)| = 168`** = `(8 − 1)(8 − 2)(8 − 4)`. `GL(3, 𝔽₂)` acts
  on the 7 nonzero vectors of `𝔽₂³` (the Fano points) preserving lines, and is the full
  collineation group (fundamental theorem of projective geometry; not proved here).
  ORACLE: physics/su3_gauge_field.v : su3_color_is_fano_axis -/
theorem gl3_f2_card : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.card_GL_field (n := 3) (𝔽 := ZMod 2)]
  have : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  simp only [this, Fin.prod_univ_three]
  norm_num

end TDLean.Physics.Tables
