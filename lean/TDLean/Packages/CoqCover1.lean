/-
  TDLean.Packages.CoqCover1 -- the unnamed results of `packages/GHS/` (phase 2 of the Coq
  migration: every Coq result gets a checked or recorded outcome).

  * `InvolutionEquivalence.v`: the native fixed points and the lens image of `1/2`, from the
    definitions already in `TDLean.Packages.GHS` (`nativeInvolution`, `lens`).
  * `RiemannHypothesis.v`: the finite tables of the file (`inv_diag`, `G_diag`,
    `is_zero_pair`, `shares_diag_with`, `zero_multiplicity`), transcribed verbatim and checked
    by `decide`. The `Abort`ed `no_off_axis_zeros` is **false**: `N_in`, `N_out` and `Map`
    all have multiplicity `> 1` (the file's own comment inside the aborted proof says so).
  * `Triple.v`: the positivity facts for the canonical depths and the tower, and the two
    zone lemmas, from `GHS.tower` / `GHS.Triple`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `PackagesWave1`.
-/
import TDLean.Packages.GHS

namespace TDLean.Packages.CoqCover1

open TDLean.Packages.GHS

/-! ### `InvolutionEquivalence.v` -/

/-- `InvolutionEquivalence.v : native_fixed_point`. -/
noncomputable def nativeFixedPoint : MillenniumProblem → ℝ
  | .birchSD => 1
  | _ => 1 / 2

/-- Every native involution has exactly one fixed point, the lens image of `1/2`.
  ORACLE: packages/GHS/InvolutionEquivalence.v : native_involution_unique_fixed_point lens_maps_fixed_point -/
theorem native_fixed_points (p : MillenniumProblem) :
    (∀ x, nativeInvolution p x = x ↔ x = nativeFixedPoint p) ∧
    lens p (1 / 2) = nativeFixedPoint p := by
  cases p <;>
    refine ⟨fun x => ?_, ?_⟩ <;>
    simp only [nativeInvolution, nativeFixedPoint, lens, selfDual, affineInv, id] <;>
    first | (constructor <;> intro h <;> linarith) | norm_num

/-! ### `RiemannHypothesis.v` -/

/-- `RiemannHypothesis.v : InvStatus`. -/
inductive InvStatus | invertible | zero | trivialZero
  deriving DecidableEq

/-- `RiemannHypothesis.v : inv_diag` (a defined table). -/
def invDiag : Sym3 → InvStatus
  | .I => .zero
  | .N => .invertible
  | .F => .trivialZero

/-- `RiemannHypothesis.v : G_diag`. -/
def gDiag (s : Sym3) : Sym3 := gForward s s

/-- `RiemannHypothesis.v : is_zero_pair`. -/
def IsZeroPair (a b : Sym7) : Prop := a ≠ b ∧ compose7 a a = compose7 b b

instance : DecidableRel IsZeroPair := fun _ _ => by unfold IsZeroPair; infer_instance

/-- `RiemannHypothesis.v : shares_diag_with`, verbatim. -/
def sharesDiagWith (s : Sym7) : List Sym7 :=
  [Sym7.Iin, .Nin, .Fin, .Map, .Iout, .Nout, .Fout].filter fun t =>
    match diag s, diag t with
    | .Iin, .Iin => true | .Iout, .Iout => true
    | .Fin, .Fin => true | .Fout, .Fout => true
    | _, _ => false

/-- `RiemannHypothesis.v : zero_multiplicity`. -/
def zeroMultiplicity (s : Sym7) : ℕ := (sharesDiagWith s).length

/-- The tables of `RiemannHypothesis.v`, Parts 2-5. The "zeros" are the fibres of the
  squaring map of a seven-letter table; nothing here concerns ζ.
  ORACLE: packages/GHS/RiemannHypothesis.v : nontrivial_zero_at_I N_is_invertible F_is_trivial_zero I_has_two_preimages zero_pair_domain zero_pair_codomain zero_pair_map F_not_nontrivial_zero I_in_collision I_out_collision F_in_no_collision F_out_no_collision mult_I_in mult_I_out mult_F nontrivial_zeros_on_diagonal zeros_at_identity -/
theorem rh_tables :
    invDiag .I = .zero ∧ invDiag .N = .invertible ∧ invDiag .F = .trivialZero ∧
    (gDiag .I = .I ∧ gDiag .N = .I ∧ Sym3.I ≠ .N) ∧
    IsZeroPair .Iin .Nin ∧ IsZeroPair .Iout .Nout ∧ IsZeroPair .Map .Nin ∧
    (¬ IsZeroPair .Iin .Fin ∧ ¬ IsZeroPair .Iout .Fout) ∧
    sharesDiagWith .Iin = [.Iin, .Nin, .Map] ∧ sharesDiagWith .Iout = [.Iout, .Nout] ∧
    sharesDiagWith .Fin = [.Fin] ∧ sharesDiagWith .Fout = [.Fout] ∧
    zeroMultiplicity .Iin = 3 ∧ zeroMultiplicity .Iout = 2 ∧
    (zeroMultiplicity .Fin = 1 ∧ zeroMultiplicity .Fout = 1) ∧
    (1 < zeroMultiplicity .Iin ∧ 1 < zeroMultiplicity .Iout ∧
      ¬ 1 < zeroMultiplicity .Fin ∧ ¬ 1 < zeroMultiplicity .Fout) ∧
    (diag .Iin = .Iin ∧ diag .Iout = .Iout) := by
  decide

/-- **`no_off_axis_zeros` (`Abort`ed in Rocq) is false**: `N_in`, `N_out` and `Map` are
  "nontrivial zeros" (multiplicity `> 1`) because they square to `I_in` / `I_out`. The
  "critical line" of the file therefore contains every symbol except `F_in`, `F_out`.
  ORACLE: packages/GHS/RiemannHypothesis.v : no_off_axis_zeros -/
theorem no_off_axis_zeros_false :
    ¬ (¬ 1 < zeroMultiplicity .Nin ∧ ¬ 1 < zeroMultiplicity .Nout ∧
        ¬ 1 < zeroMultiplicity .Map) := by
  decide

/-! ### `Triple.v` -/

/-- The canonical depths are in `(0, 1]`; the tower `1/(n+1)` (Rocq, `n : positive`; here
  `GHS.tower n = 1/(n+2)`, `n : ℕ`) is in `(0, 1]` and below `disc_point = 1`; a triple's
  own effect is in its effect zone.
  ORACLE: packages/GHS/Triple.v : one_pos one_le1 third_pos third_le1 tower_pos tower_le1 effect_in_effect_zone disc_above_tower -/
theorem triple_depths :
    (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 ∧ (0 : ℚ) < 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1 ∧
    (∀ n : ℕ, 0 < (tower n).1 ∧ (tower n).1 ≤ 1) ∧
    (∀ t : Triple, t.observer.1 ≤ t.effect.1) := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, fun n => (tower n).2,
    fun t => t.effect_above⟩

end TDLean.Packages.CoqCover1
