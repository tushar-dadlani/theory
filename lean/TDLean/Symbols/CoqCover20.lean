/-
  TDLean.Symbols.CoqCover20 -- the unnamed results of `03-symbol-triangle/FanoRayBundle.v`
  and `03-symbol-triangle/DualPrism.v`.

  Both files encode the seven Fano symbols as 0/1 triples of naturals (`Vec3`), with
  coordinate projections to pairs (`SquareCell`, `Vec2`) and a bit-XOR `xb` on `ℕ`. The
  definitions are transcribed verbatim (fields of type `ℕ`, as in Rocq), and every closed
  fact the files check by `reflexivity` is re-checked here by `decide`, one batch theorem per
  file section (verdict TABLE).

  `DualPrism.v` also has Admitted lemmas. Three of them are false by evaluation and are
  refuted here (verdict FALSE):
  * `map_fixed_only_Map` (`fano_map v = v ↔ b1 v = b3 v ∧ b2 v = b2 v`): fails at
    `F_out = (1,0,1)`, which `fano_map` sends to `F_in`;
  * `dual_reads_codomain`: fails at `N_in` (`P_dual N_out = (1,1)`, `P_fwd N_in = (0,1)`);
  * `other_side_of_prism` (the file's capstone): its first conjunct
    `∀ v, P_dual v = P_fwd (fano_map v)` fails at `I_in`, and its third conjunct fails at
    `(0,0,0)` (already `Refutations.map_unique_agreement_false`).
  The true content (`P_dual = P_fwd ∘ rotation`, the actual relation) is stated as
  `pDual_eq_pFwd_rot`.

  Tier: `decide` on `ℕ`-records; L1 or fewer (guards in `TDLean/Audit/SymbolsCover20.lean`).
-/
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Symbols.CoqCover20

/-! ## `FanoRayBundle.v` -/
namespace FanoRayBundle

/-- ORACLE (definition): 03-symbol-triangle/FanoRayBundle.v : Vec3 -/
structure Vec3 where
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  deriving DecidableEq, Repr

/-- ORACLE (definition): 03-symbol-triangle/FanoRayBundle.v : xb -/
def xb : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

def vecXor (u v : Vec3) : Vec3 := ⟨xb u.v1 v.v1, xb u.v2 v.v2, xb u.v3 v.v3⟩
def isZero (u : Vec3) : Bool := u.v1 == 0 && u.v2 == 0 && u.v3 == 0

def FP_I_in : Vec3 := ⟨1, 0, 0⟩
def FP_N_in : Vec3 := ⟨0, 1, 0⟩
def FP_F_in : Vec3 := ⟨0, 0, 1⟩
def FP_Map : Vec3 := ⟨1, 1, 1⟩
def FP_I_out : Vec3 := ⟨1, 1, 0⟩
def FP_N_out : Vec3 := ⟨0, 1, 1⟩
def FP_F_out : Vec3 := ⟨1, 0, 1⟩

def isFanoLine (a b c : Vec3) : Bool := isZero (vecXor (vecXor a b) c)

/-- ORACLE (definition): 03-symbol-triangle/FanoRayBundle.v : SquareCell -/
structure SquareCell where
  cx : ℕ
  cy : ℕ
  deriving DecidableEq, Repr

def SV_FF : SquareCell := ⟨0, 0⟩
def SV_IF : SquareCell := ⟨1, 0⟩
def SV_FN : SquareCell := ⟨0, 1⟩
def SV_IN : SquareCell := ⟨1, 1⟩

def projectToBase (p : Vec3) : SquareCell := ⟨p.v1, p.v2⟩
def sameCell (p q : Vec3) : Bool := p.v1 == q.v1 && p.v2 == q.v2

/-- ORACLE (definition): 03-symbol-triangle/FanoRayBundle.v : FanoRay -/
structure FanoRay where
  rp1 : Vec3
  rp2 : Vec3
  rp3 : Vec3
  ray_valid : isFanoLine rp1 rp2 rp3 = true

structure RayProjection where
  bp1 : SquareCell
  bp2 : SquareCell
  bp3 : SquareCell
  deriving DecidableEq, Repr

def projectRay (r : FanoRay) : RayProjection :=
  ⟨projectToBase r.rp1, projectToBase r.rp2, projectToBase r.rp3⟩

def mapBundleLine3 : FanoRay := ⟨FP_I_in, FP_N_out, FP_Map, by decide⟩
def mapBundleLine5 : FanoRay := ⟨FP_N_in, FP_F_out, FP_Map, by decide⟩
def mapBundleLine6 : FanoRay := ⟨FP_F_in, FP_I_out, FP_Map, by decide⟩
def iInBundleLine1 : FanoRay := ⟨FP_I_in, FP_N_in, FP_I_out, by decide⟩
def iInBundleLine2 : FanoRay := ⟨FP_I_in, FP_F_in, FP_F_out, by decide⟩
def line4Ray : FanoRay := ⟨FP_N_in, FP_F_in, FP_N_out, by decide⟩
def line7Ray : FanoRay := ⟨FP_I_out, FP_N_out, FP_F_out, by decide⟩

def avoidsFF (r : RayProjection) : Bool :=
  let notFF (c : SquareCell) := !(c.cx == 0 && c.cy == 0)
  notFF r.bp1 && notFF r.bp2 && notFF r.bp3

/-- The projections of the seven points and the three collisions.
  ORACLE: 03-symbol-triangle/FanoRayBundle.v : proj_I_in_is_IF proj_N_in_is_FN proj_F_in_is_FF proj_Map_is_IN proj_I_out_is_IN proj_N_out_is_FN proj_F_out_is_IF collision_I_in_F_out collision_N_in_N_out collision_Map_I_out F_in_has_no_collision fano_line_4_check fano_line_7_check -/
theorem projections_table :
    projectToBase FP_I_in = SV_IF ∧ projectToBase FP_N_in = SV_FN ∧
    projectToBase FP_F_in = SV_FF ∧ projectToBase FP_Map = SV_IN ∧
    projectToBase FP_I_out = SV_IN ∧ projectToBase FP_N_out = SV_FN ∧
    projectToBase FP_F_out = SV_IF ∧
    sameCell FP_I_in FP_F_out = true ∧ sameCell FP_N_in FP_N_out = true ∧
    sameCell FP_Map FP_I_out = true ∧
    (sameCell FP_F_in FP_I_in = false ∧ sameCell FP_F_in FP_N_in = false ∧
      sameCell FP_F_in FP_Map = false ∧ sameCell FP_F_in FP_I_out = false ∧
      sameCell FP_F_in FP_N_out = false ∧ sameCell FP_F_in FP_F_out = false) ∧
    isFanoLine FP_N_in FP_F_in FP_N_out = true ∧
    isFanoLine FP_I_out FP_N_out FP_F_out = true := by
  decide

/-- The projections of the five named rays, their collapses and which avoid the cell `FF`.
  ORACLE: 03-symbol-triangle/FanoRayBundle.v : map_line3_projects_to_IF_FN_IN map_line5_projects_to_FN_IF_IN map_line6_projects_to_FF_IN_IN map_lines_3_5_merge map_line6_collapses I_in_line1_projects I_in_line2_projects I_in_line2_collapses line4_collapses line4_projects line7_no_collapse line1_avoids_FF line7_avoids_FF line2_hits_FF line4_hits_FF line6_hits_FF map_bundle_covers_square map_bundle_hits_FF map_bundle_hits_IF map_bundle_hits_FN map_bundle_hits_IN -/
theorem rays_table :
    projectRay mapBundleLine3 = ⟨SV_IF, SV_FN, SV_IN⟩ ∧
    projectRay mapBundleLine5 = ⟨SV_FN, SV_IF, SV_IN⟩ ∧
    projectRay mapBundleLine6 = ⟨SV_FF, SV_IN, SV_IN⟩ ∧
    ((projectRay mapBundleLine3).bp1 = SV_IF ∧ (projectRay mapBundleLine3).bp2 = SV_FN ∧
      (projectRay mapBundleLine3).bp3 = SV_IN) ∧
    ((projectRay mapBundleLine5).bp1 = SV_FN ∧ (projectRay mapBundleLine5).bp2 = SV_IF ∧
      (projectRay mapBundleLine5).bp3 = SV_IN) ∧
    (projectRay mapBundleLine6).bp2 = (projectRay mapBundleLine6).bp3 ∧
    projectRay iInBundleLine1 = ⟨SV_IF, SV_FN, SV_IN⟩ ∧
    projectRay iInBundleLine2 = ⟨SV_IF, SV_FF, SV_IF⟩ ∧
    (projectRay iInBundleLine2).bp1 = (projectRay iInBundleLine2).bp3 ∧
    (projectRay line4Ray).bp1 = (projectRay line4Ray).bp3 ∧
    projectRay line4Ray = ⟨SV_FN, SV_FF, SV_FN⟩ ∧
    ((projectRay line7Ray).bp1 ≠ (projectRay line7Ray).bp2 ∧
      (projectRay line7Ray).bp2 ≠ (projectRay line7Ray).bp3 ∧
      (projectRay line7Ray).bp1 ≠ (projectRay line7Ray).bp3) ∧
    avoidsFF (projectRay iInBundleLine1) = true ∧ avoidsFF (projectRay line7Ray) = true ∧
    avoidsFF (projectRay iInBundleLine2) = false ∧ avoidsFF (projectRay line4Ray) = false ∧
    avoidsFF (projectRay mapBundleLine6) = false ∧
    (projectRay mapBundleLine6).bp1 = SV_FF ∧ (projectRay mapBundleLine3).bp1 = SV_IF ∧
    (projectRay mapBundleLine3).bp2 = SV_FN ∧ (projectRay mapBundleLine3).bp3 = SV_IN := by
  decide

/-- The capstone conjunction, re-checked.
  ORACLE: 03-symbol-triangle/FanoRayBundle.v : fano_ray_bundle_projection -/
theorem fano_ray_bundle_projection :
    isFanoLine FP_I_in FP_N_in FP_I_out = true ∧ isFanoLine FP_I_in FP_F_in FP_F_out = true ∧
    isFanoLine FP_I_in FP_N_out FP_Map = true ∧ isFanoLine FP_N_in FP_F_in FP_N_out = true ∧
    isFanoLine FP_N_in FP_F_out FP_Map = true ∧ isFanoLine FP_F_in FP_I_out FP_Map = true ∧
    isFanoLine FP_I_out FP_N_out FP_F_out = true ∧
    sameCell FP_I_in FP_F_out = true ∧ sameCell FP_N_in FP_N_out = true ∧
    sameCell FP_Map FP_I_out = true ∧
    projectToBase FP_Map = SV_IN ∧ projectToBase FP_F_in = SV_FF ∧
    projectRay mapBundleLine3 = ⟨SV_IF, SV_FN, SV_IN⟩ ∧
    projectRay mapBundleLine5 = ⟨SV_FN, SV_IF, SV_IN⟩ ∧
    projectRay mapBundleLine6 = ⟨SV_FF, SV_IN, SV_IN⟩ ∧
    avoidsFF (projectRay iInBundleLine2) = false ∧ avoidsFF (projectRay line4Ray) = false ∧
    avoidsFF (projectRay mapBundleLine6) = false ∧
    avoidsFF (projectRay iInBundleLine1) = true ∧ avoidsFF (projectRay line7Ray) = true := by
  decide

end FanoRayBundle

/-! ## `DualPrism.v` -/
namespace DualPrism

/-- ORACLE (definition): 03-symbol-triangle/DualPrism.v : Vec3 -/
structure Vec3 where
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  deriving DecidableEq, Repr

/-- ORACLE (definition): 03-symbol-triangle/DualPrism.v : Vec2 -/
structure Vec2 where
  s1 : ℕ
  s2 : ℕ
  deriving DecidableEq, Repr

def P_fwd (v : Vec3) : Vec2 := ⟨v.b1, v.b2⟩
def P_dual (v : Vec3) : Vec2 := ⟨v.b2, v.b3⟩
def P_mid (v : Vec3) : Vec2 := ⟨v.b1, v.b3⟩

def ZERO : Vec2 := ⟨0, 0⟩
def REAL : Vec2 := ⟨1, 0⟩
def IMAG : Vec2 := ⟨0, 1⟩
def DIAG : Vec2 := ⟨1, 1⟩

def FP_I_in : Vec3 := ⟨1, 0, 0⟩
def FP_N_in : Vec3 := ⟨0, 1, 0⟩
def FP_F_in : Vec3 := ⟨0, 0, 1⟩
def FP_Map : Vec3 := ⟨1, 1, 1⟩
def FP_I_out : Vec3 := ⟨1, 1, 0⟩
def FP_N_out : Vec3 := ⟨0, 1, 1⟩
def FP_F_out : Vec3 := ⟨1, 0, 1⟩

def xb : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

/-- ORACLE (definition): 03-symbol-triangle/DualPrism.v : fano_map, verbatim. -/
def fanoMap (v : Vec3) : Vec3 :=
  ⟨xb v.b1 (match v.b2, v.b3 with | 0, 1 => 1 | _, _ => 0),
   xb v.b2 (match v.b1, v.b3 with | 1, 0 => 1 | _, _ => 0),
   xb v.b3 (match v.b1, v.b2 with | 0, 1 => 1 | _, _ => 0)⟩

def v2eqb (u v : Vec2) : Bool := u.s1 == v.s1 && u.s2 == v.s2
def agrees (v : Vec3) : Bool := v2eqb (P_fwd v) (P_dual v)

def dualZeroBand : List Vec3 := [FP_I_in]
def dualRealBand : List Vec3 := [FP_N_in, FP_I_out]
def dualImagBand : List Vec3 := [FP_F_in, FP_F_out]
def dualDiagBand : List Vec3 := [FP_Map, FP_N_out]

def isDoublyLive (v : Vec3) : Bool := !v2eqb (P_fwd v) ZERO && !v2eqb (P_dual v) ZERO
def allFano : List Vec3 := [FP_I_in, FP_N_in, FP_F_in, FP_Map, FP_I_out, FP_N_out, FP_F_out]
def doublyLivePoints : List Vec3 := allFano.filter isDoublyLive
def isDoublyDiag (v : Vec3) : Bool := v2eqb (P_fwd v) DIAG && v2eqb (P_dual v) DIAG
def doublyDiagPoints : List Vec3 := allFano.filter isDoublyDiag
def isTriplyDiag (v : Vec3) : Bool :=
  v2eqb (P_fwd v) DIAG && v2eqb (P_dual v) DIAG && v2eqb (P_mid v) DIAG
def triplyDiagPoints : List Vec3 := allFano.filter isTriplyDiag
def isTriplyLiveBase (v : Vec3) : Bool :=
  !v2eqb (P_fwd v) ZERO && !v2eqb (P_dual v) ZERO && !v2eqb (P_mid v) ZERO
def triplyLiveBase : ℕ := (allFano.filter isTriplyLiveBase).length

/-- The three projections and `fano_map` on the seven points.
  ORACLE: 03-symbol-triangle/DualPrism.v : fwd_I_in fwd_N_in fwd_F_in fwd_Map fwd_I_out fwd_N_out fwd_F_out dual_I_in dual_N_in dual_F_in dual_Map dual_I_out dual_N_out dual_F_out map_I_in map_N_in map_F_in map_Map map_I_out map_N_out map_F_out mid_I_in mid_N_in mid_F_in mid_Map mid_I_out mid_N_out mid_F_out -/
theorem projection_table :
    (P_fwd FP_I_in = REAL ∧ P_fwd FP_N_in = IMAG ∧ P_fwd FP_F_in = ZERO ∧ P_fwd FP_Map = DIAG ∧
      P_fwd FP_I_out = DIAG ∧ P_fwd FP_N_out = IMAG ∧ P_fwd FP_F_out = REAL) ∧
    (P_dual FP_I_in = ZERO ∧ P_dual FP_N_in = REAL ∧ P_dual FP_F_in = IMAG ∧
      P_dual FP_Map = DIAG ∧ P_dual FP_I_out = REAL ∧ P_dual FP_N_out = DIAG ∧
      P_dual FP_F_out = IMAG) ∧
    (fanoMap FP_I_in = FP_I_out ∧ fanoMap FP_N_in = FP_N_out ∧ fanoMap FP_F_in = FP_F_out ∧
      fanoMap FP_Map = FP_Map ∧ fanoMap FP_I_out = FP_I_in ∧ fanoMap FP_N_out = FP_N_in ∧
      fanoMap FP_F_out = FP_F_in) ∧
    (P_mid FP_I_in = REAL ∧ P_mid FP_N_in = ZERO ∧ P_mid FP_F_in = IMAG ∧ P_mid FP_Map = DIAG ∧
      P_mid FP_I_out = REAL ∧ P_mid FP_N_out = IMAG ∧ P_mid FP_F_out = DIAG) := by
  decide

/-- Agreement, bands, live and diagonal counts, and the literal power table.
  ORACLE: 03-symbol-triangle/DualPrism.v : map_agrees_with_itself no_other_agrees dual_bands_correct dual_band_total five_doubly_live doubly_live_are F_in_not_doubly_live I_in_not_doubly_live one_doubly_diag doubly_diag_is_Map three_absorptions domain_triangle_absorbed map_is_triply_diag triply_diag_is_Map_only triply_live_base_is_4 three_prism_equations -/
theorem bands_table :
    agrees FP_Map = true ∧
    (agrees FP_I_in = false ∧ agrees FP_N_in = false ∧ agrees FP_F_in = false ∧
      agrees FP_I_out = false ∧ agrees FP_N_out = false ∧ agrees FP_F_out = false) ∧
    ((∀ p ∈ dualZeroBand, P_dual p = ZERO) ∧ (∀ p ∈ dualRealBand, P_dual p = REAL) ∧
      (∀ p ∈ dualImagBand, P_dual p = IMAG) ∧ (∀ p ∈ dualDiagBand, P_dual p = DIAG)) ∧
    dualZeroBand.length + dualRealBand.length + dualImagBand.length + dualDiagBand.length = 7 ∧
    doublyLivePoints.length = 5 ∧
    doublyLivePoints = [FP_N_in, FP_Map, FP_I_out, FP_N_out, FP_F_out] ∧
    isDoublyLive FP_F_in = false ∧ isDoublyLive FP_I_in = false ∧
    doublyDiagPoints.length = 1 ∧ doublyDiagPoints = [FP_Map] ∧
    (P_fwd FP_F_in = ZERO ∧ P_dual FP_I_in = ZERO ∧ P_mid FP_N_in = ZERO) ∧
    triplyDiagPoints.length = 1 ∧ triplyDiagPoints = [FP_Map] ∧ triplyLiveBase = 4 ∧
    (7 ^ 1 = 7 ∧ 6 ^ 1 = 6 ∧ 7 ^ 1 - 6 ^ 1 = 1 ∧ 7 ^ 2 = 49 ∧ 6 ^ 2 = 36 ∧ 5 ^ 2 = 25 ∧
      7 ^ 3 = 343 ∧ 6 ^ 3 = 216 ∧ 5 ^ 3 = 125 ∧ 4 ^ 3 = 64 ∧ 1 ^ 100 = 1) := by
  decide

/-- `DualPrism.v:198` (Admitted) is false: `F_out = (1,0,1)` has `b1 = b3` but is not fixed.
  ORACLE: 03-symbol-triangle/DualPrism.v : map_fixed_only_Map -/
theorem map_fixed_only_Map_false :
    ¬ ∀ v : Vec3, fanoMap v = v ↔ v.b1 = v.b3 ∧ v.b2 = v.b2 := fun h => by
  have := (h FP_F_out).2 ⟨rfl, rfl⟩
  exact absurd this (by decide)

/-- `DualPrism.v:207` (Admitted) is false at `N_in`.
  ORACLE: 03-symbol-triangle/DualPrism.v : dual_reads_codomain -/
theorem dual_reads_codomain_false : P_dual (fanoMap FP_N_in) ≠ P_fwd FP_N_in := by decide

/-- `DualPrism.v:540 other_side_of_prism` (Admitted capstone) is false: its first conjunct
  fails at `I_in` (and its third at `(0,0,0)`).
  ORACLE: 03-symbol-triangle/DualPrism.v : other_side_of_prism -/
theorem other_side_of_prism_false :
    ¬ ((∀ v : Vec3, P_dual v = P_fwd (fanoMap v)) ∧
      (∀ v : Vec3, agrees v = true → v.b1 = 1 ∧ v.b2 = 1 ∧ v.b3 = 1)) := fun h => by
  have := h.1 FP_I_in
  exact absurd this (by decide)

/-- What is true: `P_dual` is `P_fwd` after the cyclic rotation `(b1,b2,b3) ↦ (b2,b3,b1)`. -/
theorem pDual_eq_pFwd_rot (v : Vec3) : P_dual v = P_fwd ⟨v.b2, v.b3, v.b1⟩ := rfl

end DualPrism

end TDLean.Symbols.CoqCover20
