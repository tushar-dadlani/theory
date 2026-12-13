/-
  TDLean.Geometry.CoqCover4 -- the unnamed results of
  `geometry-metric/triadic_euclidean_geometry.v` (phase 2 of the Coq migration).

  The file's "reals" are a `Parameter R` with `Rplus`, `Rmult`, `Ropp` and six axioms
  (commutativity, an order, `0 ≤ x·x`). A "triadic real" is `I r`, `N r` or `F`; any sum or
  product mixing `I` and `N` phases is `F`, and the squared distance of two points is computed
  in this arithmetic. So the distance between points of different phases is `F`, the
  "Ω-circle" (centre `F`, radius `F`) contains every point, and "inter-plane angles" are the
  literal pair `(0, 90)`. None of this is Euclidean geometry.

  Ported here over an arbitrary carrier `R` with arbitrary operations (`ROps`): every
  unnamed statement except `tdist_sym` holds with no axioms at all.

  **`tdist_sym` (Admitted in Rocq) is independent of the file's axioms**: in the model
  `R := ℤ`, `Rle := ≤`, `Ropp := fun _ => 0` (which satisfies all six axioms)
  `tdist_sq p q = (q.x)² + (q.y)²` is not symmetric (`tdist_sym_independent`). It holds for
  every commutative ring with the intended operations (`tdist_sym`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.Ring

namespace TDLean.Geometry.CoqCover4

/-- The `Parameter`s `Rplus`, `Rmult`, `Ropp` of the file, as data. -/
structure ROps (R : Type) where
  plus : R → R → R
  mult : R → R → R
  opp : R → R

inductive TVal | I | N | F deriving DecidableEq

/-- `triadic_euclidean_geometry.v : TReal`. -/
inductive TReal (R : Type) | i (r : R) | n (r : R) | f

namespace TReal
variable {R : Type} (O : ROps R)

def phase : TReal R → TVal | .i _ => .I | .n _ => .N | .f => .F

def add : TReal R → TReal R → TReal R
  | .f, _ => .f
  | _, .f => .f
  | .i a, .i b => .i (O.plus a b)
  | .n a, .n b => .n (O.plus a b)
  | .i _, .n _ => .f
  | .n _, .i _ => .f

def mul : TReal R → TReal R → TReal R
  | .f, _ => .f
  | _, .f => .f
  | .i a, .i b => .i (O.mult a b)
  | .n a, .n b => .i (O.mult a b)
  | .i a, .n b => .n (O.mult a b)
  | .n a, .i b => .n (O.mult a b)

def opp : TReal R → TReal R | .i r => .i (O.opp r) | .n r => .n (O.opp r) | .f => .f

def sub (x y : TReal R) : TReal R := add O x (opp O y)
end TReal

open TReal

structure TPoint (R : Type) where
  px : TReal R
  py : TReal R

inductive PointSpecies | classical | mirror | crossPhase | omega deriving DecidableEq

variable {R : Type} (O : ROps R)

def pointSpecies (p : TPoint R) : PointSpecies :=
  match p.px, p.py with
  | .f, _ => .omega
  | _, .f => .omega
  | .i _, .i _ => .classical
  | .n _, .n _ => .mirror
  | _, _ => .crossPhase

def omegaPoint : TPoint R := ⟨.f, .f⟩
def origin (r0 : R) : TPoint R := ⟨.i r0, .i r0⟩
def mirrorOrigin (r0 : R) : TPoint R := ⟨.n r0, .n r0⟩

/-- `triadic_euclidean_geometry.v : tdist_sq`. -/
def tdistSq (p q : TPoint R) : TReal R :=
  add O (mul O (sub O q.px p.px) (sub O q.px p.px)) (mul O (sub O q.py p.py) (sub O q.py p.py))

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : classical_dist_i_phase -/
theorem classical_dist_i_phase (p q : TPoint R) (hp : pointSpecies p = .classical)
    (hq : pointSpecies q = .classical) : (tdistSq O p q).phase = .I := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> obtain ⟨c | c | _, d | d | _⟩ := q <;>
    first | rfl | (cases hp; done) | (cases hq; done)

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : mirror_dist_i_phase -/
theorem mirror_dist_i_phase (p q : TPoint R) (hp : pointSpecies p = .mirror)
    (hq : pointSpecies q = .mirror) : (tdistSq O p q).phase = .I := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> obtain ⟨c | c | _, d | d | _⟩ := q <;>
    first | rfl | (cases hp; done) | (cases hq; done)

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : cross_phase_dist_omega -/
theorem cross_phase_dist_omega (a b c d : R) :
    tdistSq O ⟨.i a, .i b⟩ ⟨.n c, .n d⟩ = .f := rfl

/-- `tdist_sym` with the intended operations of a commutative ring.
  ORACLE: geometry-metric/triadic_euclidean_geometry.v : tdist_sym -/
theorem tdist_sym {S : Type} [CommRing S] (p q : TPoint S) :
    tdistSq ⟨(· + ·), (· * ·), (- ·)⟩ p q = tdistSq ⟨(· + ·), (· * ·), (- ·)⟩ q p := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> obtain ⟨c | c | _, d | d | _⟩ := q <;>
    simp [tdistSq, sub, add, mul, opp] <;> ring

/-- The Admitted `tdist_sym` does not follow from the file's axioms: `R := ℤ` with
  `Ropp := fun _ => 0` satisfies them all, and there the squared distance is not symmetric. -/
theorem tdist_sym_independent :
    tdistSq (⟨(· + ·), (· * ·), fun _ => 0⟩ : ROps ℤ) ⟨.i 0, .i 0⟩ ⟨.i 1, .i 0⟩ ≠
      tdistSq ⟨(· + ·), (· * ·), fun _ => 0⟩ ⟨.i 1, .i 0⟩ ⟨.i 0, .i 0⟩ := by
  intro h; injection h with h'; revert h'; decide

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : dist_to_omega -/
theorem dist_to_omega (p : TPoint R) : tdistSq O p omegaPoint = .f := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> rfl

inductive LineSpecies | iLine | nLine | omegaLine | crossLine deriving DecidableEq

structure TLine (R : Type) where
  lpoint : TPoint R
  ldir : TPoint R
  lspec : LineSpecies

def onLine (ln : TLine R) (p : TPoint R) : Prop :=
  match ln.lspec with
  | .omegaLine => True
  | _ => ∃ t : TReal R, p.px = add O ln.lpoint.px (mul O t ln.ldir.px) ∧
      p.py = add O ln.lpoint.py (mul O t ln.ldir.py)

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : omega_on_every_omega_line -/
theorem omega_on_every_omega_line (ln : TLine R) (h : ln.lspec = .omegaLine) :
    onLine O ln omegaPoint := by
  unfold onLine; rw [h]; trivial

def dualAngle : ℕ × ℕ := (0, 90)

def interPlaneAngle (l1 l2 : TLine R) : ℕ × ℕ :=
  match l1.lspec, l2.lspec with
  | .iLine, .iLine => (0, 0)
  | .nLine, .nLine => (0, 0)
  | _, _ => dualAngle

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : cross_plane_angle_dual -/
theorem cross_plane_angle_dual (l1 l2 : TLine R) (h1 : l1.lspec = .iLine)
    (h2 : l2.lspec = .nLine) : interPlaneAngle l1 l2 = dualAngle := by
  unfold interPlaneAngle; rw [h1, h2]

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : dual_angle_flat dual_angle_ortho dual_angle_both -/
theorem dual_angle_both : dualAngle.1 = 0 ∧ dualAngle.2 = 90 := ⟨rfl, rfl⟩

def parallel (one : R) (l1 l2 : TLine R) : Prop :=
  match l1.lspec, l2.lspec with
  | .iLine, .iLine => ∃ k, mul O l1.ldir.px (.i one) = mul O k l2.ldir.px
  | .nLine, .nLine => ∃ k, mul O l1.ldir.px (.i one) = mul O k l2.ldir.px
  | _, _ => False

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : cross_plane_never_parallel -/
theorem cross_plane_never_parallel (one : R) (l1 l2 : TLine R) (h1 : l1.lspec = .iLine)
    (h2 : l2.lspec = .nLine) : ¬ parallel O one l1 l2 := by
  unfold parallel; rw [h1, h2]; exact id

structure TTriangle (R : Type) where
  v1 : TPoint R
  v2 : TPoint R
  v3 : TPoint R

inductive TriSpecies | iTriangle | nTriangle | omegaTriangle | dualTriangle deriving DecidableEq

def triSpecies (t : TTriangle R) : TriSpecies :=
  match pointSpecies t.v1, pointSpecies t.v2, pointSpecies t.v3 with
  | .omega, _, _ => .omegaTriangle
  | _, .omega, _ => .omegaTriangle
  | _, _, .omega => .omegaTriangle
  | .classical, .classical, .classical => .iTriangle
  | .mirror, .mirror, .mirror => .nTriangle
  | _, _, _ => .dualTriangle

def fundamentalTriangle (r0 : R) : TTriangle R := ⟨⟨.i r0, .i r0⟩, ⟨.n r0, .n r0⟩, omegaPoint⟩

/-- Despite its name, the statement is that the triangle is an *Ω*-triangle.
  ORACLE: geometry-metric/triadic_euclidean_geometry.v : fundamental_tri_is_dual -/
theorem fundamental_tri_is_dual (r0 : R) : triSpecies (fundamentalTriangle r0) = .omegaTriangle :=
  rfl

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : fundamental_tri_omega_sides -/
theorem fundamental_tri_omega_sides (r0 : R) :
    tdistSq O (fundamentalTriangle r0).v1 (fundamentalTriangle r0).v2 = .f ∧
    tdistSq O (fundamentalTriangle r0).v1 (fundamentalTriangle r0).v3 = .f ∧
    tdistSq O (fundamentalTriangle r0).v2 (fundamentalTriangle r0).v3 = .f := ⟨rfl, rfl, rfl⟩

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : E4_all_interplane_angles_equal -/
theorem E4_all_interplane_angles_equal (l1 l2 l3 l4 : TLine R) (h1 : l1.lspec = .iLine)
    (h2 : l2.lspec = .nLine) (h3 : l3.lspec = .iLine) (h4 : l4.lspec = .nLine) :
    interPlaneAngle l1 l2 = interPlaneAngle l3 l4 := by
  rw [cross_plane_angle_dual l1 l2 h1 h2, cross_plane_angle_dual l3 l4 h3 h4]

structure TCircle (R : Type) where
  center : TPoint R
  radius : TReal R

def onCircle (c : TCircle R) (p : TPoint R) : Prop :=
  tdistSq O p c.center = mul O c.radius c.radius

def omegaCircle : TCircle R := ⟨omegaPoint, .f⟩

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : omega_circle_universal -/
theorem omega_circle_universal (p : TPoint R) (h : tdistSq O p omegaPoint = .f) :
    onCircle O omegaCircle p := h

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : all_points_on_omega_circle -/
theorem all_points_on_omega_circle (p : TPoint R) : onCircle O omegaCircle p := dist_to_omega O p

def phaseFlip (p : TPoint R) : TPoint R :=
  match p.px, p.py with
  | .i a, .i b => ⟨.n a, .n b⟩
  | .n a, .n b => ⟨.i a, .i b⟩
  | _, _ => omegaPoint

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : phase_flip_involutive -/
theorem phase_flip_involutive (p : TPoint R)
    (h : pointSpecies p = .classical ∨ pointSpecies p = .mirror) : phaseFlip (phaseFlip p) = p := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> first | rfl | (rcases h with h | h <;> cases h <;> done)

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : phase_flip_preserves_dist -/
theorem phase_flip_preserves_dist (p q : TPoint R) (hp : pointSpecies p = .classical)
    (hq : pointSpecies q = .classical) : tdistSq O (phaseFlip p) (phaseFlip q) = tdistSq O p q := by
  obtain ⟨a | a | _, b | b | _⟩ := p <;> obtain ⟨c | c | _, d | d | _⟩ := q <;>
    first | rfl | (cases hp; done) | (cases hq; done)

/-- ORACLE: geometry-metric/triadic_euclidean_geometry.v : origins_phi_congruent -/
theorem origins_phi_congruent (r0 : R) :
    phaseFlip (origin r0) = mirrorOrigin r0 ∨ phaseFlip (mirrorOrigin r0) = origin r0 :=
  Or.inl rfl

end TDLean.Geometry.CoqCover4
