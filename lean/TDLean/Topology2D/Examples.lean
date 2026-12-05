/-
  TDLean.Topology2D.Examples -- sanity checks, all by `decide +kernel` (no `native_decide`).

  * `∂Δ³`, the octahedron and the icosahedron are closed connected surfaces with `χ = 2`, hence
    (by `sphere_of_chi`) bistellar-equivalent to `∂Δ³`;
  * the 7-vertex (Möbius–Császár) torus is a closed connected surface with `χ = 0`, hence
    `H₁(T; F₂) ≠ 0` (by `chi_of_acyc`).
-/
import TDLean.Topology2D.Check

namespace TDLean.Topology2D

/-- The octahedron: one vertex from each antipodal pair `{0,1}, {2,3}, {4,5}`. -/
def octa : List Face :=
  [mk 0 2 4, mk 0 2 5, mk 0 3 4, mk 0 3 5, mk 1 2 4, mk 1 2 5, mk 1 3 4, mk 1 3 5]

/-- The icosahedron: apex `0`, upper ring `1..5`, lower ring `6..10`, bottom `11`. -/
def icosa : List Face :=
  [mk 0 1 2, mk 1 2 6, mk 2 6 7, mk 11 6 7, mk 0 2 3, mk 2 3 7, mk 3 7 8, mk 11 7 8,
   mk 0 3 4, mk 3 4 8, mk 4 8 9, mk 11 8 9, mk 0 4 5, mk 4 5 9, mk 5 9 10, mk 11 9 10,
   mk 0 5 1, mk 5 1 10, mk 1 10 6, mk 11 10 6]

/-- The 7-vertex torus: triangles `{i, i+1, i+3}` and `{i, i+2, i+3}` mod 7. -/
def torus7 : List Face :=
  [mk 0 1 3, mk 1 2 4, mk 2 3 5, mk 3 4 6, mk 4 5 0, mk 5 6 1, mk 6 0 2,
   mk 0 2 3, mk 1 3 4, mk 2 4 5, mk 3 5 6, mk 4 6 0, mk 5 0 1, mk 6 1 2]

theorem tet0_surf : surfB tet0 = true := by decide +kernel
theorem tet0_chi : chi tet0 = 2 := by decide +kernel

theorem octa_surf : surfB octa = true := by decide +kernel
theorem octa_chi : chi octa = 2 := by decide +kernel

theorem icosa_surf : surfB icosa = true := by decide +kernel
theorem icosa_chi : chi icosa = 2 := by decide +kernel

theorem torus7_surf : surfB torus7 = true := by decide +kernel
theorem torus7_chi : chi torus7 = 0 := by decide +kernel

theorem octa_closed : Closed octa ∧ Conn octa := surfB_sound octa_surf
theorem icosa_closed : Closed icosa ∧ Conn icosa := surfB_sound icosa_surf
theorem torus7_closed : Closed torus7 ∧ Conn torus7 := surfB_sound torus7_surf

/-- The octahedron is bistellar-equivalent to `∂Δ³`. -/
theorem octa_sphere : PEquiv octa tet0 :=
  sphere_of_chi octa_closed.1 octa_closed.2 octa_chi

/-- The icosahedron is bistellar-equivalent to `∂Δ³`. -/
theorem icosa_sphere : PEquiv icosa tet0 :=
  sphere_of_chi icosa_closed.1 icosa_closed.2 icosa_chi

/-- The 7-vertex torus has nonzero `H₁(F₂)` (since `χ = 0 ≠ 2`). -/
theorem torus7_not_acyc : ¬ Acyc torus7 := fun h => by
  have := chi_of_acyc torus7_closed.1 torus7_closed.2 h
  rw [torus7_chi] at this
  exact absurd this (by decide)

end TDLean.Topology2D
