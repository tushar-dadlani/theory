/-
  TDLean.Symbols.Square -- step 4 of the ladder: what four symbols honestly are.

  `04-symbol-square/` was not ported in wave 1. Its content, once the numerology and the false
  Admitted lemmas (`Symbols/Refutations.lean`) are set aside:

  * `set4sym.v`: `Sym4` has no operation; the algebra is on the four cells `{0,1}²` with
    `cell_xor` -- the Klein four-group `(ℤ/2)²`, **not** `ℤ/4` (`cells_not_zmod4`). The
    "axis-swap = multiplication by `i`" of the prose holds only mod 2 (`rot_eq_swap_mod_two`): the
    four cells are `ℤ[i]/(2)`, and `2 = -i(1+i)²` ramifies (`two_eq_neg_I_mul_sq`). The swap's
    fixed points are the diagonal (`Refutations.swap_fixed_iff_diag`).
  * `DegenerateFace.v`, `HalfRayCone.v`, `InfinityThroughApex.v`: the "square base" of the Fano
    "pyramid" is the affine plane `AG(2,2)` = PG(2,2) minus a line. The four Fano points with
    last coordinate `1` project bijectively onto the cells (`affine_part_bijective`), the three
    with last coordinate `0` form a line, the line at infinity (`line_at_infinity`), and the
    projection's fibres over the cells have sizes `1, 2, 2, 2` -- exactly the "standing wave"
    literals `HalfRayCone.v:200-209` and `set4sym.v:288` write down without deriving them
    (`prism_fiber_card`).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Group.Equiv.Defs
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Symbols.Square

/-- ORACLE: 04-symbol-square/set4sym.v : Cell -- the four cells, as `(ℤ/2)²`. -/
abbrev Cell := ZMod 2 × ZMod 2

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists


/-- ORACLE: 04-symbol-square/set4sym.v : cell_xor -- every cell is its own inverse (exponent 2). -/
theorem cell_add_self (x : Cell) : x + x = 0 := by revert x; decide

/-- The cells are the Klein four-group, not the cyclic group `ℤ/4`.
  ORACLE: 04-symbol-square/set4sym.v : set4_rotation_period_2 -/
theorem cells_not_zmod4 : IsEmpty (ZMod 4 ≃+ Cell) := ⟨fun e => by
  have h : e 2 = 0 := by
    rw [show (2 : ZMod 4) = 1 + 1 from rfl, map_add, cell_add_self]
  exact absurd (e.injective (h.trans (map_zero e).symm)) (by decide)⟩

/-- Rotation by `i`, `(a, b) ↦ (-b, a)`, is the swap mod 2: the prose's "axis-swap =
  multiplication by `i`" (`set4sym.v:141, :368`) holds in `ℤ[i]/(2)` only.
  ORACLE: 04-symbol-square/set4sym.v : set4_swap_involution -/
theorem rot_eq_swap_mod_two (p : Cell) : (-p.2, p.1) = p.swap := by revert p; decide

end

/-- `2 = -i (1 + i)²` in `ℤ[i]`: `2` ramifies, which is why `ℤ[i]/(2)` has the nilpotent
  `1 + i` (the cell `DIAG`). ORACLE: 04-symbol-square/set4sym.v : set4_rotation_period_2 -/
theorem two_eq_neg_I_mul_sq :
    (2 : GaussianInt) = -⟨0, 1⟩ * (1 + ⟨0, 1⟩) ^ 2 := by
  ext <;> simp [sq] <;> norm_num

/-! ## The Fano plane minus a line -/

/-- Points of PG(2,2): nonzero vectors of `𝔽₂³` (same encoding as `Fano.toVec`). -/
abbrev V3 := ZMod 2 × ZMod 2 × ZMod 2

/-- ORACLE: 04-symbol-square/InfinityThroughApex.v : P_fwd -- the forward projection. -/
def proj (v : V3) : Cell := (v.1, v.2.1)

/-- The four points with last coordinate `1` map bijectively onto the cells.
  ORACLE: 04-symbol-square/DegenerateFace.v : degenerate_face_unique -/
theorem affine_part_bijective :
    Function.Bijective fun v : {v : V3 // v.2.2 = 1} => proj v.1 := by
  constructor
  · rintro ⟨⟨a, b, c⟩, hc⟩ ⟨⟨a', b', c'⟩, hc'⟩ h
    simp only [proj, Prod.mk.injEq] at h hc hc'
    obtain ⟨rfl, rfl⟩ := h
    subst hc hc'
    rfl
  · rintro ⟨a, b⟩; exact ⟨⟨(a, b, 1), rfl⟩, rfl⟩

/-- The three points with last coordinate `0` are a Fano line (their sum is `0`): the line at
  infinity. ORACLE: 03-symbol-triangle/FanoRayBundle.v : fano_line_1 -/
theorem line_at_infinity :
    ((1, 0, 0) : V3) + (0, 1, 0) + (1, 1, 0) = 0 := by decide

/-- The projection's fibres over the cells, restricted to the seven Fano points, have sizes
  `1, 2, 2, 2` (`HalfRayCone.v:200-209` writes them as literals).
  ORACLE: 04-symbol-square/set4sym.v : set4_standing_wave -/
theorem prism_fiber_card (c : Cell) :
    (Finset.univ.filter fun v : V3 => v ≠ 0 ∧ proj v = c).card = if c = 0 then 1 else 2 := by
  revert c; decide

end TDLean.Symbols.Square
