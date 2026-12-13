/-
  TDLean.Symbols.CoqCover21 -- the unnamed results of `03-symbol-triangle/PrismFocus.v`.

  Six projections `ℕ³ → ℕ²` (three coordinate pairs `P12, P23, P13`, and three "twisted" ones
  whose first coordinate is the XOR of all three bits) applied to the seven Fano points.
  Every closed fact is a table lookup, re-checked by `decide` (verdict TABLE).

  The "spectral" part is honest arithmetic but circular: `live_kN k n` is *defined* as
  `(7 - k)ⁿ` (`LEDGER`/`wave_synthesis_ladder.md`: "results circular"), so
  `map_signal_constant` is `1ⁿ = 1` and `live_decays` is `(7 - k)ⁿ < 7ⁿ` for `k, n ≥ 1`.
  Both are ported (verdict PORTED, `pow_facts`). Nothing ties `live_kN` to the staircase
  `7, 6, …, 1` of filtered point counts, which is a separate table.

  Tier: L1 or fewer (guards in `TDLean/Audit/SymbolsCover21.lean`).
-/
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Symbols.CoqCover21

/-- ORACLE (definition): 03-symbol-triangle/PrismFocus.v : Vec3 -/
structure Vec3 where
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  deriving DecidableEq, Repr

/-- ORACLE (definition): 03-symbol-triangle/PrismFocus.v : Vec2 -/
structure Vec2 where
  s1 : ℕ
  s2 : ℕ
  deriving DecidableEq, Repr

def xb : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

def FP_I_in : Vec3 := ⟨1, 0, 0⟩
def FP_N_in : Vec3 := ⟨0, 1, 0⟩
def FP_F_in : Vec3 := ⟨0, 0, 1⟩
def FP_Map : Vec3 := ⟨1, 1, 1⟩
def FP_I_out : Vec3 := ⟨1, 1, 0⟩
def FP_N_out : Vec3 := ⟨0, 1, 1⟩
def FP_F_out : Vec3 := ⟨1, 0, 1⟩
def allFano : List Vec3 := [FP_I_in, FP_N_in, FP_F_in, FP_Map, FP_I_out, FP_N_out, FP_F_out]

def ZERO : Vec2 := ⟨0, 0⟩
def REAL : Vec2 := ⟨1, 0⟩
def IMAG : Vec2 := ⟨0, 1⟩
def DIAG : Vec2 := ⟨1, 1⟩
def v2eqb (u v : Vec2) : Bool := u.s1 == v.s1 && u.s2 == v.s2

def P12 (v : Vec3) : Vec2 := ⟨v.b1, v.b2⟩
def P23 (v : Vec3) : Vec2 := ⟨v.b2, v.b3⟩
def P13 (v : Vec3) : Vec2 := ⟨v.b1, v.b3⟩
def P12x (v : Vec3) : Vec2 := ⟨xb (xb v.b1 v.b2) v.b3, v.b3⟩
def P23x (v : Vec3) : Vec2 := ⟨xb (xb v.b1 v.b2) v.b3, v.b1⟩
def P13x (v : Vec3) : Vec2 := ⟨xb (xb v.b1 v.b2) v.b3, v.b2⟩

def survP12 (v : Vec3) : Bool := !v2eqb (P12 v) ZERO
def survP23 (v : Vec3) : Bool := !v2eqb (P23 v) ZERO
def survP13 (v : Vec3) : Bool := !v2eqb (P13 v) ZERO
def survP12x (v : Vec3) : Bool := !v2eqb (P12x v) ZERO
def survP23x (v : Vec3) : Bool := !v2eqb (P23x v) ZERO
def survP13x (v : Vec3) : Bool := !v2eqb (P13x v) ZERO
def survivesAll6 (v : Vec3) : Bool :=
  survP12 v && survP23 v && survP13 v && survP12x v && survP23x v && survP13x v
def focalPoints : List Vec3 := allFano.filter survivesAll6
def diagOnAll6 (v : Vec3) : Bool :=
  v2eqb (P12 v) DIAG && v2eqb (P23 v) DIAG && v2eqb (P13 v) DIAG &&
    v2eqb (P12x v) DIAG && v2eqb (P23x v) DIAG && v2eqb (P13x v) DIAG
def alwaysDiagPoints : List Vec3 := allFano.filter diagOnAll6

def ptsK1 : List Vec3 := allFano.filter survP12
def ptsK2 : List Vec3 := ptsK1.filter survP23
def ptsK3 : List Vec3 := ptsK2.filter survP13
def ptsK4 : List Vec3 := ptsK3.filter survP12x
def ptsK5 : List Vec3 := ptsK4.filter survP23x

def afterDomainPrisms : List Vec3 := allFano.filter fun v => survP12 v && survP23 v && survP13 v
def afterCodomainPrisms : List Vec3 :=
  allFano.filter fun v => survP12x v && survP23x v && survP13x v

/-- ORACLE (definition): 03-symbol-triangle/PrismFocus.v : live_kN, total_N, focal_N -/
def liveKN (k n : ℕ) : ℕ := (7 - k) ^ n
def totalN (n : ℕ) : ℕ := 7 ^ n
def focalN (n : ℕ) : ℕ := 1 ^ n

/-- Absorptions and survivals under the six projections, the focal point, the staircase.
  ORACLE: 03-symbol-triangle/PrismFocus.v : P12_absorbs_Fin P23_absorbs_Iin P13_absorbs_Nin P12x_absorbs_Iout P23x_absorbs_Nout P13x_absorbs_Fout Map_survives_P12 Map_survives_P23 Map_survives_P13 Map_survives_P12x Map_survives_P23x Map_survives_P13x map_is_focal only_map_is_focal focal_count_is_one I_in_absorbed N_in_absorbed F_in_absorbed I_out_absorbed N_out_absorbed F_out_absorbed map_always_diag only_map_always_diag live_at_0 live_at_1 live_at_2 live_at_3 live_at_4 live_at_5 live_at_6 staircase -/
theorem projection_table :
    P12 FP_F_in = ZERO ∧ P23 FP_I_in = ZERO ∧ P13 FP_N_in = ZERO ∧
    P12x FP_I_out = ZERO ∧ P23x FP_N_out = ZERO ∧ P13x FP_F_out = ZERO ∧
    P12 FP_Map = DIAG ∧ P23 FP_Map = DIAG ∧ P13 FP_Map = DIAG ∧
    P12x FP_Map = DIAG ∧ P23x FP_Map = DIAG ∧ P13x FP_Map = DIAG ∧
    survivesAll6 FP_Map = true ∧ focalPoints = [FP_Map] ∧ focalPoints.length = 1 ∧
    survivesAll6 FP_I_in = false ∧ survivesAll6 FP_N_in = false ∧
    survivesAll6 FP_F_in = false ∧ survivesAll6 FP_I_out = false ∧
    survivesAll6 FP_N_out = false ∧ survivesAll6 FP_F_out = false ∧
    alwaysDiagPoints = [FP_Map] ∧
    allFano.length = 7 ∧ ptsK1.length = 6 ∧ ptsK2.length = 5 ∧ ptsK3.length = 4 ∧
    ptsK4.length = 3 ∧ ptsK5.length = 2 ∧ focalPoints.length = 1 := by
  decide

/-- Which points survive the three domain and the three codomain projections.
  ORACLE: 03-symbol-triangle/PrismFocus.v : domain_prisms_absorb_domain codomain_prisms_absorb_codomain after_domain_prisms_correct after_codomain_prisms_correct map_in_both_survival_sets domain_codomain_disjoint live_k0_N1 live_k1_N1 live_k6_N1 live_k1_N2 live_k6_N2 live_k6_N3 live_k6_N10 -/
theorem prisms_table :
    (P12 FP_F_in = ZERO ∧ P23 FP_I_in = ZERO ∧ P13 FP_N_in = ZERO) ∧
    (P12x FP_I_out = ZERO ∧ P23x FP_N_out = ZERO ∧ P13x FP_F_out = ZERO) ∧
    afterDomainPrisms = [FP_Map, FP_I_out, FP_N_out, FP_F_out] ∧
    afterCodomainPrisms = [FP_I_in, FP_N_in, FP_F_in, FP_Map] ∧
    (FP_Map ∈ afterDomainPrisms ∧ FP_Map ∈ afterCodomainPrisms) ∧
    (FP_I_in ∉ afterDomainPrisms ∧ FP_N_in ∉ afterDomainPrisms ∧ FP_F_in ∉ afterDomainPrisms ∧
      FP_I_out ∉ afterCodomainPrisms ∧ FP_N_out ∉ afterCodomainPrisms ∧
      FP_F_out ∉ afterCodomainPrisms) ∧
    liveKN 0 1 = 7 ∧ liveKN 1 1 = 6 ∧ liveKN 6 1 = 1 ∧ liveKN 1 2 = 36 ∧ liveKN 6 2 = 1 ∧
    liveKN 6 3 = 1 ∧ liveKN 6 10 = 1 := by
  decide

/-- `1ⁿ = 1` twice, and `(7 - k)ⁿ < 7ⁿ` for `k, n ≥ 1` (circular: `live_kN` is defined
  as the power).
  ORACLE: 03-symbol-triangle/PrismFocus.v : focal_is_always_1 map_signal_constant live_decays -/
theorem pow_facts :
    (∀ n, focalN n = 1) ∧ (∀ n, liveKN 6 n = 1) ∧
    (∀ k n, 1 ≤ k → 1 ≤ n → liveKN k n < totalN n) := by
  refine ⟨fun n => Nat.one_pow n, fun n => Nat.one_pow n, fun k n hk hn => ?_⟩
  exact Nat.pow_lt_pow_left (by omega) (by omega)

/-- The two capstones, re-assembled.
  ORACLE: 03-symbol-triangle/PrismFocus.v : spectral_collapse focal_convergence -/
theorem spectral_collapse_and_focal_convergence :
    (focalPoints = [FP_Map] ∧
      (P12 FP_Map = DIAG ∧ P23 FP_Map = DIAG ∧ P13 FP_Map = DIAG ∧
        P12x FP_Map = DIAG ∧ P23x FP_Map = DIAG ∧ P13x FP_Map = DIAG) ∧
      (∀ n, liveKN 6 n = 1) ∧ (∀ n, liveKN 6 n = 1 ^ n) ∧
      afterDomainPrisms = [FP_Map, FP_I_out, FP_N_out, FP_F_out] ∧
      afterCodomainPrisms = [FP_I_in, FP_N_in, FP_F_in, FP_Map]) ∧
    ((allFano.length = 7 ∧ ptsK1.length = 6 ∧ ptsK2.length = 5 ∧ ptsK3.length = 4 ∧
        ptsK4.length = 3 ∧ ptsK5.length = 2 ∧ focalPoints.length = 1) ∧
      focalPoints = [FP_Map] ∧ alwaysDiagPoints = [FP_Map] ∧ (∀ n, liveKN 6 n = 1) ∧
      (∀ k n, 1 ≤ k → 1 ≤ n → liveKN k n < totalN n) ∧
      (afterDomainPrisms = [FP_Map, FP_I_out, FP_N_out, FP_F_out] ∧
        afterCodomainPrisms = [FP_I_in, FP_N_in, FP_F_in, FP_Map]) ∧
      (∀ n, focalN n = 1)) := by
  obtain ⟨h1, h2, h3⟩ := pow_facts
  refine ⟨⟨by decide, by decide, h2, fun n => rfl, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, h2, h3, ⟨by decide, by decide⟩, h1⟩⟩

end TDLean.Symbols.CoqCover21
