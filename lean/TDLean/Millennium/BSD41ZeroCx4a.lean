/-
  TDLean.Millennium.BSD41ZeroCx4a -- the finite checks behind the Gauss sum of `χ₄₁` (fibre tables of
  `r ↦ mr mod 41` and of the pair sums), by `decide +kernel`, kept in a file with light imports.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussSum
import TDLean.Constructive.CxBSD41Defs

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem chi41_fibA_Z41d : ∀ m, m < 11 → ∀ t, t < 41 →
    fibZ chi41v (fun r => (m * r) % (40 + 1)) (40 + 1) t = chi41v m * chi41v t := by
  decide +kernel

theorem chi41_fibB_Z41d : ∀ m, m < 10 → ∀ t, t < 41 →
    fibZ chi41v (fun r => ((m + 11) * r) % (40 + 1)) (40 + 1) t = chi41v (m + 11) * chi41v t := by
  decide +kernel

theorem chi41_fibC_Z41d : ∀ m, m < 10 → ∀ t, t < 41 →
    fibZ chi41v (fun r => ((m + 21) * r) % (40 + 1)) (40 + 1) t = chi41v (m + 21) * chi41v t := by
  decide +kernel

theorem chi41_fibD_Z41d : ∀ m, m < 10 → ∀ t, t < 41 →
    fibZ chi41v (fun r => ((m + 31) * r) % (40 + 1)) (40 + 1) t = chi41v (m + 31) * chi41v t := by
  decide +kernel

theorem chi41_fibZ41d : ∀ m, m < 41 → ∀ t, t < 41 →
    fibZ chi41v (fun r => (m * r) % (40 + 1)) (40 + 1) t = chi41v m * chi41v t := by
  intro m hm
  rcases Nat.lt_or_ge m 11 with h | h
  · exact chi41_fibA_Z41d m h
  rcases Nat.lt_or_ge m 21 with h2 | h2
  · have := chi41_fibB_Z41d (m - 11) (by omega); rwa [Nat.sub_add_cancel h] at this
  rcases Nat.lt_or_ge m 31 with h3 | h3
  · have := chi41_fibC_Z41d (m - 21) (by omega); rwa [Nat.sub_add_cancel h2] at this
  · have := chi41_fibD_Z41d (m - 31) (by omega); rwa [Nat.sub_add_cancel h3] at this

/-- The pair weight `χ(i/41) χ(i mod 41)`. -/
abbrev vpZ41d (i : Nat) : Int := chi41v (i / 41) * chi41v (i % 41)

/-- The pair phase `(i/41 + i mod 41) mod 41`. -/
abbrev spZ41d (i : Nat) : Nat := (i / 41 + i % 41) % 41

theorem fibp_constZ41d : ∀ t, t < 41 → 0 < t →
    fibZ vpZ41d spZ41d (41 * 41) t = fibZ vpZ41d spZ41d (41 * 41) 1 := by
  decide +kernel

theorem fibp_valZ41d : fibZ vpZ41d spZ41d (41 * 41) 0 - fibZ vpZ41d spZ41d (41 * 41) 1 = 41 := by
  decide +kernel

end TDLean.Millennium.BSD.MCx
