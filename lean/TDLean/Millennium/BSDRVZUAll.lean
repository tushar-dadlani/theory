/-
  TDLean.Millennium.BSDRVZUAll -- **route T, M4 (T5(i)) for the eight rank-2 primes**: `|Re Λ_p(1)| ≤ 1/20`
  for `x³ + y³ = p`, `p = 19, 37, 127, 163, 271, 379, 397, 433` (choice-free).

  `Λ_p = LamPE (scC p) 1 aₙ(y² + y = x³ + k) (a_kX_bd k)`, `4k + 1 = −27p²`: the `Λ` of
  `BSDRVZH2.hecke_trick_cube_aN` (and `hecke_trick_E19`) and of `BSDCubeDer2nd<p>.LamD2<p>_der2_apart`.
  The gap is `θ = 9√3Ω₁/(π·5184^{1/3}) = 0.5065` (`scripts/explore/rvz/rvz_u_theta.md`): `Λ_p(1) = 8.76599…·T_p`
  with `5184T_p³ ∈ ℤ`, so `|Re Λ_p(1)| ≤ 1/20` forces `T_p = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDRVZU19
import TDLean.Millennium.BSDRVZU37
import TDLean.Millennium.BSDRVZU127
import TDLean.Millennium.BSDRVZU163
import TDLean.Millennium.BSDRVZU271
import TDLean.Millennium.BSDRVZU379
import TDLean.Millennium.BSDRVZU397
import TDLean.Millennium.BSDRVZU433

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

/-- `Λ_p = LamPE (scC p) 1 aₙ (a_kX_bd k)` for `4k + 1 = −27p²`, any proof of `5 ≤ p`. -/
abbrev LamU (p : ℕ) (h5 : 5 ≤ p) (k : ℤ) : Cx :=
  LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) (a_kX_bd k) oneB

/-- **The eight bounds** `|Re Λ_p(1)| ≤ 1/20`. -/
theorem lamU_eight :
    R.Le (R.abs (LamU 19 h5U19 (-2437)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 37 h5U37 (-9241)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 127 h5U127 (-108871)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 163 h5U163 (-179341)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 271 h5U271 (-495727)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 379 h5U379 (-969577)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 397 h5U397 (-1063861)).re) (R.ofQ ⟨1, 20, by decide⟩) ∧
    R.Le (R.abs (LamU 433 h5U433 (-1265551)).re) (R.ofQ ⟨1, 20, by decide⟩) :=
  ⟨lamU19_le, lamU37_le, lamU127_le, lamU163_le, lamU271_le, lamU379_le, lamU397_le, lamU433_le⟩

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamU_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamU_eight
