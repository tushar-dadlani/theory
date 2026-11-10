/-
  TDLean.Constructive.CxRHModulus308 -- **The extended verified prefix: the first 303 searches of the target halt.**

  `Cx.mod_band` on the Turing rectangle `rW₃₀₈ = [−95/2, 48] × [−154, 154]` of W739: its edge bound (`Cx.lowW308`), its
  exact count `286` (`Cx.count_exact_W308`) and the `286` zeros listed on the line `1/8` apart (`Cx.zsW3`, `Cx.reW3`,
  `Cx.hapW3`) give the band bound of every box `(m, S)` with `S ≤ 302`, so

  **`Cx.rh_prefix_ext : ∀ n ≤ 302, rhTest n (modKp308 c₃₀₈ n) = true`**, unconditionally, with
  `modKp308 c n = 3·(KA + modKB (modMx 7 286 404 c n) 153 + 1) + 2` an explicit closed number for each `n`.

  The edge index `c₃₀₈ = cXW 0 (4⁴⁸ − 1) (GLA 346) 3` is kept as a variable until the last line (`Cx.mod_prefix_gen`):
  the kernel must never unfold `GLA`. It stops at `302` because box `n` reaches `‖s‖ ≤ n + 4` and `rW₃₀₈` reaches
  `|Im s| ≤ 308` with the margin `1/2` the interior points need.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHModulusBox
import TDLean.Constructive.CxRH308

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The band bound from `rW₃₀₈`**, for any edge index with the edge bound and the count. -/
theorem mod308_band {c : Nat} (hlow : BdLowF rW308 Xi c)
    (hcount : Eqv (xiCount rW308_bd c) (c2pi * ofR (R.ofQ (mq 286)))) {m S : Nat} (hS : S ≤ 302) :
    BandBound m S (modKB (modMx 7 286 404 c m) 153) := by
  obtain ⟨Ls⟩ := lzsW3
  exact mod_band rW308_bd (by decide) hinW3 (B0 := 1) (by decide) (by decide) (A := 7) 286 (zsW3 Ls) (h0sW3 Ls)
    (fun i hi => by rw [reW3 Ls hi]; exact R.eqv_refl _) (hapW3 Ls) hlow hcount (D := 404) (by decide) (by decide)
    (T := 153) (by decide) (by decide) (by decide) (by decide) (by omega)

/-- The level of the extended prefix at box `n`, for an edge index `c`. -/
def modKp308 (c n : Nat) : Nat := 3 * modKbox (modKB (modMx 7 286 404 c n) 153) + 2

theorem mod_prefix_gen {c : Nat} (hlow : BdLowF rW308 Xi c)
    (hcount : Eqv (xiCount rW308_bd c) (c2pi * ofR (R.ofQ (mq 286)))) :
    ∀ n, n ≤ 302 → rhTest n (modKp308 c n) = true :=
  fun _ hn => loc_modulus_gen (mod308_band hlow hcount hn)

/-- **The extended verified prefix**: the first 303 searches of the target halt, unconditionally, each at an
  explicit level. -/
theorem rh_prefix_ext : ∀ n, n ≤ 302 → rhTest n (modKp308 (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3) n) = true :=
  mod_prefix_gen lowW308 count_exact_W308

end Cx

end TDLean.Constructive
