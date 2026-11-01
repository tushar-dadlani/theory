/-
  TDLean.Constructive.CxZetaExp -- **`ζ(s)` is exponentially close to `1` far to the right** (W621, Turing's bound
  TB5, part 8).

  For `Re s = σ ≥ 2`: `(n+1)^{−σ} = (n+1)^{−2} (n+1)^{−(σ−2)} ≤ (n+1)^{−2} 2^{−(σ−2)}` (`Cx.rpow_split`,
  `R.rpow_mono_n`), `(n+1)^{−2} = 1/(n+1)²` (`Cx.rpow2_inv`, from `exp(2 log(n+1)) = (n+1)²`), so `(N+2)^{−2} ≤ 1/((N+1)(N+2))`, and the
  telescoping sum `Σ_{n=1}^{N} 1/(n(n+1)) = 1 − 1/(N+1)` gives **`|Σ_{n=0}^{N} (n+1)^{−s} − 1| ≤ 2·2^{−(σ−2)} (1 − 1/(N+1))`**
  (`Cx.zsum_near1`); letting `N → ∞` against the error of the partial sums (`Cx.zeta_spec`, `R.le_of_le_add_all`),
  **`|ζ(s) − 1| ≤ 2·2^{2−σ}`** (`Cx.zeta_near_exp`), and the same for the continuation `ζ_C` (`Cx.zetaC_near_exp`).

  The lemmas through `Cx.zeta_near_exp` now live in `CxZetaRight`, where they fix the threshold `σ₀ = 4` (W655).

  This is the decay in `σ` that the right side of Turing's rectangle needs: at `σ ≈ 2 log₂ T` the argument of `ζ` is
  `O(1/T)`, so the weighted right-side integral is `O(1)`. (The bound `|ζ − 1| ≤ 1/2` of `Cx.zeta_near_one` holds only from
  a large fixed `σ₀` on, with no decay.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMPoly
import TDLean.Constructive.CxZetaRight

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The same for the continuation `ζ_C`. -/
theorem zetaC_near_exp {j S k : Nat} {s : Cx} (hC : CDom j S k s) (hs : ZHalf 0 s) (hσ : R.Le (R.ofQ (mq 2)) s.re) :
    R.Le (norm (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ + -ofR (R.ofQ 1))) (zNc s.re) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 _)) (eqv_refl _)))
    (zeta_near_exp hs hσ)

end Cx

end TDLean.Constructive
