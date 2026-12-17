/-
  TDLean.Constructive.CxZetaLowMu -- **W290a: `|ζ(s)| ≥ 1/(2j + 6)` on `Re s ≥ 1 + 1/(j+1)`**.

  From `ζ(s) · Σ μ(n) n^{−s} = 1` (`Cx.zeta_muSer`) and `‖Σ μ(n) n^{−s}‖ ≤ 2(j+2) + 2` (`Cx.dLim_bd`):
  `1 ≤ ‖ζ‖ · (2j + 6)` (`Cx.zeta_lower_mu`). The bound is linear in `1/(σ − 1)`, as classically
  (`|ζ(σ+it)| ≥ ζ(2σ)/ζ(σ)`); the Euler-product bound `Cx.zeta_lower` is doubly exponential in `j` and
  would make the parameters of the `c/log t` region circular.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuSeries
import TDLean.Constructive.CxGammaHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖ζ(s)‖ ≥ 1/(2j + 6)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower_mu {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc (2 * (j + 2) + 2 - 1))) (norm (zeta j s hs)) := by
  have h1 : R.Le (R.ofQ 1) (norm (zeta j s hs) * R.ofQ (mq (2 * (j + 2) + 2))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (zeta_muSer hs)) (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (by decide))))))) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_left' (norm_nonneg _) (dLim_bd (muT_dbound hs))))
  have hk : 2 * (j + 2) + 2 - 1 + 1 = 2 * (j + 2) + 2 := by omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * (j + 2) + 2 - 1)))
    (e2 := .mul (.const (invSucc (2 * (j + 2) + 2 - 1))) (.const 1)) fun v => by simp only [RE.ev]; exact Q.eqv_symm (qmul_one _)))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) h1) (R.le_of_eqv ?_))
  refine RE.eqv [norm (zeta j s hs)] (e1 := .mul (.const (invSucc (2 * (j + 2) + 2 - 1)))
    (.mul (.var 0) (.const (mq (2 * (j + 2) + 2))))) (e2 := .var 0) fun v => ?_
  simp only [RE.ev]; rw [← hk]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The rate of `ζ` on `Re s ≥ 1 + 1/(j+1)`**: `2(j+2) + 1` (`Cx.zeta_lower_mu`). Until W656 it was the Euler-product
  rate `zKe j = 2·3^{(4j+4)^{j+1}+1} + 1` (`Cx.zeta_lower_euler`); `zK 7` drops from `2·3^{2^{40}+1}+1` to `19`. -/
abbrev zK (j : Nat) : Nat := 2 * (j + 2) + 2 - 1

/-- **`‖ζ(s)‖ ≥ 1/(zK j + 1)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower {j : Nat} {s : Cx} (hs : ZHalf j s) : R.Le (R.ofQ (invSucc (zK j))) (norm (zeta j s hs)) :=
  zeta_lower_mu hs

end Cx

end TDLean.Constructive
