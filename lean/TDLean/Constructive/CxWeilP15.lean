/-
  TDLean.Constructive.CxWeilP15 -- **W942: the certificate data for the rung `a = 1/5`** (move 11).

  `e^{1/5} ∈ [1.2214027, 1.2214028]` (`Cx.p15_eL`, `Cx.p15_eH`), `log π ≤ 1.14473` (`Cx.p15_lpi`), the extension
  atoms (`Cx.p15X`: `β = 1/2, 1, 2, 4, 8, 16, 64`), the parameters `Cx.p15D` (`K = 79` Weierstrass terms,
  `ε = 1/100`, rounding `2^{−40}`, `cos`/`sin` Taylor depth 96) and their global hypotheses `Cx.p15_good`.
  The interval checks are in `Cx.CxWeilP15C1`–`C6`, the assembly in `Cx.CxWeilP15Fin`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiCover
import TDLean.Constructive.CxEulerVal

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Constants -/

abbrev p15a : Q := ⟨1, 5, by decide⟩
abbrev p15eL : Q := ⟨12214027, 10000000, by decide⟩
abbrev p15eH : Q := ⟨12214028, 10000000, by decide⟩
abbrev p15lpi : Q := ⟨114473, 100000, by decide⟩

theorem p15_eL : R.Le (R.ofQ p15eL) (R.exp (R.ofQ p15a)) :=
  R.le_trans (R.ofQ_le (by decide +kernel : Q.Le p15eL (tay p15a 24 + -(tm (mq (R.bound (R.ofQ p15a))) 24))))
    (R.exp_ofQ_ge p15a (by decide +kernel))

theorem p15_eH : R.Le (R.exp (R.ofQ p15a)) (R.ofQ p15eH) :=
  R.le_trans (R.exp_ofQ_le p15a (K := 24) (by decide +kernel))
    (R.ofQ_le (by decide +kernel : Q.Le (tay p15a 24 + tm (mq (R.bound (R.ofQ p15a))) 24) p15eH))

theorem p15_lpi : R.Le R.lpi (R.ofQ p15lpi) := lpi_hi (K := kE p15lpi) (by decide +kernel) (by decide +kernel)

/-! ## The certificate -/

def p15X : List WbX :=
  [⟨-(invSucc 1), 1, 1, ⟨12, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-1, 1, 1, ⟨-99, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-(mq 2), 1, 2, ⟨792, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-(mq 4), 1, 4, ⟨-1095, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-(mq 8), 1, 8, ⟨10266, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-(mq 16), 1, 16, ⟨-32308, 1000, by decide⟩, by decide, by decide⟩,
   ⟨-(mq 64), 1, 64, ⟨76776, 1000, by decide⟩, by decide, by decide⟩]

abbrev p15c0 : Q := -p15lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 79)

def p15D : PxPar where
  a := p15a
  K := 79
  L := p15X
  P := 40
  NT := 96
  M := 25
  M' := 25
  eT := ⟨1, 2 ^ 40, by decide⟩
  eL := p15eL
  eH := p15eH
  c0L := p15c0
  ε := ⟨1, 100, by decide⟩

theorem p15_c0 : R.Le (R.ofQ p15c0) (wbc0 79) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const p15c0)
    (e2 := .add (.add (.neg (.const p15lpi)) (.neg (.const uQ))) (.neg (.const (mq 3 * invSucc 3 * invSucc 79)))) fun v => Q.eqv_refl _))
    (R.add_le_add (R.add_le_add (R.neg_le_neg p15_lpi) (R.neg_le_neg eulerGamma_le)) (R.le_refl _))

theorem p15_good : PxGood p15D where
  ha := by decide
  hNT := by decide
  heT := by decide +kernel
  hM' := by decide
  hE1 := p15_eL
  hE2 := p15_eH
  heL := by decide
  hc0 := p15_c0

end Cx

end TDLean.Constructive
