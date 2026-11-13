/-
Constructive analysis, wave 796: **the Riemann hypothesis implies the monotonicity of `|ξ|` to the right of the
critical line, with a rate; RH ⇔ `XiMono`** (consequences of RH, and a reformulation; RH stays open).

`Cx.XiMono` (`TDLean.Constructive.CxMonoDef`): `|ξ(w − γ)|² ≤ |ξ(w)|²` for every rational `γ > 0` and every `w`
with `Re w ≥ 1/4 + γ/2`, in the coordinate `w = s/2` of `Cx.Xi` (critical line `Re w = 1/4`). `Cx.XiMonoS`
(`TDLean.Constructive.CxMonoSDef`) is the same statement on `Re w ≤ X` with the factor
`exp(2κ(Re w − (1/4 + γ/2)))`, for `X ≥ 4 + γ` and `2κ(X − (1/4 + γ/2)) ≤ γ/5`.

* `Cx.rh_mono : RiemannHypothesis → XiMono` — a consequence of RH.
* `Cx.rh_monoS : RiemannHypothesis → XiMonoS` — a consequence of RH.
* `Cx.rh_iff_mono : RiemannHypothesis ↔ XiMono` — a reformulation of RH, with `Cx.mono_rh`
  (`TDLean.Constructive.CxMonoConv`) for the other direction.

Route (`TDLean.Constructive.CxMonoQuot`): under RH the quotient `ξ(z − γ)/ξ(z)` is holomorphic and of
exponential type on the strip `1/4 + γ/2 ≤ Re z ≤ X`; its modulus is `1` on the left line (functional equation)
and at most `1` on the right line (far-right monotonicity, with the rate `exp(γ/5)`); the strip principle
`strip_pl` and the three-lines theorem `strip_three` give the bound inside. For `XiMono` the right line is taken
beyond the given point.

Scope: `rh_mono` and `rh_monoS` assume RH; `rh_iff_mono` restates RH. Neither `XiMono` nor `XiMonoS` is proved,
and no case of RH is proved here; the Riemann hypothesis is open.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoQuot
import TDLean.Constructive.CxMonoConv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-- **RH ⇒ monotonicity** (a consequence of RH): under the Riemann hypothesis, `|ξ(w − γ)|² ≤ |ξ(w)|²` for every
rational `γ > 0` and every `w` with `Re w ≥ 1/4 + γ/2`. -/
theorem rh_mono (hRH : RiemannHypothesis) : XiMono := by
  intro γ hγ w hw
  have hB : R.Le w.re (R.ofQ (mq (R.bound w.re))) := le_bound_mq w.re
  generalize R.bound w.re = B at hB
  have h4 : Q.Le (mq 4) (mq (B + 4)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_add_left 4 B))
  have hBq : Q.Le (mq B) (mq (B + 4)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_add_right B 4))
  have hX : Q.Le (mq 4 + γ) (mq (B + 4) + γ) := Q.add_le_add h4 (Q.le_refl γ)
  have hwX : R.Le w.re (R.ofQ (mq (B + 4) + γ)) :=
    R.le_trans hB (R.ofQ_le (Q.le_trans hBq (Q.le_add_of_nonneg_right (Q.le_of_lt hγ))))
  exact rm_mono_strip hRH (rm_strip hγ hX) hw hwX

/-- **RH ⇒ monotonicity with a rate** (a consequence of RH): under the Riemann hypothesis, for rational `γ > 0`,
`X ≥ 4 + γ` and `κ` with `2κ(X − (1/4 + γ/2)) ≤ γ/5`, and every `w` with `1/4 + γ/2 ≤ Re w ≤ X`,
`exp(2κ(Re w − (1/4 + γ/2)))·|ξ(w − γ)|² ≤ |ξ(w)|²`. -/
theorem rh_monoS (hRH : RiemannHypothesis) : XiMonoS := by
  intro γ X κ hγ hX hκ w hw hwX
  exact rm_monoS_strip hRH (rm_strip hγ hX) hκ hw hwX

/-- **RH ⇔ monotonicity** (a reformulation of RH; RH stays open). -/
theorem rh_iff_mono : RiemannHypothesis ↔ XiMono := ⟨rh_mono, mono_rh⟩

end Cx

end TDLean.Constructive
