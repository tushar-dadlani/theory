import TDLean.Millennium.HeckeC3CxTor
import TDLean.Constructive.CxEllDup

/-!
# Route C, step C3-8 (part 3): `InvOrbitCx` from `X`-values along a doubling orbit

* **`orbitOfEll`**: an `InvOrbitCx` from value data along the doubling orbit `w, 2w, 4w, …`
  (`XN(2ʲw) ≈ xⱼ·XD(2ʲw)`, inverses `dⱼ` of `XD(2ʲw)`, closure `X(2ᵏw) = X(w)` projectively, inverses of
  `xⱼ` and `xⱼ² − 1`): `step` is `Cx.ellX_step_v`, `per` is `Cx.ellX_per_v`; `(orbitOfEll …).xs = x`.
  (C3-7's `Cx.apOrbit` is the concrete instance; `HeckeC3CxEll` adapts its `Cx.CxInvOrbit` directly.)

Imports `CxEllDup`, hence not importable next to `CxEllID4b` (`Cx.ellHD` clash with `CxEllWr`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
/-! ## 1. Orbits from `X`-values -/

/-- **An `InvOrbitCx` from `X`-values along the doubling orbit of `w`.** -/
def orbitOfEll (w : Cx) (k : ℕ) (hk : 1 ≤ k) (x d xinv minv : ℕ → Cx)
    (hx : ∀ j, Cx.Eqv (Cx.ellXN (Cx.ellD2 j w)) (x j * Cx.ellXD (Cx.ellD2 j w)))
    (hd : ∀ j, Cx.Eqv (Cx.ellXD (Cx.ellD2 j w) * d j) (Cx.ofR (R.ofQ 1)))
    (hcl : Cx.ellXEq (Cx.ellD2 k w) w)
    (hxi : ∀ j, Cx.Eqv (x j * xinv j) (Cx.ofR (R.ofQ 1)))
    (hmi : ∀ j, Cx.Eqv ((x j * x j + -Cx.ofR (R.ofQ 1)) * minv j) (Cx.ofR (R.ofQ 1))) : InvOrbitCx where
  xs := x
  k := k
  hk := hk
  step j := Cx.ellX_step_v (hx j) (hx (j + 1)) (hd j)
  per := Cx.ellX_per_v hcl (hx 0) (hx k) (hd k)
  xinv := xinv
  minv := minv
  hx := hxi
  hm := hmi

theorem orbitOfEll_xs (w : Cx) (k : ℕ) (hk : 1 ≤ k) (x d xinv minv : ℕ → Cx) (hx hd hcl hxi hmi) (j : ℕ) :
    (orbitOfEll w k hk x d xinv minv hx hd hcl hxi hmi).xs j = x j := rfl

end TDLean.Millennium.HeckeC3Cx
