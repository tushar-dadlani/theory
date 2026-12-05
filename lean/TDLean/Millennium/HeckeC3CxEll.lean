import TDLean.Millennium.HeckeC3CxSig
import TDLean.Constructive.CxEllCM

/-!
# Route C, step C3-8 (part 3): `X(σv) = −X(v)` unconditionally

`HeckeC3CxSig` with the CM law discharged by `Cx.ellCM` (`CxEllCM`):

* **`ellX_sig_v_uncond`**: `w' ≈ iw + (m + ni)`, `XN(w) ≈ x·XD(w)`, `XN(w') ≈ x'·XD(w')`, `XD(w')·d' ≈ 1`
  ⇒ `x' ≈ −x`;
* **`hXsig_of_ell_uncond`**: for `Ob x y : InvOrbitCx` with `(Ob x y).xs 0 = X(wpt p r x y)` in value form and
  inverses of `XD(wpt p r x y)`, the transferred orbits `fun x y => (Ob x y).toQ` satisfy the `hXσ` hypothesis
  of `HeckeC3Norm.sixteen_dvd_birch_analytic`. Remaining input: apartness of `θ₁(π·wpt)` from `0`.

This file imports `CxEllCM`, so it cannot be imported next to `HeckeC3Norm` (`Cx.cmW` clash); the assembly
`HeckeC3CxBirch` uses `HeckeC3CxSig` with an `hCM : Cx.EllCM` argument instead, discharged by `Cx.ellCM`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **ID2 across a lattice shift, value form, unconditional.** -/
theorem ellX_sig_v_uncond {w w' x x' d' : Cx} {m n : ℤ}
    (hw : Cx.Eqv w' (Cx.cI * w + (Cx.ofZ m + Cx.cI * Cx.ofZ n)))
    (hx : Cx.Eqv (Cx.ellXN w) (x * Cx.ellXD w)) (hx' : Cx.Eqv (Cx.ellXN w') (x' * Cx.ellXD w'))
    (hd' : Cx.Eqv (Cx.ellXD w' * d') (Cx.ofR (R.ofQ 1))) : Cx.Eqv x' (-x) :=
  ellX_sig_v Cx.ellCM hw hx hx' hd'

/-- **`hXσ` discharged**, modulo the inverses of `XD(wpt) = θ₁(π·wpt)²`. -/
theorem hXsig_of_ell_uncond {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (Ob : ℕ → ℕ → InvOrbitCx) (dX : ℕ → ℕ → Cx)
    (hX0 : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXN (wpt p r x y)) ((Ob x y).xs 0 * Cx.ellXD (wpt p r x y)))
    (hdX : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (Cx.ellXD (wpt p r x y) * dX x y) (Cx.ofR (R.ofQ 1))) :
    ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob (r * x % p) ((p - r) * y % p)).toQ).xs 0 = -((Ob x y).toQ).xs 0 :=
  hXsig_of_ell Cx.ellCM hp hrp hr Ob dX hX0 hdX

end TDLean.Millennium.HeckeC3Cx
