/-
  TDLean.PureReal.CTuringList308 -- **H327: Turing's bound for listed zeros: `∫ N(t) dt` against `∫ θ`, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringList` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave427.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMomSand308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `Σ_{i<n} (y − Im zᵢ)`. -/
def sumH {r : Rct} {M : Nat} (y : R) : (Nat → ZPt r M) → Nat → R
  | _, 0 => R.ofQ 0
  | zs, n + 1 => (y + -(zs 0).z.im) + sumH y (fun i => zs (i + 1)) n

theorem sumZ_im {r : Rct} {M : Nat} (c0 : C) : ∀ (zs : Nat → ZPt r M) (n : Nat),
    R.Eqv (sumZ c0 zs n).im (-sumH c0.im zs n)
  | _, 0 => RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel)
  | zs, n + 1 => by
    show R.Eqv (((zs 0).z.im + -c0.im) + (sumZ c0 (fun i => zs (i + 1)) n).im)
      (-((c0.im + -(zs 0).z.im) + sumH c0.im (fun i => zs (i + 1)) n))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (sumZ_im c0 (fun i => zs (i + 1)) n)) ?_
    exact RE.eqvQ [(zs 0).z.im, c0.im, sumH c0.im (fun i => zs (i + 1)) n]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .neg (.add (.add (.var 1) (.neg (.var 0))) (.var 2))) (by decide +kernel)

theorem c2pi_mul_re (W : C) : R.Eqv (c2pi * W).re (-(R.ofQ 2 * R.pi * W.im)) := by
  show R.Eqv (R.ofQ 0 * W.re + -((R.pi + R.pi) * W.im)) (-(R.ofQ 2 * R.pi * W.im))
  exact RE.eqvQ [W.re, W.im, R.pi] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.add (.var 2) (.var 2)) (.var 1))))
    (e2 := .neg (.mul (.mul (.const 2) (.var 2)) (.var 1))) (by decide +kernel)

end C

end TDLean.PureReal
