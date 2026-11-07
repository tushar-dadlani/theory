/-
  TDLean.PureReal.CGammaLeft -- **H95: the shifted products for continuing `Γ` to the left, with no axioms at all**
  (the parts of `TDLean.Constructive.CxGammaLeft` the RH chain uses): `C.Pp N s = s(s+1)⋯(s+N−1)` and the shift
  `C.shN N s = s + N`, with `s + (N+1) = (s + N) + 1` (`C.shN_succ`) and `s + 0 = s` (`C.shN_zero`).

  Guards: `TDLean/Audit/PureRealWave135.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCoefLow

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `s(s+1)⋯(s+N−1)`. -/
def Pp : Nat → C → C
  | 0, _ => ofR (R.ofQ 1)
  | N + 1, s => Pp N s * (s + ofR (R.ofQ (qn N)))

/-- `s + N`. -/
abbrev shN (N : Nat) (s : C) : C := s + ofR (R.ofQ (qn N))

theorem shN_succ (N : Nat) (s : C) : Eqv (shN (N + 1) s) (shN N s + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [s.re] (e1 := .add (.var 0) (.const (qn (N + 1))))
      (e2 := .add (.add (.var 0) (.const (qn N))) (.const 1)) fun v => by
        show Q.Eqv (v 0 + qn (N + 1)) (v 0 + qn N + 1)
        generalize v 0 = x; pring,
   RE.eqv [s.im] (e1 := .add (.var 0) (.const 0))
      (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by
        show Q.Eqv (v 0 + 0) (v 0 + 0 + 0)
        generalize v 0 = x; pring⟩

theorem shN_zero (s : C) : Eqv (shN 0 s) s := eqv_symm (cz_eqv s)

end C

end TDLean.PureReal
