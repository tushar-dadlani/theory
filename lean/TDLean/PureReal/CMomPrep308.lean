/-
  TDLean.PureReal.CMomPrep308 -- **H200: small preliminaries of the first moment, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLogDerivHolo`, `CxEFLogd`, `CxEFParam` and `CxEFStackZ` the height-308 chain uses): the bound on
  partial power sums (`C.psumN_norm_le`), `|u|² = dsq 0 0 u` (`C.dsq0_alg`), `m²|u|² ≥ 1` from `n1 u ≥ d` and
  `m²d²/2 ≥ 1` (`C.dsq_of_far`), and the parameter inequality `C.hmG_mono`.

  Guards: `TDLean/Audit/PureRealWave240.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDeriv2308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `n1 (Σ_{n ≤ N} aₙ zⁿ) ≤ B Σ_{n ≤ N} r'ⁿ` from termwise bounds. -/
theorem psumN_norm_le {a : Nat → C} {B m : Nat} {z : C}
    (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n))) (N : Nat) :
    R.Le (n1 (psumN a z N)) (R.ofQ (qn B * qsum (qpw (rad m)) N)) := psumN_n1_le hT N

/-- `|u|² = dsq 0 0 u`. -/
theorem dsq0_alg (u : C) : R.Eqv (normSq u) (dsq 0 0 u) :=
  RE.eqvQ [u.re, u.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) (by decide +kernel)

/-- `m²|u|² ≥ 1` from `n1 u ≥ d` and `m² d²/2 ≥ 1`. -/
theorem dsq_of_far {u : C} {d : Q} {m : Nat} (hd0 : Q.Le 0 d) (h : R.Le (R.ofQ d) (n1 u))
    (hm : Q.Le (invSucc 0) (qn (m * m) * (d * d * invSucc 1))) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq 0 0 u) :=
  R.le_trans (R.ofQ_le hm) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
    (R.mul_le_mul_ofQ (Q.ofZ_le (Z.ofNat_le (Nat.zero_le _))) (R.le_of_le_of_eqv (ns_sep hd0 h) (dsq0_alg u))))

/-- `(2k+2)² · (1/(k+1))² · 1/2 ≥ 1`. -/
theorem hmG_q (k : Nat) :
    Q.Le (invSucc 0) (qn ((2 * k + 2) * (2 * k + 2)) * (invSucc k * invSucc k * invSucc 1)) :=
  Q.le_of_le_of_eqv (show Q.Le (invSucc 0) (qn 2) by decide)
    (show Q.Eqv (qn 2) (qn ((2 * k + 2) * (2 * k + 2)) * (invSucc k * invSucc k * invSucc 1)) by pring)

theorem qmr {a b c : Q} (h : Q.Le a b) (hc : Q.Le 0 c) : Q.Le (a * c) (b * c) :=
  Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (show Q.Eqv (c * a) (a * c) by pring) (Q.mul_le_mul_left' hc h))
    (show Q.Eqv (c * b) (b * c) by pring)

theorem hmG_mono {kg m : Nat} (hm : 2 * kg + 2 ≤ m) :
    Q.Le (invSucc 0) (qn (m * m) * (invSucc kg * invSucc kg * invSucc 1)) :=
  Q.le_trans (hmG_q kg) (qmr (qn_le_of (Nat.mul_le_mul hm hm))
    (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg _)))

end C

end TDLean.PureReal
