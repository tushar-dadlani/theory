/-
  TDLean.PureReal.PRamGram -- **H478: positivity of a Gram matrix from interval enclosures of its entries, with no
  axioms at all** (move 10 of `docs/rh_status.md`: the interface for the Weil Gram-matrix certificates).

  `Ram.gramCert k D d B K ρ lo hi` bundles the Gershgorin interval certificate (`Ram.certG`) and the endpoint bound
  (`Ram.boundChk`). **`Ram.gram_psd_of_cert`**: if it passes and `k × k` real numbers `W_ij` (rows of a list) lie in the
  intervals `[lo_ij, hi_ij]` (`Ram.InBoxR`), then `Σᵢⱼ cᵢ cⱼ W_ij ≥ 0` for every real vector `c` of length `k`
  (`Ram.qfRR W c c = Σᵢ cᵢ Σⱼ cⱼ W_ij`). For the Weil functional, `W_ij = W(fᵢ ∗ f̃ⱼ)` and this is Weil positivity on the
  span of `f₁, …, f_k`. Nothing about ζ is claimed here: the enclosures are hypotheses.

  Guards: `TDLean/Audit/PureRealWave578.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamIntervalV

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- **A Gram certificate**: the Gershgorin interval certificate and the endpoint bound. -/
def gramCert (k : Nat) (D : Q) (d B : Nat) (K Rs : List (List Z)) (lo hi : List (List Q)) : Bool :=
  certG k D d K Rs lo hi && boundChk B lo hi

/-- **Gram positivity from certified interval entries**: `Σᵢⱼ cᵢ cⱼ W_ij ≥ 0` for every real `c`. -/
theorem gram_psd_of_cert {k : Nat} {D : Q} {d B : Nat} {K Rs : List (List Z)} {lo hi : List (List Q)}
    (hc : gramCert k D d B K Rs lo hi = true) (W : List (List R)) (hW : InBoxR lo hi W)
    (c : List R) (hl : c.length = k) : R.Le (R.ofQ 0) (qfRR W c c) :=
  boxG_psd_realv (band hc).1 (band hc).2 W hW c hl

/-- The same for rational coefficient vectors. -/
theorem gram_psd_of_cert_q {k : Nat} {D : Q} {d B : Nat} {K Rs : List (List Z)} {lo hi : List (List Q)}
    (hc : gramCert k D d B K Rs lo hi = true) (W : List (List R)) (hW : InBoxR lo hi W)
    (c : List Q) (hl : c.length = k) : R.Le (R.ofQ 0) (qfRA W c c) :=
  boxG_psd_real (band hc).1 W hW c hl

end Ram

end TDLean.PureReal
