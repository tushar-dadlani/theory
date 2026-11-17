/-
  TDLean.PureReal.PRamMomInst -- **H442: the moment bounds and the spectral link for the certified Ramanujan graphs,
  with no axioms at all** (move 9 of `docs/rh_status.md`, "Next").

  For the Paley graphs `P₁₃, P₁₇, P₂₉, P₃₇`, the cubic Cayley graph of `A₅` and the cubic Cayley graph of `PSL(2,7)`:
  the kernel checks that the adjacency matrix equals its transpose and that every row sums to `q + 1`; then from the
  existing Ramanujan certificates (no new spectra), for every `m`,
  `(q+1)^{2m} ≤ tr(A^{2m}) ≤ (q+1)^{2m} + (n − 1)(4q)^m` (`Ram.*_moment`, by `Ram.moment_even`), and every real
  spectrum certified by its even power sums has `λ² ≤ 4q` (`Ram.*_spec`, by `Ram.spectrum_ram`).

  Guards: `TDLean/Audit/PureRealWave542.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamSpec
import TDLean.PureReal.PRamPaley
import TDLean.PureReal.PRamA5
import TDLean.PureReal.PRamPSL27

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- The two decidable side conditions of `Ram.moment_even` and `Ram.spectrum_ram`. -/
def sideChk (N : List (List Nat)) (q : Nat) : Bool :=
  matEqb (adjRows N) (transp (adjRows N)) && rowsOk N.length (Z.ofNat (q + 1)) (adjRows N)

/-- **The moment bound from a Ramanujan certificate and the side check.** -/
theorem moment_of {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true) (hn : 0 < N.length)
    (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m) (trA (adjRows N) (m + m) (unitsQ N.length)) ∧
    Q.Le (trA (adjRows N) (m + m) (unitsQ N.length))
      (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m +
        (zq (Z.ofNat N.length) - 1) * qp (zq (Z.ofNat (4 * q))) m) :=
  moment_even hR (band h).1 (band h).2 hn m

/-- **The spectral link from a Ramanujan certificate and the side check.** -/
theorem spec_of {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true) (hn : 0 < N.length)
    (hq : 1 ≤ q) (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows N) (m + m) (unitsQ N.length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * q)))) :=
  spectrum_ram hR (band h).1 (band h).2 hn hq lams hpow

theorem paley13_side : sideChk (paley 13) 5 = true := by decide +kernel
theorem paley17_side : sideChk (paley 17) 7 = true := by decide +kernel
theorem paley29_side : sideChk (paley 29) 13 = true := by decide +kernel
theorem paley37_side : sideChk (paley 37) 17 = true := by decide +kernel
theorem a5_side : sideChk a5N 2 = true := by decide +kernel
theorem psl27_side : sideChk psl27N 2 = true := by decide +kernel

theorem a5_ramN : Ramanujan a5N 2 := by have h := a5_ram; rw [nllEqb_sound _ _ a5_graphEq] at h; exact h
theorem psl27_ramN : Ramanujan psl27N 2 := by have h := psl27_ram; rw [nllEqb_sound _ _ psl27_graphEq] at h; exact h

/-- **Even moments** of `paley 13`: `6^{2m} ≤ tr(A^{2m}) ≤ 6^{2m} + (n − 1)·20^m`. -/
theorem paley13_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (5 + 1))) m * qp (zq (Z.ofNat (5 + 1))) m) (trA (adjRows (paley 13)) (m + m) (unitsQ (paley 13).length)) ∧
    Q.Le (trA (adjRows (paley 13)) (m + m) (unitsQ (paley 13).length))
      (qp (zq (Z.ofNat (5 + 1))) m * qp (zq (Z.ofNat (5 + 1))) m +
        (zq (Z.ofNat (paley 13).length) - 1) * qp (zq (Z.ofNat (4 * 5))) m) :=
  moment_of paley13_ram paley13_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `paley 13` has `λ² ≤ 20`. -/
theorem paley13_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (5 + 1))) m * qp (zq (Z.ofNat (5 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (paley 13)) (m + m) (unitsQ (paley 13).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 5)))) :=
  spec_of paley13_ram paley13_side (by decide +kernel) (by decide) lams hpow

/-- **Even moments** of `paley 17`: `8^{2m} ≤ tr(A^{2m}) ≤ 8^{2m} + (n − 1)·28^m`. -/
theorem paley17_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (7 + 1))) m * qp (zq (Z.ofNat (7 + 1))) m) (trA (adjRows (paley 17)) (m + m) (unitsQ (paley 17).length)) ∧
    Q.Le (trA (adjRows (paley 17)) (m + m) (unitsQ (paley 17).length))
      (qp (zq (Z.ofNat (7 + 1))) m * qp (zq (Z.ofNat (7 + 1))) m +
        (zq (Z.ofNat (paley 17).length) - 1) * qp (zq (Z.ofNat (4 * 7))) m) :=
  moment_of paley17_ram paley17_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `paley 17` has `λ² ≤ 28`. -/
theorem paley17_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (7 + 1))) m * qp (zq (Z.ofNat (7 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (paley 17)) (m + m) (unitsQ (paley 17).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 7)))) :=
  spec_of paley17_ram paley17_side (by decide +kernel) (by decide) lams hpow

/-- **Even moments** of `paley 29`: `14^{2m} ≤ tr(A^{2m}) ≤ 14^{2m} + (n − 1)·52^m`. -/
theorem paley29_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (13 + 1))) m * qp (zq (Z.ofNat (13 + 1))) m) (trA (adjRows (paley 29)) (m + m) (unitsQ (paley 29).length)) ∧
    Q.Le (trA (adjRows (paley 29)) (m + m) (unitsQ (paley 29).length))
      (qp (zq (Z.ofNat (13 + 1))) m * qp (zq (Z.ofNat (13 + 1))) m +
        (zq (Z.ofNat (paley 29).length) - 1) * qp (zq (Z.ofNat (4 * 13))) m) :=
  moment_of paley29_ram paley29_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `paley 29` has `λ² ≤ 52`. -/
theorem paley29_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (13 + 1))) m * qp (zq (Z.ofNat (13 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (paley 29)) (m + m) (unitsQ (paley 29).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 13)))) :=
  spec_of paley29_ram paley29_side (by decide +kernel) (by decide) lams hpow

/-- **Even moments** of `paley 37`: `18^{2m} ≤ tr(A^{2m}) ≤ 18^{2m} + (n − 1)·68^m`. -/
theorem paley37_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (17 + 1))) m * qp (zq (Z.ofNat (17 + 1))) m) (trA (adjRows (paley 37)) (m + m) (unitsQ (paley 37).length)) ∧
    Q.Le (trA (adjRows (paley 37)) (m + m) (unitsQ (paley 37).length))
      (qp (zq (Z.ofNat (17 + 1))) m * qp (zq (Z.ofNat (17 + 1))) m +
        (zq (Z.ofNat (paley 37).length) - 1) * qp (zq (Z.ofNat (4 * 17))) m) :=
  moment_of paley37_ram paley37_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `paley 37` has `λ² ≤ 68`. -/
theorem paley37_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (17 + 1))) m * qp (zq (Z.ofNat (17 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (paley 37)) (m + m) (unitsQ (paley 37).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 17)))) :=
  spec_of paley37_ram paley37_side (by decide +kernel) (by decide) lams hpow

/-- **Even moments** of `a5N`: `3^{2m} ≤ tr(A^{2m}) ≤ 3^{2m} + (n − 1)·8^m`. -/
theorem a5_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m) (trA (adjRows (a5N)) (m + m) (unitsQ (a5N).length)) ∧
    Q.Le (trA (adjRows (a5N)) (m + m) (unitsQ (a5N).length))
      (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m +
        (zq (Z.ofNat (a5N).length) - 1) * qp (zq (Z.ofNat (4 * 2))) m) :=
  moment_of a5_ramN a5_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `a5N` has `λ² ≤ 8`. -/
theorem a5_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (a5N)) (m + m) (unitsQ (a5N).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 2)))) :=
  spec_of a5_ramN a5_side (by decide +kernel) (by decide) lams hpow

/-- **Even moments** of `psl27N`: `3^{2m} ≤ tr(A^{2m}) ≤ 3^{2m} + (n − 1)·8^m`. -/
theorem psl27_moment (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m) (trA (adjRows (psl27N)) (m + m) (unitsQ (psl27N).length)) ∧
    Q.Le (trA (adjRows (psl27N)) (m + m) (unitsQ (psl27N).length))
      (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m +
        (zq (Z.ofNat (psl27N).length) - 1) * qp (zq (Z.ofNat (4 * 2))) m) :=
  moment_of psl27_ramN psl27_side (by decide +kernel) m

/-- **A trace-certified spectrum** of `psl27N` has `λ² ≤ 8`. -/
theorem psl27_spec (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (2 + 1))) m * qp (zq (Z.ofNat (2 + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows (psl27N)) (m + m) (unitsQ (psl27N).length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * 2)))) :=
  spec_of psl27_ramN psl27_side (by decide +kernel) (by decide) lams hpow

end Ram

end TDLean.PureReal
