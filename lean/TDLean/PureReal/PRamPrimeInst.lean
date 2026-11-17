/-
  TDLean.PureReal.PRamPrimeInst -- **H448: the graph prime number theorem with RH-quality error for the certified
  Ramanujan graphs, prime-cycle form, with no axioms at all** (move 9 of `docs/rh_status.md`, "Next").

  For `P₁₃, P₁₇, P₂₉, P₃₇`, the cubic Cayley graph of `A₅` and the cubic Cayley graph of `PSL(2,7)`: the kernel checks
  that there are no loops (`NB.noLoopChk`) and that `tr A₁ = 0`; then, from the existing certificates, for every `t`
  `|N_{2t+2} − (q^{2t+2} + q)| ≤ err` (`Ram.*_primeE`) and `|N_{2t+3} − (q^{2t+3} + q²)| ≤ err` (`Ram.*_primeO`),
  `N_m = NB.trB N m` the number of closed non-backtracking tailless walks of length `m`, and
  `err = E_m + (q−1)Σ_{1≤k,2k<m} E_{m−2k}`, `E_j = 2(n−1)(j+1)q^{⌈j/2⌉}` (`Ram.errN`).

  Guards: `TDLean/Audit/PureRealWave548.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamPrime

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

theorem paley13_noLoop : NB.noLoopChk (paley 13) = true := by decide +kernel
theorem paley13_tr1 : zeqb (NB.trNb (paley 13) 5 (paley 13).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `paley 13`**: `|N_{2t+2} − (5^{2t+2} + 5)| ≤ err`. -/
theorem paley13_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 5)) (t + t + 2) + zq (Z.ofNat 5) -
        errN (zq (Z.ofNat (paley 13).length)) (zq (Z.ofNat 5)) (zq (Z.ofNat (5 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (paley 13) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 13) (t + t + 2))))
      (qp (zq (Z.ofNat 5)) (t + t + 2) + zq (Z.ofNat 5) +
        errN (zq (Z.ofNat (paley 13).length)) (zq (Z.ofNat 5)) (zq (Z.ofNat (5 - 1))) (t + t)) :=
  prime_even paley13_ram paley13_side paley13_good paley13_noLoop (by decide) (by decide +kernel) paley13_tr1 t

/-- **Prime cycles of odd length on `paley 13`**: `|N_{2t+3} − (5^{2t+3} + 5²)| ≤ err`. -/
theorem paley13_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 5)) (t + t + 3) + zq (Z.ofNat 5) * zq (Z.ofNat 5) -
        errN (zq (Z.ofNat (paley 13).length)) (zq (Z.ofNat 5)) (zq (Z.ofNat (5 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (paley 13) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 13) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 5)) (t + t + 3) + zq (Z.ofNat 5) * zq (Z.ofNat 5) +
        errN (zq (Z.ofNat (paley 13).length)) (zq (Z.ofNat 5)) (zq (Z.ofNat (5 - 1))) (t + t + 1)) :=
  prime_odd paley13_ram paley13_side paley13_good paley13_noLoop (by decide) (by decide +kernel) paley13_tr1 t

theorem paley17_noLoop : NB.noLoopChk (paley 17) = true := by decide +kernel
theorem paley17_tr1 : zeqb (NB.trNb (paley 17) 7 (paley 17).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `paley 17`**: `|N_{2t+2} − (7^{2t+2} + 7)| ≤ err`. -/
theorem paley17_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 7)) (t + t + 2) + zq (Z.ofNat 7) -
        errN (zq (Z.ofNat (paley 17).length)) (zq (Z.ofNat 7)) (zq (Z.ofNat (7 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (paley 17) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 17) (t + t + 2))))
      (qp (zq (Z.ofNat 7)) (t + t + 2) + zq (Z.ofNat 7) +
        errN (zq (Z.ofNat (paley 17).length)) (zq (Z.ofNat 7)) (zq (Z.ofNat (7 - 1))) (t + t)) :=
  prime_even paley17_ram paley17_side paley17_good paley17_noLoop (by decide) (by decide +kernel) paley17_tr1 t

/-- **Prime cycles of odd length on `paley 17`**: `|N_{2t+3} − (7^{2t+3} + 7²)| ≤ err`. -/
theorem paley17_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 7)) (t + t + 3) + zq (Z.ofNat 7) * zq (Z.ofNat 7) -
        errN (zq (Z.ofNat (paley 17).length)) (zq (Z.ofNat 7)) (zq (Z.ofNat (7 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (paley 17) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 17) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 7)) (t + t + 3) + zq (Z.ofNat 7) * zq (Z.ofNat 7) +
        errN (zq (Z.ofNat (paley 17).length)) (zq (Z.ofNat 7)) (zq (Z.ofNat (7 - 1))) (t + t + 1)) :=
  prime_odd paley17_ram paley17_side paley17_good paley17_noLoop (by decide) (by decide +kernel) paley17_tr1 t

theorem paley29_noLoop : NB.noLoopChk (paley 29) = true := by decide +kernel
theorem paley29_tr1 : zeqb (NB.trNb (paley 29) 13 (paley 29).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `paley 29`**: `|N_{2t+2} − (13^{2t+2} + 13)| ≤ err`. -/
theorem paley29_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 13)) (t + t + 2) + zq (Z.ofNat 13) -
        errN (zq (Z.ofNat (paley 29).length)) (zq (Z.ofNat 13)) (zq (Z.ofNat (13 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (paley 29) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 29) (t + t + 2))))
      (qp (zq (Z.ofNat 13)) (t + t + 2) + zq (Z.ofNat 13) +
        errN (zq (Z.ofNat (paley 29).length)) (zq (Z.ofNat 13)) (zq (Z.ofNat (13 - 1))) (t + t)) :=
  prime_even paley29_ram paley29_side paley29_good paley29_noLoop (by decide) (by decide +kernel) paley29_tr1 t

/-- **Prime cycles of odd length on `paley 29`**: `|N_{2t+3} − (13^{2t+3} + 13²)| ≤ err`. -/
theorem paley29_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 13)) (t + t + 3) + zq (Z.ofNat 13) * zq (Z.ofNat 13) -
        errN (zq (Z.ofNat (paley 29).length)) (zq (Z.ofNat 13)) (zq (Z.ofNat (13 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (paley 29) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 29) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 13)) (t + t + 3) + zq (Z.ofNat 13) * zq (Z.ofNat 13) +
        errN (zq (Z.ofNat (paley 29).length)) (zq (Z.ofNat 13)) (zq (Z.ofNat (13 - 1))) (t + t + 1)) :=
  prime_odd paley29_ram paley29_side paley29_good paley29_noLoop (by decide) (by decide +kernel) paley29_tr1 t

theorem paley37_noLoop : NB.noLoopChk (paley 37) = true := by decide +kernel
theorem paley37_tr1 : zeqb (NB.trNb (paley 37) 17 (paley 37).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `paley 37`**: `|N_{2t+2} − (17^{2t+2} + 17)| ≤ err`. -/
theorem paley37_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 17)) (t + t + 2) + zq (Z.ofNat 17) -
        errN (zq (Z.ofNat (paley 37).length)) (zq (Z.ofNat 17)) (zq (Z.ofNat (17 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (paley 37) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 37) (t + t + 2))))
      (qp (zq (Z.ofNat 17)) (t + t + 2) + zq (Z.ofNat 17) +
        errN (zq (Z.ofNat (paley 37).length)) (zq (Z.ofNat 17)) (zq (Z.ofNat (17 - 1))) (t + t)) :=
  prime_even paley37_ram paley37_side paley37_good paley37_noLoop (by decide) (by decide +kernel) paley37_tr1 t

/-- **Prime cycles of odd length on `paley 37`**: `|N_{2t+3} − (17^{2t+3} + 17²)| ≤ err`. -/
theorem paley37_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 17)) (t + t + 3) + zq (Z.ofNat 17) * zq (Z.ofNat 17) -
        errN (zq (Z.ofNat (paley 37).length)) (zq (Z.ofNat 17)) (zq (Z.ofNat (17 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (paley 37) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (paley 37) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 17)) (t + t + 3) + zq (Z.ofNat 17) * zq (Z.ofNat 17) +
        errN (zq (Z.ofNat (paley 37).length)) (zq (Z.ofNat 17)) (zq (Z.ofNat (17 - 1))) (t + t + 1)) :=
  prime_odd paley37_ram paley37_side paley37_good paley37_noLoop (by decide) (by decide +kernel) paley37_tr1 t

theorem a5_noLoop : NB.noLoopChk (a5N) = true := by decide +kernel
theorem a5_tr1 : zeqb (NB.trNb (a5N) 2 (a5N).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `a5N`**: `|N_{2t+2} − (2^{2t+2} + 2)| ≤ err`. -/
theorem a5_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 2)) (t + t + 2) + zq (Z.ofNat 2) -
        errN (zq (Z.ofNat (a5N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (a5N) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (a5N) (t + t + 2))))
      (qp (zq (Z.ofNat 2)) (t + t + 2) + zq (Z.ofNat 2) +
        errN (zq (Z.ofNat (a5N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t)) :=
  prime_even a5_ramN a5_side a5_good a5_noLoop (by decide) (by decide +kernel) a5_tr1 t

/-- **Prime cycles of odd length on `a5N`**: `|N_{2t+3} − (2^{2t+3} + 2²)| ≤ err`. -/
theorem a5_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 2)) (t + t + 3) + zq (Z.ofNat 2) * zq (Z.ofNat 2) -
        errN (zq (Z.ofNat (a5N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (a5N) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (a5N) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 2)) (t + t + 3) + zq (Z.ofNat 2) * zq (Z.ofNat 2) +
        errN (zq (Z.ofNat (a5N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t + 1)) :=
  prime_odd a5_ramN a5_side a5_good a5_noLoop (by decide) (by decide +kernel) a5_tr1 t

theorem psl27_noLoop : NB.noLoopChk (psl27N) = true := by decide +kernel
theorem psl27_tr1 : zeqb (NB.trNb (psl27N) 2 (psl27N).length 1) 0 = true := by decide +kernel

/-- **Prime cycles of even length on `psl27N`**: `|N_{2t+2} − (2^{2t+2} + 2)| ≤ err`. -/
theorem psl27_primeE (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 2)) (t + t + 2) + zq (Z.ofNat 2) -
        errN (zq (Z.ofNat (psl27N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t))
      (zq (Z.ofNat (NB.trB (psl27N) (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (psl27N) (t + t + 2))))
      (qp (zq (Z.ofNat 2)) (t + t + 2) + zq (Z.ofNat 2) +
        errN (zq (Z.ofNat (psl27N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t)) :=
  prime_even psl27_ramN psl27_side psl27_good psl27_noLoop (by decide) (by decide +kernel) psl27_tr1 t

/-- **Prime cycles of odd length on `psl27N`**: `|N_{2t+3} − (2^{2t+3} + 2²)| ≤ err`. -/
theorem psl27_primeO (t : Nat) :
    Q.Le (qp (zq (Z.ofNat 2)) (t + t + 3) + zq (Z.ofNat 2) * zq (Z.ofNat 2) -
        errN (zq (Z.ofNat (psl27N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB (psl27N) (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB (psl27N) (t + t + 1 + 2))))
      (qp (zq (Z.ofNat 2)) (t + t + 3) + zq (Z.ofNat 2) * zq (Z.ofNat 2) +
        errN (zq (Z.ofNat (psl27N).length)) (zq (Z.ofNat 2)) (zq (Z.ofNat (2 - 1))) (t + t + 1)) :=
  prime_odd psl27_ramN psl27_side psl27_good psl27_noLoop (by decide) (by decide +kernel) psl27_tr1 t

end Ram

end TDLean.PureReal
