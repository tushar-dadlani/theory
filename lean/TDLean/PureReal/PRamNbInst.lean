/-
  TDLean.PureReal.PRamNbInst -- **H446: the graph prime number theorem with RH-quality error for the certified
  Ramanujan graphs, with no axioms at all** (move 9 of `docs/rh_status.md`, "Next": the growth rung).

  For `P₁₃, P₁₇, P₂₉, P₃₇`, the cubic Cayley graph of `A₅` and the cubic Cayley graph of `PSL(2,7)`, from their existing
  certificates and side checks (`PRamMomInst`), no new spectra: for every `m`, `h`, `d` with `m + 2 + d = 2h`,
  `|tr A_{m+2} − (q+1)q^{m+1}| ≤ 2(n − 1)(m + 3) q^h` (`Ram.*_nb`, by `Ram.nb_trace`), where `tr A_{m+2}` counts the
  closed non-backtracking walks of length `m + 2` (vertex form `Ram.trNbV`), and the same for the walk count
  `NB.trNb N q n (m+2)` itself (`Ram.*_nbW`, through `Ram.trNbV_bridge`; the graphs pass `NB.goodChk`).
  * **`Ram.nm_of_tail`**: the step that will give the prime-cycle counts `N_m`: from the tail identity
    `N_m + (q−1)·S = tr A_m` (`NB.TailId`, open in general as `NB.TailConj`) and two-sided bounds on `tr A_m` and on
    the tail sum `S`, the same bound holds for `N_m` with main term `c − (q−1)·c_S` and error `E + (q−1)·E_S`.

  Guards: `TDLean/Audit/PureRealWave546.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamNbTrace
import TDLean.PureReal.PRamNbBridge
import TDLean.PureReal.PRamMomInst

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram


/-! ## The walk-count form -/

/-- **The growth rung for the walk count** `NB.trNb` (closed non-backtracking walks of length `m + 2`). -/
theorem nb_walks {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hq : 1 ≤ q) (hn0 : 0 < N.length) {m hh d : Nat} (hd : m + 2 + d = hh + hh) :
    Q.Le (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1) -
        (zq (Z.ofNat N.length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) hh + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) hh))
      (zq (NB.trNb N q N.length (m + 2))) ∧
    Q.Le (zq (NB.trNb N q N.length (m + 2)))
      (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1) +
        (zq (Z.ofNat N.length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) hh + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) hh)) := by
  have hb := trNbV_bridge (NB.good_inRange (NB.goodChk_sound hg)) q m
  have ht := nb_trace hR (band h).1 (band h).2 hq hn0 hd
  exact ⟨Q.le_of_le_of_eqv ht.1 hb, Q.le_of_eqv_of_le hb ht.2⟩

/-- **The tail step** (to be fed with `NB.TailId` once `NB.TailConj` is proved): `N + r·S = T`, `r ≥ 0`,
  `|T − c| ≤ E`, `|S − c'| ≤ E'` give `|N − (c − r·c')| ≤ E + r·E'`. -/
theorem nm_of_tail {Nm S T r c c' E E' : Q} (hId : Q.Eqv (Nm + r * S) T) (hr : Q.Le 0 r)
    (hT1 : Q.Le (c - E) T) (hT2 : Q.Le T (c + E)) (hS1 : Q.Le (c' - E') S) (hS2 : Q.Le S (c' + E')) :
    Q.Le ((c - r * c') - (E + r * E')) Nm ∧ Q.Le Nm ((c - r * c') + (E + r * E')) := by
  have ml : ∀ {a b : Q}, Q.Le a b → Q.Le (r * a) (r * b) := fun {a b} h =>
    q_le_of_sub_nonneg (Q.le_of_le_of_eqv (q_mul_nonneg hr (q_sub_nonneg h))
      (by generalize r = R0; generalize a = A0; generalize b = B0; pring))
  have hN : Q.Eqv Nm (T + -(r * S)) := by
    refine Q.eqv_trans' ?_ (Q.add_respects hId (Q.eqv_refl' _))
    generalize Nm = A0; generalize r * S = B0; pring
  have nl : ∀ {a b : Q}, Q.Le a b → Q.Le (-b) (-a) := fun {a b} h => by
    have := Q.add_le_add h (Q.le_refl (-a + -b))
    exact Q.le_of_eqv_of_le (by generalize a = A0; generalize b = B0; pring)
      (Q.le_of_le_of_eqv this (by generalize a = A0; generalize b = B0; pring))
  constructor
  · refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm' hN)
    refine Q.le_of_eqv_of_le ?_ (Q.add_le_add hT1 (nl (ml hS2)))
    generalize c = C0; generalize c' = C1; generalize E = E0; generalize E' = E1; generalize r = R0; pring
  · refine Q.le_of_eqv_of_le (Q.eqv_symm' hN) ?_
    refine Q.le_of_le_of_eqv (Q.add_le_add hT2 (nl (ml hS1))) ?_
    generalize c = C0; generalize c' = C1; generalize E = E0; generalize E' = E1; generalize r = R0; pring

/-- **Closed non-backtracking walks on `paley 13`**: `|tr A_{m+2} − 6·5^{m+1}| ≤ 2(n − 1)(m + 3)·5^h`. -/
theorem paley13_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 5)) (m + 2) + qp (zq (Z.ofNat 5)) (m + 1) -
        (zq (Z.ofNat (paley 13).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h))
      (trNbV (adjRows (paley 13)) (zq (Z.ofNat 5)) m (unitsQ (paley 13).length)) ∧
    Q.Le (trNbV (adjRows (paley 13)) (zq (Z.ofNat 5)) m (unitsQ (paley 13).length))
      (qp (zq (Z.ofNat 5)) (m + 2) + qp (zq (Z.ofNat 5)) (m + 1) +
        (zq (Z.ofNat (paley 13).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h)) :=
  nb_trace paley13_ram (band paley13_side).1 (band paley13_side).2 (by decide) (by decide +kernel) hd

/-- **Closed non-backtracking walks on `paley 17`**: `|tr A_{m+2} − 8·7^{m+1}| ≤ 2(n − 1)(m + 3)·7^h`. -/
theorem paley17_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 7)) (m + 2) + qp (zq (Z.ofNat 7)) (m + 1) -
        (zq (Z.ofNat (paley 17).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h))
      (trNbV (adjRows (paley 17)) (zq (Z.ofNat 7)) m (unitsQ (paley 17).length)) ∧
    Q.Le (trNbV (adjRows (paley 17)) (zq (Z.ofNat 7)) m (unitsQ (paley 17).length))
      (qp (zq (Z.ofNat 7)) (m + 2) + qp (zq (Z.ofNat 7)) (m + 1) +
        (zq (Z.ofNat (paley 17).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h)) :=
  nb_trace paley17_ram (band paley17_side).1 (band paley17_side).2 (by decide) (by decide +kernel) hd

/-- **Closed non-backtracking walks on `paley 29`**: `|tr A_{m+2} − 14·13^{m+1}| ≤ 2(n − 1)(m + 3)·13^h`. -/
theorem paley29_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 13)) (m + 2) + qp (zq (Z.ofNat 13)) (m + 1) -
        (zq (Z.ofNat (paley 29).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h))
      (trNbV (adjRows (paley 29)) (zq (Z.ofNat 13)) m (unitsQ (paley 29).length)) ∧
    Q.Le (trNbV (adjRows (paley 29)) (zq (Z.ofNat 13)) m (unitsQ (paley 29).length))
      (qp (zq (Z.ofNat 13)) (m + 2) + qp (zq (Z.ofNat 13)) (m + 1) +
        (zq (Z.ofNat (paley 29).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h)) :=
  nb_trace paley29_ram (band paley29_side).1 (band paley29_side).2 (by decide) (by decide +kernel) hd

/-- **Closed non-backtracking walks on `paley 37`**: `|tr A_{m+2} − 18·17^{m+1}| ≤ 2(n − 1)(m + 3)·17^h`. -/
theorem paley37_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 17)) (m + 2) + qp (zq (Z.ofNat 17)) (m + 1) -
        (zq (Z.ofNat (paley 37).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h))
      (trNbV (adjRows (paley 37)) (zq (Z.ofNat 17)) m (unitsQ (paley 37).length)) ∧
    Q.Le (trNbV (adjRows (paley 37)) (zq (Z.ofNat 17)) m (unitsQ (paley 37).length))
      (qp (zq (Z.ofNat 17)) (m + 2) + qp (zq (Z.ofNat 17)) (m + 1) +
        (zq (Z.ofNat (paley 37).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h)) :=
  nb_trace paley37_ram (band paley37_side).1 (band paley37_side).2 (by decide) (by decide +kernel) hd

/-- **Closed non-backtracking walks on `a5N`**: `|tr A_{m+2} − 3·2^{m+1}| ≤ 2(n − 1)(m + 3)·2^h`. -/
theorem a5_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) -
        (zq (Z.ofNat (a5N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h))
      (trNbV (adjRows (a5N)) (zq (Z.ofNat 2)) m (unitsQ (a5N).length)) ∧
    Q.Le (trNbV (adjRows (a5N)) (zq (Z.ofNat 2)) m (unitsQ (a5N).length))
      (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) +
        (zq (Z.ofNat (a5N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h)) :=
  nb_trace a5_ramN (band a5_side).1 (band a5_side).2 (by decide) (by decide +kernel) hd

/-- **Closed non-backtracking walks on `psl27N`**: `|tr A_{m+2} − 3·2^{m+1}| ≤ 2(n − 1)(m + 3)·2^h`. -/
theorem psl27_nb {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) -
        (zq (Z.ofNat (psl27N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h))
      (trNbV (adjRows (psl27N)) (zq (Z.ofNat 2)) m (unitsQ (psl27N).length)) ∧
    Q.Le (trNbV (adjRows (psl27N)) (zq (Z.ofNat 2)) m (unitsQ (psl27N).length))
      (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) +
        (zq (Z.ofNat (psl27N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h)) :=
  nb_trace psl27_ramN (band psl27_side).1 (band psl27_side).2 (by decide) (by decide +kernel) hd

theorem paley13_good : NB.goodChk (paley 13) 5 = true := by decide +kernel

/-- **Closed non-backtracking walks on `paley 13`, as walk counts**:
  `|#{closed NB walks of length m+2} − 6·5^{m+1}| ≤ 2(n − 1)(m + 3)·5^h`. -/
theorem paley13_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 5)) (m + 2) + qp (zq (Z.ofNat 5)) (m + 1) -
        (zq (Z.ofNat (paley 13).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h))
      (zq (NB.trNb (paley 13) 5 (paley 13).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (paley 13) 5 (paley 13).length (m + 2)))
      (qp (zq (Z.ofNat 5)) (m + 2) + qp (zq (Z.ofNat 5)) (m + 1) +
        (zq (Z.ofNat (paley 13).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 5)) h)) :=
  nb_walks paley13_ram paley13_side paley13_good (by decide) (by decide +kernel) hd

theorem paley17_good : NB.goodChk (paley 17) 7 = true := by decide +kernel

/-- **Closed non-backtracking walks on `paley 17`, as walk counts**:
  `|#{closed NB walks of length m+2} − 8·7^{m+1}| ≤ 2(n − 1)(m + 3)·7^h`. -/
theorem paley17_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 7)) (m + 2) + qp (zq (Z.ofNat 7)) (m + 1) -
        (zq (Z.ofNat (paley 17).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h))
      (zq (NB.trNb (paley 17) 7 (paley 17).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (paley 17) 7 (paley 17).length (m + 2)))
      (qp (zq (Z.ofNat 7)) (m + 2) + qp (zq (Z.ofNat 7)) (m + 1) +
        (zq (Z.ofNat (paley 17).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 7)) h)) :=
  nb_walks paley17_ram paley17_side paley17_good (by decide) (by decide +kernel) hd

theorem paley29_good : NB.goodChk (paley 29) 13 = true := by decide +kernel

/-- **Closed non-backtracking walks on `paley 29`, as walk counts**:
  `|#{closed NB walks of length m+2} − 14·13^{m+1}| ≤ 2(n − 1)(m + 3)·13^h`. -/
theorem paley29_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 13)) (m + 2) + qp (zq (Z.ofNat 13)) (m + 1) -
        (zq (Z.ofNat (paley 29).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h))
      (zq (NB.trNb (paley 29) 13 (paley 29).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (paley 29) 13 (paley 29).length (m + 2)))
      (qp (zq (Z.ofNat 13)) (m + 2) + qp (zq (Z.ofNat 13)) (m + 1) +
        (zq (Z.ofNat (paley 29).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 13)) h)) :=
  nb_walks paley29_ram paley29_side paley29_good (by decide) (by decide +kernel) hd

theorem paley37_good : NB.goodChk (paley 37) 17 = true := by decide +kernel

/-- **Closed non-backtracking walks on `paley 37`, as walk counts**:
  `|#{closed NB walks of length m+2} − 18·17^{m+1}| ≤ 2(n − 1)(m + 3)·17^h`. -/
theorem paley37_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 17)) (m + 2) + qp (zq (Z.ofNat 17)) (m + 1) -
        (zq (Z.ofNat (paley 37).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h))
      (zq (NB.trNb (paley 37) 17 (paley 37).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (paley 37) 17 (paley 37).length (m + 2)))
      (qp (zq (Z.ofNat 17)) (m + 2) + qp (zq (Z.ofNat 17)) (m + 1) +
        (zq (Z.ofNat (paley 37).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 17)) h)) :=
  nb_walks paley37_ram paley37_side paley37_good (by decide) (by decide +kernel) hd

theorem a5_good : NB.goodChk (a5N) 2 = true := by decide +kernel

/-- **Closed non-backtracking walks on `a5N`, as walk counts**:
  `|#{closed NB walks of length m+2} − 3·2^{m+1}| ≤ 2(n − 1)(m + 3)·2^h`. -/
theorem a5_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) -
        (zq (Z.ofNat (a5N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h))
      (zq (NB.trNb (a5N) 2 (a5N).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (a5N) 2 (a5N).length (m + 2)))
      (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) +
        (zq (Z.ofNat (a5N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h)) :=
  nb_walks a5_ramN a5_side a5_good (by decide) (by decide +kernel) hd

theorem psl27_good : NB.goodChk (psl27N) 2 = true := by decide +kernel

/-- **Closed non-backtracking walks on `psl27N`, as walk counts**:
  `|#{closed NB walks of length m+2} − 3·2^{m+1}| ≤ 2(n − 1)(m + 3)·2^h`. -/
theorem psl27_nbW {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) -
        (zq (Z.ofNat (psl27N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h))
      (zq (NB.trNb (psl27N) 2 (psl27N).length (m + 2))) ∧
    Q.Le (zq (NB.trNb (psl27N) 2 (psl27N).length (m + 2)))
      (qp (zq (Z.ofNat 2)) (m + 2) + qp (zq (Z.ofNat 2)) (m + 1) +
        (zq (Z.ofNat (psl27N).length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat 2)) h)) :=
  nb_walks psl27_ramN psl27_side psl27_good (by decide) (by decide +kernel) hd

end Ram

end TDLean.PureReal
