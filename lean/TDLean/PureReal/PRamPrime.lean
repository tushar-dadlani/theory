/-
  TDLean.PureReal.PRamPrime -- **H447: the graph prime number theorem with RH-quality error, in the prime-cycle
  form, for every certified Ramanujan graph, with no axioms at all** (move 9 of `docs/rh_status.md`, "Next").

  `N_m = tr(Bᵐ)` (`NB.trB`) counts the closed non-backtracking tailless walks of length `m`. By the tail correction
  (`NB.tail_thm_trAL`, other agent, H469) `N_m + (q−1)·Σ_{1≤k, 2k<m} tr A_{m−2k} = tr A_m`; every `tr A_j` (`j ≥ 2`)
  is `(q+1)q^{j−1}` up to `E_j = 2(n−1)(j+1)q^{⌈j/2⌉}` (`Ram.nb_walks`), and `tr A₁ = 0` (no loops). Hence
  * `Ram.term_bound`, `Ram.ts_bound`: two-sided bounds for every term and for the tail sum (`NB.ts`);
  * **`Ram.nb_prime`**: `|N_{m+2} − main| ≤ E_{m+2} + (q−1)·ΣE` (`Ram.cts`, `Ram.eN`), by `Ram.nm_of_tail`;
  * **`Ram.main_even`, `Ram.main_odd`**: the main term is exactly `q^m + q` for even `m ≥ 2` and `q^m + q²` for odd
    `m ≥ 3` (the `q` resp. `q²` come from the trivial eigenvalue and from `tr A₁ = 0`);
  * **`Ram.prime_even`, `Ram.prime_odd`**: `|N_m − (q^m + q)| ≤ err m`, `|N_m − (q^m + q²)| ≤ err m`, with
    `err m = E_m + (q−1)Σ_{1≤k,2k<m} E_{m−2k} = O(n·m²·q^{m/2})`.

  Guards: `TDLean/Audit/PureRealWave547.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamNbInst
import TDLean.PureReal.PNbTailThm308

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Half-ceilings -/

/-- `⌈j/2⌉`. -/
def hc : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => hc j + 1

/-- `j mod 2`. -/
def par : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => par j

theorem hc_par : ∀ j, j + par j = hc j + hc j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    show j + 2 + par j = (hc j + 1) + (hc j + 1)
    rw [Nat.add_right_comm j 2 (par j), hc_par j]
    show hc j + hc j + 2 = hc j + 1 + (hc j + 1)
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1 (hc j) 1, Nat.add_comm 1 (hc j), Nat.add_assoc]

/-! ## Terms -/

/-- The main term of `tr A_j`: `0` for `j ≤ 1`, `q^j + q^{j−1}` for `j ≥ 2`. -/
def cN (q : Q) : Nat → Q
  | 0 => 0
  | 1 => 0
  | m + 2 => qp q (m + 2) + qp q (m + 1)

/-- The error of `tr A_j`: `0` for `j ≤ 1`, `2(n−1)(j+1)q^{⌈j/2⌉}` for `j ≥ 2`. -/
def eN (n q : Q) : Nat → Q
  | 0 => 0
  | 1 => 0
  | m + 2 => (n - 1) * (zq (Z.ofNat (m + 3)) * qp q (hc (m + 2)) + zq (Z.ofNat (m + 3)) * qp q (hc (m + 2)))

/-- `Σ_{1≤k, 2k<m} f (m − 2k)`, as `NB.ts`. -/
def cts (f : Nat → Q) : Nat → Q
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | m + 3 => f (m + 1) + cts f (m + 1)

/-- **Every term**: `|tr A_j − c_j| ≤ e_j` for `j ≥ 1`. -/
theorem term_bound {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    (h1 : zeqb (NB.trNb N q N.length 1) 0 = true) : ∀ j, 1 ≤ j →
    Q.Le (cN (zq (Z.ofNat q)) j - eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) j) (zq (Z.ofNat (NB.trAL N q j))) ∧
    Q.Le (zq (Z.ofNat (NB.trAL N q j))) (cN (zq (Z.ofNat q)) j + eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) j)
  | 0, h0 => absurd h0 (Nat.not_succ_le_zero 0)
  | 1, _ => by
    have e : Q.Eqv (zq (Z.ofNat (NB.trAL N q 1))) 0 :=
      zq_eqv (Z.eqv_trans (NB.trAL_eq (NB.goodChk_sound hg) 1) (zeqb_sound h1))
    exact ⟨Q.le_of_eqv_of_le (show Q.Eqv (0 : Q) (0 - 0) by pring) (Q.le_of_le_of_eqv (Q.le_refl 0) (Q.eqv_symm' e)),
      Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.le_of_eqv' (show Q.Eqv (0 : Q) (0 + 0) by pring))⟩
  | m + 2, _ => by
    have hw := nb_walks hR h hg hq hn0 (hd := hc_par (m + 2))
    have e : Q.Eqv (zq (NB.trNb N q N.length (m + 2))) (zq (Z.ofNat (NB.trAL N q (m + 2)))) :=
      zq_eqv (Z.eqv_symm (NB.trAL_eq (NB.goodChk_sound hg) (m + 2)))
    exact ⟨Q.le_of_le_of_eqv hw.1 e, Q.le_of_eqv_of_le e hw.2⟩

theorem zq_nat_add (a b : Nat) : Q.Eqv (zq (Z.ofNat (a + b))) (zq (Z.ofNat a) + zq (Z.ofNat b)) :=
  Q.eqv_trans' (zq_eqv (Z.ofNat_add a b)) (Q.eqv_symm' (Q.ofZ_add _ _))

/-- **The tail sum**: `|Σ tr A_{m−2k} − Σ c_{m−2k}| ≤ Σ e_{m−2k}`. -/
theorem ts_bound {C : Nat → Nat} {c e : Nat → Q}
    (h : ∀ j, 1 ≤ j → Q.Le (c j - e j) (zq (Z.ofNat (C j))) ∧ Q.Le (zq (Z.ofNat (C j))) (c j + e j)) :
    ∀ m, Q.Le (cts c m - cts e m) (zq (Z.ofNat (NB.ts C m))) ∧ Q.Le (zq (Z.ofNat (NB.ts C m))) (cts c m + cts e m)
  | 0 => ⟨show Q.Le (0 - 0) (zq (Z.ofNat 0)) from Q.le_of_eqv' (by pring),
    show Q.Le (zq (Z.ofNat 0)) (0 + 0) from Q.le_of_eqv' (by pring)⟩
  | 1 => ⟨show Q.Le (0 - 0) (zq (Z.ofNat 0)) from Q.le_of_eqv' (by pring),
    show Q.Le (zq (Z.ofNat 0)) (0 + 0) from Q.le_of_eqv' (by pring)⟩
  | 2 => ⟨show Q.Le (0 - 0) (zq (Z.ofNat 0)) from Q.le_of_eqv' (by pring),
    show Q.Le (zq (Z.ofNat 0)) (0 + 0) from Q.le_of_eqv' (by pring)⟩
  | m + 3 => by
    have ht := h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have ih := ts_bound h (m + 1)
    have e1 : Q.Eqv (zq (Z.ofNat (NB.ts C (m + 3)))) (zq (Z.ofNat (C (m + 1))) + zq (Z.ofNat (NB.ts C (m + 1)))) :=
      zq_nat_add _ _
    constructor
    · refine Q.le_of_le_of_eqv (Q.le_of_eqv_of_le ?_ (Q.add_le_add ht.1 ih.1)) (Q.eqv_symm' e1)
      show Q.Eqv (c (m + 1) - e (m + 1) + (cts c (m + 1) - cts e (m + 1))) (c (m + 1) + cts c (m + 1) - (e (m + 1) + cts e (m + 1)))
      generalize c (m + 1) = A0; generalize e (m + 1) = B0; generalize cts c (m + 1) = C0; generalize cts e (m + 1) = D0; pring
    · refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_of_le_of_eqv (Q.add_le_add ht.2 ih.2) ?_)
      show Q.Eqv (c (m + 1) + e (m + 1) + (cts c (m + 1) + cts e (m + 1))) (c (m + 1) + cts c (m + 1) + (e (m + 1) + cts e (m + 1)))
      generalize c (m + 1) = A0; generalize e (m + 1) = B0; generalize cts c (m + 1) = C0; generalize cts e (m + 1) = D0; pring

/-! ## The prime-cycle counts -/

/-- **`|N_{m+2} − (c − (q−1)·Σc)| ≤ e + (q−1)·Σe`** for every certified Ramanujan graph without loops. -/
theorem nb_prime {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hl : NB.noLoopChk N = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    (h1 : zeqb (NB.trNb N q N.length 1) 0 = true) (m : Nat) :
    Q.Le ((cN (zq (Z.ofNat q)) (m + 2) - zq (Z.ofNat (q - 1)) * cts (cN (zq (Z.ofNat q))) (m + 2)) -
        (eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (m + 2) +
          zq (Z.ofNat (q - 1)) * cts (eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q))) (m + 2)))
      (zq (Z.ofNat (NB.trB N (m + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB N (m + 2))))
      ((cN (zq (Z.ofNat q)) (m + 2) - zq (Z.ofNat (q - 1)) * cts (cN (zq (Z.ofNat q))) (m + 2)) +
        (eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (m + 2) +
          zq (Z.ofNat (q - 1)) * cts (eN (zq (Z.ofNat N.length)) (zq (Z.ofNat q))) (m + 2))) := by
  have hT := term_bound hR h hg hq hn0 h1
  have hS := ts_bound (C := NB.trAL N q) hT (m + 2)
  have hid := NB.tail_thm_trAL (NB.goodChk_sound hg) (NB.noLoopChk_sound hl) hq (m + 2) (Nat.le_add_left 1 (m + 1))
  rw [NB.tailSum_ts] at hid
  have hId : Q.Eqv (zq (Z.ofNat (NB.trB N (m + 2))) + zq (Z.ofNat (q - 1)) * zq (Z.ofNat (NB.ts (NB.trAL N q) (m + 2))))
      (zq (Z.ofNat (NB.trAL N q (m + 2)))) := by
    rw [← hid]
    exact Q.eqv_symm' (Q.eqv_trans' (zq_nat_add _ _) (Q.add_respects (Q.eqv_refl' _) (zq_mul_nat _ _)))
  have hT2 := hT (m + 2) (Nat.le_add_left 1 (m + 1))
  exact nm_of_tail hId (Q.ofNat_nonneg _) hT2.1 hT2.2 hS.1 hS.2

/-! ## The main term in closed form -/

theorem zq_pred {q : Nat} (hq : 1 ≤ q) : Q.Eqv (zq (Z.ofNat (q - 1))) (zq (Z.ofNat q) - 1) := by
  cases q with
  | zero => exact absurd hq (Nat.not_succ_le_zero 0)
  | succ q =>
    show Q.Eqv (zq (Z.ofNat q)) (zq (Z.ofNat (q + 1)) - 1)
    refine Q.eqv_trans' ?_ (Q.sub_respects (Q.eqv_symm' (zq_succ q)) (Q.eqv_refl' 1))
    generalize zq (Z.ofNat q) = X; pring

/-- The main term `c_m − (q − 1)·Σ_{1≤k,2k<m} c_{m−2k}`, at `m + 2`. -/
def mainN (q : Q) (m : Nat) : Q := cN q (m + 2) - (q - 1) * cts (cN q) (m + 2)

theorem main_step (q : Q) (m : Nat) : Q.Eqv (mainN q (m + 2)) (mainN q m + (qp q (m + 4) - qp q (m + 2))) := by
  show Q.Eqv (qp q (m + 4) + qp q (m + 3) - (q - 1) * (cN q (m + 2) + cts (cN q) (m + 2)))
    (qp q (m + 2) + qp q (m + 1) - (q - 1) * cts (cN q) (m + 2) + (qp q (m + 4) - qp q (m + 2)))
  show Q.Eqv (qp q (m + 1) * q * q * q + qp q (m + 1) * q * q - (q - 1) * ((qp q (m + 1) * q + qp q (m + 1)) + cts (cN q) (m + 2)))
    (qp q (m + 1) * q + qp q (m + 1) - (q - 1) * cts (cN q) (m + 2) + (qp q (m + 1) * q * q * q - qp q (m + 1) * q))
  generalize qp q (m + 1) = P; generalize cts (cN q) (m + 2) = C0; generalize q = Q0; pring

/-- **Even `m ≥ 2`: the main term is `q^m + q`.** -/
theorem main_even (q : Q) : ∀ t, Q.Eqv (mainN q (t + t)) (qp q (t + t + 2) + q)
  | 0 => by
    show Q.Eqv (1 * q * q + 1 * q - (q - 1) * 0) (1 * q * q + q)
    generalize q = Q0; pring
  | t + 1 => by
    have e : t + 1 + (t + 1) = (t + t) + 2 := by nring
    rw [e]
    refine Q.eqv_trans' (main_step q (t + t)) (Q.eqv_trans' (Q.add_respects (main_even q t) (Q.eqv_refl' _)) ?_)
    generalize qp q (t + t + 4) = A0; generalize qp q (t + t + 2) = B0; generalize q = Q0; pring

/-- **Odd `m ≥ 3`: the main term is `q^m + q²`.** -/
theorem main_odd (q : Q) : ∀ t, Q.Eqv (mainN q (t + t + 1)) (qp q (t + t + 3) + q * q)
  | 0 => by
    show Q.Eqv (1 * q * q * q + 1 * q * q - (q - 1) * (0 + 0)) (1 * q * q * q + q * q)
    generalize q = Q0; pring
  | t + 1 => by
    have e : t + 1 + (t + 1) + 1 = (t + t + 1) + 2 := by nring
    rw [e]
    refine Q.eqv_trans' (main_step q (t + t + 1)) (Q.eqv_trans' (Q.add_respects (main_odd q t) (Q.eqv_refl' _)) ?_)
    rw [show t + t + 1 + 4 = t + 1 + (t + 1) + 3 by nring, show t + t + 1 + 2 = t + t + 3 by nring]
    rw [show t + 1 + (t + 1) + 3 = t + t + 3 + 2 by nring]
    generalize qp q (t + t + 3 + 2) = A0; generalize qp q (t + t + 3) = B0; generalize q = Q0; pring

/-- The error `E_m + (q−1)·Σ_{1≤k,2k<m} E_{m−2k}`, at `m + 2`. -/
def errN (n q : Q) (r : Q) (m : Nat) : Q := eN n q (m + 2) + r * cts (eN n q) (m + 2)

theorem prime_gen {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hl : NB.noLoopChk N = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    (h1 : zeqb (NB.trNb N q N.length 1) 0 = true) (m : Nat) {M : Q} (hM : Q.Eqv (mainN (zq (Z.ofNat q)) m) M) :
    Q.Le (M - errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) m) (zq (Z.ofNat (NB.trB N (m + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB N (m + 2)))) (M + errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) m) := by
  have hp := nb_prime hR h hg hl hq hn0 h1 m
  have e : Q.Eqv (cN (zq (Z.ofNat q)) (m + 2) - zq (Z.ofNat (q - 1)) * cts (cN (zq (Z.ofNat q))) (m + 2)) M :=
    Q.eqv_trans' (Q.sub_respects (Q.eqv_refl' _) (Q.mul_respects (zq_pred hq) (Q.eqv_refl' _))) hM
  exact ⟨Q.le_of_eqv_of_le (Q.sub_respects e (Q.eqv_refl' _)) hp.1,
    Q.le_of_le_of_eqv hp.2 (Q.add_respects e (Q.eqv_refl' _))⟩

/-- **The graph prime number theorem, even lengths**: `|N_{2t+2} − (q^{2t+2} + q)| ≤ err`. -/
theorem prime_even {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hl : NB.noLoopChk N = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    (h1 : zeqb (NB.trNb N q N.length 1) 0 = true) (t : Nat) :
    Q.Le (qp (zq (Z.ofNat q)) (t + t + 2) + zq (Z.ofNat q) - errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) (t + t))
      (zq (Z.ofNat (NB.trB N (t + t + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB N (t + t + 2))))
      (qp (zq (Z.ofNat q)) (t + t + 2) + zq (Z.ofNat q) + errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) (t + t)) :=
  prime_gen hR h hg hl hq hn0 h1 (t + t) (main_even _ t)

/-- **The graph prime number theorem, odd lengths**: `|N_{2t+3} − (q^{2t+3} + q²)| ≤ err`. -/
theorem prime_odd {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q) (h : sideChk N q = true)
    (hg : NB.goodChk N q = true) (hl : NB.noLoopChk N = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    (h1 : zeqb (NB.trNb N q N.length 1) 0 = true) (t : Nat) :
    Q.Le (qp (zq (Z.ofNat q)) (t + t + 3) + zq (Z.ofNat q) * zq (Z.ofNat q) -
        errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) (t + t + 1))
      (zq (Z.ofNat (NB.trB N (t + t + 1 + 2)))) ∧
    Q.Le (zq (Z.ofNat (NB.trB N (t + t + 1 + 2))))
      (qp (zq (Z.ofNat q)) (t + t + 3) + zq (Z.ofNat q) * zq (Z.ofNat q) +
        errN (zq (Z.ofNat N.length)) (zq (Z.ofNat q)) (zq (Z.ofNat (q - 1))) (t + t + 1)) :=
  prime_gen hR h hg hl hq hn0 h1 (t + t + 1) (main_odd _ t)


end Ram

end TDLean.PureReal
