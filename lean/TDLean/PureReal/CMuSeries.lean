/-
  TDLean.PureReal.CMuSeries -- **H103: `ζ(s) · Σ μ(n) n^{−s} = 1` and `‖ζ(s)‖ ≥ 1/(2j+6)` on `Re s ≥ 1 + 1/(j+1)`, with
  no axioms at all** (the parts of `TDLean.Constructive.CxMuSeries`, `CxZetaLowMu` the RH chain uses), on the Möbius
  function of `TDLean.Factor.PureMobius` / `PureMertens`: `μ(n) ∈ {I, N, F}` read as `1, −1, 0` (`C.cxSym`), signed
  sums `(plus, minus)` read as complex numbers (`C.cxPair`).
  * the Dirichlet product of `n^{−s}` and `μ(n)n^{−s}` is the unit sequence (`C.dconv_eq`): the inner sum over the
    first factor picks the cofactor when `e + 1 ∣ n + 1` (`C.dsum_pick`, decided by `decDvd`, no `%`), and the
    remaining divisor sum is `Σ_{d ∣ n+1} μ(d)` in range form (`Factor.Pure.musum_divisors_range`), which is `1` or `0`
    (`mobius_inversion_one`, `mobius_inversion`);
  * **`C.zeta_muSer`**: `ζ(s) U(s) = 1` with `U(s) = Σ μ(n) n^{−s}` (`C.muSer`), and **`C.zeta_lower`** with rate `C.zK`.
  Changed from the original: `μ` is the symbol-valued `Factor.Pure.muNat` instead of the integer-valued
  `FactorGraph.muNat`, so `C.muT` is `cxSym (muNat (n+1)) · n^{−s}`; the unit sequence is `C.dlt`.

  Guards: `TDLean/Audit/PureRealWave143.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFdPoint
import TDLean.Factor.PureMertens

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Symbols and signed sums as complex numbers -/

/-- `I, N, F ↦ 1, −1, 0`. -/
def cxSym : TDLean.Factor.Pure.Sym → C
  | .I => ofR (R.ofQ 1)
  | .N => ofR (R.ofQ (-1))
  | .F => ofR (R.ofQ 0)

/-- A signed sum `(plus, minus)` as `plus − minus`. -/
def cxPair (p : Nat × Nat) : C := ofR (R.ofQ (qn p.1 + -qn p.2))

theorem cxPair_padd (p q : Nat × Nat) :
    Eqv (cxPair (TDLean.Factor.Pure.padd p q)) (cxPair p + cxPair q) :=
  ⟨RE.eqv [] (e1 := .const (qn (p.1 + q.1) + -qn (p.2 + q.2)))
      (e2 := .add (.const (qn p.1 + -qn p.2)) (.const (qn q.1 + -qn q.2))) fun _ => by
        show Q.Eqv (qn (p.1 + q.1) + -qn (p.2 + q.2)) (qn p.1 + -qn p.2 + (qn q.1 + -qn q.2))
        generalize p.1 = a; generalize p.2 = b; generalize q.1 = c; generalize q.2 = d; pring,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide⟩

theorem esum_rsum (g : Nat → Nat × Nat) :
    ∀ N, Eqv (esum (fun e => cxPair (g (e + 1))) N) (cxPair (TDLean.Factor.Pure.rsum g N))
  | 0 => ⟨R.ofQ_eqv (show Q.Eqv 0 (qn 0 + -qn 0) by decide), R.eqv_refl _⟩
  | N + 1 => eqv_trans (add_respects (esum_rsum g N) (eqv_refl _)) (eqv_symm (cxPair_padd _ _))

theorem cxPair_zero {p : Nat × Nat} (h : p.1 = p.2) : Eqv (cxPair p) (ofR (R.ofQ 0)) := by
  refine ⟨?_, R.eqv_refl _⟩
  show R.Eqv (R.ofQ (qn p.1 + -qn p.2)) (R.ofQ 0)
  rw [h]
  exact R.ofQ_eqv (by generalize p.2 = a; pring)

/-- `G` if decided true, `0` otherwise. -/
def pickC {p : Prop} : Decidable p → C → C
  | isTrue _, G => G
  | isFalse _, _ => ofR (R.ofQ 0)

theorem sym_one : ∀ s : TDLean.Factor.Pure.Sym,
    Eqv (cxSym s) (cxPair (TDLean.Factor.Pure.nsmul 1 (TDLean.Factor.Pure.val s)))
  | .I => ⟨R.ofQ_eqv (show Q.Eqv 1 (qn (1 * 1) + -qn (1 * 0)) by decide), R.eqv_refl _⟩
  | .N => ⟨R.ofQ_eqv (show Q.Eqv (-1) (qn (1 * 0) + -qn (1 * 1)) by decide), R.eqv_refl _⟩
  | .F => ⟨R.ofQ_eqv (show Q.Eqv 0 (qn (1 * 0) + -qn (1 * 0)) by decide), R.eqv_refl _⟩

theorem sym_zero : ∀ s : TDLean.Factor.Pure.Sym,
    Eqv (ofR (R.ofQ 0)) (cxPair (TDLean.Factor.Pure.nsmul 0 (TDLean.Factor.Pure.val s)))
  | .I => ⟨R.ofQ_eqv (show Q.Eqv 0 (qn (0 * 1) + -qn (0 * 0)) by decide), R.eqv_refl _⟩
  | .N => ⟨R.ofQ_eqv (show Q.Eqv 0 (qn (0 * 0) + -qn (0 * 1)) by decide), R.eqv_refl _⟩
  | .F => ⟨R.ofQ_eqv (show Q.Eqv 0 (qn (0 * 0) + -qn (0 * 0)) by decide), R.eqv_refl _⟩

theorem pick_sym {p : Prop} (dd : Decidable p) (s : TDLean.Factor.Pure.Sym) :
    Eqv (pickC dd (cxSym s)) (cxPair (TDLean.Factor.Pure.nsmul (TDLean.Factor.Pure.ind dd) (TDLean.Factor.Pure.val s))) := by
  cases dd with
  | isTrue _ => exact sym_one s
  | isFalse _ => exact sym_zero s

theorem pick_mul {p : Prop} (dd : Decidable p) (G c : C) : Eqv (pickC dd (G * c)) (pickC dd G * c) := by
  cases dd with
  | isTrue _ => exact eqv_refl _
  | isFalse _ => exact eqv_symm (zero_mul_eqv c)

/-! ## The Dirichlet product is the unit sequence -/

/-- The `d`-sum picks the unique cofactor. -/
theorem dsum_pick (G : C) (n e : Nat) :
    Eqv (esum (fun d => cond (decide ((d + 1) * (e + 1) = n + 1)) G (ofR (R.ofQ 0))) (n + 1))
      (pickC (TDLean.Factor.EuclidLoop.decDvd (e + 1) (n + 1)) G) := by
  cases TDLean.Factor.EuclidLoop.decDvd (e + 1) (n + 1) with
  | isTrue hd =>
    obtain ⟨c, hc⟩ := hd
    cases c with
    | zero => exact (Nat.noConfusion (hc : Nat.succ n = 0) : False).elim
    | succ q =>
      have hqn : q < n + 1 := by
        have h1 := Nat.mul_le_mul_right (q + 1) (Nat.succ_le_succ (Nat.zero_le e))
        rw [Nat.one_mul, ← hc] at h1
        exact h1
      refine eqv_trans (esum_single (q := q) (n + 1) hqn (fun d _ hd => ?_)) ?_
      · have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he => hd (by
          have h2 : (d + 1) * (e + 1) = (q + 1) * (e + 1) := by rw [he, hc, Nat.mul_comm]
          exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos e) h2))
        show Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) G (ofR (R.ofQ 0))) (ofR (R.ofQ 0))
        rw [decide_eq_false hne]; exact eqv_refl _
      · have hq : (q + 1) * (e + 1) = n + 1 := by rw [hc, Nat.mul_comm]
        show Eqv (cond (decide ((q + 1) * (e + 1) = n + 1)) G (ofR (R.ofQ 0))) G
        rw [decide_eq_true hq]; exact eqv_refl _
  | isFalse hd =>
    refine esum_zero (fun d _ => ?_) (n + 1) (Nat.le_refl _)
    have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he => hd ⟨d + 1, by rw [← he, Nat.mul_comm]⟩
    show Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) G (ofR (R.ofQ 0))) (ofR (R.ofQ 0))
    rw [decide_eq_false hne]; exact eqv_refl _

/-- `μ(n+1)(n+1)^{−s}`. -/
def muT (s : C) (n : Nat) : C := cxSym (TDLean.Factor.Pure.muNat (n + 1)) * npowN s n

/-- **The Dirichlet product as a divisor sum**: `c_n = (Σ_{d ∣ n+1} μ(d)) (n+1)^{−s}`. -/
theorem dconv_mu (s : C) (n : Nat) :
    Eqv (dconv (npowN s) (muT s) n) (cxPair (TDLean.Factor.Pure.musum (TDLean.Factor.Pure.divisors (n + 1))) * npowN s n) := by
  have h1 : Eqv (dconv (npowN s) (muT s) n)
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
        (cxSym (TDLean.Factor.Pure.muNat (e + 1)) * npowN s n) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) := by
    refine esum_congr (fun d _ => esum_congr (fun e _ => ?_) _ (Nat.le_refl _)) _ (Nat.le_refl _)
    match Nat.decEq ((d + 1) * (e + 1)) (n + 1) with
    | isTrue h =>
      show Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (npowN s d * (cxSym (TDLean.Factor.Pure.muNat (e + 1)) * npowN s e))
        (ofR (R.ofQ 0))) (cond (decide ((d + 1) * (e + 1) = n + 1)) (cxSym (TDLean.Factor.Pure.muNat (e + 1)) * npowN s n)
        (ofR (R.ofQ 0)))
      rw [decide_eq_true h]
      have h3 : d + e + d * e + 1 = n + 1 := by rw [← h]; nring
      have hn : d + e + d * e = n := Nat.succ.inj h3
      refine eqv_trans (eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) ?_) (mul_comm' _ _)
      refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ?_ (eqv_refl _))
      exact eqv_trans (npowN_mul s d e) (by rw [hn]; exact eqv_refl _)
    | isFalse h =>
      show Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (npowN s d * (cxSym (TDLean.Factor.Pure.muNat (e + 1)) * npowN s e))
        (ofR (R.ofQ 0))) (cond (decide ((d + 1) * (e + 1) = n + 1)) (cxSym (TDLean.Factor.Pure.muNat (e + 1)) * npowN s n)
        (ofR (R.ofQ 0)))
      rw [decide_eq_false h]; exact eqv_refl (ofR (R.ofQ 0))
  refine eqv_trans h1 (eqv_trans (esum_swap _ (n + 1) (n + 1)) ?_)
  refine eqv_trans (esum_congr (fun e _ => dsum_pick _ n e) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_congr (fun e _ => pick_mul _ _ _) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_mul_right (fun e => pickC (TDLean.Factor.EuclidLoop.decDvd (e + 1) (n + 1))
    (cxSym (TDLean.Factor.Pure.muNat (e + 1)))) (npowN s n) (n + 1)) ?_
  refine eqv_trans (mul_respects (eqv_trans (esum_congr (fun e _ => pick_sym _ _) _ (Nat.le_refl _))
    (esum_rsum (fun d => TDLean.Factor.Pure.nsmul (TDLean.Factor.Pure.dvdInd d (n + 1))
      (TDLean.Factor.Pure.val (TDLean.Factor.Pure.muNat d))) (n + 1))) (eqv_refl _)) ?_
  rw [← TDLean.Factor.Pure.musum_divisors_range (Nat.succ_pos n)]
  exact eqv_refl _

/-- The unit sequence `[n = 0]`. -/
def dlt : Nat → C
  | 0 => ofR (R.ofQ 1)
  | _ + 1 => ofR (R.ofQ 0)

theorem dconv_val (s : C) : ∀ n,
    Eqv (cxPair (TDLean.Factor.Pure.musum (TDLean.Factor.Pure.divisors (n + 1))) * npowN s n) (dlt n)
  | 0 => by
    show Eqv (cxPair (TDLean.Factor.Pure.musum (TDLean.Factor.Pure.divisors 1)) * npowN s 0) (ofR (R.ofQ 1))
    rw [TDLean.Factor.Pure.mobius_inversion_one]
    have h10 : Eqv (cxPair (1, 0)) (ofR (R.ofQ 1)) := ⟨R.ofQ_eqv (show Q.Eqv (qn 1 + -qn 0) 1 by decide), R.eqv_refl _⟩
    exact eqv_trans (mul_respects h10 (npowN_zero s)) (mul_one_eqv (ofR (R.ofQ 1)))
  | n + 1 => eqv_trans (mul_respects (cxPair_zero (TDLean.Factor.Pure.mobius_inversion (n := n + 1 + 1)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))) (eqv_refl _)) (zero_mul_eqv _)

theorem dconv_eq (s : C) (n : Nat) : Eqv (dconv (npowN s) (muT s) n) (dlt n) :=
  eqv_trans (dconv_mu s n) (dconv_val s n)

theorem rpowNeg_zero (σ : R) : R.Eqv (R.rpowNeg σ 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.eqv_trans (R.mul_respects (R.eqv_refl σ) R.lnat_zero)
    (RE.eqv [σ] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 * 0) 0
      generalize v 0 = a; pring)))
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))) R.exp_zero

theorem norm_dlt : ∀ n, R.Le (n1 (dlt n)) (R.ofQ (qn 1) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
  | 0 => R.le_trans one_le_mq1 (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpowNeg_zero _))
      (RE.eqv [] (e1 := .mul (.const (qn 1)) (.const 1)) (e2 := .const (qn 1)) fun _ =>
        show Q.Eqv (qn 1 * 1) (qn 1) by decide))))
  | _ + 1 => R.le_trans n1_zero_le' (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 1)) (R.exp_nonneg _))

/-- The unit sequence is bounded. -/
theorem dconv_dbound (s : C) : DBound (dconv (npowN s) (muT s)) 1 0 := fun n =>
  R.le_of_eqv_of_le (n1_respects (dconv_eq s n)) (norm_dlt n)

theorem dsum_dconv (s : C) : ∀ N, Eqv (dsum (dconv (npowN s) (muT s)) N) (ofR (R.ofQ 1))
  | 0 => dconv_eq s 0
  | N + 1 => eqv_trans (add_respects (dsum_dconv s N) (dconv_eq s (N + 1))) (eqv_symm (add_zero' _))

theorem dLim_dconv (s : C) : Eqv (dLim (dconv (npowN s) (muT s)) (dconv_dbound s)) (ofR (R.ofQ 1)) :=
  dLim_eqv_of (dconv_dbound s) (Cn := 0) (fun _ => 0) fun k N _ =>
    R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (dsum_dconv s N) (eqv_refl _)) (sub_self_zero _))))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (qn 0 * invSucc k) by pring)))

/-! ## The series `Σ μ(n) n^{−s}` -/

theorem norm_cxSym (s : TDLean.Factor.Pure.Sym) : R.Le (n1 (cxSym s)) (R.ofQ 1) := by
  cases s <;> exact R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (by decide))

theorem muT_dbound {j : Nat} {s : C} (hs : ZHalf j s) : DBound (muT s) 2 j := fun m =>
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (norm_cxSym _) (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 1 by decide)) (npow_dbound hs m))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
        (e1 := .mul (.const 1) (.mul (.const (qn 2)) (.var 0))) (e2 := .mul (.const (qn 2)) (.var 0)) fun v => by
          show Q.Eqv (1 * (qn 2 * v 0)) (qn 2 * v 0)
          generalize v 0 = a; pring))))

/-- **`U(s) = Σ μ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def muSer (j : Nat) (s : C) (hs : ZHalf j s) : C := dLim (muT s) (muT_dbound hs)

/-- **`ζ(s) · Σ μ(n) n^{−s} = 1`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_muSer {j : Nat} {s : C} (hs : ZHalf j s) : Eqv (zeta j s hs * muSer j s hs) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (dLim_zeta hs)) (eqv_refl _))
    (eqv_trans (dmul_lim (npow_dbound hs) (muT_dbound hs) (dconv_dbound s)) (dLim_dconv s))

/-! ## `ζ` bounded below (`CxZetaLowMu`) -/

theorem zl_alg (x : Nat) (v : Q) : Q.Eqv (invSucc (x + 1) * (v * qn (x + 2))) v := by pring

theorem zl_alg1 (x : Q) : Q.Eqv x (x * 1) := by pring

/-- **`‖ζ(s)‖ ≥ 1/(2j + 6)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower_mu {j : Nat} {s : C} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc (2 * (j + 2) + 2 - 1))) (n1 (zeta j s hs)) := by
  have h1 : R.Le (R.ofQ 1) (n1 (zeta j s hs) * R.ofQ (qn (2 * (j + 2) + 2))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_respects (zeta_muSer hs)) (R.eqv_trans (n1_ofR _)
      (R.abs_of_nonneg' (R.ofQ_le (show Q.Le 0 1 by decide))))))) (R.le_trans (n1_mul_le _ _)
        (R.mul_le_mul_left (n1_nonneg _) (dLim_bd (muT_dbound hs))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * (j + 2) + 2 - 1)))
    (e2 := .mul (.const (invSucc (2 * (j + 2) + 2 - 1))) (.const 1)) fun _ => zl_alg1 _))
    (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) h1) (R.le_of_eqv ?_))
  exact RE.eqv [n1 (zeta j s hs)] (e1 := .mul (.const (invSucc (2 * (j + 2) + 2 - 1)))
    (.mul (.var 0) (.const (qn (2 * (j + 2) + 2))))) (e2 := .var 0) fun v => zl_alg (2 * (j + 2)) (v 0)

/-- **The rate of `ζ` on `Re s ≥ 1 + 1/(j+1)`**: `2(j+2) + 1` (`C.zeta_lower_mu`). -/
abbrev zK (j : Nat) : Nat := 2 * (j + 2) + 2 - 1

/-- **`‖ζ(s)‖ ≥ 1/(zK j + 1)`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower {j : Nat} {s : C} (hs : ZHalf j s) : R.Le (R.ofQ (invSucc (zK j))) (n1 (zeta j s hs)) :=
  zeta_lower_mu hs

end C

end TDLean.PureReal
