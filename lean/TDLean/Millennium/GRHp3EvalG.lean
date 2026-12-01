/-
  TDLean.Millennium.GRHp3EvalG -- **GRH for `E_3 : y² = x³ − 9x`, step 2b: a certified evaluator for `I(v)` and
  `Λ_3(1 + it)`** (choice-free).

  The truncated integrand of `GRHp3TruncG` is `g_v(u) = Σ_{k ≤ 95} c(k+1) e^{vu − C_k eᵘ}`, `C_k = λ(k+1)`. With the
  coefficient table `ct3` (`c(k+1) = ct3 k`, `cP3_ct3`):
  * **node data** at a rational `m ≥ 0`: `e^m ∈ [E_L, E_H]`, `Y = λeᵐ ∈ [Y_L, Y_U]`, `e^{−Y} ∈ [q_L, q_H]`, and
    **`e^{−C_k eᵐ} = e^{−(k+1)Y} ∈ [q_L^{k+1}, q_H^{k+1}]`** (rounded powers, `pw_hiG`, `pw_loG`): one exponential per
    node serves all 96 theta terms;
  * **`pieceG`**: on each of the 500 pieces of half-width `1/200` of `[0, 5]`, `|∫_piece g_v − T_j(v)| ≤ e_j` for every
    `Re v ≤ 1`, `‖v‖ ≤ 11`, with `T_j(v) = 2δ g_v(m_j) + (δ³/3) Σ_k c(k+1)((v − y_k)² − y_k) e^{vm_j − y_k}` and `e_j`
    a stored integer checked by the kernel against the quartic remainder (`Cx.quart_rem`) of all 96 terms
    (`errOKG`), **`runEG_int`** for runs;
  * **`ball_TG`**: a certified ball for `T_j(1 + ib)` (`valOKG`), and **`runVG_sum`** for runs;
  * **`lam3_valG`**: `|Λ_3(1 + ib) − 2S| ≤ 2(E_tr + Σ e_j + 500·10⁻¹⁶)` from an error run and a value run
    (`Λ_3(1 + ib) = 2 Re I(1 + ib)`, from `ε = 1` and `conj I(v) = I(v̄)`).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3TruncG
import TDLean.Constructive.CxLamEval1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The coefficients of `E_3` -/

/-- `c(k+1)` for `k ≤ 95`, `c = cP 3` (`aₙ(E_3)`). -/
def ct3L : List Int :=
  [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0,
   -1, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0,
   -7, 0, 0, 0, -14, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
   -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0]

def ct3 (k : Nat) : Int := ct3L.getD k 0

/-! ## Node data -/

/-- `e^m`, `Y = λ e^m`, `e^{−Y}` brackets at a node `m`. -/
abbrev nEL (m : Q) : Q := zeL m
abbrev nEH (m : Q) : Q := zeH m
abbrev nYL (m : Q) : Q := rdn PRC (lamLG * zeL m)
abbrev nYU (m : Q) : Q := rup PRC (lamUG * zeH m)
abbrev nqL (m : Q) : Q := negLo (nYU m)
abbrev nqH (m : Q) : Q := negHi (nYL m)

/-- Rounded powers (the upper ones to `2^{−400}`, so that they stay small next to the growth of `e^{Aδ}`). -/
def pwU (U : Q) : Nat → Q
  | 0 => 1
  | n + 1 => rup 400 (pwU U n * U)
def pwL (L : Q) : Nat → Q
  | 0 => 1
  | n + 1 => rdn PRC (pwL L n * L)

/-- **The side conditions at a node.** -/
def nodeOK (m : Q) : Bool :=
  decide (Q.Le 0 m) && expOK m 40 && decide (Q.Le 0 (zeL m)) && negLoOK (nYU m) && negHiOK (nYL m) &&
    decide (Q.Le 0 (nqL m)) && decide (Q.Le 0 (nqH m))

theorem nodeOK_parts {m : Q} (h : nodeOK m = true) :
    Q.Le 0 m ∧ expOK m 40 = true ∧ Q.Le 0 (zeL m) ∧ negLoOK (nYU m) = true ∧ negHiOK (nYL m) = true ∧
      Q.Le 0 (nqL m) ∧ Q.Le 0 (nqH m) := by
  unfold nodeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `Y = λ e^m`. -/
abbrev Ym (m : Q) : R := R.exp (lBP 3) * R.exp (R.ofQ m)

theorem lamLG_nonneg : Q.Le 0 lamLG := by unfold lamLG bLG Q.Le invSucc; decide

theorem Ym_bounds {m : Q} (h : nodeOK m = true) :
    R.Le (R.ofQ (nYL m)) (Ym m) ∧ R.Le (Ym m) (R.ofQ (nYU m)) := by
  obtain ⟨_, h2, h3, _⟩ := nodeOK_parts h
  obtain ⟨e1, e2⟩ := expEnc_spec h2
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (prod_lo lam3_loG e1 lamLG_nonneg h3),
    R.le_trans (prod_hi lam3_hiG e2 (R.exp_nonneg _) (R.exp_nonneg _)) (R.ofQ_le (rup_ge PRC _))⟩

theorem qm_bounds {m : Q} (h : nodeOK m = true) :
    R.Le (R.ofQ (nqL m)) (R.exp (-Ym m)) ∧ R.Le (R.exp (-Ym m)) (R.ofQ (nqH m)) := by
  obtain ⟨_, _, _, h4, h5, _⟩ := nodeOK_parts h
  obtain ⟨y1, y2⟩ := Ym_bounds h
  exact ⟨R.le_trans (negLo_spec h4) (R.exp_mono (R.neg_le_neg y2)),
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (negHi_spec h5)⟩

/-! ## Powers -/

theorem pwU_nonneg {U : Q} (hU : Q.Le 0 U) : ∀ n, Q.Le 0 (pwU U n)
  | 0 => by unfold pwU; decide
  | n + 1 => Q.le_trans (Q.mul_nonneg (pwU_nonneg hU n) hU) (rup_ge 400 _)

theorem pwL_nonneg {L : Q} (hL : Q.Le 0 L) : ∀ n, Q.Le 0 (pwL L n)
  | 0 => by unfold pwL; decide
  | n + 1 => rdn_nonneg PRC (Q.mul_nonneg (pwL_nonneg hL n) hL)

theorem exp_mq_succ (n : Nat) (B : R) :
    R.Eqv (R.exp (R.ofQ (mq (n + 1)) * B)) (R.exp (R.ofQ (mq n) * B) * R.exp B) :=
  R.eqv_trans (R.exp_respects (RE.eqv [B] (e1 := .mul (.const (mq (n + 1))) (.var 0))
    (e2 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) fun v => by qrcG)) (R.exp_add _ _)

/-- **`e^{nB} ≤ U^n`** (rounded up) from `e^B ≤ U`. -/
theorem pw_hiG {B : R} {U : Q} (hB : R.Le (R.exp B) (R.ofQ U)) : ∀ n, R.Le (R.exp (R.ofQ (mq n) * B)) (R.ofQ (pwU U n))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [B] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0)
      fun v => by qrcG)) R.exp_zero)
  | n + 1 => by
    have ih := pw_hiG hB n
    exact R.le_trans (R.le_of_eqv (exp_mq_succ n B)) (R.le_trans (prod_hi ih hB (R.exp_nonneg _) (R.exp_nonneg _))
      (R.ofQ_le (rup_ge 400 _)))

/-- **`L^n ≤ e^{nB}`** (rounded down) from `L ≤ e^B`, `L ≥ 0`. -/
theorem pw_loG {B : R} {L : Q} (hB : R.Le (R.ofQ L) (R.exp B)) (hL : Q.Le 0 L) :
    ∀ n, R.Le (R.ofQ (pwL L n)) (R.exp (R.ofQ (mq n) * B))
  | 0 => R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [B] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun v => by qrcG)) R.exp_zero))
  | n + 1 => by
    have ih := pw_loG hB hL n
    exact R.le_trans (R.ofQ_le (rdn_le PRC _)) (R.le_trans (prod_lo ih hB (pwL_nonneg hL n) hL)
      (R.le_of_eqv (R.eqv_symm (exp_mq_succ n B))))

/-- `C_k eᵐ = (k+1) Y`. -/
theorem Cy_eqv (k : Nat) (m : Q) :
    R.Eqv (R.exp (LbP 3 k) * R.exp (R.ofQ m)) (R.ofQ (mq (k + 1)) * Ym m) :=
  R.eqv_trans (R.mul_respects (exp_LbP3G k) (R.eqv_refl _)) (RE.eqv [R.exp (lBP 3), R.exp (R.ofQ m)]
    (e1 := .mul (.mul (.var 0) (.const (mq (k + 1)))) (.var 1)) (e2 := .mul (.const (mq (k + 1))) (.mul (.var 0) (.var 1)))
    fun v => by qrcG)

/-- **`e^{−C_k eᵐ} ∈ [q_L^{k+1}, q_H^{k+1}]`.** -/
theorem eCk_bounds {m : Q} (h : nodeOK m = true) (k : Nat) :
    R.Le (R.ofQ (pwL (nqL m) (k + 1))) (R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m)))) ∧
      R.Le (R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m)))) (R.ofQ (pwU (nqH m) (k + 1))) := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := nodeOK_parts h
  obtain ⟨q1, q2⟩ := qm_bounds h
  have e : R.Eqv (R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m)))) (R.exp (R.ofQ (mq (k + 1)) * -Ym m)) :=
    R.exp_respects (R.eqv_trans (R.neg_respects (Cy_eqv k m)) (RE.eqv [Ym m] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
      (e2 := .mul (.const (mq (k + 1))) (.neg (.var 0))) fun v => by qrcG))
  exact ⟨R.le_trans (pw_loG q1 h6 (k + 1)) (R.le_of_eqv (R.eqv_symm e)), R.le_trans (R.le_of_eqv e) (pw_hiG q2 (k + 1))⟩

/-! ## Rounding a ball -/

/-- Round the centre of a ball to `2^{−80}` and widen the radius. -/
def bRnd (u : Bl) : Bl :=
  (rdn PRC u.1, rdn PRC u.2.1, rup PRC (u.2.2 + (Q.abs (u.1 + -rdn PRC u.1) + Q.abs (u.2.1 + -rdn PRC u.2.1))))

theorem ball_rnd {z : Cx} {u : Bl} (h : InBl z u) : InBl z (bRnd u) := by
  show InB z (rdn PRC u.1) (rdn PRC u.2.1) (rup PRC (u.2.2 + (Q.abs (u.1 + -rdn PRC u.1) + Q.abs (u.2.1 + -rdn PRC u.2.1))))
  have hz : InB z u.1 u.2.1 u.2.2 := h
  generalize rdn PRC u.1 = a' at ⊢
  generalize rdn PRC u.2.1 = b' at ⊢
  have e : Eqv (z + -cq a' b') ((z + -cq u.1 u.2.1) + cq (u.1 + -a') (u.2.1 + -b')) :=
    ⟨RE.eqv [(z).re, (z).im] (e1 := (.add (.var 0) (.neg (.const a'))))
      (e2 := (.add (.add (.var 0) (.neg (.const u.1))) (.const (u.1 + -a')))) fun v => by qrc,
    RE.eqv [(z).re, (z).im] (e1 := (.add (.var 1) (.neg (.const b'))))
      (e2 := (.add (.add (.var 1) (.neg (.const u.2.1))) (.const (u.2.1 + -b')))) fun v => by qrc⟩
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hz (norm_cq _ _)) (R.ofQ_le (rup_ge PRC _)))


/-! ## The theta terms and their Taylor data -/

/-- `Φ_k(w, x) = e^{wx − C_k eˣ}` and its Taylor data at a node `m`. -/
abbrev ΦG (w : Cx) (k : Nat) (x : R) : Cx := thPhi w (R.exp (LbP 3 k)) x
abbrev yG (k : Nat) (m : Q) : R := R.exp (LbP 3 k) * R.exp (R.ofQ m)
abbrev aG (w : Cx) (k : Nat) (m : Q) : Cx := w + -ofR (yG k m)
abbrev e1G (w : Cx) (k : Nat) (m : Q) : Cx := aG w k m * ΦG w k (R.ofQ m)
abbrev e2G (w : Cx) (k : Nat) (m : Q) : Cx := (aG w k m * aG w k m + -ofR (yG k m)) * ΦG w k (R.ofQ m)
abbrev e3G (w : Cx) (k : Nat) (m : Q) : Cx :=
  (aG w k m * aG w k m * aG w k m + -(aG w k m * ofR (yG k m) + aG w k m * ofR (yG k m) + aG w k m * ofR (yG k m)) +
    -ofR (yG k m)) * ΦG w k (R.ofQ m)

section Taylor

variable (c : Nat → Int)

abbrev wtG (k : Nat) : Cx := ofZ (c (k + 1))
abbrev L1G (w : Cx) (m : Q) : Cx := dsum (fun k => wtG c k * e1G w k m) 95
abbrev L2G (w : Cx) (m : Q) : Cx := dsum (fun k => wtG c k * e2G w k m) 95
abbrev L3G (w : Cx) (m : Q) : Cx := dsum (fun k => wtG c k * e3G w k m) 95

theorem hBP_phiG (w : Cx) (k : Nat) {x : R} (hx : R.Le (R.ofQ 0) x) :
    Eqv (hBP 3 c w k x) (wtG c k * ΦG w k x) := by
  have h := R.rpos_of_nonneg hx
  exact mul_respects (eqv_refl _) (exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects h))
    (neg_respects (ofR_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))))

theorem gP_phiG (w : Cx) {x : R} (hx : R.Le (R.ofQ 0) x) :
    Eqv (gPv c w x) (dsum (fun k => wtG c k * ΦG w k x) 95) :=
  dsum_respects (fun k => hBP_phiG c w k hx) 95

theorem gP_respG (w : Cx) : ∀ x y, R.Eqv x y → Eqv (gPv c w x) (gPv c w y) := fun x y h =>
  dsum_respects (fun k => mul_respects (eqv_refl _) (exp_respects (add_respects (mul_respects (eqv_refl _)
    (ofR_respects (R.rpos_respects h))) (neg_respects (ofR_respects (R.mul_respects (R.eqv_refl _)
      (R.exp_respects (R.rpos_respects h)))))))) 95

end Taylor

/-! ## The error check -/

/-- `‖v‖ ≤ 11`, `e^δ`, `e^{11δ}`, `e^{Y_U e^δ δ}`. -/
abbrev wNG : Q := mq 11
abbrev eDG : Q := expHi ldel 20
abbrev E0G : Q := expHi (wNG * ldel) 20
abbrev E1G (m : Q) : Q := expHi (nYU m * eDG * ldel) 20
/-- The data of `Cx.quart_rem` for term `k` at node `m`. -/
abbrev CeG (m : Q) (k : Nat) : Q := mq (k + 1) * nYU m
abbrev FmG (m : Q) (k : Nat) : Q := mq 2 * (zeH m * pwU (nqH m) (k + 1))
abbrev eAG (m : Q) (k : Nat) : Q := rup PRC (E0G * pwU (E1G m) (k + 1))
/-- **The weighted quartic constant of term `k`**, `0` for a zero coefficient. -/
def KqG (m : Q) (k : Nat) : Q :=
  if ct3 k = 0 then 0 else Q.abs (ofInt (ct3 k)) * quartK wNG (CeG m k) (FmG m k) eDG (eAG m k)
abbrev pKG (m : Q) : Q := qdsum (KqG m) 95

/-- **The check of the error `e` of piece `j`.** -/
def errOKG (p : Nat × Int) : Bool :=
  decide (p.1 < 500) && expOK ldel 20 && nodeOK (lMid p.1) && expOK (wNG * ldel) 20 &&
    decide (Q.Le 0 (nYU (lMid p.1))) && expOK (nYU (lMid p.1) * eDG * ldel) 20 &&
    decide (Q.Le (pKG (lMid p.1) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4)) (qS p.2))

theorem errOKG_parts {p : Nat × Int} (h : errOKG p = true) :
    p.1 < 500 ∧ expOK ldel 20 = true ∧ nodeOK (lMid p.1) = true ∧ expOK (wNG * ldel) 20 = true ∧
      Q.Le 0 (nYU (lMid p.1)) ∧ expOK (nYU (lMid p.1) * eDG * ldel) 20 = true ∧
      Q.Le (pKG (lMid p.1) * (ldel * ldel * ldel * ldel * ldel) * (invSucc 4 + invSucc 4)) (qS p.2) := by
  unfold errOKG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem norm_ofZ_leG (z : Int) (X : Cx) : R.Le (norm (ofZ z * X)) (R.ofQ (Q.abs (ofInt z)) * norm X) :=
  R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.mul_le_mul_nonneg (R.le_of_eqv (RE.eqv []
    (e1 := .abs (.const (ofInt z))) (e2 := .const (Q.abs (ofInt z))) fun _ => Q.eqv_refl _)) (norm_nonneg _))

theorem eA_qeqv (N C Y e d : Q) (n : Nat) :
    Q.Eqv ((N + C * e) * d) (N * d + mq n * (Y * e * d)) ↔ Q.Eqv ((N + C * e) * d) (N * d + mq n * (Y * e * d)) :=
  Iff.rfl

/-- **The term bound of `Cx.quart_rem` for term `k`.** -/
theorem term_remG {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNG)) {p : Nat × Int}
    (h : errOKG p = true) (k : Nat) (x : R) (hh : R.Le (R.abs (x + -R.ofQ (lMid p.1))) (R.ofQ ldel)) :
    R.Le (norm (ΦG w k x + -ΦG w k (R.ofQ (lMid p.1)) + -(e1G w k (lMid p.1) * ofR (x + -R.ofQ (lMid p.1))) +
      -(e2G w k (lMid p.1) * ofR ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * R.ofQ (invSucc 1))) +
      -(e3G w k (lMid p.1) * ofR ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) *
        R.ofQ (invSucc 5)))))
      (R.ofQ (quartK wNG (CeG (lMid p.1) k) (FmG (lMid p.1) k) eDG (eAG (lMid p.1) k)) *
        ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)))) := by
  obtain ⟨_, h2, hn, h4, h5, h6, _⟩ := errOKG_parts h
  generalize lMid p.1 = m at hn hh h5 h6 ⊢
  obtain ⟨hm0, he, _⟩ := nodeOK_parts hn
  obtain ⟨_, y2⟩ := Ym_bounds hn
  obtain ⟨_, q2⟩ := eCk_bounds hn k
  -- `C eᵐ ≤ Ce`
  have hCe : R.Le (R.exp (LbP 3 k) * R.exp (R.ofQ m)) (R.ofQ (CeG m k)) :=
    R.le_trans (R.le_of_eqv (Cy_eqv k m)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) y2)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.const (nYU m))) (e2 := .const (CeG m k))
        fun _ => Q.eqv_refl _)))
  -- `‖Φ(m)‖ ≤ Fm`
  have hF : R.Le (norm (thPhi w (R.exp (LbP 3 k)) (R.ofQ m))) (R.ofQ (FmG m k)) := by
    have hre := re_th1G hv (R.ofQ_le hm0) (R.exp (LbP 3 k))
    have ee : R.Eqv (R.exp (R.ofQ m + -(R.exp (LbP 3 k) * R.exp (R.ofQ m))))
        (R.exp (R.ofQ m) * R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m)))) := R.exp_add _ _
    have hp := prod_hi (expEnc_spec he).2 q2 (R.exp_nonneg _) (R.exp_nonneg _)
    refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
      (R.le_trans (R.exp_mono hre) (R.le_trans (R.le_of_eqv ee) hp))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (zeH m * pwU (nqH m) (k + 1))))
      (e2 := .const (FmG m k)) fun _ => Q.eqv_refl _
  -- `e^{(Nv + Ce eδ)δ} ≤ eA`
  have heA : R.Le (R.exp (R.ofQ ((wNG + CeG m k * eDG) * ldel))) (R.ofQ (eAG m k)) := by
    have q : Q.Eqv ((wNG + CeG m k * eDG) * ldel) (wNG * ldel + mq (k + 1) * (nYU m * eDG * ldel)) := by
      unfold CeG
      generalize nYU m = Y
      generalize eDG = e
      generalize (ldel : Q) = d
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring
    have e1 : R.Eqv (R.exp (R.ofQ ((wNG + CeG m k * eDG) * ldel)))
        (R.exp (R.ofQ (wNG * ldel)) * R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eDG * ldel))) :=
      R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv q) (RE.eqv []
        (e1 := .const (wNG * ldel + mq (k + 1) * (nYU m * eDG * ldel)))
        (e2 := .add (.const (wNG * ldel)) (.mul (.const (mq (k + 1))) (.const (nYU m * eDG * ldel))))
        fun _ => Q.eqv_refl _))) (R.exp_add _ _)
    have p1 : R.Le (R.exp (R.ofQ (wNG * ldel))) (R.ofQ E0G) := (expEnc_spec h4).2
    have p2 : R.Le (R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eDG * ldel))) (R.ofQ (pwU (E1G m) (k + 1))) :=
      pw_hiG (expEnc_spec h6).2 (k + 1)
    have p3 : R.Le (R.exp (R.ofQ (wNG * ldel)) * R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eDG * ldel)))
        (R.ofQ (E0G * pwU (E1G m) (k + 1))) :=
      prod_hi p1 p2 (R.exp_nonneg (R.ofQ (wNG * ldel))) (R.exp_nonneg (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eDG * ldel)))
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans p3 (R.ofQ_le (rup_ge PRC (E0G * pwU (E1G m) (k + 1)))))
  exact quart_rem (R.exp_nonneg _) hh hN hCe hF (expEnc_spec h2).2 heA


/-! ## The quartic remainder of the integrand, and one piece -/

section Piece

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

theorem zero_mulX (X F : R) : R.Le (R.ofQ (Q.abs (ofInt 0)) * X) (R.ofQ 0 * F) :=
  R.le_of_eqv (RE.eqv [X, F] (e1 := .mul (.const (Q.abs (ofInt 0))) (.var 0)) (e2 := .mul (.const 0) (.var 1))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt Q.abs
      simp only [mul_num, mul_den, Int.natAbs_zero, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring)

include hct in
/-- **The quartic remainder of the integrand on a piece.** -/
theorem piece_remG {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNG))
    {p : Nat × Int} (h : errOKG p = true) (x : R) (h1 : R.Le (R.ofQ (lMid p.1 + -ldel)) x)
    (h2 : R.Le x (R.ofQ (lMid p.1 + ldel))) :
    R.Le (norm (gPv c w x + -gPv c w (R.ofQ (lMid p.1)) + -(L1G c w (lMid p.1) * ofR (x + -R.ofQ (lMid p.1))) +
      -sqG (L2G c w (lMid p.1)) (lMid p.1) x + -cubG (L3G c w (lMid p.1)) (lMid p.1) x))
      (R.ofQ (pKG (lMid p.1)) * ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) *
        (x + -R.ofQ (lMid p.1)))) := by
  have hn := (errOKG_parts h).2.2.1
  have hm0 : Q.Le 0 (lMid p.1) := (nodeOK_parts hn).1
  have hlo : Q.Le 0 (lMid p.1 + -ldel) := Q.le_of_le_of_eqv (lEnd_nonneg _) (Q.eqv_symm (lm_lo _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hlo) h1
  have hh : R.Le (R.abs (x + -R.ofQ (lMid p.1))) (R.ofQ ldel) := by
    generalize lMid p.1 = m at h1 h2 ⊢
    refine R.abs_le_of_both ?_ ?_
    · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (m + ldel)) (.neg (.const m))) (e2 := .const ldel) fun v => by qrc))
    · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const m))))
        (e2 := .add (.const m) (.neg (.var 0))) fun v => by qrc))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const m) (.neg (.const (m + -ldel)))) (e2 := .const ldel) fun v => by qrc)))
  have hF0 : R.Le (R.ofQ 0) ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) *
      (x + -R.ofQ (lMid p.1))) := by
    generalize x + -R.ofQ (lMid p.1) = d
    exact R.le_of_le_of_eqv (R.mul_self_nonneg (d * d)) (RE.eqv [d] (e1 := .mul (.mul (.var 0) (.var 0))
      (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qrc)
  have term : ∀ k, k ≤ 95 → R.Le (norm (wtG c k * ΦG w k x + -(wtG c k * ΦG w k (R.ofQ (lMid p.1))) +
      -((wtG c k * e1G w k (lMid p.1)) * ofR (x + -R.ofQ (lMid p.1))) +
      -((wtG c k * e2G w k (lMid p.1)) * ofR ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * R.ofQ (invSucc 1))) +
      -((wtG c k * e3G w k (lMid p.1)) * ofR ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) *
        (x + -R.ofQ (lMid p.1)) * R.ofQ (invSucc 5)))))
      (R.ofQ (KqG (lMid p.1) k) * ((x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) *
        (x + -R.ofQ (lMid p.1)))) := by
    intro k hk
    have q := term_remG hv hN h k x hh
    refine R.le_of_eqv_of_le (norm_respects (wrem_alg _ _ _ _ _ _ _ _ _)) (R.le_trans (norm_ofZ_leG _ _) ?_)
    rw [hct k hk]
    unfold KqG
    split
    · rename_i h0
      rw [h0]
      exact zero_mulX _ _
    · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) q) (R.le_of_eqv ?_)
      generalize (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) * (x + -R.ofQ (lMid p.1)) = F
      exact RE.eqv [F] (e1 := .mul (.const (Q.abs (ofInt (ct3 k)))) (.mul (.const (quartK wNG (CeG (lMid p.1) k)
        (FmG (lMid p.1) k) eDG (eAG (lMid p.1) k))) (.var 0)))
        (e2 := .mul (.const (Q.abs (ofInt (ct3 k)) * quartK wNG (CeG (lMid p.1) k) (FmG (lMid p.1) k) eDG
          (eAG (lMid p.1) k))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize Q.abs (ofInt (ct3 k)) = a; generalize quartK _ _ _ _ _ = b
          generalize v 0 = z; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; ring
  have S := rem_dsum (fun k => wtG c k * ΦG w k x) (fun k => wtG c k * ΦG w k (R.ofQ (lMid p.1)))
    (fun k => wtG c k * e1G w k (lMid p.1)) (fun k => wtG c k * e2G w k (lMid p.1))
    (fun k => wtG c k * e3G w k (lMid p.1)) _ _ _ (KqG (lMid p.1)) _ 95 term
  refine R.le_of_eqv_of_le (norm_respects ?_) S
  exact add_respects (add_respects (add_respects (add_respects (gP_phiG c w hx0)
    (neg_respects (gP_phiG c w (R.ofQ_le hm0)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

/-- **The midpoint term of piece `j`.** -/
abbrev TLG (w : Cx) (j : Nat) : Cx :=
  gPv c w (R.ofQ (lMid j)) * ofR (R.ofQ (ldel + ldel)) + L2G c w (lMid j) * ofR (R.ofQ (ldel * ldel * ldel * invSucc 2))

include hct in
/-- **One certified piece**: `|∫_piece g_w − T_j(w)| ≤ e_j`. -/
theorem pieceG {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNG)) {p : Nat × Int}
    (h : errOKG p = true) (hj : p.1 + 1 ≤ 500) :
    R.Le (norm (intI (gPv c w) (gP_uci c w) (lEnd_abs (Nat.le_of_succ_le hj)) (lEnd_abs hj) +
      -TLG c w p.1)) (R.ofQ (qS p.2)) := by
  obtain ⟨hlt, _, _, _, _, _, h7⟩ := errOKG_parts h
  have ha : Q.Le (Q.abs (lMid p.1 + -ldel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (lm_lo _))) (lEnd_abs (Nat.le_of_succ_le hj))
  have hb : Q.Le (Q.abs (lMid p.1 + ldel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (lm_hi _))) (lEnd_abs hj)
  have mp := midpt3 (gP_uci c w) (gP_respG c w) (by decide) (by decide : Q.Le 0 ldel) (lMid_abs hlt) ha hb
    (L1G c w (lMid p.1)) (L2G c w (lMid p.1)) (L3G c w (lMid p.1)) (piece_remG c hct hv hN h)
  have e := intI_endpoints (gP_uci c w) (gP_uci c w) (gP_respG c w) (lm_lo _) (lm_hi _) ha hb
    (lEnd_abs (Nat.le_of_succ_le hj)) (lEnd_abs hj)
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) mp) (R.ofQ_le h7)

end Piece

/-! ## Runs of pieces -/

/-- **A run of errors**: consecutive pieces `a, a+1, …`, each checked. -/
def runEG (ps : List (Nat × Int)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && errOKG p && ih (a + 1)) ps

theorem runEG_cons {p : Nat × Int} {ps : List (Nat × Int)} {a : Nat} (h1 : p.1 = a) (h2 : errOKG p = true)
    (h3 : runEG ps (a + 1) = true) : runEG (p :: ps) a = true := by
  show (decide (p.1 = a) && errOKG p && runEG ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runEG_append (l1 l2 : List (Nat × Int)) : ∀ a, runEG l1 a = true → runEG l2 (a + l1.length) = true →
    runEG (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && errOKG p && runEG ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runEG_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

section Runs

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def TGsum (w : Cx) : Nat → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => TLG c w a + TGsum w (a + 1) n

theorem intI_lEndG {w : Cx} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (lEnd i)) (mq 5))
    (hb : Q.Le (Q.abs (lEnd j)) (mq 5)) (ha' : Q.Le (Q.abs (lEnd i')) (mq 5)) (hb' : Q.Le (Q.abs (lEnd j')) (mq 5)) :
    Eqv (intI (gPv c w) (gP_uci c w) ha hb) (intI (gPv c w) (gP_uci c w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

include hct in
/-- **A certified run**: `|∫ g_w − Σ T_j(w)| ≤ Σ e_j`. -/
theorem runEG_int {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNG)) :
    ∀ (ps : List (Nat × Int)) (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 500) → runEG ps a = true →
      R.Le (norm (intI (gPv c w) (gP_uci c w) (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (lEnd_abs h) +
        -TGsum c w a ps.length)) (R.ofQ (qS (sumE ps))) := by
  intro ps
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && errOKG p && runEG ps (a + 1)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨he, hc⟩, hr⟩ := hok'
    have h1 : p.1 + 1 ≤ 500 := by simp only [List.length_cons] at h; omega
    have pg := pieceG c hct hv hN hc h1
    have hs : sumE (p :: ps) = p.2 + sumE ps := rfl
    rw [hs]
    have eT : Eqv (-TLG c w a) (-TLG c w p.1) := by rw [he]; exact eqv_refl _
    cases ps with
    | nil =>
      have eI := intI_lEndG c (w := w) he (show p.1 + 1 = a + [p].length by simp only [List.length_cons, List.length_nil]; omega)
        (lEnd_abs (Nat.le_of_succ_le h1)) (lEnd_abs h1) (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (lEnd_abs h)
      have hT : TGsum c w a [p].length = TLG c w a + ofR (R.ofQ 0) := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) pg) (R.ofQ_le (Q.le_of_eqv ?_))
      · exact eqv_trans (add0_algW _ _) (add_respects (eqv_symm eI) eT)
      · show Q.Eqv (qS p.2) (qS (p.2 + 0))
        unfold Q.Eqv qS; simp
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 500 := by simp only [List.length_cons] at h ⊢; omega
      have ih := ihn (a + 1) (by simp) h2 hr
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := by simp only [List.length_cons]; omega
      have sp := intI_split (gP_uci c w) (gP_respG c w) (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
        (lEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2)) (lEnd_abs h2) (lEnd_lt hlt1) (lEnd_lt hlt2)
      have eB := intI_lEndG c (w := w) (i := a) (j := a + 1 + (p' :: ps').length) (i' := a)
        (j' := a + (p :: p' :: ps').length) rfl (by simp only [List.length_cons]; omega)
        (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (lEnd_abs h2)
        (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (lEnd_abs h)
      have eP := intI_lEndG c (w := w) he (show p.1 + 1 = a + 1 by omega) (lEnd_abs (Nat.le_of_succ_le h1)) (lEnd_abs h1)
        (lEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (lEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2))
      have pg' := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eP) eT)) pg
      have hT : TGsum c w a (p :: p' :: ps').length = TLG c w a + TGsum c w (a + 1) (p' :: ps').length := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) (normAddB pg' ih)) (R.ofQ_le (Q.le_of_eqv (qS_add _ _)))
      exact eqv_trans (add_respects (eqv_trans (eqv_symm eB) sp) (eqv_refl _)) (sum2_alg _ _ _ _)

end Runs


/-! ## Certified values of the midpoint terms on the line `Re w = 1` -/

/-- The point `1 + ib`. -/
abbrev vG (b : Q) : Cx := ⟨R.ofQ 1, R.ofQ b⟩

theorem re_vG (b : Q) (C x : R) : R.Eqv (vG b * ofR x + -ofR (C * R.exp x)).re (x + -(C * R.exp x)) := by
  show R.Eqv (R.ofQ 1 * x + -(R.ofQ b * R.ofQ 0) + -(C * R.exp x)) _
  exact RE.eqv [x, C * R.exp x] (e1 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const b) (.const 0))))
    (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc

theorem im_vG (b : Q) (C x : R) : R.Eqv (vG b * ofR x + -ofR (C * R.exp x)).im (R.ofQ b * x) := by
  show R.Eqv (R.ofQ 1 * R.ofQ 0 + R.ofQ b * x + -(R.ofQ 0)) _
  exact RE.eqv [x] (e1 := .add (.add (.mul (.const 1) (.const 0)) (.mul (.const b) (.var 0)))
    (.neg (.const 0))) (e2 := .mul (.const b) (.var 0)) fun v => by qrh2

/-- `e^{m − C_k eᵐ}` brackets. -/
abbrev PLG (m : Q) (k : Nat) : Q := rdn PRC (zeL m * pwL (nqL m) (k + 1))
abbrev PUG (m : Q) (k : Nat) : Q := rup PRC (zeH m * pwU (nqH m) (k + 1))
/-- `cos(bm)`, `sin(bm)` brackets, `|bm| ≤ 48`, `200` terms. -/
abbrev cLG (b m : Q) : Q := (cpStep PRC (b * m) 200).2.1 + -(tm (mq 48) 200)
abbrev cHG (b m : Q) : Q := (cpStep PRC (b * m) 200).2.2 + tm (mq 48) 200
abbrev sLG (b m : Q) : Q := (spStep PRC (b * m) 200).2.1 + -(tm (mq 48) 200)
abbrev sHG (b m : Q) : Q := (spStep PRC (b * m) 200).2.2 + tm (mq 48) 200

def angOKG (b m : Q) : Bool := decide (Q.Le 0 b) && decide (Q.Le (Q.abs (b * m)) (mq 48))

theorem P_boundsG {b m : Q} (hn : nodeOK m = true) (k : Nat) :
    R.Le (R.ofQ (PLG m k)) (R.exp (vG b * ofR (R.ofQ m) + -ofR (R.exp (LbP 3 k) * R.exp (R.ofQ m))).re) ∧
      R.Le (R.exp (vG b * ofR (R.ofQ m) + -ofR (R.exp (LbP 3 k) * R.exp (R.ofQ m))).re) (R.ofQ (PUG m k)) := by
  obtain ⟨_, he, hzl, _, _, hql, _⟩ := nodeOK_parts hn
  obtain ⟨q1, q2⟩ := eCk_bounds hn k
  obtain ⟨e1, e2⟩ := expEnc_spec he
  have ee : R.Eqv (R.exp (vG b * ofR (R.ofQ m) + -ofR (R.exp (LbP 3 k) * R.exp (R.ofQ m))).re)
      (R.exp (R.ofQ m) * R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m)))) :=
    R.eqv_trans (R.exp_respects (re_vG b _ _)) (R.exp_add _ _)
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (R.le_of_le_of_eqv (prod_lo e1 q1 hzl (pwL_nonneg hql _)) (R.eqv_symm ee)),
    R.le_trans (R.le_of_eqv_of_le ee (prod_hi e2 q2 (R.exp_nonneg _) (R.exp_nonneg _))) (R.ofQ_le (rup_ge PRC _))⟩

/-- The box of `Φ_k(1 + ib, m)` as a ball. -/
abbrev bPhiG (b m : Q) (k : Nat) : Bl :=
  ((encLo (PLG m k) (PUG m k) (cLG b m) + encHi (PLG m k) (PUG m k) (cHG b m)) * invSucc 1,
    (encLo (PLG m k) (PUG m k) (sLG b m) + encHi (PLG m k) (PUG m k) (sHG b m)) * invSucc 1,
    (encHi (PLG m k) (PUG m k) (cHG b m) + -encLo (PLG m k) (PUG m k) (cLG b m)) * invSucc 1 +
      (encHi (PLG m k) (PUG m k) (sHG b m) + -encLo (PLG m k) (PUG m k) (sLG b m)) * invSucc 1)

theorem ball_PhiG {b m : Q} (hn : nodeOK m = true) (ha : angOKG b m = true) (k : Nat) :
    InBl (ΦG (vG b) k (R.ofQ m)) (bPhiG b m k) := by
  have ha' : Q.Le 0 b ∧ Q.Le (Q.abs (b * m)) (mq 48) := by
    unfold angOKG at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha
  obtain ⟨h10, h11⟩ := ha'
  obtain ⟨hm0, _, hzl, _, _, hql, _⟩ := nodeOK_parts hn
  obtain ⟨p1, p2⟩ := P_boundsG (b := b) hn k
  have h0 : Q.Le 0 (b * m) := Q.mul_nonneg h10 hm0
  have c1 := cos_lo_step h0 h11 PRC (K := 200) (by decide)
  have c2 := cos_hi_step h0 h11 PRC (K := 200) (by decide)
  have s1 := sin_lo_step h0 h11 PRC (K := 200) (by decide)
  have s2 := sin_hi_step h0 h11 PRC (K := 200) (by decide)
  have hPL : Q.Le 0 (PLG m k) := rdn_nonneg PRC (Q.mul_nonneg hzl (pwL_nonneg hql _))
  have ea : R.Eqv (vG b * ofR (R.ofQ m) + -ofR (R.exp (LbP 3 k) * R.exp (R.ofQ m))).im (R.ofQ (b * m)) :=
    R.eqv_trans (im_vG b _ _) (RE.eqv [] (e1 := .mul (.const b) (.const m)) (e2 := .const (b * m))
      fun _ => Q.eqv_refl _)
  have c1' := R.le_of_le_of_eqv c1 (R.cos_respects (R.eqv_symm ea))
  have c2' := R.le_of_eqv_of_le (R.cos_respects ea) c2
  have s1' := R.le_of_le_of_eqv s1 (R.sin_respects (R.eqv_symm ea))
  have s2' := R.le_of_eqv_of_le (R.sin_respects ea) s2
  exact ball_of_box (lo_enc p1 p2 hPL c1') (hi_enc p1 p2 hPL c2') (lo_enc p1 p2 hPL s1') (hi_enc p1 p2 hPL s2')

/-- `y_k = C_k eᵐ` as a real ball. -/
abbrev bYG (m : Q) (k : Nat) : Bl :=
  ((mq (k + 1) * nYL m + mq (k + 1) * nYU m) * invSucc 1, 0, (mq (k + 1) * nYU m + -(mq (k + 1) * nYL m)) * invSucc 1)
abbrev bAG (b m : Q) (k : Nat) : Bl := bAdd (1, b, 0) (bNeg (bYG m k))

theorem ball_yG {m : Q} (hn : nodeOK m = true) (k : Nat) : InBl (ofR (yG k m)) (bYG m k) := by
  obtain ⟨y1, y2⟩ := Ym_bounds hn
  have e := Cy_eqv k m
  have l : R.Le (R.ofQ (mq (k + 1) * nYL m)) (yG k m) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (k + 1) * nYL m)) (e2 := .mul (.const (mq (k + 1))) (.const (nYL m)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) y1) (R.le_of_eqv (R.eqv_symm e)))
  have u : R.Le (yG k m) (R.ofQ (mq (k + 1) * nYU m)) :=
    R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) y2)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.const (nYU m))) (e2 := .const (mq (k + 1) * nYU m))
        fun _ => Q.eqv_refl _)))
  exact ball_real l u

/-- The weighted term and its second Taylor datum; zero coefficients skipped, every term rounded. -/
def bGG (b m : Q) (k : Nat) : Bl := if ct3 k = 0 then (0, 0, 0) else bRnd (bMul (ofInt (ct3 k), 0, 0) (bPhiG b m k))
def bQG (b m : Q) (k : Nat) : Bl :=
  if ct3 k = 0 then (0, 0, 0)
  else bRnd (bMul (ofInt (ct3 k), 0, 0) (bMul (bAdd (bMul (bAG b m k) (bAG b m k)) (bNeg (bYG m k))) (bPhiG b m k)))
/-- **The ball of the midpoint term `T_j`.** -/
abbrev bTG (b m : Q) : Bl :=
  bAdd (bMul (bdsum (bGG b m) 95) (ldel + ldel, 0, 0)) (bMul (bdsum (bQG b m) 95) (ldel * ldel * ldel * invSucc 2, 0, 0))

theorem ball_zeroG (X : Cx) : InBl (ofZ 0 * X) (0, 0, 0) := by
  show R.Le (norm (ofZ 0 * X + -cq 0 0)) (R.ofQ 0)
  have e : Eqv (ofZ 0 * X + -cq 0 0) (cq 0 0) :=
    ⟨RE.eqv [X.re, X.im] (e1 := .add (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.const 0))) (e2 := .const 0) fun v => by qrc,
     RE.eqv [X.re, X.im] (e1 := .add (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.const 0))) (e2 := .const 0) fun v => by qrc⟩
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects e) (norm_cq 0 0)) (R.ofQ_le (Q.le_of_eqv (by decide)))

section Vals

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
theorem ball_TG {b m : Q} (ha : angOKG b m = true) (hn : nodeOK m = true) :
    InBl (gPv c (vG b) (R.ofQ m) * ofR (R.ofQ (ldel + ldel)) +
      L2G c (vG b) m * ofR (R.ofQ (ldel * ldel * ldel * invSucc 2))) (bTG b m) := by
  have hm0 := (nodeOK_parts hn).1
  have hg : ∀ k, k ≤ 95 → InBl (wtG c k * ΦG (vG b) k (R.ofQ m)) (bGG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bGG
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · exact ball_rnd (ball_mul (ball_cq _ 0) (ball_PhiG hn ha k))
  have hq : ∀ k, k ≤ 95 → InBl (wtG c k * e2G (vG b) k m) (bQG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bQG
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · have by5 := ball_yG hn k
      have ba5 : InBl (aG (vG b) k m) (bAG b m k) := ball_add (ball_cq 1 b) (ball_neg by5)
      exact ball_rnd (ball_mul (ball_cq _ 0) (ball_mul (ball_add (ball_mul ba5 ba5) (ball_neg by5)) (ball_PhiG hn ha k)))
  have g := InB_respects (eqv_symm (gP_phiG c (vG b) (R.ofQ_le hm0))) (bsum_spec 95 hg)
  exact ball_add (ball_mul g (ball_cq _ 0)) (ball_mul (bsum_spec 95 hq) (ball_cq _ 0))

end Vals

/-- **The check of one stored value** at `1 + ib`. -/
def valOKG (b : Q) (p : PV) : Bool :=
  angOKG b (lMid p.1) && nodeOK (lMid p.1) && near (bTG b (lMid p.1)) p.2 sV

/-- **A run of values**: consecutive pieces `a, a+1, …`, each checked. -/
def runVG (b : Q) (ps : List PV) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && valOKG b p && ih (a + 1)) ps

theorem runVG_cons {b : Q} {p : PV} {ps : List PV} {a : Nat} (h1 : p.1 = a) (h2 : valOKG b p = true)
    (h3 : runVG b ps (a + 1) = true) : runVG b (p :: ps) a = true := by
  show (decide (p.1 = a) && valOKG b p && runVG b ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runVG_append (b : Q) (l1 l2 : List PV) : ∀ a, runVG b l1 a = true → runVG b l2 (a + l1.length) = true →
    runVG b (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && valOKG b p && runVG b ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runVG_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

section Vals2

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
theorem valOKG_spec {b : Q} {p : PV} (h : valOKG b p = true) : InB (TLG c (vG b) p.1) (qS p.2.1) (qS p.2.2) sV := by
  unfold valOKG at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hn⟩, hnr⟩ := h
  exact near_spec (ball_TG c hct ha hn) hnr

include hct in
/-- **A checked run of values sums**: `Σ T_j(1 + ib)` lies within `n·10⁻¹⁶` of the summed integers. -/
theorem runVG_sum (b : Q) : ∀ (ps : List PV) (a : Nat), runVG b ps a = true →
    InB (TGsum c (vG b) a ps.length) (qS (sumV1 ps)) (qS (sumV2 ps)) (mq ps.length * sV) := by
  intro ps
  induction ps with
  | nil =>
    intro a _
    exact InB_congr (ball_cq 0 0) (by decide) (by decide) (by unfold Q.Le; decide)
  | cons p ps ih =>
    intro a h
    have h' : (decide (p.1 = a) && valOKG b p && runVG b ps (a + 1)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr⟩ := h'
    have v := valOKG_spec c hct hc
    rw [he] at v
    refine InB_congr (ball_add v (ih (a + 1) hr)) (qS_add _ _) (qS_add _ _) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [List.length_cons, add_num, add_den, mul_num, mul_den]; push_cast; ring

end Vals2

/-! ## The value of `Λ_3(1 + ib)` -/

section Lam

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

theorem vG_re (b : Q) : R.Le (vG b).re (R.ofQ 1) := R.le_refl _

theorem vG_norm {b : Q} (hq : Q.Le (Q.abs 1 + Q.abs b) wNG) : R.Le (norm (vG b)) (R.ofQ wNG) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 1)) (.abs (.const b)))
    (e2 := .const (Q.abs 1 + Q.abs b)) fun _ => Q.eqv_refl _)) (R.ofQ_le hq)

theorem tri3G_alg (A I1 I2 T Cc : Cx) (e : Eqv I1 I2) :
    Eqv (A + -Cc) ((A + -I1) + ((I2 + -T) + (T + -Cc))) :=
  eqv_trans (CE.eqv [A, I2, T, Cc] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 3)))))
      (fun v => by cering) (fun v => by cering))
    (add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e))) (eqv_refl _))

/-- The error of a value: truncation, the piece errors and the value tolerance. -/
abbrev EvG (psE : List (Nat × Int)) : Q := Etr3G + (qS (sumE psE) + mq 500 * sV)

include hct in
set_option maxRecDepth 20000 in
/-- **`I(1 + ib)` from an error run and a value run** of 500 pieces each. -/
theorem lam3_valIG {b : Q} (hq : Q.Le (Q.abs 1 + Q.abs b) wNG) (psE : List (Nat × Int))
    (hE : runEG psE 0 = true) (hlE : psE.length = 500) (psV : List PV) (hV : runVG b psV 0 = true)
    (hlV : psV.length = 500) :
    InB (IvCP 3 c hc (vG b)) (qS (sumV1 psV)) (qS (sumV2 psV)) (EvG psE) := by
  have hv := vG_re b
  have hN := vG_norm hq
  have t := IvP3_truncG c hc hv
  have hne : psE ≠ [] := by intro h0; rw [h0] at hlE; exact absurd hlE (by decide)
  have h5 : 0 + psE.length ≤ 500 := by rw [hlE]
  have r := runEG_int c hct hv hN psE 0 hne h5 hE
  have v := runVG_sum c hct b psV 0 hV
  have eL : Q.Eqv (mq 5) (lEnd (0 + psE.length)) := by rw [hlE]; decide
  have eI := intI_endpoints (gP_uci c (vG b)) (gP_uci c (vG b)) (gP_respG c (vG b))
    (show Q.Eqv 0 (lEnd 0) by decide) eL (zero_abs_le 5) (mq_abs_le 5)
    (lEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) h5)) (lEnd_abs h5)
  have eT : TGsum c (vG b) 0 psE.length = TGsum c (vG b) 0 psV.length := by rw [hlE, hlV]
  rw [eT, hlV] at r
  rw [hlV] at v
  exact R.le_of_eqv_of_le (norm_respects (tri3G_alg _ _ _ _ _ eI)) (normAddB t (normAddB r v))

theorem re_twoG (X : Cx) : R.Eqv (X + ofZ 1 * conj X).re (X.re + X.re) := by
  show R.Eqv (X.re + (R.ofQ (ofInt 1) * X.re + -(R.ofQ 0 * -X.im))) _
  exact RE.eqv [X.re, X.im] (e1 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0))
    (.neg (.mul (.const 0) (.neg (.var 1)))))) (e2 := .add (.var 0) (.var 0)) fun v => by qrc

/-- **`Λ(1 + ib) = 2 Re I(1 + ib)`** (`ε = 1`). -/
theorem rlam_twoG (b : Q) :
    R.Eqv (LamP 3 1 c hc (wPG (R.ofQ b))).re ((IvCP 3 c hc (vG b)).re + (IvCP 3 c hc (vG b)).re) := by
  have e2 : Eqv (two + -wPG (R.ofQ b)) (conj (vG b)) := eqv_symm (wPG_conj (R.ofQ b))
  have e1 : Eqv (LamP 3 1 c hc (wPG (R.ofQ b))) (IvCP 3 c hc (vG b) + ofZ 1 * conj (IvCP 3 c hc (vG b))) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (IvCP_respects 3 c hc e2) (eqv_symm (cj_IvCPG 3 c hc (vG b)))))
  exact R.eqv_trans e1.1 (re_twoG _)

include hct in
/-- **The certified value**: `|Λ_3(1 + ib) − 2S| ≤ 2E` with `S` the summed stored values. -/
theorem lam3_valG {b : Q} (hq : Q.Le (Q.abs 1 + Q.abs b) wNG) (psE : List (Nat × Int))
    (hE : runEG psE 0 = true) (hlE : psE.length = 500) (psV : List PV) (hV : runVG b psV 0 = true)
    (hlV : psV.length = 500) :
    R.Le (R.ofQ (qS (sumV1 psV) + qS (sumV1 psV) + -(EvG psE + EvG psE))) (LamP 3 1 c hc (wPG (R.ofQ b))).re ∧
      R.Le (LamP 3 1 c hc (wPG (R.ofQ b))).re (R.ofQ (qS (sumV1 psV) + qS (sumV1 psV) + (EvG psE + EvG psE))) := by
  have h := lam3_valIG c hc hct hq psE hE hlE psV hV hlV
  have e := rlam_twoG c hc b
  generalize IvCP 3 c hc (vG b) = Z at h e
  generalize (LamP 3 1 c hc (wPG (R.ofQ b))).re = L at e ⊢
  generalize EvG psE = E at h ⊢
  generalize qS (sumV2 psV) = S2 at h
  generalize qS (sumV1 psV) = S at h ⊢
  have hr : R.Le (R.abs (Z.re + -R.ofQ S)) (R.ofQ E) := R.le_trans (abs_re_le (Z + -cq S S2)) h
  generalize Z.re = X at hr e
  have lo : R.Le (R.ofQ S + -R.ofQ E) X := by
    have := R.le_trans (R.neg_le_abs _) hr
    exact R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .add (.const S) (.neg (.const E)))
      (e2 := .add (.add (.const S) (.neg (.const E))) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add
        (R.le_refl _) (R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .const 0)
          (e2 := .add (.neg (.add (.var 0) (.neg (.const S)))) (.add (.var 0) (.neg (.const S)))) fun v => by qrc))
          (R.add_le_add this (R.le_refl _)))) (R.le_of_eqv (RE.eqv [X] (e1 := .add (.add (.const S) (.neg (.const E)))
            (.add (.const E) (.add (.var 0) (.neg (.const S))))) (e2 := .var 0) fun v => by qrc)))
  have hi : R.Le X (R.ofQ S + R.ofQ E) := by
    have := R.le_trans (R.le_abs_self' _) hr
    exact R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .add (.const S) (.add (.var 0) (.neg (.const S))))
      fun v => by qrc)) (R.add_le_add (R.le_refl _) this)
  constructor
  · refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (S + S + -(E + E)))
      (e2 := .add (.add (.const S) (.neg (.const E))) (.add (.const S) (.neg (.const E)))) fun _ => by qrc))
      (R.add_le_add lo lo)) (R.eqv_symm e)
  · refine R.le_of_eqv_of_le e (R.le_trans (R.add_le_add hi hi) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const S) (.const E)) (.add (.const S) (.const E))) (e2 := .const (S + S + (E + E)))
      fun _ => by qrc)))

end Lam


/-! ## The sample heights `t = b` -/

abbrev gb0 : Q := 0
abbrev gb1 : Q := ⟨11, 5, by decide⟩
abbrev gb2 : Q := ⟨37, 10, by decide⟩
abbrev gb3 : Q := ⟨51, 10, by decide⟩
abbrev gb4 : Q := ⟨63, 10, by decide⟩
abbrev gb5 : Q := ⟨36, 5, by decide⟩
abbrev gb6 : Q := ⟨42, 5, by decide⟩
abbrev gb7 : Q := ⟨93, 10, by decide⟩

end TDLean.Millennium.BSD.MCx
