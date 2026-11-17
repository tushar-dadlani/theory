/-
  TDLean.Constructive.CxWeilConst -- **W881: certified rational enclosures of the constants of the explicit formula**
  (move 10 of `docs/rh_status.md`; for the named terms of the explicit formula, W860+).

  All brackets have width `10⁻¹⁵` (`log`) or come from them by exact interval arithmetic; each is one kernel call.
  * **`Cx.lnI m`**, **`Cx.ln_in m`**: `log(m+1) ∈ lnI m` for `m = 1, …, 6` (`n = m+1 = 2, …, 7`), by `Cx.lnatOK`
    (`e^{l₁} ≤ n ≤ e^{l₂}` with the exponential series enclosures of `CxXiEval`).
  * **`Cx.isq_in`**: `e^{−log(m+1)/2} = 1/√(m+1) ∈ [e^{−l₂/2}, e^{−l₁/2}]` (`Cx.negLo`/`Cx.negHi`, exp monotone).
  * `π ∈ [piL, piU]` (`Cx.pi_in`, width `2·10⁻¹⁸`); **`Cx.logpi_in`**: `log π ∈ [1.144729885849400, …+10⁻¹⁵]`.
  * **`Cx.gSpl_in`**: `g(log(m+1))` (the B-spline `Cx.gSpl`) in an interval, from the signs of `log n + k` (`log n > 0`,
    `log n − 2 < 0` for `n ≤ 7`, `log 2 − 1 < 0 < log n − 1` for `n ≥ 3`; `Cx.mneg_pos`/`Cx.mneg_neg`), so
    `g(log 2) = (4(L−1)³ − (L−2)³)/6` and `g(log n) = −(L−2)³/6` for `3 ≤ n ≤ 7`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSCert
import TDLean.Constructive.CxRSTerm
import TDLean.Constructive.CxWeilPrimeSum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `10¹⁵`. -/
abbrev wcS : Nat := 1000000000000000

/-- The brackets of `log n`, `n = m + 1`. -/
def lnI : Nat → Q × Q
  | 1 => (⟨693147180559945, wcS, by decide⟩, ⟨693147180559946, wcS, by decide⟩)
  | 2 => (⟨1098612288668109, wcS, by decide⟩, ⟨1098612288668110, wcS, by decide⟩)
  | 3 => (⟨1386294361119890, wcS, by decide⟩, ⟨1386294361119891, wcS, by decide⟩)
  | 4 => (⟨1609437912434100, wcS, by decide⟩, ⟨1609437912434101, wcS, by decide⟩)
  | 5 => (⟨1791759469228055, wcS, by decide⟩, ⟨1791759469228056, wcS, by decide⟩)
  | 6 => (⟨1945910149055313, wcS, by decide⟩, ⟨1945910149055314, wcS, by decide⟩)
  | _ => (0, 0)

theorem ln1 : lnatOK 1 (lnI 1).1 (lnI 1).2 = true := by decide +kernel
theorem ln2 : lnatOK 2 (lnI 2).1 (lnI 2).2 = true := by decide +kernel
theorem ln3 : lnatOK 3 (lnI 3).1 (lnI 3).2 = true := by decide +kernel
theorem ln4 : lnatOK 4 (lnI 4).1 (lnI 4).2 = true := by decide +kernel
theorem ln5 : lnatOK 5 (lnI 5).1 (lnI 5).2 = true := by decide +kernel
theorem ln6 : lnatOK 6 (lnI 6).1 (lnI 6).2 = true := by decide +kernel

/-- **`log n ∈ lnI m`** for `n = m + 1 ∈ {2, …, 7}`. -/
theorem ln_in : ∀ m, 1 ≤ m → m ≤ 6 → InIv (R.lnat m) (lnI m)
  | 1, _, _ => lnat_in ln1
  | 2, _, _ => lnat_in ln2
  | 3, _, _ => lnat_in ln3
  | 4, _, _ => lnat_in ln4
  | 5, _, _ => lnat_in ln5
  | 6, _, _ => lnat_in ln6
  | 0, h, _ => absurd h (by decide)
  | _ + 7, _, h => absurd h (by omega)

/-! ## `1/√n = e^{−log n/2}` -/

theorem half_mul_le {L : R} {l : Q} (h : R.Le L (R.ofQ l)) : R.Le (L * R.ofQ (invSucc 1)) (R.ofQ (invSucc 1 * l)) :=
  R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const l)) (e2 := .const (invSucc 1 * l))
      fun _ => Q.eqv_refl _)))

theorem half_mul_ge {L : R} {l : Q} (h : R.Le (R.ofQ l) L) : R.Le (R.ofQ (invSucc 1 * l)) (L * R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * l)) (e2 := .mul (.const (invSucc 1)) (.const l))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h) (R.le_of_eqv (R.mul_comm _ _)))

/-- **`e^{−L/2} ∈ [e^{−l₂/2}, e^{−l₁/2}]`** for `L ∈ [l₁, l₂]`. -/
theorem isq_in {L : R} {i : Q × Q} (h : InIv L i) (hlo : negLoOK (invSucc 1 * i.2) = true)
    (hhi : negHiOK (invSucc 1 * i.1) = true) :
    InIv (R.exp (-(L * R.ofQ (invSucc 1)))) (negLo (invSucc 1 * i.2), negHi (invSucc 1 * i.1)) :=
  ⟨R.le_trans (negLo_spec hlo) (R.exp_mono (R.neg_le_neg (half_mul_le h.2))),
   R.le_trans (R.exp_mono (R.neg_le_neg (half_mul_ge h.1))) (negHi_spec hhi)⟩

theorem isq1 : negLoOK (invSucc 1 * (lnI 1).2) = true ∧ negHiOK (invSucc 1 * (lnI 1).1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem isq2 : negLoOK (invSucc 1 * (lnI 2).2) = true ∧ negHiOK (invSucc 1 * (lnI 2).1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem isq3 : negLoOK (invSucc 1 * (lnI 3).2) = true ∧ negHiOK (invSucc 1 * (lnI 3).1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem isq4 : negLoOK (invSucc 1 * (lnI 4).2) = true ∧ negHiOK (invSucc 1 * (lnI 4).1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem isq5 : negLoOK (invSucc 1 * (lnI 5).2) = true ∧ negHiOK (invSucc 1 * (lnI 5).1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem isq6 : negLoOK (invSucc 1 * (lnI 6).2) = true ∧ negHiOK (invSucc 1 * (lnI 6).1) = true := ⟨by decide +kernel, by decide +kernel⟩

/-- The bracket of `1/√n`. -/
abbrev isqI (m : Nat) : Q × Q := (negLo (invSucc 1 * (lnI m).2), negHi (invSucc 1 * (lnI m).1))

/-- **`1/√n ∈ isqI m`** for `n = m + 1 ∈ {2, …, 7}`. -/
theorem isq_in' : ∀ m, 1 ≤ m → m ≤ 6 → InIv (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) (isqI m)
  | 1, a, b => isq_in (ln_in 1 a b) isq1.1 isq1.2
  | 2, a, b => isq_in (ln_in 2 a b) isq2.1 isq2.2
  | 3, a, b => isq_in (ln_in 3 a b) isq3.1 isq3.2
  | 4, a, b => isq_in (ln_in 4 a b) isq4.1 isq4.2
  | 5, a, b => isq_in (ln_in 5 a b) isq5.1 isq5.2
  | 6, a, b => isq_in (ln_in 6 a b) isq6.1 isq6.2
  | 0, h, _ => absurd h (by decide)
  | _ + 7, _, h => absurd h (by omega)

/-! ## `log π` -/

/-- The bracket of `log π`. -/
abbrev logPiI : Q × Q := (⟨1144729885849400, wcS, by decide⟩, ⟨1144729885849401, wcS, by decide⟩)

theorem lpi_chk : (expOK logPiI.1 (kE logPiI.1) && decide (Q.Le (expHi logPiI.1 (kE logPiI.1)) piL)) = true ∧
    (expOK logPiI.2 (kE logPiI.2) && decide (Q.Le piU (expLo logPiI.2 (kE logPiI.2)))) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **`log π ∈ logPiI`** (for any positivity witness of `π`). -/
theorem logpi_in (hp : R.PosBound R.pi) : InIv (R.log R.pi hp) logPiI := by
  have c1 := lpi_chk.1
  have c2 := lpi_chk.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c1 c2
  refine ⟨R.le_of_exp_le ?_, R.le_of_exp_le ?_⟩
  · exact R.le_trans (expEnc_spec c1.1).2 (R.le_trans (R.ofQ_le c1.2) (R.le_trans pi_in.1
      (R.le_of_eqv (R.eqv_symm (R.exp_log _ hp)))))
  · exact R.le_trans (R.le_of_eqv (R.exp_log _ hp)) (R.le_trans pi_in.2 (R.le_trans (R.ofQ_le c2.2) (expEnc_spec c2.1).1))

/-! ## `g(log n)` -/

theorem spc_zero {x : R} (h : R.Eqv x (R.ofQ 0)) : R.Eqv (spCub x) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects h h) h)) (R.eqv_refl _))
    (RE.eqv [] (e1 := .mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide)

theorem spc_resp {x y : R} (h : R.Eqv x y) : R.Eqv (spCub x) (spCub y) :=
  R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects h h) h)) (R.eqv_refl _)

/-- **`g(L) = −(L−2)³/6`** for `1 ≤ L ≤ 2`. -/
theorem gSpl_mid {L : R} (h1 : R.Le (R.ofQ 1) L) (h2 : R.Le L (R.ofQ (mq 2))) :
    R.Eqv (gSpl L) (spCub (L + R.ofQ (-mq 2))) := by
  have h0 : R.Le (R.ofQ 0) L := R.le_trans (R.ofQ_le (by decide)) h1
  have p0 := mneg_pos h0
  have p1 := mneg_pos (shift_ge (c := 1) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p2 := mneg_pos (shift_ge (c := -1) (R.le_trans (R.ofQ_le (by decide)) h1))
  have p3 := mneg_pos (shift_ge (c := mq 2) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p4 := mneg_neg (shift_le (c := -mq 2) (R.le_trans h2 (R.ofQ_le (by decide))))
  show R.Eqv (gSum (mneg L) (mneg (L + R.ofQ 1)) (mneg (L + R.ofQ (-1)))
    (mneg (L + R.ofQ (mq 2))) (mneg (L + R.ofQ (-mq 2)))) _
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (spc_zero p0)) (R.mul_respects (R.eqv_refl _) (spc_zero p1)))
    (R.mul_respects (R.eqv_refl _) (spc_zero p2))) (spc_zero p3)) (spc_resp p4)) ?_
  exact RE.eqv [spCub (L + R.ofQ (-mq 2))] (e1 := .add (.add (.add (.add (.mul (.const (mq 6)) (.const 0))
    (.mul (.const (-mq 4)) (.const 0))) (.mul (.const (-mq 4)) (.const 0))) (.const 0)) (.var 0)) (e2 := .var 0)
    fun v => by simp only [RE.ev]; qeq

/-- **`g(L) = −4·(−(L−1)³/6) + (−(L−2)³/6)`** for `0 ≤ L ≤ 1`. -/
theorem gSpl_low {L : R} (h0 : R.Le (R.ofQ 0) L) (h1 : R.Le L (R.ofQ 1)) :
    R.Eqv (gSpl L) (R.ofQ (-mq 4) * spCub (L + R.ofQ (-1)) + spCub (L + R.ofQ (-mq 2))) := by
  have p0 := mneg_pos h0
  have p1 := mneg_pos (shift_ge (c := 1) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p2 := mneg_neg (shift_le (c := -1) (R.le_trans h1 (R.ofQ_le (by decide))))
  have p3 := mneg_pos (shift_ge (c := mq 2) (R.le_trans (R.ofQ_le (by decide)) h0))
  have p4 := mneg_neg (shift_le (c := -mq 2) (R.le_trans h1 (R.ofQ_le (by decide))))
  show R.Eqv (gSum (mneg L) (mneg (L + R.ofQ 1)) (mneg (L + R.ofQ (-1)))
    (mneg (L + R.ofQ (mq 2))) (mneg (L + R.ofQ (-mq 2)))) _
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (spc_zero p0)) (R.mul_respects (R.eqv_refl _) (spc_zero p1)))
    (R.mul_respects (R.eqv_refl _) (spc_resp p2))) (spc_zero p3)) (spc_resp p4)) ?_
  exact RE.eqv [spCub (L + R.ofQ (-1)), spCub (L + R.ofQ (-mq 2))] (e1 := .add (.add (.add (.add (.mul (.const (mq 6)) (.const 0))
    (.mul (.const (-mq 4)) (.const 0))) (.mul (.const (-mq 4)) (.var 0))) (.const 0)) (.var 1))
    (e2 := .add (.mul (.const (-mq 4)) (.var 0)) (.var 1))
    fun v => by simp only [RE.ev]; qeq

/-- The bracket of `−x³/6`. -/
abbrev spI (X : Q × Q) : Q × Q := ivMulR (ivNegR (ivMulR (ivMulR X X) X)) (invSucc 5, invSucc 5)

theorem const_in (c : Q) : InIv (R.ofQ c) (c, c) := ⟨R.le_refl _, R.le_refl _⟩

theorem spc_in {x : R} {X : Q × Q} (h : InIv x X) : InIv (spCub x) (spI X) :=
  ivMulR_spec (iv_in_negR (ivMulR_spec (ivMulR_spec h h) h)) (const_in _)

theorem shift_in {x : R} {X : Q × Q} (h : InIv x X) (c : Q) : InIv (x + R.ofQ c) (ivAdd X (c, c)) :=
  iv_in_add h (const_in c)

/-- The bracket of `g(log 2)`. -/
abbrev gSplI1 : Q × Q :=
  ivAdd (ivMulR (-mq 4, -mq 4) (spI (ivAdd (lnI 1) (-1, -1)))) (spI (ivAdd (lnI 1) (-mq 2, -mq 2)))

/-- The bracket of `g(log n)`, `3 ≤ n = m + 1 ≤ 7`. -/
abbrev gSplI (m : Nat) : Q × Q := spI (ivAdd (lnI m) (-mq 2, -mq 2))

theorem gchk : ∀ m, 2 ≤ m → m ≤ 6 → (decide (Q.Le 1 (lnI m).1) && decide (Q.Le (lnI m).2 (mq 2))) = true
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 0, h, _ => absurd h (by decide)
  | 1, h, _ => absurd h (by decide)
  | _ + 7, _, h => absurd h (by omega)

theorem gchk1 : (decide (Q.Le 0 (lnI 1).1) && decide (Q.Le (lnI 1).2 1)) = true := by decide +kernel

/-- **`g(log 2) ∈ gSplI1`.** -/
theorem gSpl_in1 : InIv (gSpl (R.lnat 1)) gSplI1 := by
  have hl := ln_in 1 (by decide) (by decide)
  have c := gchk1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have e := gSpl_low (R.le_trans (R.ofQ_le c.1) hl.1) (R.le_trans hl.2 (R.ofQ_le c.2))
  have hi := iv_in_add (ivMulR_spec (const_in (-mq 4)) (spc_in (shift_in hl (-1)))) (spc_in (shift_in hl (-mq 2)))
  exact ⟨R.le_trans hi.1 (R.le_of_eqv (R.eqv_symm e)), R.le_trans (R.le_of_eqv e) hi.2⟩

/-- **`g(log n) ∈ gSplI m`** for `n = m + 1 ∈ {3, …, 7}`. -/
theorem gSpl_in (m : Nat) (h2 : 2 ≤ m) (h6 : m ≤ 6) : InIv (gSpl (R.lnat m)) (gSplI m) := by
  have hl := ln_in m (Nat.le_trans (by decide) h2) h6
  have c := gchk m h2 h6
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have e := gSpl_mid (R.le_trans (R.ofQ_le c.1) hl.1) (R.le_trans hl.2 (R.ofQ_le c.2))
  have hi := spc_in (shift_in hl (-mq 2))
  exact ⟨R.le_trans hi.1 (R.le_of_eqv (R.eqv_symm e)), R.le_trans (R.le_of_eqv e) hi.2⟩

/-! ## `Λ(n)` and the prime terms -/

theorem vonM4 : R.Eqv (R.vonM 4) (R.lnat 1) := by
  have e : R.vonM 4 = R.ofQ 0 + R.ofQ (mq 0) * R.lg 0 + R.ofQ (mq 0) * R.lg 1 + R.ofQ (mq 1) * R.lg 2 +
      R.ofQ (mq 0) * R.lg 3 + R.ofQ (mq 0) * R.lg 4 := rfl
  rw [e]
  exact RE.eqv [R.lg 0, R.lg 1, R.lg 2, R.lg 3, R.lg 4]
    (e1 := .add (.add (.add (.add (.add (.const 0) (.mul (.const (mq 0)) (.var 0))) (.mul (.const (mq 0)) (.var 1)))
      (.mul (.const (mq 1)) (.var 2))) (.mul (.const (mq 0)) (.var 3))) (.mul (.const (mq 0)) (.var 4)))
    (e2 := .var 2) fun v => by simp only [RE.ev]; qeq

theorem vonM6 : R.Eqv (R.vonM 6) (R.ofQ 0) := by
  have e : R.vonM 6 = R.ofQ 0 + R.ofQ (mq 0) * R.lg 0 + R.ofQ (mq 0) * R.lg 1 + R.ofQ (mq 0) * R.lg 2 +
      R.ofQ (mq 0) * R.lg 3 + R.ofQ (mq 0) * R.lg 4 + R.ofQ (mq 0) * R.lg 5 + R.ofQ (mq 0) * R.lg 6 := rfl
  rw [e]
  exact RE.eqv [R.lg 0, R.lg 1, R.lg 2, R.lg 3, R.lg 4, R.lg 5, R.lg 6]
    (e1 := .add (.add (.add (.add (.add (.add (.add (.const 0) (.mul (.const (mq 0)) (.var 0))) (.mul (.const (mq 0)) (.var 1)))
      (.mul (.const (mq 0)) (.var 2))) (.mul (.const (mq 0)) (.var 3))) (.mul (.const (mq 0)) (.var 4)))
      (.mul (.const (mq 0)) (.var 5))) (.mul (.const (mq 0)) (.var 6)))
    (e2 := .const 0) fun v => by simp only [RE.ev]; qeq

/-- The bracket of `Λ(n)`, `n = m + 1`. -/
def lamI : Nat → Q × Q
  | 3 => lnI 1
  | 5 => (0, 0)
  | m => lnI m

theorem lam_in : ∀ m, 1 ≤ m → m ≤ 6 → InIv (R.vonM (m + 1)) (lamI m)
  | 1, _, _ => let h := ln_in 1 (by decide) (by decide)
      ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm (R.vonM_prime (p := 2) (by decide)))),
       R.le_trans (R.le_of_eqv (R.vonM_prime (p := 2) (by decide))) h.2⟩
  | 2, _, _ => let h := ln_in 2 (by decide) (by decide)
      ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm (R.vonM_prime (p := 3) (by decide)))),
       R.le_trans (R.le_of_eqv (R.vonM_prime (p := 3) (by decide))) h.2⟩
  | 3, _, _ => let h := ln_in 1 (by decide) (by decide)
      ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm vonM4)), R.le_trans (R.le_of_eqv vonM4) h.2⟩
  | 4, _, _ => let h := ln_in 4 (by decide) (by decide)
      ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm (R.vonM_prime (p := 5) (by decide)))),
       R.le_trans (R.le_of_eqv (R.vonM_prime (p := 5) (by decide))) h.2⟩
  | 5, _, _ => ⟨R.le_of_eqv (R.eqv_symm vonM6), R.le_of_eqv vonM6⟩
  | 6, _, _ => let h := ln_in 6 (by decide) (by decide)
      ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm (R.vonM_prime (p := 7) (by decide)))),
       R.le_trans (R.le_of_eqv (R.vonM_prime (p := 7) (by decide))) h.2⟩
  | 0, h, _ => absurd h (by decide)
  | _ + 7, _, h => absurd h (by omega)

/-- The bracket of `g(log n)`. -/
def gI' (m : Nat) : Q × Q := match m with
  | 1 => gSplI1
  | m => gSplI m

theorem g_in' : ∀ m, 1 ≤ m → m ≤ 6 → InIv (gSpl (R.lnat m)) (gI' m)
  | 1, _, _ => gSpl_in1
  | 2, _, _ => gSpl_in 2 (by decide) (by decide)
  | 3, _, _ => gSpl_in 3 (by decide) (by decide)
  | 4, _, _ => gSpl_in 4 (by decide) (by decide)
  | 5, _, _ => gSpl_in 5 (by decide) (by decide)
  | 6, _, _ => gSpl_in 6 (by decide) (by decide)
  | 0, h, _ => absurd h (by decide)
  | _ + 7, _, h => absurd h (by omega)

/-- **The bracket of the prime term** `wPrimeT m = Λ(n)·n^{−1/2}·π·g(log n)`. -/
def wPI (m : Nat) : Q × Q := ivMulR (ivMulR (ivMulR (lamI m) (isqI m)) (piL, piU)) (gI' m)

/-- **`wPrimeT m ∈ wPI m`** for `n = m + 1 ∈ {2, …, 7}`. -/
theorem wPrimeT_in (m : Nat) (h1 : 1 ≤ m) (h6 : m ≤ 6) : InIv (wPrimeT m) (wPI m) :=
  ivMulR_spec (ivMulR_spec (ivMulR_spec (lam_in m h1 h6) (isq_in' m h1 h6)) pi_in) (g_in' m h1 h6)

end Cx

end TDLean.Constructive
