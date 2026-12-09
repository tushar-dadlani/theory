/-
  TDLean.Millennium.BSDCubeCertM2 -- **the cheap generic certificate `Λ_p(1) # 0` for `x³ + y³ = p`,
  `p ≡ 5 (mod 9)` prime** (choice-free).

  The certificate `cube_cert_apart` of `BSDCubeCert` has two quadratic kernel costs besides the theta
  table: each head lower bound `lowG` recomputes `rL^{m+1}` (or `rH^{m+1}`) exactly (numbers with
  `~6m` digits), and every entry is looked up by index. Here the head is one linear pass:

  * `PLM`, `PHM`: running powers `DEN·rL^m`, `DEN·rH^m` rounded down / up at a fixed denominator `DEN`
    (`PL_le`: `PL m / DEN ≤ rL^m`, `PH_ge`: `rH^m ≤ PH m / DEN`);
  * `loFM`: the rounded head term lower bound (`loF_le`: `≤ lowG`);
  * `sumGoM`: one pass over the table, returning `(PH (N0+1), Σ lo)` (`sumGo_eq`);
  * `CCertM`, `CCertM.Valid`: the data and decidable conditions, `CCertM.toC`/`Valid.toV` the old
    certificate with `lw` computed (no `lw` table and no `hlw` checks);
  * **`cube_certM_apart`**: with the tree table check `TbOKT` of `BSDCubeCertM1`,
    `Λ_p(1) = LamPE (scC p) 1 aₙ (1)` is apart from `0` -- the same conclusion as `cube_cert_apart`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertM1

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Rounded running powers -/

/-- `⌊pl · rL⌋`. -/
def stLM (rL : Q) (pl : ℤ) : ℤ := pl * rL.num / (rL.den : ℤ)

/-- `⌈ph · rH⌉`. -/
def stHM (rH : Q) (ph : ℤ) : ℤ := (ph * rH.num + ((rH.den : ℤ) - 1)) / (rH.den : ℤ)

/-- `DEN · rL^m`, rounded down step by step. -/
def PLM (rL : Q) (DEN : ℤ) : ℕ → ℤ
  | 0 => DEN
  | m + 1 => stLM rL (PLM rL DEN m)

/-- `DEN · rH^m`, rounded up step by step. -/
def PHM (rH : Q) (DEN : ℤ) : ℕ → ℤ
  | 0 => DEN
  | m + 1 => stHM rH (PHM rH DEN m)

theorem PL_nonneg {rL : Q} {DEN : ℤ} (hr : 0 ≤ rL.num) (hD : 0 ≤ DEN) : ∀ m, 0 ≤ PLM rL DEN m
  | 0 => hD
  | m + 1 => Int.ediv_nonneg (Int.mul_nonneg (PL_nonneg hr hD m) hr) (Int.natCast_nonneg _)

theorem PL_le {rL : Q} {DEN : ℕ} (hr : 0 ≤ rL.num) :
    ∀ m, PLM rL DEN m * ((powC rL m).den : ℤ) ≤ (powC rL m).num * DEN
  | 0 => by show (DEN : ℤ) * ((1 : ℕ) : ℤ) ≤ 1 * DEN; omega
  | m + 1 => by
    have ih := PL_le (DEN := DEN) hr m
    have hf := Int.ediv_mul_le (PLM rL DEN m * rL.num) (Int.ne_of_gt rL.den_pos_int)
    show stLM rL (PLM rL DEN m) * (((powC rL m).den * rL.den : ℕ) : ℤ) ≤ ((powC rL m).num * rL.num) * DEN
    unfold stLM
    rw [Nat.cast_mul]
    have hd0 : (0 : ℤ) ≤ ((powC rL m).den : ℤ) := Int.natCast_nonneg _
    calc PLM rL DEN m * rL.num / (rL.den : ℤ) * (((powC rL m).den : ℤ) * (rL.den : ℤ))
        = (PLM rL DEN m * rL.num / (rL.den : ℤ) * (rL.den : ℤ)) * ((powC rL m).den : ℤ) := by ring
      _ ≤ (PLM rL DEN m * rL.num) * ((powC rL m).den : ℤ) := Int.mul_le_mul_of_nonneg_right hf hd0
      _ = rL.num * (PLM rL DEN m * ((powC rL m).den : ℤ)) := by ring
      _ ≤ rL.num * ((powC rL m).num * DEN) := Int.mul_le_mul_of_nonneg_left ih hr
      _ = ((powC rL m).num * rL.num) * DEN := by ring

theorem ceil_geM (x : ℤ) {b : ℤ} (hb : 0 < b) : x ≤ (x + (b - 1)) / b * b := by
  have h := Int.lt_ediv_add_one_mul_self (x + (b - 1)) hb
  have e : ((x + (b - 1)) / b + 1) * b = (x + (b - 1)) / b * b + b := by ring
  rw [e] at h
  omega

theorem PH_ge {rH : Q} {DEN : ℕ} (hr : 0 ≤ rH.num) :
    ∀ m, (powC rH m).num * DEN ≤ PHM rH DEN m * ((powC rH m).den : ℤ)
  | 0 => by show 1 * (DEN : ℤ) ≤ (DEN : ℤ) * ((1 : ℕ) : ℤ); omega
  | m + 1 => by
    have ih := PH_ge (DEN := DEN) hr m
    have hc := ceil_geM (PHM rH DEN m * rH.num) rH.den_pos_int
    show ((powC rH m).num * rH.num) * DEN ≤ stHM rH (PHM rH DEN m) * (((powC rH m).den * rH.den : ℕ) : ℤ)
    unfold stHM
    rw [Nat.cast_mul]
    have hd0 : (0 : ℤ) ≤ ((powC rH m).den : ℤ) := Int.natCast_nonneg _
    calc ((powC rH m).num * rH.num) * DEN = rH.num * ((powC rH m).num * DEN) := by ring
      _ ≤ rH.num * (PHM rH DEN m * ((powC rH m).den : ℤ)) := Int.mul_le_mul_of_nonneg_left ih hr
      _ = (PHM rH DEN m * rH.num) * ((powC rH m).den : ℤ) := by ring
      _ ≤ ((PHM rH DEN m * rH.num + ((rH.den : ℤ) - 1)) / (rH.den : ℤ) * (rH.den : ℤ)) * ((powC rH m).den : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hc hd0
      _ = _ := by ring

/-! ## 2. The rounded head terms -/

/-- The rounded lower bound (numerator over `DEN`) of the `m`-th term with `aₘ₊₁ = t`, from `pl ≈ DEN rL^{m+1}`,
`ph ≈ DEN rH^{m+1}`. -/
def loFM (XL XH : Q) (t : ℤ) (m : ℕ) (pl ph : ℤ) : ℤ :=
  if 0 ≤ t then t * XL.num * pl / (((m + 1 : ℕ) : ℤ) * (XL.den : ℤ))
  else t * XH.num * ph / (((m + 1 : ℕ) : ℤ) * (XH.den : ℤ))

theorem loF_le {p : ℕ} (C : CCert p) {DEN : ℕ} (hDEN : 0 < DEN) (t : ℤ) (m : ℕ) {pl ph : ℤ}
    (hXL : 0 ≤ (C.qEl * ilo17).num) (hXH : 0 ≤ (C.qEh * iq17).num)
    (hpl : pl * ((powC C.rL (m + 1)).den : ℤ) ≤ (powC C.rL (m + 1)).num * DEN)
    (hph : (powC C.rH (m + 1)).num * DEN ≤ ph * ((powC C.rH (m + 1)).den : ℤ)) :
    Q.Le ⟨loFM (C.qEl * ilo17) (C.qEh * iq17) t m pl ph, DEN, hDEN⟩ (lowG C t m) := by
  unfold loFM lowG
  have hm : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, if_pos ht]
    generalize C.qEl * ilo17 = X at hXL ⊢
    generalize powC C.rL (m + 1) = P at hpl ⊢
    unfold Q.Le
    show _ * (((1 * (m + 1)) * X.den * P.den : ℕ) : ℤ) ≤ (t * 1 * X.num * P.num) * (DEN : ℤ)
    have hb : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) * (X.den : ℤ) := Int.mul_pos hm X.den_pos_int
    have hf := Int.ediv_mul_le (t * X.num * pl) (Int.ne_of_gt hb)
    have hP0 : (0 : ℤ) ≤ (P.den : ℤ) := Int.natCast_nonneg _
    have htX : 0 ≤ t * X.num := Int.mul_nonneg ht hXL
    rw [Nat.cast_mul, Nat.cast_mul, Nat.one_mul]
    calc t * X.num * pl / (((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * ((((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * (P.den : ℤ))
        = (t * X.num * pl / (((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * (((m + 1 : ℕ) : ℤ) * (X.den : ℤ))) * (P.den : ℤ) := by ring
      _ ≤ (t * X.num * pl) * (P.den : ℤ) := Int.mul_le_mul_of_nonneg_right hf hP0
      _ = (t * X.num) * (pl * (P.den : ℤ)) := by ring
      _ ≤ (t * X.num) * (P.num * DEN) := Int.mul_le_mul_of_nonneg_left hpl htX
      _ = _ := by ring
  · rw [if_neg ht, if_neg ht]
    generalize C.qEh * iq17 = X at hXH ⊢
    generalize powC C.rH (m + 1) = P at hph ⊢
    unfold Q.Le
    show _ * (((1 * (m + 1)) * X.den * P.den : ℕ) : ℤ) ≤ (t * 1 * X.num * P.num) * (DEN : ℤ)
    have hb : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) * (X.den : ℤ) := Int.mul_pos hm X.den_pos_int
    have hf := Int.ediv_mul_le (t * X.num * ph) (Int.ne_of_gt hb)
    have hP0 : (0 : ℤ) ≤ (P.den : ℤ) := Int.natCast_nonneg _
    have htX : t * X.num ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hXH
    rw [Nat.cast_mul, Nat.cast_mul, Nat.one_mul]
    have hneg : (t * X.num) * (ph * (P.den : ℤ)) ≤ (t * X.num) * (P.num * DEN) := by
      have := Int.mul_le_mul_of_nonneg_left hph (Int.neg_nonneg_of_nonpos htX)
      have e1 : -(t * X.num) * (P.num * (DEN : ℤ)) = -((t * X.num) * (P.num * DEN)) := by ring
      have e2 : -(t * X.num) * (ph * (P.den : ℤ)) = -((t * X.num) * (ph * (P.den : ℤ))) := by ring
      rw [e1, e2] at this
      omega
    calc t * X.num * ph / (((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * ((((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * (P.den : ℤ))
        = (t * X.num * ph / (((m + 1 : ℕ) : ℤ) * (X.den : ℤ)) * (((m + 1 : ℕ) : ℤ) * (X.den : ℤ))) * (P.den : ℤ) := by ring
      _ ≤ (t * X.num * ph) * (P.den : ℤ) := Int.mul_le_mul_of_nonneg_right hf hP0
      _ = (t * X.num) * (ph * (P.den : ℤ)) := by ring
      _ ≤ (t * X.num) * (P.num * DEN) := hneg
      _ = _ := by ring

/-! ## 3. One pass over the table -/

section Pass

variable (rL rH XL XH : Q)

/-- The rounded head lower bounds, from the running powers. -/
def lwGoM : List ℤ → ℕ → ℤ → ℤ → List ℤ
  | [], _, _, _ => []
  | t :: l, m, pl, ph => loFM XL XH t m (stLM rL pl) (stHM rH ph) :: lwGoM l (m + 1) (stLM rL pl) (stHM rH ph)

/-- **The kernel's pass**: `(final ph, S + Σ lo)`. -/
def sumGoM : List ℤ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ
  | [], _, _, ph, S => (ph, S)
  | t :: l, m, pl, ph, S =>
    sumGoM l (m + 1) (stLM rL pl) (stHM rH ph) (S + loFM XL XH t m (stLM rL pl) (stHM rH ph))

theorem sumGo_eq (DEN : ℤ) : ∀ (l : List ℤ) (m : ℕ) (S : ℤ),
    sumGoM rL rH XL XH l m (PLM rL DEN m) (PHM rH DEN m) S =
      (PHM rH DEN (m + l.length), S + sumUpTo (lwGoM rL rH XL XH l m (PLM rL DEN m) (PHM rH DEN m)) l.length)
  | [], m, S => by
    show (PHM rH DEN m, S) = (PHM rH DEN (m + 0), S + sumUpTo [] 0)
    rw [Nat.add_zero, sumUpTo_zero, Int.add_zero]
  | t :: l, m, S => by
    have ih := sumGo_eq DEN l (m + 1) (S + loFM XL XH t m (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1)))
    show sumGoM rL rH XL XH l (m + 1) (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1))
        (S + loFM XL XH t m (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1))) =
      (PHM rH DEN (m + (l.length + 1)), S + (loFM XL XH t m (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1)) +
        sumUpTo (lwGoM rL rH XL XH l (m + 1) (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1))) l.length))
    rw [ih, show m + 1 + l.length = m + (l.length + 1) by omega, Int.add_assoc]

theorem lwGo_get (DEN : ℤ) : ∀ (l : List ℤ) (m i : ℕ), i < l.length →
    (lwGoM rL rH XL XH l m (PLM rL DEN m) (PHM rH DEN m)).getD i 0 =
      loFM XL XH (l.getD i 0) (m + i) (PLM rL DEN (m + i + 1)) (PHM rH DEN (m + i + 1))
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | t :: l, m, 0, _ => rfl
  | t :: l, m, i + 1, h => by
    have ih := lwGo_get DEN l (m + 1) i (by simp only [List.length_cons] at h; omega)
    show (lwGoM rL rH XL XH l (m + 1) (PLM rL DEN (m + 1)) (PHM rH DEN (m + 1))).getD i 0 = _
    rw [ih, show m + 1 + i = m + (i + 1) by omega]
    rfl

end Pass

/-! ## 4. The certificate data and its conditions -/

/-- The rational data of a cheap certificate for `x³ + y³ = p`: as `CCert`, without the `lw` table, with the
multiplicative split table `st` (both tables are Braun trees, `BTM`). The rounding denominator is `ld + 1`. -/
structure CCertM (p : ℕ) where
  qEl : Q
  qEh : Q
  qFl : Q
  qFh : Q
  lamL : Q
  lamH : Q
  rL : Q
  rH : Q
  KL : ℕ
  KH : ℕ
  D : Q
  T : Q
  N0 : ℕ
  Ki : ℕ
  dd : ℕ
  ld : ℕ
  tr : BTM ℤ
  st : BTM ℕ

namespace CCertM

variable {p : ℕ} (C : CCertM p)

/-- The head table `[a₁, …, a_{N0+1}]` read off the tree. -/
def tbl : List ℤ := C.tr.toL (C.N0 + 1)

theorem tbl_len : C.tbl.length = C.N0 + 1 := BTM.toL_len _ _

/-- The computed head lower bounds. -/
def lwL : List ℤ :=
  lwGoM C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) C.tbl 0 (PLM C.rL (C.ld + 1 : ℕ) 0) (PHM C.rH (C.ld + 1 : ℕ) 0)

/-- The kernel's one pass. -/
def fin : ℤ × ℤ :=
  sumGoM C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) C.tbl 0 (C.ld + 1 : ℕ) (C.ld + 1 : ℕ) 0

/-- The old certificate, with `lw` computed. -/
def toC : CCert p where
  qEl := C.qEl
  qEh := C.qEh
  qFl := C.qFl
  qFh := C.qFh
  lamL := C.lamL
  lamH := C.lamH
  rL := C.rL
  rH := C.rH
  KL := C.KL
  KH := C.KH
  D := C.D
  T := C.T
  N0 := C.N0
  Ki := C.Ki
  dd := C.dd
  ld := C.ld
  tbl := C.tbl
  lw := C.lwL

end CCertM

/-- The decidable conditions of a cheap certificate. -/
structure CCertM.Valid {p : ℕ} (h5 : 5 ≤ p) (C : CCertM p) : Prop where
  hEh0 : 0 < C.qEh.num
  hEhnn : Q.Le 0 C.qEh
  hEh : Q.Le (invSucc 31 * mq (27 * (p * p))) (C.qEh * C.qEh)
  hFl : Q.Le (C.qFl * C.qEh) 1
  hFl0 : Q.Le 0 C.qFl
  hFh0 : 0 < C.qFh.num
  hFhnn : Q.Le 0 C.qFh
  hFh : Q.Le (qNi p h5 * mq 32) (C.qFh * C.qFh)
  hEl : Q.Le (C.qEl * C.qFh) 1
  hEl0 : Q.Le 0 C.qEl
  hlamL : Q.Le C.lamL (blo17 * C.qFl)
  hlamH : Q.Le (qbU * C.qFh) C.lamH
  hKL : 2 * R.bound (R.ofQ C.lamL) ≤ C.KL
  hrH : Q.Le 1 (C.rH * (tay C.lamL C.KL + -(tm (mq (R.bound (R.ofQ C.lamL))) C.KL)))
  hrH0 : Q.Le 0 C.rH
  hKH : 2 * R.bound (R.ofQ C.lamH) ≤ C.KH
  hrL : Q.Le (C.rL * (tay C.lamH C.KH + tm (mq (R.bound (R.ofQ C.lamH))) C.KH)) 1
  hrL0 : Q.Le 0 C.rL
  hD0 : Q.Le 0 C.D
  hDr : Q.Eqv (C.D * C.rH) (C.D + -4 * (C.qEh * iq17) * C.rH)
  hheadM : Q.Le (C.T + C.D * ⟨C.fin.1, C.ld + 1, Nat.succ_pos _⟩) ⟨C.fin.2, C.ld + 1, Nat.succ_pos _⟩
  hinv : Q.Le (invSucc C.Ki) C.qFl
  hT : Q.Le (invSucc C.dd) (C.T + C.T)

namespace CCertM.Valid

variable {p : ℕ} {h5 : 5 ≤ p} {C : CCertM p} (V : C.Valid h5)
include V

theorem fin_eq : C.fin = (PHM C.rH (C.ld + 1 : ℕ) (C.N0 + 1), sumUpTo C.lwL (C.N0 + 1)) := by
  unfold CCertM.fin CCertM.lwL
  have h := sumGo_eq C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) (C.ld + 1 : ℕ) C.tbl 0 0
  rw [Nat.zero_add, Int.zero_add, C.tbl_len] at h
  exact h

theorem hXL : 0 ≤ (C.qEl * ilo17).num :=
  Int.mul_nonneg (Q.num_nonneg_of_le V.hEl0) (by unfold ilo17; decide)

theorem hXH : 0 ≤ (C.qEh * iq17).num :=
  Int.mul_nonneg (Q.num_nonneg_of_le V.hEhnn) (by unfold iq17; decide)

theorem hlwM : ∀ m, m < C.N0 + 1 → Q.Le (lwQ C.toC m) (lowG C.toC (C.toC.tbl.getD m 0) m) := fun m hm => by
  have hr := Q.num_nonneg_of_le V.hrL0
  have hr' := Q.num_nonneg_of_le V.hrH0
  have e := lwGo_get C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) (C.ld + 1 : ℕ) C.tbl 0 m (by rw [C.tbl_len]; exact hm)
  rw [Nat.zero_add] at e
  unfold lwQ
  show Q.Le ⟨C.lwL.getD m 0, C.ld + 1, Nat.succ_pos _⟩ _
  unfold CCertM.lwL
  rw [e]
  exact loF_le C.toC (Nat.succ_pos _) _ m V.hXL V.hXH (PL_le hr (m + 1))
    (PH_ge hr' (m + 1))

theorem hheadC : Q.Le (C.toC.T + C.toC.D * powC C.toC.rH (C.toC.N0 + 1))
    ⟨sumUpTo C.toC.lw (C.toC.N0 + 1), C.toC.ld + 1, Nat.succ_pos _⟩ := by
  have h := V.hheadM
  rw [V.fin_eq] at h
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul V.hD0 (Q.le_refl _) (powC_nonneg V.hrH0 _) ?_)) h
  have := PH_ge (Q.num_nonneg_of_le V.hrH0) (DEN := C.ld + 1) (C.N0 + 1)
  unfold Q.Le
  show (powC C.rH (C.N0 + 1)).num * ((C.ld + 1 : ℕ) : ℤ) ≤ PHM C.rH (C.ld + 1 : ℕ) (C.N0 + 1) * _
  exact this

/-- The old conditions, with `hlw`, `hhead` proved. -/
theorem toV : C.toC.Valid h5 where
  hEh0 := V.hEh0
  hEhnn := V.hEhnn
  hEh := V.hEh
  hFl := V.hFl
  hFl0 := V.hFl0
  hFh0 := V.hFh0
  hFhnn := V.hFhnn
  hFh := V.hFh
  hEl := V.hEl
  hEl0 := V.hEl0
  hlamL := V.hlamL
  hlamH := V.hlamH
  hKL := V.hKL
  hrH := V.hrH
  hrH0 := V.hrH0
  hKH := V.hKH
  hrL := V.hrL
  hrL0 := V.hrL0
  hD0 := V.hD0
  hDr := V.hDr
  hlw := V.hlwM
  hhead := V.hheadC
  hinv := V.hinv
  hT := V.hT

end CCertM.Valid

/-! ## 5. The certificate for `x³ + y³ = p` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hk

/-- **The cheap certificate**: from a valid `CCertM p` and its multiplicative theta table, `Λ_p(1)` is apart
from `0` (the conclusion of `cube_cert_apart`). -/
def cube_certM_apart (C : CCertM p) (V : C.Valid (p_ge5C hp hp9))
    (htb : ∀ m, m < C.N0 + 1 → TbOKT p C.tr C.st m) :
    Apart0 (LamPE (scC p (p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) (a_kC_bd hp hp9 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT)
    (Lam_one_reC V.toV (a_kC_bd hp hp9 hk) fun m hm => by
      rw [tb_aNT hp hp9 hk htb m hm]
      exact (BTM.toL_get C.tr hm).symm))

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.loF_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.loF_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.sumGo_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.sumGo_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.CCertM.Valid.toV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.CCertM.Valid.toV

/-- info: 'TDLean.Millennium.BSD.SX.CS.cube_certM_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.cube_certM_apart
