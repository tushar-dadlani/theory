/-
  TDLean.Spectral.CheapSign

  ORACLE: spectral-theory/CheapSign.v

  WHAT THE ROCQ FILE PROVES. Two packaged sign tests for `Ξ(t) = xir t` at a rational
  `t = tq > 0`, chaining `ZetaEnclose.Izeta2` (an interval for `ζ(½ + it)`), `ThetaEnclose.Itheta`
  (an interval for the Riemann–Siegel `θ(t)`) and `ZSign.IZ` (an interval for Hardy's `Z(t)`):
  * `xir_neg_cheap`: if the tail bound `Kh(s)(M+1)^{−Re s}/(M+1) ≤ Bq` holds and the boolean
    certificate says `thr ≤ lo(IZ …)` with `thr > 0`, then `Ξ(t) < 0`;
  * `xir_pos_cheap`: likewise with `hi(IZ …) ≤ −thr`, giving `0 < Ξ(t)`.
  Both Rocq results are ported with their names and statements.

  TRANSCRIPTION. `Q2R` is the cast `ℚ → ℝ`; `Qle_bool a b = true` is `decide (a ≤ b) = true`;
  `Qopp` is `-`; `INR (S M)` is `(M : ℝ) + 1`; `Rpower` is `CoqReals.Rpower`; the inlined
  boolean computation of the Rocq hypothesis is kept verbatim (`match … with`).

  BEYOND ROCQ.
  * `Zfun_pos_cheap`, `Zfun_neg_cheap`: the same certificates give the sign of Hardy's `Z`.
  * `xir_neg_cheap_r`, `xir_pos_cheap_r`: the tail hypothesis replaced by the rational check
    `1 ≤ r²(M+1)`, `⅙(½+t)(3/2+t) r/(M+1) ≤ Bq` (`ZetaEnclose.tail_le`).
  * **Non-vacuity, kernel-checked** (`decide +kernel`, no `native_decide`): `chk10_cheap`
    evaluates the whole pipeline at `t = 10` (`M = 30`, `θ` with 50 terms), giving
    `Z(10) ≤ −1`; hence `xir_10_pos_cheap : 0 < Ξ(10)` and `Zfun_10_le : Z(10) ≤ −1`. This is
    an independent certificate of `FirstZeroChk10.xir_10_pos` (which uses the Simpson
    quadrature of `Ξ`'s integral, not `ζ` and `θ`); the two agree.

  FINDINGS. Both true as stated, none vacuous. The Rocq file evaluates nothing: it proves no
  sign at any specific `t` (the header's "each new sample point costs one vm_compute" is a
  plan). The hypothesis `1 ≤ nt` is what `Itheta_sound` needs; `0 < thr` makes the test strict.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZSign
import TDLean.Spectral.ThetaEnclose
import TDLean.Spectral.FirstZeroChk10

namespace TDLean.Spectral.CheapSign

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.ZetaEnclose (Izeta2 Izeta2_sound tail_le)
open TDLean.Spectral.ThetaEnclose (Itheta Itheta_sound)
open TDLean.Spectral.ZSign (IZ IZ_sound xir_neg_of_IZ xir_pos_of_IZ)
open TDLean.Spectral.XirSignZ (Zfun crit_ne1 xir_neg_iff_Z_pos xir_pos_iff_Z_neg)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.ZetaEM (Kh)
open TDLean.Spectral.ZetaFn (zF zF_eq)
open TDLean.Spectral.CoqReals (Rpower)

/-- The common core: the certificate's `IZ` interval contains `Z(t)`. -/
theorem IZ_contains (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (Ht : 0 < (tq : ℝ)) (Hnt : 1 ≤ nt)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (zr zi i : Itv) (HZ : Izeta2 p m pl pr pc mc nc K tq M Bq = some (zr, zi))
    (HI : IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi = some i) :
    Icontains i (Zfun tq) := by
  have H0 : 0 < (crit (tq : ℝ)).re := XirSignZ.crit_Re_pos _
  have H1 := crit_ne1 (tq : ℝ)
  obtain ⟨Zr, Zi⟩ := Izeta2_sound p m pl pr pc mc nc K tq M Bq zr zi H0 H1 HB HZ
  rw [← zF_eq _ H0 H1] at Zr Zi
  exact IZ_sound pc mc nc _ zr zi i tq Ht.le (Itheta_sound prt Mt Mat tq nt Ht Hnt) Zr Zi HI

/-- `Z(t) > 0` from the `thr ≤ lo` certificate. -/
theorem Zfun_pos_cheap (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ)) (Hnt : 1 ≤ nt)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (thr ≤ i.ilo)
          | none => false
      | none => false) = true) :
    0 < Zfun tq := by
  split at Hc
  · rename_i zr zi HZ
    split at Hc
    · rename_i i HI
      have hle : (thr : ℝ) ≤ (i.ilo : ℝ) := by exact_mod_cast of_decide_eq_true Hc
      exact (Hthr.trans_le hle).trans_le
        (IZ_contains p m pl pr pc mc nc K tq M Bq prt Mt Mat nt Ht Hnt HB zr zi i HZ HI).1
    · cases Hc
  · cases Hc

/-- `Z(t) < 0` from the `hi ≤ −thr` certificate. -/
theorem Zfun_neg_cheap (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ)) (Hnt : 1 ≤ nt)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (i.ihi ≤ -thr)
          | none => false
      | none => false) = true) :
    Zfun tq < 0 := by
  split at Hc
  · rename_i zr zi HZ
    split at Hc
    · rename_i i HI
      have hle : (i.ihi : ℝ) ≤ -(thr : ℝ) := by exact_mod_cast of_decide_eq_true Hc
      exact (IZ_contains p m pl pr pc mc nc K tq M Bq prt Mt Mat nt Ht Hnt HB zr zi i HZ HI
        ).2.trans_lt (by linarith)
    · cases Hc
  · cases Hc

/-- ORACLE: spectral-theory/CheapSign.v : xir_neg_cheap.
If the tail bound holds and the inlined certificate gives `thr ≤ lo(IZ …)` with `thr > 0`,
then `Ξ(t) < 0`. -/
theorem xir_neg_cheap (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ)) (Hnt : 1 ≤ nt)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (thr ≤ i.ilo)
          | none => false
      | none => false) = true) :
    xir tq < 0 :=
  (xir_neg_iff_Z_pos _).2
    (Zfun_pos_cheap p m pl pr pc mc nc K tq M Bq prt Mt Mat nt thr Ht Hthr Hnt HB Hc)

/-- ORACLE: spectral-theory/CheapSign.v : xir_pos_cheap.
If the tail bound holds and the inlined certificate gives `hi(IZ …) ≤ −thr` with `thr > 0`,
then `0 < Ξ(t)`. -/
theorem xir_pos_cheap (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ)) (Hnt : 1 ≤ nt)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (i.ihi ≤ -thr)
          | none => false
      | none => false) = true) :
    0 < xir tq :=
  (xir_pos_iff_Z_neg _).2
    (Zfun_neg_cheap p m pl pr pc mc nc K tq M Bq prt Mt Mat nt thr Ht Hthr Hnt HB Hc)

/-! ## Beyond Rocq: the tail hypothesis by rational arithmetic -/

/-- `xir_neg_cheap` with the tail bound discharged by `ZetaEnclose.tail_le`. -/
theorem xir_neg_cheap_r (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (r : ℝ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ))
    (Hnt : 1 ≤ nt) (Hr : 0 < r) (Hr2 : 1 ≤ r ^ 2 * ((M : ℝ) + 1))
    (HB : 6⁻¹ * ((2⁻¹ + (tq : ℝ)) * (3 / 2 + tq)) * r / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (thr ≤ i.ilo)
          | none => false
      | none => false) = true) :
    xir tq < 0 :=
  xir_neg_cheap p m pl pr pc mc nc K tq M Bq prt Mt Mat nt thr Ht Hthr Hnt
    ((tail_le _ M r Ht.le Hr Hr2).trans HB) Hc

/-- `xir_pos_cheap` with the tail bound discharged by `ZetaEnclose.tail_le`. -/
theorem xir_pos_cheap_r (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (prt Mt Mat nt : ℕ) (thr : ℚ) (r : ℝ) (Ht : 0 < (tq : ℝ)) (Hthr : 0 < (thr : ℝ))
    (Hnt : 1 ≤ nt) (Hr : 0 < r) (Hr2 : 1 ≤ r ^ 2 * ((M : ℝ) + 1))
    (HB : 6⁻¹ * ((2⁻¹ + (tq : ℝ)) * (3 / 2 + tq)) * r / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match Izeta2 p m pl pr pc mc nc K tq M Bq with
      | some (zr, zi) =>
          match IZ pc mc nc (Itheta prt Mt Mat tq nt) zr zi with
          | some i => decide (i.ihi ≤ -thr)
          | none => false
      | none => false) = true) :
    0 < xir tq :=
  xir_pos_cheap p m pl pr pc mc nc K tq M Bq prt Mt Mat nt thr Ht Hthr Hnt
    ((tail_le _ M r Ht.le Hr Hr2).trans HB) Hc

/-! ## Beyond Rocq: a kernel-checked instance at `t = 10` -/

/-- The cheap certificate at `t = 10`: `hi(IZ …) ≤ −1`, evaluated exactly over `ℚ` in the
kernel (`decide +kernel`). -/
theorem chk10_cheap :
    (match Izeta2 30 14 24 16 24 6 4 6 10 30 (13 / 100) with
      | some (zr, zi) =>
          match IZ 24 6 4 (Itheta 20 4 4 10 50) zr zi with
          | some i => decide (i.ihi ≤ -1)
          | none => false
      | none => false) = true := by
  decide +kernel

/-- **`0 < Ξ(10)` by the cheap pipeline** (`ζ` enclosure, `θ` enclosure, `Z`); independent
of, and agreeing with, `FirstZeroChk10.xir_10_pos`. -/
theorem xir_10_pos_cheap : 0 < xir 10 := by
  have h := xir_pos_cheap_r 30 14 24 16 24 6 4 6 10 30 (13 / 100) 20 4 4 50 1 (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    chk10_cheap
  simpa using h

/-- **`Z(10) ≤ −1`** for Hardy's `Z` (`XirSignZ.Zfun`); `Z(10) = −1.5473…`. -/
theorem Zfun_10_le : Zfun 10 ≤ -1 := by
  have Ht : (0 : ℝ) < ((10 : ℚ) : ℝ) := by norm_num
  have HB := (tail_le _ 30 (1 / 5) Ht.le (by norm_num) (by norm_num)).trans
    (show 6⁻¹ * ((2⁻¹ + ((10 : ℚ) : ℝ)) * (3 / 2 + ((10 : ℚ) : ℝ))) * (1 / 5) / (((30 : ℕ) : ℝ) + 1)
      ≤ ((13 / 100 : ℚ) : ℝ) by norm_num)
  have Hc := chk10_cheap
  split at Hc
  · rename_i zr zi HZ
    split at Hc
    · rename_i i HI
      have hle : (i.ihi : ℝ) ≤ -1 := by exact_mod_cast of_decide_eq_true Hc
      have := (IZ_contains 30 14 24 16 24 6 4 6 10 30 (13 / 100) 20 4 4 50 Ht (by norm_num)
        HB zr zi i HZ HI).2
      simpa using this.trans hle
    · cases Hc
  · cases Hc

end TDLean.Spectral.CheapSign
