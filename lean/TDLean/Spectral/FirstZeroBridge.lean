/-
  TDLean.Spectral.FirstZeroBridge

  ORACLE: spectral-theory/FirstZeroBridge.v

  WHAT THE ROCQ FILE PROVES. Bookkeeping lemmas that convert a computed enclosure into real
  inequalities, so that the computation files (`FirstZeroChk*`) contain only a boolean:
  * `msum_encl`: `Imsum 46 … tq hq n = some ⟨lo, hi⟩ → lo ≤ msum (gint tq) 0 hq n ≤ hi`
    (the precision-46 instance of `XirSignChange.Imsum_sound`);
  * `INR_lit`: a natural numeral's real cast through `ℤ`;
  * `Qbound_hi`, `Qbound_lo`: `Qle_bool q r = true → q ≤ r` read in `ℝ`;
  * `extract_ub`, `extract_lb`: a boolean check on an `Option Itv` plus soundness of every
    `some i` gives a real upper / lower bound.
  All 7 Rocq lemmas are ported with their names.

  TRANSCRIPTION. `Q2R` is the cast `ℚ → ℝ`, `Qle_bool a b` is `decide (a ≤ b)`, `INR`/`IZR`
  are the casts `ℕ → ℝ`/`ℤ → ℝ`, `mkI lo hi` is `⟨lo, hi⟩ : Itv`.

  BEYOND ROCQ. `xir_pos_of_chk`, `xir_neg_of_chk`: the full bridge the Rocq file prepares but
  does not state: a TRUE midpoint check (`Imsum` at `L = 13/8`, `n` panels, upper bound `r`)
  plus `Mfin t (13/8) ≤ EM` and `r + EM (13/8)³/(24n²) + 6·10⁻⁸ < 1/(2(¼ + t²))` gives
  `Ξ(t) > 0` (and symmetrically `Ξ(t) < 0`). Still conditional: the check is a hypothesis.
  `stepI`, `stepsOk`, `Imsum_of_steps`: a linear-cost way to discharge such a check in Lean's
  kernel (a checked table of the partial sums), used by `FirstZeroChk10`.

  FINDINGS. All statements true and elementary; nothing here computes, and no sign of `Ξ` is
  proved in this file. The Rocq comments concern Coq's evaluator (`INR` unary, avoiding
  `simpl`); in Lean `INR_lit` is a cast identity. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.XirConstants

namespace TDLean.Spectral.FirstZeroBridge

open Real
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.IntervalArithFun (Iround)
open TDLean.Spectral.IntervalGint (Igint)
open TDLean.Spectral.XirSignChange (Imsum Imsum_sound xir_pos_of xir_neg_of)
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.IntegrandLip (gint Mfin)
open TDLean.Spectral.CompositeQuad (msum)

/-- ORACLE: spectral-theory/FirstZeroBridge.v : msum_encl.
`Imsum 46 25 32 14 32 12 30 5 4 46 tq hq n = some ⟨lo, hi⟩` (and `0 ≤ hq`) gives
`lo ≤ msum (gint tq) 0 hq n ≤ hi`. -/
theorem msum_encl (tq hq : ℚ) (n : ℕ) (lo hi : ℚ) (Hh : 0 ≤ (hq : ℝ))
    (H : Imsum 46 25 32 14 32 12 30 5 4 46 tq hq n = some ⟨lo, hi⟩) :
    (lo : ℝ) ≤ msum (gint tq) 0 hq n ∧ msum (gint tq) 0 hq n ≤ (hi : ℝ) :=
  Imsum_sound 46 25 32 14 32 12 30 5 4 46 tq hq n ⟨lo, hi⟩ Hh H

/-- ORACLE: spectral-theory/FirstZeroBridge.v : INR_lit.
`(n : ℤ) = z → (n : ℝ) = (z : ℝ)`. -/
theorem INR_lit (n : ℕ) (z : ℤ) (H : (n : ℤ) = z) : (n : ℝ) = (z : ℝ) := by
  rw [← H, Int.cast_natCast]

/-- ORACLE: spectral-theory/FirstZeroBridge.v : Qbound_hi.
`Qle_bool q r = true → q ≤ r` in `ℝ`. -/
theorem Qbound_hi (q r : ℚ) (H : decide (q ≤ r) = true) : (q : ℝ) ≤ (r : ℝ) := by
  exact_mod_cast of_decide_eq_true H

/-- ORACLE: spectral-theory/FirstZeroBridge.v : Qbound_lo.
`Qle_bool r q = true → r ≤ q` in `ℝ`. -/
theorem Qbound_lo (q r : ℚ) (H : decide (r ≤ q) = true) : (r : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast of_decide_eq_true H

/-- ORACLE: spectral-theory/FirstZeroBridge.v : extract_ub.
A true check `ihi i ≤ r` on `o`, and `x ∈ i` for every `o = some i`, give `x ≤ r`. -/
theorem extract_ub (o : Option Itv) (r : ℚ) (x : ℝ)
    (H : (match o with | some i => decide (i.ihi ≤ r) | none => false) = true)
    (Hs : ∀ i, o = some i → Icontains i x) : x ≤ (r : ℝ) := by
  cases o with
  | none => cases H
  | some i => exact (Hs i rfl).2.trans (Qbound_hi _ _ H)

/-- ORACLE: spectral-theory/FirstZeroBridge.v : extract_lb.
A true check `r ≤ ilo i` on `o`, and `x ∈ i` for every `o = some i`, give `r ≤ x`. -/
theorem extract_lb (o : Option Itv) (r : ℚ) (x : ℝ)
    (H : (match o with | some i => decide (r ≤ i.ilo) | none => false) = true)
    (Hs : ∀ i, o = some i → Icontains i x) : (r : ℝ) ≤ x := by
  cases o with
  | none => cases H
  | some i => exact (Qbound_lo _ _ H).trans (Hs i rfl).1

/-- The truncation term at `L = 13/8` (`XirConstants.ET_ub`). -/
theorem ET_13_8 : ReTCTailBound.Cc * Real.exp (-(π * Real.exp (13 / 8))) / π
    ≤ 6 / 100000000 := XirConstants.ET_ub

/-- **From a midpoint check to `Ξ(t) > 0`** (beyond Rocq; still conditional on the check):
`Imsum` at `t`, `h = (13/8)/n`, with upper bound `r`, plus `Mfin t (13/8) ≤ EM` and
`r + EM (13/8)³/(24n²) + 6·10⁻⁸ < 1/(2(¼ + t²))`. -/
theorem xir_pos_of_chk (tq hq r : ℚ) (n : ℕ) (Hn : 0 < n) (EM : ℝ)
    (Hhq : (hq : ℝ) = 13 / 8 / n) (HEM : Mfin tq (13 / 8) ≤ EM)
    (H : (match Imsum 46 25 32 14 32 12 30 5 4 46 tq hq n with
      | some i => decide (i.ihi ≤ r) | none => false) = true)
    (Hlt : (r : ℝ) + (EM * (13 / 8) ^ 3 / (24 * (n : ℝ) ^ 2) + 6 / 100000000)
      < (2 * (4⁻¹ + (tq : ℝ) ^ 2))⁻¹) : 0 < xir tq := by
  have Hh : 0 ≤ (hq : ℝ) := by rw [Hhq]; positivity
  have HS := extract_ub _ r _ H fun i hi => Imsum_sound _ _ _ _ _ _ _ _ _ _ _ _ _ i Hh hi
  rw [Hhq] at HS
  exact xir_pos_of tq (13 / 8) n EM _ Hn (by norm_num) HEM ET_13_8 r HS Hlt (by positivity)

/-- **From a midpoint check to `Ξ(t) < 0`** (beyond Rocq; conditional on the check). -/
theorem xir_neg_of_chk (tq hq r : ℚ) (n : ℕ) (Hn : 0 < n) (EM : ℝ)
    (Hhq : (hq : ℝ) = 13 / 8 / n) (HEM : Mfin tq (13 / 8) ≤ EM)
    (H : (match Imsum 46 25 32 14 32 12 30 5 4 46 tq hq n with
      | some i => decide (r ≤ i.ilo) | none => false) = true)
    (Hlt : (2 * (4⁻¹ + (tq : ℝ) ^ 2))⁻¹
      < (r : ℝ) - (EM * (13 / 8) ^ 3 / (24 * (n : ℝ) ^ 2) + 6 / 100000000)) :
    xir tq < 0 := by
  have Hh : 0 ≤ (hq : ℝ) := by rw [Hhq]; positivity
  have HS := extract_lb _ r _ H fun i hi => Imsum_sound _ _ _ _ _ _ _ _ _ _ _ _ _ i Hh hi
  rw [Hhq] at HS
  exact xir_neg_of tq (13 / 8) n EM _ Hn (by norm_num) HEM ET_13_8 r HS Hlt (by positivity)

/-! ## Beyond Rocq: a linear-cost kernel check of `Imsum`

Lean's kernel re-evaluates the accumulated fold `Imsum` at quadratic cost in `n`. The
checkpoint form below certifies `Imsum … n = some (A n)` for an explicit table `A` of
intervals, one kernel step per panel: each step is `stepI (A k) k = some (A (k+1))`, checked
by `decide +kernel`. The table is checked, not trusted. -/

/-- One accumulation step of `Imsum` (precision-46 parameters). -/
def stepI (tq hq : ℚ) (acc : Itv) (k : ℕ) : Option Itv :=
  match Igint 46 25 32 14 32 12 30 5 4 tq (XirSignChange.Inode hq k) with
  | some v => some (Iround 46 (Iadd acc (Imul (Iconst hq) v)))
  | none => none

theorem Imsum_succ_of (tq hq : ℚ) (k : ℕ) (acc acc' : Itv)
    (h : Imsum 46 25 32 14 32 12 30 5 4 46 tq hq k = some acc)
    (h' : stepI tq hq acc k = some acc') :
    Imsum 46 25 32 14 32 12 30 5 4 46 tq hq (k + 1) = some acc' := by
  simp only [Imsum, h]
  unfold stepI at h'
  split at h' <;> simp_all

/-- Boolean equality `o = some i`. -/
def eqI (o : Option Itv) (i : Itv) : Bool :=
  match o with
  | some j => decide (j.ilo = i.ilo) && decide (j.ihi = i.ihi)
  | none => false

theorem eqI_sound (o : Option Itv) (i : Itv) (h : eqI o i = true) : o = some i := by
  cases o with
  | none => cases h
  | some j =>
    simp only [eqI, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j; cases i; simp_all

/-- All steps `a, …, a + len − 1` of the table `A` are certified. -/
def stepsOk (tq hq : ℚ) (A : ℕ → Itv) (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => eqI (stepI tq hq (A a) a) (A (a + 1)) && stepsOk tq hq A (a + 1) len

theorem stepsOk_cons (tq hq : ℚ) (A : ℕ → Itv) (a len : ℕ)
    (h1 : eqI (stepI tq hq (A a) a) (A (a + 1)) = true)
    (h2 : stepsOk tq hq A (a + 1) len = true) : stepsOk tq hq A a (len + 1) = true := by
  simp only [stepsOk, Bool.and_eq_true]; exact ⟨h1, h2⟩

/-- Certified steps from `0` give `Imsum … n = some (A n)`. -/
theorem Imsum_of_steps (tq hq : ℚ) (A : ℕ → Itv) (n : ℕ)
    (h0 : Imsum 46 25 32 14 32 12 30 5 4 46 tq hq 0 = some (A 0))
    (H : stepsOk tq hq A 0 n = true) :
    Imsum 46 25 32 14 32 12 30 5 4 46 tq hq n = some (A n) := by
  have key : ∀ len a, stepsOk tq hq A a len = true →
      Imsum 46 25 32 14 32 12 30 5 4 46 tq hq a = some (A a) →
      Imsum 46 25 32 14 32 12 30 5 4 46 tq hq (a + len) = some (A (a + len)) := by
    intro len
    induction len with
    | zero => intro a _ h; exact h
    | succ len ih =>
      intro a hs ha
      simp only [stepsOk, Bool.and_eq_true] at hs
      have h1 := Imsum_succ_of tq hq a _ _ ha (eqI_sound _ _ hs.1)
      have := ih (a + 1) hs.2 h1
      rwa [show a + 1 + len = a + (len + 1) by omega] at this
  simpa using key n 0 H h0

end TDLean.Spectral.FirstZeroBridge
