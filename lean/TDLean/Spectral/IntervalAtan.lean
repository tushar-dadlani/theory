/-
  TDLean.Spectral.IntervalAtan

  ORACLE: spectral-theory/IntervalAtan.v

  WHAT IS PROVED. A computable rational interval enclosure of `arctan`. The alternating
  partial sums `Σ_{i≤M} (-1)^i q^{2i+1}/(2i+1)` are computed over `ℚ` with an accumulator
  (`atanAcc`, `atanQ`) and identified with the real sums of `CertifiedPi`
  (`atanAcc_spec`, `atanQ_spec`), so `CertifiedPi.atan_enclose` becomes the interval
  `Iatan01 M q = [S_{2M+1}, S_{2M}]` (`Iatan01_sound`, `0 < q < 1`; `Iatan01_sound0`,
  `0 ≤ q < 1`), extended to `|q| < 1` by oddness (`Iatan_sm_sound`). Large arguments are
  reduced by `atan q = π/2 - atan (1/q)` (`q ≥ 2`) and `atan q = π/4 + atan ((q-1)/(q+1))`
  (`atan_shift`, `q > -1`) against certified `π/2`, `π/4` (`Ihalfpi_sound`,
  `Iquarterpi_sound`), giving `Iatan_sound` for `q > 0`. All 25 Rocq results are ported.

  MATHLIB IDENTIFICATIONS. `atan` is `Real.arctan`; `Ratan_seq`, `tg_alt`, `sum_f_R0` are the
  `CertifiedPi` transcriptions (`sumR f N = ∑ i ∈ range (N+1), f i`). `atan_shift` is
  `Real.arctan_add` at `x = 1` (Rocq proves it via a derivative and the MVT); the `q ≥ 2`
  reduction is `Real.arctan_inv_of_pos`; oddness is `Real.arctan_neg`. `derivable_pt_lim` is
  `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`), so `d_minc`/`d_plc` are stated with
  `HasDerivAt`. Rocq's `Qle_bool a b` is `decide (a ≤ b)`; `Qred` is the identity on Lean's
  always-reduced `ℚ`; `psumR f n = ∑ i ∈ range n, f i` (`psumR_eq`).

  FINDINGS. All 25 statements are true; none vacuous. `Iatan_sound` assumes `0 < q`, but
  the `q > 0` branches are never taken for `q ≤ 0`, and for `-1 < q ≤ 0` the code falls into
  `Iatan_sm`, which is sound: `Iatan_sound'` proves soundness for every `q > -1`. For
  `q ≤ -1` the code evaluates the divergent series at `|q| ≥ 1` (no reduction is applied to
  negative arguments), so the Rocq hypothesis is the right kind of restriction, only
  stated more tightly than necessary. The enclosure is kernel-computable
  (`atan_two_enclosure`, by `decide +kernel` and soundness; no `native_decide`).
  Axioms: the standard three.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.CertifiedPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace TDLean.Spectral.IntervalAtan

open Real Finset TDLean.Spectral.IntervalArith TDLean.Spectral.CertifiedPi

/-! ## ℚ/ℝ plumbing -/

/-- ORACLE: spectral-theory/IntervalAtan.v : Qle_R'. -/
theorem Qle_R' (a b : ℚ) (h : decide (a ≤ b) = true) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast of_decide_eq_true h

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_Qred. Lean's `ℚ` is always reduced, so
`Qred q` is `q.num / q.den = q`. -/
theorem Q2R_Qred (q : ℚ) : (((q.num : ℚ) / q.den : ℚ) : ℝ) = (q : ℝ) := by
  rw [Rat.num_div_den]

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_one. -/
theorem Q2R_one : (((1 : ℚ)) : ℝ) = 1 := Rat.cast_one

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_mone. -/
theorem Q2R_mone : (((-1 : ℚ)) : ℝ) = -1 := by push_cast; rfl

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_zero. -/
theorem Q2R_zero : (((0 : ℚ)) : ℝ) = 0 := Rat.cast_zero

/-- ORACLE: spectral-theory/IntervalAtan.v : qpow. -/
def qpow (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => q * qpow q n

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_qpow. -/
theorem Q2R_qpow (q : ℚ) (n : ℕ) : ((qpow q n : ℚ) : ℝ) = (q : ℝ) ^ n := by
  induction n with
  | zero => simp [qpow]
  | succ n ih => rw [qpow, Rat.cast_mul, ih, pow_succ']

/-- ORACLE: spectral-theory/IntervalAtan.v : qinj. -/
def qinj (n : ℕ) : ℚ := ((n : ℤ) : ℚ)

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_qinj. -/
theorem Q2R_qinj (n : ℕ) : ((qinj n : ℚ) : ℝ) = (n : ℝ) := by simp [qinj]

/-- ORACLE: spectral-theory/IntervalAtan.v : qinj_ne0. -/
theorem qinj_ne0 (n : ℕ) (hn : 1 ≤ n) : qinj n ≠ 0 := by
  simp only [qinj, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]; omega

/-! ## The alternating partial sums over ℚ -/

/-- ORACLE: spectral-theory/IntervalAtan.v : psumR. `psumR f n = f 0 + … + f (n-1)`. -/
noncomputable def psumR (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => psumR f m + f m

theorem psumR_eq (f : ℕ → ℝ) (n : ℕ) : psumR f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [psumR, ih, sum_range_succ]

/-- ORACLE: spectral-theory/IntervalAtan.v : psumR_sum. -/
theorem psumR_sum (f : ℕ → ℝ) (N : ℕ) : psumR f (N + 1) = sumR f N := by
  rw [psumR_eq]; rfl

/-- ORACLE: spectral-theory/IntervalAtan.v : atanAcc. Accumulator: power `pw = q^{2n+1}`,
sign `sg = (-1)^n`, partial sum `acc`. -/
def atanAcc : ℕ → ℚ → ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _, _, acc => acc
  | j + 1, q2, n, pw, sg, acc =>
      atanAcc j q2 (n + 1) (pw * q2) (-sg) (acc + sg * (pw / qinj (2 * n + 1)))

/-- ORACLE: spectral-theory/IntervalAtan.v : atanQ. `Σ_{i≤M} (-1)^i q^{2i+1}/(2i+1)`
over `ℚ`. -/
def atanQ (M : ℕ) (q : ℚ) : ℚ := atanAcc (M + 1) (q * q) 0 q 1 0

/-- ORACLE: spectral-theory/IntervalAtan.v : atanAcc_spec. -/
theorem atanAcc_spec (j : ℕ) (x : ℝ) (q2 : ℚ) (n : ℕ) (pw sg acc : ℚ)
    (hq2 : (q2 : ℝ) = x * x) (hpw : (pw : ℝ) = x ^ (2 * n + 1))
    (hsg : (sg : ℝ) = (-1) ^ n) (hacc : (acc : ℝ) = psumR (tg_alt (Ratan_seq x)) n) :
    ((atanAcc j q2 n pw sg acc : ℚ) : ℝ) = psumR (tg_alt (Ratan_seq x)) (n + j) := by
  induction j generalizing n pw sg acc with
  | zero => simpa [atanAcc] using hacc
  | succ j ih =>
    rw [atanAcc, show n + (j + 1) = (n + 1) + j by omega]
    apply ih
    · rw [Rat.cast_mul, hpw, hq2]; ring
    · rw [Rat.cast_neg, hsg]; ring
    · rw [Rat.cast_add, Rat.cast_mul, Rat.cast_div, hacc, hsg, hpw, Q2R_qinj, psumR]
      simp [tg_alt, Ratan_seq]

/-- ORACLE: spectral-theory/IntervalAtan.v : atanQ_spec. The rational sums are the real
partial sums `sum_f_R0 (tg_alt (Ratan_seq q)) M`. -/
theorem atanQ_spec (M : ℕ) (q : ℚ) :
    ((atanQ M q : ℚ) : ℝ) = sumR (tg_alt (Ratan_seq (q : ℝ))) M := by
  unfold atanQ
  rw [atanAcc_spec (M + 1) (q : ℝ) (q * q) 0 q 1 0 (by push_cast; ring) (by simp)
    (by simp) (by simp [psumR]), zero_add, psumR_sum]

/-! ## The enclosure on `(0, 1)` -/

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan01. -/
def Iatan01 (M : ℕ) (q : ℚ) : Itv := ⟨atanQ (2 * M + 1) q, atanQ (2 * M) q⟩

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan01_sound. -/
theorem Iatan01_sound (M : ℕ) (q : ℚ) (hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1) :
    Icontains (Iatan01 M q) (arctan (q : ℝ)) := by
  unfold Iatan01 Icontains
  rw [atanQ_spec, atanQ_spec]
  exact atan_enclose _ M hq

/-! ## The argument-shift identity -/

/-- ORACLE: spectral-theory/IntervalAtan.v : d_minc. -/
theorem d_minc (c x : ℝ) : HasDerivAt (fun y => y - c) 1 x := (hasDerivAt_id x).sub_const c

/-- ORACLE: spectral-theory/IntervalAtan.v : d_plc. -/
theorem d_plc (c x : ℝ) : HasDerivAt (fun y => y + c) 1 x := (hasDerivAt_id x).add_const c

/-- ORACLE: spectral-theory/IntervalAtan.v : atan_shift.
`atan q = π/4 + atan ((q-1)/(q+1))` for `q > -1`. -/
theorem atan_shift (q : ℝ) (hq : -1 < q) : arctan q = π / 4 + arctan ((q - 1) / (q + 1)) := by
  have hp : 0 < q + 1 := by linarith
  have hlt : 1 * ((q - 1) / (q + 1)) < 1 := by
    rw [one_mul, div_lt_one hp]; linarith
  rw [← arctan_one, arctan_add hlt]
  congr 1
  field_simp
  ring

/-! ## The enclosure on `[0, 1)` and on `(-1, 1)` -/

/-- ORACLE: spectral-theory/IntervalAtan.v : sum_tg0. -/
theorem sum_tg0 (N : ℕ) : sumR (tg_alt (Ratan_seq 0)) N = 0 := by
  simp [sumR, tg_alt, Ratan_seq]

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan01_sound0. -/
theorem Iatan01_sound0 (M : ℕ) (q : ℚ) (hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1) :
    Icontains (Iatan01 M q) (arctan (q : ℝ)) := by
  rcases hq.1.lt_or_eq with hp | he
  · exact Iatan01_sound M q ⟨hp, hq.2⟩
  · unfold Iatan01 Icontains
    rw [atanQ_spec, atanQ_spec, ← he, sum_tg0, sum_tg0, arctan_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan_sm. -/
def Iatan_sm (M : ℕ) (q : ℚ) : Itv :=
  if decide (0 ≤ q) then Iatan01 M q else Ineg (Iatan01 M (-q))

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan_sm_sound. -/
theorem Iatan_sm_sound (M : ℕ) (q : ℚ) (hq : -1 < (q : ℝ) ∧ (q : ℝ) < 1) :
    Icontains (Iatan_sm M q) (arctan (q : ℝ)) := by
  unfold Iatan_sm
  by_cases h0 : 0 ≤ q
  · rw [if_pos (decide_eq_true h0)]
    exact Iatan01_sound0 M q ⟨by exact_mod_cast h0, hq.2⟩
  · rw [if_neg (by simpa using h0)]
    have hn : (q : ℝ) < 0 := by exact_mod_cast not_le.mp h0
    have := Ineg_sound _ _ (Iatan01_sound0 M (-q) ⟨by push_cast; linarith,
      by push_cast; linarith⟩)
    simpa [arctan_neg] using this

/-! ## Certified `π/2` and `π/4` -/

/-- ORACLE: spectral-theory/IntervalAtan.v : Ihalfpi. -/
def Ihalfpi : Itv := ⟨15707963266 / 10000000000, 15707963273 / 10000000000⟩

/-- ORACLE: spectral-theory/IntervalAtan.v : Ihalfpi_sound. -/
theorem Ihalfpi_sound : Icontains Ihalfpi (π / 2) := by
  have hl := PI_lower; have hu := PI_upper
  unfold Icontains Ihalfpi; push_cast; constructor <;> linarith

/-- ORACLE: spectral-theory/IntervalAtan.v : Iquarterpi. -/
def Iquarterpi : Itv := ⟨7853981633 / 10000000000, 7853981637 / 10000000000⟩

/-- ORACLE: spectral-theory/IntervalAtan.v : Iquarterpi_sound. -/
theorem Iquarterpi_sound : Icontains Iquarterpi (π / 4) := by
  have hl := PI_lower; have hu := PI_upper
  unfold Icontains Iquarterpi; push_cast; constructor <;> linarith

/-! ## Small ℚ/ℝ bridges -/

/-- ORACLE: spectral-theory/IntervalAtan.v : Qlt_R. -/
theorem Qlt_R (a b : ℚ) (h : decide (a ≤ b) = false) : (b : ℝ) < (a : ℝ) := by
  have : ¬ a ≤ b := of_decide_eq_false h
  exact_mod_cast not_le.mp this

/-- ORACLE: spectral-theory/IntervalAtan.v : Qne0_of_R. -/
theorem Qne0_of_R (q : ℚ) (h : (q : ℝ) ≠ 0) : q ≠ 0 := by
  rintro rfl; exact h Rat.cast_zero

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_two. -/
theorem Q2R_two : (((2 : ℚ)) : ℝ) = 2 := by norm_num

/-- ORACLE: spectral-theory/IntervalAtan.v : Q2R_half. -/
theorem Q2R_half : (((1 / 2 : ℚ)) : ℝ) = 2⁻¹ := by norm_num

/-! ## The general enclosure -/

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan. Every argument is reduced to
`|·| ≤ 1/2`: `q ≥ 2` by `π/2 - atan (1/q)`, `1/2 < q < 2` by `π/4 + atan ((q-1)/(q+1))`. -/
def Iatan (M : ℕ) (q : ℚ) : Itv :=
  if decide (2 ≤ q) then Isub Ihalfpi (Iatan_sm M q⁻¹)
  else if decide (q ≤ 1 / 2) then Iatan_sm M q
  else Iadd Iquarterpi (Iatan_sm M ((q - 1) / (q + 1)))

/-- `Iatan_sound` for every `q > -1` (the Rocq statement assumes `q > 0`). -/
theorem Iatan_sound' (M : ℕ) (q : ℚ) (hq : -1 < (q : ℝ)) :
    Icontains (Iatan M q) (arctan (q : ℝ)) := by
  unfold Iatan
  by_cases h2 : 2 ≤ q
  · rw [if_pos (decide_eq_true h2)]
    have hge : (2 : ℝ) ≤ q := by exact_mod_cast h2
    have hpos : (0 : ℝ) < q := by linarith
    have hinv : 0 < (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ ≤ 2⁻¹ :=
      ⟨inv_pos.mpr hpos, inv_anti₀ (by norm_num) hge⟩
    have h := Isub_sound _ _ _ _ Ihalfpi_sound
      (Iatan_sm_sound M q⁻¹ (by push_cast; constructor <;> linarith))
    rw [Rat.cast_inv, arctan_inv_of_pos hpos] at h
    simpa using h
  · rw [if_neg (by simpa using h2)]
    have hlt2 : (q : ℝ) < 2 := by exact_mod_cast not_le.mp h2
    by_cases hh : q ≤ 1 / 2
    · rw [if_pos (decide_eq_true hh)]
      have : (q : ℝ) ≤ 1 / 2 := by
        have := (Rat.cast_le (K := ℝ)).mpr hh; push_cast at this; exact this
      exact Iatan_sm_sound M q ⟨hq, by linarith⟩
    · rw [if_neg (by simpa using hh)]
      have hgt : (1 / 2 : ℝ) < q := by
        have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hh); push_cast at this; exact this
      have hp : (0 : ℝ) < q + 1 := by linarith
      have hval : (((q - 1) / (q + 1) : ℚ) : ℝ) = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by
        push_cast; rfl
      rw [atan_shift _ hq]
      refine Iadd_sound _ _ _ _ Iquarterpi_sound ?_
      rw [← hval]
      refine Iatan_sm_sound M _ ?_
      rw [hval]
      constructor
      · rw [lt_div_iff₀ hp]; linarith
      · rw [div_lt_one hp]; linarith

/-- ORACLE: spectral-theory/IntervalAtan.v : Iatan_sound. For `q > 0`, `Iatan M q`
encloses `arctan q`, at every truncation `M`. -/
theorem Iatan_sound (M : ℕ) (q : ℚ) (hpos : 0 < (q : ℝ)) :
    Icontains (Iatan M q) (arctan (q : ℝ)) :=
  Iatan_sound' M q (by linarith)

/-! ## The enclosure runs in the kernel -/

/-- `1.10714 ≤ arctan 2 ≤ 1.10715`: `decide +kernel` evaluates `Iatan 6 2` exactly over `ℚ`,
and `Iatan_sound` transfers it to `Real.arctan`. -/
theorem atan_two_enclosure : (1.10714 : ℝ) ≤ arctan 2 ∧ arctan 2 ≤ 1.10715 := by
  have hb : (1.10714 : ℚ) ≤ (Iatan 6 2).ilo ∧ (Iatan 6 2).ihi ≤ 1.10715 := by
    decide +kernel
  have h := Iatan_sound 6 2 (by norm_num)
  have lo' : ((1.10714 : ℚ) : ℝ) ≤ ((Iatan 6 2).ilo : ℝ) := by exact_mod_cast hb.1
  have hi' : ((Iatan 6 2).ihi : ℝ) ≤ ((1.10715 : ℚ) : ℝ) := by exact_mod_cast hb.2
  push_cast at h lo' hi'
  exact ⟨lo'.trans h.1, h.2.trans hi'⟩

end TDLean.Spectral.IntervalAtan
