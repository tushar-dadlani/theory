/-
  TDLean.Spectral.IntervalLn

  ORACLE: spectral-theory/IntervalLn.v

  WHAT IS PROVED. Rational interval enclosures of `log u` and of `u^(-3/4)`, obtained by
  inverting the `exp` enclosure `IntervalArithFun.Iexp_pt` rather than by a series:
  * `exp_le_m`, `ln_le_mono`, `Q2R_2`, `Q2R_m34`: plumbing;
  * `exp_hi_le_ln`, `ln_le_exp_lo`: if the upper end of the `exp a` enclosure is `≤ u` then
    `a ≤ log u`; if `u ≤` the lower end of the `exp b` enclosure then `log u ≤ b`;
  * `Iln_bisect_sound`: the bisection `Iln_bisect p m fuel u lo hi` encloses `log u`,
    given an initial bracket `0 ≤ lo ≤ log u ≤ hi ≤ 2` and `2 ≤ m`;
  * `Iexp_itv_sound`: `exp` of an interval, by monotonicity;
  * `Ipow_neg34_sound`: `Ipow_neg34 p m L` encloses `u ^ (-3/4)` when `L` encloses `log u`.
  All 9 Rocq results are ported.

  MATHLIB IDENTIFICATIONS. `ln` is `Real.log` (`u > 0` throughout), `exp` is `Real.exp`,
  `exp_le_m` is `Real.exp_le_exp`, `ln_le_mono` is `Real.log_le_log`. Rocq's
  `Rpower u (-(3/4))` (`= exp (-(3/4) · ln u)`) is mathlib's `u ^ (-(3/4) : ℝ)` for `u > 0`
  (`Real.rpow_def_of_pos`, cf. `CoqReals.Rpower_eq_rpow`); `Ipow_neg34_sound` is stated with
  `rpow`. `Qle_bool a b` is `decide (a ≤ b)`.

  FINDINGS. All 9 statements are true; none vacuous. The bracket hypotheses
  `0 ≤ lo`, `hi ≤ 2`, `2 ≤ m` of `Iln_bisect_sound` exist only to discharge the reduction
  side conditions `-1 ≤ mid/2^m < 1` of `Iexp_pt_sound`, whose lower half is unnecessary
  (`IntervalArithFun.Iexp_pt_sound'`). `Iln_bisect_sound'` needs only `hi < 2^m` (any sign
  of `lo`), so the Rocq theorem as stated only covers `u ∈ [1, e²]` while the algorithm is
  sound on any bracket below `2^m`. Likewise `Iexp_itv_sound'` drops all hypotheses but
  `ihi / 2^m < 1`. Axioms: the standard three.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.IntervalLn

open TDLean.Spectral.IntervalArith TDLean.Spectral.IntervalArithFun

/-- ORACLE: spectral-theory/IntervalLn.v : exp_le_m. -/
theorem exp_le_m (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h

/-- ORACLE: spectral-theory/IntervalLn.v : Q2R_2. -/
theorem Q2R_2 : (((2 : ℚ)) : ℝ) = 2 := by norm_num

/-- ORACLE: spectral-theory/IntervalLn.v : ln_le_mono. -/
theorem ln_le_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-! ## A. One-sided inversion of the `exp` enclosure -/

/-- `exp_hi_le_ln` with only the hypothesis `a / 2^m < 1`. -/
theorem exp_hi_le_ln' (p m : ℕ) (a u : ℚ) (hhi : (a : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1)
    (hle : ((Iexp_pt p m a).ihi : ℝ) ≤ (u : ℝ)) : (a : ℝ) ≤ Real.log (u : ℝ) := by
  have h := (Iexp_pt_sound' p m a hhi).2
  have := ln_le_mono _ _ (Real.exp_pos _) (h.trans hle)
  rwa [Real.log_exp] at this

/-- ORACLE: spectral-theory/IntervalLn.v : exp_hi_le_ln. -/
theorem exp_hi_le_ln (p m : ℕ) (a u : ℚ) (_hlo : -1 ≤ (a : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (hhi : (a : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1)
    (hle : ((Iexp_pt p m a).ihi : ℝ) ≤ (u : ℝ)) : (a : ℝ) ≤ Real.log (u : ℝ) :=
  exp_hi_le_ln' p m a u hhi hle

/-- `ln_le_exp_lo` with only the hypotheses `b / 2^m < 1`, `0 < u`. -/
theorem ln_le_exp_lo' (p m : ℕ) (b u : ℚ) (hhi : (b : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1)
    (hu : 0 < (u : ℝ)) (hle : (u : ℝ) ≤ ((Iexp_pt p m b).ilo : ℝ)) :
    Real.log (u : ℝ) ≤ (b : ℝ) := by
  have h := (Iexp_pt_sound' p m b hhi).1
  have := ln_le_mono _ _ hu (hle.trans h)
  rwa [Real.log_exp] at this

/-- ORACLE: spectral-theory/IntervalLn.v : ln_le_exp_lo. -/
theorem ln_le_exp_lo (p m : ℕ) (b u : ℚ) (_hlo : -1 ≤ (b : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (hhi : (b : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1) (hu : 0 < (u : ℝ))
    (hle : (u : ℝ) ≤ ((Iexp_pt p m b).ilo : ℝ)) : Real.log (u : ℝ) ≤ (b : ℝ) :=
  ln_le_exp_lo' p m b u hhi hu hle

/-! ## B. Bisection -/

/-- ORACLE: spectral-theory/IntervalLn.v : Iln_bisect. Narrows `[lo, hi]` only when the
`exp` enclosure at the midpoint decides the comparison with `u`. -/
def Iln_bisect (p m : ℕ) : ℕ → ℚ → ℚ → ℚ → Itv
  | 0, _, lo, hi => ⟨lo, hi⟩
  | f + 1, u, lo, hi =>
      let mid := (lo + hi) / 2
      if decide ((Iexp_pt p m mid).ihi ≤ u) then Iln_bisect p m f u mid hi
      else if decide (u ≤ (Iexp_pt p m mid).ilo) then Iln_bisect p m f u lo mid
      else ⟨lo, hi⟩

/-- `Iln_bisect_sound` for any initial bracket `lo ≤ log u ≤ hi` with `hi < 2^m`. -/
theorem Iln_bisect_sound' (p m fuel : ℕ) (u lo hi : ℚ) (hu : 0 < (u : ℝ))
    (hh2 : (hi : ℝ) < ((2 ^ m : ℕ) : ℝ))
    (hl : (lo : ℝ) ≤ Real.log (u : ℝ)) (hh : Real.log (u : ℝ) ≤ (hi : ℝ)) :
    Icontains (Iln_bisect p m fuel u lo hi) (Real.log (u : ℝ)) := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hl, hh⟩
  | succ f ih =>
    have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast pow2_pos m
    have hmid : (((lo + hi) / 2 : ℚ) : ℝ) = ((lo : ℝ) + hi) / 2 := by push_cast; ring
    have hred : ((((lo + hi) / 2 : ℚ)) : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hN, hmid]; linarith
    simp only [Iln_bisect]
    split_ifs with h1 h2
    · have h1' : (((Iexp_pt p m ((lo + hi) / 2)).ihi : ℚ) : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast of_decide_eq_true h1
      exact ih _ _ hh2 (exp_hi_le_ln' p m _ u hred h1') hh
    · have h2' : (u : ℝ) ≤ (((Iexp_pt p m ((lo + hi) / 2)).ilo : ℚ) : ℝ) := by
        exact_mod_cast of_decide_eq_true h2
      have := ln_le_exp_lo' p m _ u hred hu h2'
      exact ih _ _ (by rw [hmid] at this ⊢; linarith) hl this
    · exact ⟨hl, hh⟩

/-- ORACLE: spectral-theory/IntervalLn.v : Iln_bisect_sound. -/
theorem Iln_bisect_sound (p m fuel : ℕ) (u lo hi : ℚ) (hm : 2 ≤ m) (hu : 0 < (u : ℝ))
    (_hl0 : 0 ≤ (lo : ℝ)) (hh2 : (hi : ℝ) ≤ 2) (_hlh : (lo : ℝ) ≤ (hi : ℝ))
    (hl : (lo : ℝ) ≤ Real.log (u : ℝ)) (hh : Real.log (u : ℝ) ≤ (hi : ℝ)) :
    Icontains (Iln_bisect p m fuel u lo hi) (Real.log (u : ℝ)) := by
  refine Iln_bisect_sound' p m fuel u lo hi hu ?_ hl hh
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h4
  linarith

/-! ## C. `exp` on an interval -/

/-- ORACLE: spectral-theory/IntervalLn.v : Iexp_itv. -/
def Iexp_itv (p m : ℕ) (i : Itv) : Itv := ⟨(Iexp_pt p m i.ilo).ilo, (Iexp_pt p m i.ihi).ihi⟩

/-- `Iexp_itv_sound` with only the hypothesis `ihi / 2^m < 1`. -/
theorem Iexp_itv_sound' (p m : ℕ) (i : Itv) (x : ℝ)
    (hb : (i.ihi : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1) (hx : Icontains i x) :
    Icontains (Iexp_itv p m i) (Real.exp x) := by
  have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast pow2_pos m
  have ha : (i.ilo : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (hx.1.trans hx.2) hN.le) hb
  exact ⟨(Iexp_pt_sound' p m _ ha).1.trans (exp_le_m _ _ hx.1),
    (exp_le_m _ _ hx.2).trans (Iexp_pt_sound' p m _ hb).2⟩

/-- ORACLE: spectral-theory/IntervalLn.v : Iexp_itv_sound. -/
theorem Iexp_itv_sound (p m : ℕ) (i : Itv) (x : ℝ)
    (_ha1 : -1 ≤ (i.ilo : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (_ha2 : (i.ilo : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1)
    (_hb1 : -1 ≤ (i.ihi : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (hb2 : (i.ihi : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1)
    (hx : Icontains i x) : Icontains (Iexp_itv p m i) (Real.exp x) :=
  Iexp_itv_sound' p m i x hb2 hx

/-! ## D. `u^(-3/4) = exp (-(3/4) log u)` -/

/-- ORACLE: spectral-theory/IntervalLn.v : Q2R_m34. -/
theorem Q2R_m34 : (((-3 / 4 : ℚ)) : ℝ) = -(3 / 4) := by norm_num

/-- ORACLE: spectral-theory/IntervalLn.v : Ipow_neg34. -/
def Ipow_neg34 (p m : ℕ) (L : Itv) : Itv := Iexp_itv p m (Imul (Iconst (-3 / 4)) L)

/-- ORACLE: spectral-theory/IntervalLn.v : Ipow_neg34_sound. Rocq's `Rpower u (-(3/4))` is
`u ^ (-(3/4) : ℝ)` (`rpow`, `u > 0`). -/
theorem Ipow_neg34_sound (p m : ℕ) (L : Itv) (u : ℝ) (hu : 0 < u)
    (hL : Icontains L (Real.log u))
    (hred : let S := Imul (Iconst (-3 / 4)) L;
      -1 ≤ (S.ilo : ℝ) / ((2 ^ m : ℕ) : ℝ) ∧ (S.ilo : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1 ∧
      -1 ≤ (S.ihi : ℝ) / ((2 ^ m : ℕ) : ℝ) ∧ (S.ihi : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1) :
    Icontains (Ipow_neg34 p m L) (u ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨_, _, _, hb2⟩ := hred
  have HS : Icontains (Imul (Iconst (-3 / 4)) L) (-(3 / 4) * Real.log u) := by
    rw [← Q2R_m34]; exact Imul_sound _ _ _ _ (Iconst_sound _) hL
  rw [Real.rpow_def_of_pos hu, mul_comm]
  exact Iexp_itv_sound' p m _ _ hb2 HS

end TDLean.Spectral.IntervalLn
