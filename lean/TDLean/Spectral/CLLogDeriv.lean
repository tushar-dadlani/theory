/-
  TDLean.Spectral.CLLogDeriv

  ORACLE: spectral-theory/CLLogDeriv.v

  WHAT IS PROVED. All Rocq results (`CUn_cv_opp`, `CUn_cv_shift`, `Cpsum_opp`, `Cpsum_ext`,
  `Hs0`, `Ldterm_eq`, `Ldterm_cv`, `LFun_logderiv`). For `χ = dchar p g A` non-principal mod a
  prime `p` and `Re s > 1`: the termwise derivatives `Ldterm s k = −log(k+1) χ(k+1)(k+1)^{−s}`
  sum to `−Phi(s, χ) · L(s, χ)` (`Ldterm_cv`), so **`L'(s, χ) = −Phi(s, χ) L(s, χ)`**
  (`LFun_logderiv`, `HasDerivAt`), i.e. `−L'/L = Σ Λ(n) χ(n) n^{−s}` without a complex log.

  TRANSCRIPTION. `is_Cderiv` is `HasDerivAt`; `Phichi` is `CVonMangoldtChi.Phichi` (a `tsum`,
  no proof argument); `LFun` is `CLHolo1.LFun`; `Cseries_cv`, `CUn_cv`, `Cpsum` are `CSeries`'s.
  Rocq's route (`phi_L_eq` in `Cls (seq 1 N)` form, re-indexed by `Cpsum_shift_eq_Cls`) is
  replaced by the absolute `HasSum` of `CVonMangoldtChi.Phichi_mul_LC`; same content.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `deriv_LFun_eq`: `deriv (LFun p g A) s = −Phi(s, χ) L(s, χ)`;
  * `LFun_ne_zero`: `L(s, χ) ≠ 0` on `Re s > 1` (`CTwistedEuler.LC_ne_zero`);
  * `logDeriv_LFun`: mathlib's `logDeriv (LFun p g A) s = −Phi(s, χ)`, and
    `Phichi_eq_neg_logDeriv_LFun`: `Phi = −L'/L` for the continued `LFun` (Rocq: only the
    product form).

  FINDINGS. All true as stated, none vacuous. As the Rocq header says, nothing new: the join
  of `CVonMangoldtLChi` and `CLDeriv`. `Hs0` is a one-line helper. The identity is on
  `Re s > 1` only (where `Phi` converges absolutely); nothing about `Re s = 1`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLDeriv
import TDLean.Spectral.CVonMangoldtLChi

namespace TDLean.Spectral.CLLogDeriv

open Complex Filter Topology Finset
open TDLean.Spectral.CSeries (CUn_cv Cpsum Cseries_cv Cseries_cv_iff CUn_cv_iff)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CLHolo1 (Ldterm LFun)
open TDLean.Spectral.CVonMangoldtChi (Phichi)
open TDLean.Spectral.ZmodOrder (ord)

/-- ORACLE: spectral-theory/CLLogDeriv.v : CUn_cv_opp. -/
theorem CUn_cv_opp (u : ℕ → ℂ) (l : ℂ) (H : CUn_cv u l) : CUn_cv (fun n => -u n) (-l) := by
  rw [CUn_cv_iff] at H ⊢; exact H.neg

/-- ORACLE: spectral-theory/CLLogDeriv.v : CUn_cv_shift. -/
theorem CUn_cv_shift (u : ℕ → ℂ) (l : ℂ) (H : CUn_cv u l) : CUn_cv (fun N => u (N + 1)) l := by
  rw [CUn_cv_iff] at H ⊢; exact (tendsto_add_atTop_iff_nat 1).2 H

/-- ORACLE: spectral-theory/CLLogDeriv.v : Cpsum_opp. -/
theorem Cpsum_opp (F : ℕ → ℂ) (N : ℕ) : Cpsum (fun k => -F k) N = -Cpsum F N := by
  rw [CSeries.Cpsum_eq, CSeries.Cpsum_eq, sum_neg_distrib]

/-- ORACLE: spectral-theory/CLLogDeriv.v : Cpsum_ext. -/
theorem Cpsum_ext (F G : ℕ → ℂ) (N : ℕ) (H : ∀ k, F k = G k) : Cpsum F N = Cpsum G N := by
  rw [funext H]

section LogDeriv

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1) {s : ℂ} (Hs : 1 < s.re)

include Hs in
/-- ORACLE: spectral-theory/CLLogDeriv.v : Hs0. -/
theorem Hs0 : 0 < s.re := by linarith

variable (p g A s) in
/-- ORACLE: spectral-theory/CLLogDeriv.v : Ldterm_eq.
The termwise derivative is minus the `log`-weighted term. -/
theorem Ldterm_eq (k : ℕ) :
    Ldterm p g A s k = -((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * Gchi p g A s (k + 1)) := by
  simp only [Ldterm, Gchi]; ring

include Hp Hg Hord HA Hs in
/-- `Σ Ldterm s k = −Phi(s, χ) · L(s, χ)` as an absolutely convergent `HasSum`. -/
theorem Ldterm_hasSum : HasSum (Ldterm p g A s) (-(Phichi p g A s * LFun p g A s)) := by
  rw [CLHolo1.LFun_eq_LC Hp Hg Hord HA s Hs,
    CVonMangoldtChi.Phichi_mul_LC p g A s Hp Hg Hord Hs]
  have hsum : Summable (Ldterm p g A s) :=
    Summable.of_norm (CLDeriv.summable_norm_Ldterm p g A s Hs)
  have hsum' : Summable fun n => (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A s n := by
    have := hsum.neg
    refine this.congr fun k => ?_
    simp only [Ldterm_eq, Lterm, neg_neg]
  convert hsum'.hasSum.neg using 1
  funext k; simp only [Ldterm_eq, Lterm]

include Hp Hg Hord HA Hs in
/-- ORACLE: spectral-theory/CLLogDeriv.v : Ldterm_cv. -/
theorem Ldterm_cv : Cseries_cv (Ldterm p g A s) (-(Phichi p g A s * LFun p g A s)) :=
  CSeries.Cseries_cv_of_hasSum (Ldterm_hasSum Hp Hg Hord HA Hs)

include Hp Hg Hord HA Hs in
/-- ORACLE: spectral-theory/CLLogDeriv.v : LFun_logderiv.
**`L'(s, χ) = −Phi(s, χ) · L(s, χ)`** on `Re s > 1`. -/
theorem LFun_logderiv : HasDerivAt (LFun p g A) (-(Phichi p g A s * LFun p g A s)) s :=
  CLDeriv.LFun_deriv Hp Hg Hord HA s Hs _ (Ldterm_cv Hp Hg Hord HA Hs)

/-! ## Beyond Rocq -/

include Hp Hg Hord HA Hs in
/-- `deriv (LFun p g A) s = −Phi(s, χ) L(s, χ)`. -/
theorem deriv_LFun_eq : deriv (LFun p g A) s = -(Phichi p g A s * LFun p g A s) :=
  (LFun_logderiv Hp Hg Hord HA Hs).deriv

include Hp Hg Hord HA Hs in
/-- `L(s, χ) ≠ 0` on `Re s > 1`. -/
theorem LFun_ne_zero : LFun p g A s ≠ 0 := by
  rw [CLHolo1.LFun_eq_LC Hp Hg Hord HA s Hs]
  exact CTwistedEuler.LC_ne_zero A Hp Hg Hord Hs

include Hp Hg Hord HA Hs in
/-- **mathlib's `logDeriv (L(·, χ)) s = −Phi(s, χ)`** on `Re s > 1`. -/
theorem logDeriv_LFun : logDeriv (LFun p g A) s = -Phichi p g A s := by
  rw [logDeriv_apply, deriv_LFun_eq Hp Hg Hord HA Hs,
    div_eq_iff (LFun_ne_zero Hp Hg Hord HA Hs)]
  ring

include Hp Hg Hord HA Hs in
/-- **`Phi(s, χ) = Σ' Λ(n) χ(n) n^{−s} = −L'(s, χ)/L(s, χ)`** for the continued `LFun`. -/
theorem Phichi_eq_neg_logDeriv_LFun :
    Phichi p g A s = -deriv (LFun p g A) s / LFun p g A s := by
  rw [deriv_LFun_eq Hp Hg Hord HA Hs, neg_neg, mul_div_assoc,
    div_self (LFun_ne_zero Hp Hg Hord HA Hs), mul_one]

end LogDeriv

end TDLean.Spectral.CLLogDeriv
