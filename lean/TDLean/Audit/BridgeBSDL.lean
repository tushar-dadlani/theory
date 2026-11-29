/-
  TDLean.Audit.BridgeBSDL -- **the choice-free `L(E, s)` of the Constructive tower is `BSD.L`**.

  `Millennium/BSDSharp.lean` builds `Lsharp W t j hs : Cx`, the limit of the partial sums of
  `Σ a_{n+1}(n+1)^{−s}` on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`, with no `Classical.choice`.
  Through `toC : Cx → ℂ` (`Audit/BridgeCxProto`):

  * `re_gt_of_sharp`: the hypothesis `ZSharp t j s` gives `3/2 < Re (toC s)`;
  * **`toC_Lsharp`**: `toC (Lsharp W t j hs) = BSD.L W (toC s)`;
  * **`Lsharp_eq_L`**: every `z` with `Re z > 3/2` is reached: there are `t, j` and
    `hs : ZSharp t j (ofC z)` with `toC (Lsharp W t j hs) = BSD.L W z`;
  * **`Lsharp_euler`**: the choice-free `Lsharp` has the Euler product of `BSDEuler.L_euler`.

  Summability in `ℂ` comes from the tower's own bound (`summable_of_dbound`), so `toC_Lsharp`
  needs no `Δ ≠ 0`: the tower's estimate already holds when every prime is bad.

  The tower's terms are mathlib's (`toC_npow`, `toC_dsum`), its limits are mathlib's
  (`tendsto_of_spec`), and its coefficients are `BSD.an` (`BSDSeriesBridge.aN_eq`). Classical.
-/
import TDLean.Audit.BridgeCxRH
import TDLean.Audit.BridgeCxExp
import TDLean.Millennium.BSDSharp
import TDLean.Millennium.BSDSeriesBridge
import TDLean.Millennium.BSDEuler

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology
open TDLean.Millennium.BSD

theorem qR_hq (t : ℕ) : qR (CF.hq t) = ((2 : ℝ) ^ t + 1) / (2 * 2 ^ t) := by
  unfold qR CF.hq; push_cast; ring

theorem qR_one : qR (1 : Q) = 1 := by unfold qR; norm_num [show (1 : Q).num = 1 from rfl,
  show (1 : Q).den = 1 from rfl]

/-- The tower's half-plane, read in `ℂ`. -/
theorem sharp_iff {t j : ℕ} {s : Cx} :
    CF.ZSharp t j s ↔ ((2 : ℝ) ^ t + 1) / (2 * 2 ^ t) + 1 + 1 / ((j : ℝ) + 1) ≤ (toC s).re := by
  change R.Le _ s.re ↔ _
  rw [le_iff, toReal_add, toReal_add, toReal_ofQ, toReal_ofQ, toReal_ofQ, qR_hq, qR_one,
    qR_invSucc]; rfl

theorem re_gt_of_sharp {t j : ℕ} {s : Cx} (hs : CF.ZSharp t j s) : 3 / 2 < (toC s).re := by
  have h := sharp_iff.1 hs
  have h1 : (1 : ℝ) / 2 < ((2 : ℝ) ^ t + 1) / (2 * 2 ^ t) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h2 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  linarith

theorem toC_cxInt (a : ℤ) : toC (Cx.cxInt a) = (a : ℂ) := by
  rw [toC_ofR, toReal_ofQ, qR_ofInt]; push_cast; rfl

/-- The tower's terms are the terms of `BSD.L`, shifted by one. -/
theorem toC_lT (W : WeierstrassCurve ℤ) (s : Cx) (n : ℕ) :
    toC (CF.lT W s n) = LSeries.term (fun n => (an W n : ℂ)) (toC s) (n + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  change toC (Cx.cxInt (CF.aN W (n + 1)) * Cx.npow s n) = _
  rw [toC_mul, toC_cxInt, toC_npow, aN_eq W (Nat.succ_pos n), div_eq_mul_inv,
    Complex.cpow_neg]
  push_cast; rfl

theorem toReal_rpowNeg (σ : R) (n : ℕ) :
    toReal (R.rpowNeg σ n) = ((n : ℝ) + 1) ^ (-toReal σ) := by
  unfold R.rpowNeg
  rw [toReal_exp, toReal_neg, toReal_mul, toReal_lnat,
    Real.rpow_def_of_pos (by positivity)]
  ring_nf

/-- A tower `DBound` is a mathlib bound. -/
theorem norm_le_of_dbound {f : ℕ → Cx} {K j : ℕ} (hf : Cx.DBound f K j) (n : ℕ) :
    ‖toC (f n)‖ ≤ K * ((n : ℝ) + 1) ^ (-(1 + 1 / ((j : ℝ) + 1))) := by
  have h := le_iff.1 (hf n)
  rw [toReal_norm, toReal_mul, toReal_ofQ, qR_mq, toReal_rpowNeg, toReal_add, toReal_ofQ,
    toReal_ofQ, qR_one, qR_invSucc] at h
  exact (Complex.norm_le_abs_re_add_abs_im _).trans h

/-- A tower `DBound` gives summability in `ℂ`. -/
theorem summable_of_dbound {f : ℕ → Cx} {K j : ℕ} (hf : Cx.DBound f K j) :
    Summable (fun n => toC (f n)) := by
  refine Summable.of_norm_bounded ?_ (norm_le_of_dbound hf)
  refine Summable.mul_left _ ?_
  have h := (Real.summable_nat_rpow (p := -(1 + 1 / ((j : ℝ) + 1)))).mpr
    (by have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith)
  have := (summable_nat_add_iff 1).mpr h
  simpa using this

/-- **The choice-free `L(E, s)` is `BSD.L`.** -/
theorem toC_Lsharp (W : WeierstrassCurve ℤ) {t j : ℕ} {s : Cx} (hs : CF.ZSharp t j s) :
    toC (CF.Lsharp W t j hs) = L W (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an W n : ℂ)) (toC s)
  -- the tower's partial sums converge to `toC Lsharp`
  have h1 := tendsto_of_spec (a := fun N => Cx.dsum (CF.lT W s) N) _
    (fun k N hN => CF.Lsharp_spec W t j hs k N hN)
  -- the shifted terms are summable, by the tower's own bound
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (CF.lT_dbound_sharp W t j hs)
    simpa only [toC_lT] using this
  have hL : L W (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  have e : (fun N => toC (Cx.dsum (CF.lT W s) N)) =
      fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1) := by
    funext N; rw [toC_dsum]; simp only [toC_lT, f]
  rw [e] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

/-- **Every point of `Re z > 3/2` is reached**: the choice-free `Lsharp` at `ofC z` is
`BSD.L W z`, for a suitable half-plane `ZSharp t j`. -/
theorem Lsharp_eq_L (W : WeierstrassCurve ℤ) {z : ℂ} (hz : 3 / 2 < z.re) :
    ∃ t j : ℕ, ∃ hs : CF.ZSharp t j (ofC z), toC (CF.Lsharp W t j hs) = L W z := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt (show 0 < (z.re - 3 / 2) / 2 by linarith)
  have hpow : ((t : ℝ) + 1) ≤ 2 * 2 ^ t := by
    have : (t : ℝ) + 1 ≤ 2 ^ (t + 1) := by
      have := Nat.lt_two_pow_self (n := t + 1); exact_mod_cast this.le
    rw [pow_succ] at this; linarith
  have hq : ((2 : ℝ) ^ t + 1) / (2 * 2 ^ t) ≤ 1 / 2 + 1 / ((t : ℝ) + 1) := by
    rw [show ((2 : ℝ) ^ t + 1) / (2 * 2 ^ t) = 1 / 2 + 1 / (2 * 2 ^ t) by field_simp]
    gcongr
  have hs : CF.ZSharp t t (ofC z) := by
    rw [sharp_iff, toC_ofC]; linarith
  exact ⟨t, t, hs, by rw [toC_Lsharp, toC_ofC]⟩

/-- **The Euler product of the choice-free `L(E, s)`.** -/
theorem Lsharp_euler (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {t j : ℕ} {s : Cx}
    (hs : CF.ZSharp t j s) :
    HasProd (fun p : Nat.Primes =>
      (1 - (apk W p 1 : ℂ) * ((p : ℂ) ^ toC s)⁻¹ +
        (goodIndicator W p : ℂ) * p * (((p : ℂ) ^ toC s)⁻¹) ^ 2)⁻¹)
      (toC (CF.Lsharp W t j hs)) := by
  rw [toC_Lsharp]; exact L_euler W hΔ (re_gt_of_sharp hs)

end TDLean.Audit.BridgeCx
