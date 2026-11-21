/-
  TDLean.Audit.BridgeCxLim -- wave B2 of the `cx_rh_iff_zeta_rh` cross-check: limits.

  * `tendsto_of_spec`: a tower limit statement `‖a_N − L‖ ≤ 2/(k+1)` from `μ k` on becomes a
    Mathlib limit `toC (a N) → toC L` (covers `lim_spec`, `psum_spec`, `eta_spec`);
  * `toC_pow`, `toC_psumN`: finite powers and partial sums;
  * `toC_psum`: a tower power series of exp type equals any Mathlib sum of the image terms.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxProto
import TDLean.Constructive.CxSeries

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

theorem toC_one : toC (Cx.ofR (R.ofQ 1)) = 1 := by
  rw [toC_ofR, toReal_ofQ]
  have : qR (1 : Q) = 1 := by
    show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1
    simp
  rw [this]; simp

theorem toC_zero : toC (Cx.ofR (R.ofQ 0)) = 0 := by
  rw [toC_ofR, toReal_ofQ]
  have : qR (0 : Q) = 0 := by
    show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0
    simp
  rw [this]; simp

theorem toC_sub (z w : Cx) : toC (z + -w) = toC z - toC w := by
  rw [toC_add, toC_neg, sub_eq_add_neg]

theorem toC_respects {z w : Cx} (h : Cx.Eqv z w) : toC z = toC w := cx_eqv_iff.1 h

/-- The norm bound read classically. -/
theorem norm_le_of_tower {z : Cx} {q : Q} (h : R.Le (Cx.norm z) (R.ofQ q)) : ‖toC z‖ ≤ qR q := by
  have h' := le_iff.1 h
  rw [toReal_norm, toReal_ofQ] at h'
  exact (Complex.norm_le_abs_re_add_abs_im _).trans h'

/-- **Tower limits are Mathlib limits.** -/
theorem tendsto_of_spec {a : ℕ → Cx} {L : Cx} (μ : ℕ → ℕ)
    (h : ∀ k N, μ k ≤ N → R.Le (Cx.norm (a N + -L)) (R.ofQ (invSucc k + invSucc k))) :
    Tendsto (fun N => toC (a N)) atTop (𝓝 (toC L)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨μ k, fun N hN => ?_⟩
  have b := norm_le_of_tower (h k N hN)
  rw [toC_sub, qR_add, qR_invSucc] at b
  rw [dist_eq_norm]
  linarith

theorem toC_pow (z : Cx) : ∀ n, toC (Cx.pow z n) = toC z ^ n
  | 0 => by rw [pow_zero]; exact toC_one
  | n + 1 => by
    show toC (Cx.pow z n * z) = _
    rw [toC_mul, toC_pow z n, pow_succ]

theorem toC_psumN (a : ℕ → Cx) (z : Cx) :
    ∀ N, toC (Cx.psumN a z N) = ∑ n ∈ Finset.range (N + 1), toC (a n) * toC z ^ n
  | 0 => by
    show toC (a 0 * Cx.pow z 0) = _
    rw [toC_mul, toC_pow]; simp
  | N + 1 => by
    show toC (Cx.psumN a z N + a (N + 1) * Cx.pow z (N + 1)) = _
    rw [toC_add, toC_psumN a z N, toC_mul, toC_pow, Finset.sum_range_succ _ (N + 1)]

/-- Partial sums `∑_{n ≤ N}` of a `HasSum` tend to the sum. -/
theorem hasSum_tendsto_succ {f : ℕ → ℂ} {L : ℂ} (h : HasSum f L) :
    Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f n) atTop (𝓝 L) :=
  h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- **A tower power series is the Mathlib sum of the image terms.** -/
theorem toC_psum {a : ℕ → Cx} {B : ℕ} (hA : Cx.ExpCoeffs a B) (z : Cx) {L : ℂ}
    (hL : HasSum (fun n => toC (a n) * toC z ^ n) L) : toC (Cx.psum a B hA z) = L := by
  have t := tendsto_of_spec (a := fun N => Cx.psumN a z N) _ (fun k N hN => Cx.psum_spec hA z k N hN)
  simp only [toC_psumN] at t
  exact tendsto_nhds_unique t (hasSum_tendsto_succ hL)

end TDLean.Audit.BridgeCx
