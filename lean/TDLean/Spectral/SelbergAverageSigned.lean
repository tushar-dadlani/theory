/-
  TDLean.Spectral.SelbergAverageSigned

  ORACLE: spectral-theory/SelbergAverageSigned.v

  WHAT IS PROVED. All four Rocq results and the definition `Vsig`. With `R(n) = ψ(n) − n`
  (`SelbergEndgame.Rem`) and `Vsig n = R(n)/n`:
  * `Rls_minus'`, `Rls_scal_r`: list-sum linearity;
  * `frac_diff_bound`: for `1 ≤ d ≤ N`,
    `|Λ(d)/d · Vsig ⌊N/d⌋ − Λ(d) R(⌊N/d⌋)/N| ≤ Λ(d)(Kup − 1)/N`;
  * **`selberg_average_signed`** (signed Selberg symmetry, averaged): for `N ≥ 1`,
    `|Vsig N · log N + Σ_{d≤N} (Λ(d)/d) Vsig ⌊N/d⌋| ≤ (88 + 3 Kup + 1) + (Kup − 1) Kup`,
    from `SelbergPsiForm.selberg_inequality` (`|R(N) log N + Σ Λ(d) R(⌊N/d⌋)| ≤ (89+3Kup) N`)
    divided by `N`, plus `(Kup − 1) ψ(N)/N ≤ (Kup − 1) Kup` for the reindexing defect.
  Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`) and
  `Rls (seq 1 N)` is `Σ_{d ∈ Icc 1 N}` (`SelbergSum.Rls_seq`); the statement is made over these.

  BEYOND ROCQ.
  * `selberg_average_signed_of`: any constant `C` in the R-form bound `|Rform N| ≤ C N` gives
    `C + (Kup − 1) Kup`; with `SelbergPsiForm.selberg_inequality_sharp`:
    `selberg_average_signed_sharp`, constant `(54 + 4 log 2 + Kup + 1) + (Kup − 1) Kup`.
  * `selberg_average_signed_PNT`: the statement for the repository's Chebyshev
    `TDLean.PNT.psi`, `V(x) = (ψ(x) − x)/x`.

  FINDINGS. True as stated, none vacuous. The bound is an `O(1)` signed symmetry, not a PNT
  statement: nothing here forces `Vsig N → 0`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergPsiForm
import TDLean.Spectral.MobiusOverD

namespace TDLean.Spectral.SelbergAverageSigned

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.ChebyshevBound (Kup psi_upper)
open TDLean.Spectral.SelbergEndgame (Rem Rem_bound Rem_eq_PNT ln2_pos)
open TDLean.Spectral.SelbergRForm (Rform)
open TDLean.Spectral.MobiusOverD (Rls_nil2)

/-- ORACLE (definition): spectral-theory/SelbergAverageSigned.v : Vsig. `R(n)/n`. -/
noncomputable def Vsig (n : ℕ) : ℝ := Rem n / n

/-- ORACLE: spectral-theory/SelbergAverageSigned.v : Rls_minus'. -/
theorem Rls_minus' (l : List ℕ) (f g : ℕ → ℝ) :
    Rls l (fun x => f x - g x) = Rls l f - Rls l g := by
  induction l with
  | nil => simp [Rls_nil2]
  | cons a l ih => rw [Rls_cons, Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/SelbergAverageSigned.v : Rls_scal_r. -/
theorem Rls_scal_r (l : List ℕ) (f : ℕ → ℝ) (c : ℝ) :
    Rls l (fun x => f x * c) = Rls l f * c := by
  induction l with
  | nil => simp [Rls_nil2]
  | cons a l ih => rw [Rls_cons, Rls_cons, ih]; ring

theorem Kup_sub_one_nonneg : 0 ≤ Kup - 1 := by unfold Kup; linarith [ln2_pos]

/-- ORACLE: spectral-theory/SelbergAverageSigned.v : frac_diff_bound.
Replacing `1/N` by `1/(d ⌊N/d⌋)` costs at most `Λ(d)(Kup − 1)/N`. -/
theorem frac_diff_bound (N d : ℕ) (hd : 1 ≤ d ∧ d ≤ N) :
    |Λ d / d * Vsig (N / d) - ((N : ℝ))⁻¹ * (Λ d * Rem (N / d))|
      ≤ Λ d * ((Kup - 1) * ((N : ℝ))⁻¹) := by
  obtain ⟨hd1, hdN⟩ := hd
  set m := N / d with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).2 hdN
  have hdm : d * m ≤ N := Nat.mul_div_le N d
  have hNlt : N < d * m + d := by
    have := Nat.div_add_mod N d; have := Nat.mod_lt N (show d > 0 by omega); nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdmR : (d : ℝ) * m ≤ N := by exact_mod_cast hdm
  have hNltR : (N : ℝ) ≤ d * m + d := by exact_mod_cast hNlt.le
  have hL := vonMangoldt_nonneg (n := d)
  have hK := Kup_sub_one_nonneg
  set w := ((d : ℝ) * m)⁻¹ - ((N : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := by
    rw [hw, sub_nonneg]; exact inv_anti₀ (mul_pos hd0 hm0) hdmR
  have hmw : m * w ≤ ((N : ℝ))⁻¹ := by
    have e : (m : ℝ) * w = ((N : ℝ) - d * m) / (d * N) := by
      rw [hw]; field_simp
    rw [e, div_le_iff₀ (mul_pos hd0 hN0)]
    have : ((N : ℝ))⁻¹ * (d * N) = d := by field_simp
    rw [this]; linarith
  have heq : Λ d / d * Vsig m - ((N : ℝ))⁻¹ * (Λ d * Rem m) = Λ d * Rem m * w := by
    rw [hw, Vsig]; field_simp
  rw [heq, abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hw0]
  have hR := Rem_bound m
  calc Λ d * |Rem m| * w ≤ Λ d * ((Kup - 1) * m) * w := by gcongr
    _ = Λ d * ((Kup - 1) * (m * w)) := by ring
    _ ≤ Λ d * ((Kup - 1) * ((N : ℝ))⁻¹) := by gcongr

/-- The averaged signed symmetry from any R-form constant `C` (beyond Rocq). -/
theorem selberg_average_signed_of (C : ℝ) (hC : ∀ N, 1 ≤ N → |Rform N| ≤ C * N) (N : ℕ)
    (hN : 1 ≤ N) :
    |Vsig N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d)| ≤ C + (Kup - 1) * Kup := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK := Kup_sub_one_nonneg
  set G := ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d)
  set S := ∑ d ∈ Icc 1 N, Λ d * Rem (N / d)
  have hrf : Rform N * ((N : ℝ))⁻¹ = Vsig N * Real.log N + S * ((N : ℝ))⁻¹ := by
    rw [Rform, Vsig]; field_simp; rfl
  have hsplit : Vsig N * Real.log N + G = Rform N * ((N : ℝ))⁻¹ + (G - S * ((N : ℝ))⁻¹) := by
    rw [hrf]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.2 hN0), ← div_eq_mul_inv, div_le_iff₀ hN0]
    exact hC N hN
  · have e : G - S * ((N : ℝ))⁻¹
        = ∑ d ∈ Icc 1 N, (Λ d / d * Vsig (N / d) - ((N : ℝ))⁻¹ * (Λ d * Rem (N / d))) := by
      rw [sum_sub_distrib, mul_comm, mul_sum]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun d hd => frac_diff_bound N d (by simp at hd; omega)).trans ?_
    rw [← sum_mul]
    change psi N * ((Kup - 1) * ((N : ℝ))⁻¹) ≤ _
    have hp := psi_upper N
    calc psi N * ((Kup - 1) * ((N : ℝ))⁻¹) ≤ N * Kup * ((Kup - 1) * ((N : ℝ))⁻¹) := by
          gcongr
      _ = (Kup - 1) * Kup := by field_simp

/-- ORACLE: spectral-theory/SelbergAverageSigned.v : selberg_average_signed.
**Signed Selberg symmetry, averaged**: for `N ≥ 1`,
`|Vsig N log N + Σ_{d≤N} (Λ(d)/d) Vsig ⌊N/d⌋| ≤ (88 + 3 Kup + 1) + (Kup − 1) Kup`. -/
theorem selberg_average_signed (N : ℕ) (hN : 1 ≤ N) :
    |Vsig N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d)|
      ≤ (88 + 3 * Kup + 1) + (Kup - 1) * Kup :=
  selberg_average_signed_of _ SelbergPsiForm.selberg_inequality N hN

/-- The Rocq statement verbatim over `Rls (seq 1 N)` (`List.range' 1 N`). -/
theorem selberg_average_signed_Rls (N : ℕ) (hN : 1 ≤ N) :
    |Vsig N * Real.log N + Rls (List.range' 1 N) (fun d => Λ d / d * Vsig (N / d))|
      ≤ (88 + 3 * Kup + 1) + (Kup - 1) * Kup := by
  rw [SelbergSum.Rls_seq]; exact selberg_average_signed N hN

/-- With the sharper R-form constant (beyond Rocq). -/
theorem selberg_average_signed_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Vsig N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d)|
      ≤ (54 + 4 * Real.log 2 + Kup + 1) + (Kup - 1) * Kup :=
  selberg_average_signed_of _ SelbergPsiForm.selberg_inequality_sharp N hN

/-- `Vsig n = (ψ(n) − n)/n` for the repository's `TDLean.PNT.psi`. -/
theorem Vsig_eq_PNT (n : ℕ) : Vsig n = (TDLean.PNT.psi n - n) / n := by
  rw [Vsig, Rem_eq_PNT]

/-- `selberg_average_signed` for `V(x) = (ψ(x) − x)/x`, `ψ = TDLean.PNT.psi`. -/
theorem selberg_average_signed_PNT (N : ℕ) (hN : 1 ≤ N) :
    |(TDLean.PNT.psi N - N) / N * Real.log N
        + ∑ d ∈ Icc 1 N, Λ d / d * ((TDLean.PNT.psi (N / d : ℕ) - (N / d : ℕ)) / (N / d : ℕ))|
      ≤ (88 + 3 * Kup + 1) + (Kup - 1) * Kup := by
  simpa only [Vsig_eq_PNT] using selberg_average_signed N hN

end TDLean.Spectral.SelbergAverageSigned
