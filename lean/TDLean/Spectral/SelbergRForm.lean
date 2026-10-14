/-
  TDLean.Spectral.SelbergRForm

  ORACLE: spectral-theory/SelbergRForm.v

  WHAT IS PROVED. An exact algebraic identity and a CONDITIONAL reduction; Selberg's formula
  itself is not proved in this file (nor in Rocq) — it is proved downstream, in
  `SumLogSq.selberg_symmetry_formula : SelbergSummatory`, which makes the R-form bound
  unconditional (`SumLogSq.selberg_R_form_bound`). With `ψ(N) = Σ_{n≤N} Λ(n)`,
  `R(N) = ψ(N) − N` (`SelbergEndgame.Rem`) and integer division `N/d`:
  * `Psiform N = ψ(N) log N + Σ_{d≤N} Λ(d) ψ(N/d)`,
    `Rform N = R(N) log N + Σ_{d≤N} Λ(d) R(N/d)`;
  * `selberg_identity`: `Psiform N = Rform N + N log N + log N!` for every `N` (exact; from
    `ψ = N + R` and `Σ_{d≤N} Λ(d)⌊N/d⌋ = log N!`, `Chebyshev.order_swap_identity`);
  * `Tlog_close`: `|N log N − log N!| ≤ N` for `N ≥ 1`;
  * `selberg_R_form`: IF `|Psiform N − 2N log N| ≤ C N` for all `N ≥ 1`, THEN
    `|Rform N| ≤ (C + 1) N` for all `N ≥ 1`. The hypothesis is Selberg's formula in ψ-form;
    it is assumed here (and proved in `SumLogSq`). All 3 Rocq results are ported.

  BEYOND ROCQ (linking the ψ-form to the standard form). With `Lam2 n = Λ(n) log n +
  Σ_{d∣n} Λ(d)Λ(n/d)` (`SelbergSymmetry.Lam2`):
  * `Psiform_eq_sum_Lam2`: `Psiform N = Σ_{n≤N} Lam2 n + Σ_{n≤N} Λ(n) log(N/n)` (exact);
  * `sum_vonMangoldt_log_div_le`: `0 ≤ Σ_{n≤N} Λ(n) log(N/n) ≤ (2 log 2 + 2) N` (Abel
    summation step `E(N+1) = E(N) + ψ(N) log((N+1)/N)` and Chebyshev's `ψ(N) ≤ Kup N`);
  * hence `selberg_forms_iff`: the standard summatory formula
    `Σ_{n≤N} Λ(n) log n + Σ_{mn≤N} Λ(m)Λ(n) = 2N log N + O(N)` (over integers `N ≥ 1`,
    `SelbergSummatory`) holds iff the ψ-form does, and `selberg_R_form_of_summatory`:
    the standard form with constant `C` gives `|Rform N| ≤ (C + Kup + 1) N`.
  `SelbergSummatory` is a definition (a `Prop`), not a theorem: what remains open in the
  repository is exactly `SelbergSummatory` (equivalently its ψ-form).

  REPOSITORY IDENTIFICATIONS. Rocq `psi` = `TDLean.PNT.psi` (`Chebyshev.psi_eq_PNT_psi`);
  `Psiform N = TDLean.PNT.psi N · log N + Σ_{d≤N} Λ(d) TDLean.PNT.psi (N / d)` with real
  division (`Psiform_eq_PNT`); `Lam` = `ArithmeticFunction.vonMangoldt`; Rocq
  `Rls (seq 1 N)` = `∑ d ∈ Icc 1 N`; `Tlog N = log N!` (`Chebyshev.Tlog_eq_ln_fact`).
  mathlib's `NumberTheory.Chebyshev` is not used.

  FINDINGS. All true as stated; nothing vacuous (the hypothesis of `selberg_R_form` is
  satisfiable — Selberg's theorem, proved in `SumLogSq`). `selberg_identity` needs no
  hypothesis. The header's "self-improving R-form" is only the reduction above; the
  Erdős–Selberg bootstrap is absent. Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.SelbergEndgame

namespace TDLean.Spectral.SelbergRForm

open Finset ArithmeticFunction TDLean.Spectral.Chebyshev TDLean.Spectral.ChebyshevBound
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.SelbergSymmetry (Lam2 Lam2_eq sum_Lam2_eq_psi)

/-- Rocq `Psiform N = ψ(N) log N + Σ_{d≤N} Λ(d) ψ(⌊N/d⌋)`. -/
noncomputable def Psiform (N : ℕ) : ℝ :=
  psi N * Real.log N + ∑ d ∈ Icc 1 N, Λ d * psi (N / d)

/-- Rocq `Rform N = R(N) log N + Σ_{d≤N} Λ(d) R(⌊N/d⌋)`, `R = ψ − id`. -/
noncomputable def Rform (N : ℕ) : ℝ :=
  Rem N * Real.log N + ∑ d ∈ Icc 1 N, Λ d * Rem (N / d)

/-- ORACLE: spectral-theory/SelbergRForm.v : selberg_identity.
    `Psiform N = Rform N + N log N + log N!`, every `N`. -/
theorem selberg_identity (N : ℕ) : Psiform N = Rform N + N * Real.log N + Tlog N := by
  have h : ∀ d ∈ Icc 1 N, Λ d * psi (N / d) = Λ d * ((N / d : ℕ) : ℝ) + Λ d * Rem (N / d) :=
    fun d _ => by rw [Rem]; ring
  have hc : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) = Tlog N := by
    rw [order_swap_identity]; rfl
  rw [Psiform, Rform, sum_congr rfl h, sum_add_distrib, hc, Rem]; ring

/-- ORACLE: spectral-theory/SelbergRForm.v : Tlog_close.
    `|N log N − log N!| ≤ N`. -/
theorem Tlog_close (N : ℕ) (hN : 1 ≤ N) : |N * Real.log N - Tlog N| ≤ N := by
  have h1 := TDLean.Spectral.MertensVonMangoldt.Tlog_upper N
  have h2 := TDLean.Spectral.MertensVonMangoldt.Tlog_lower N hN
  rw [abs_le]; constructor <;> linarith

/-- ORACLE: spectral-theory/SelbergRForm.v : selberg_R_form.
    CONDITIONAL: Selberg's ψ-form `|Psiform N − 2N log N| ≤ C N` (assumed) gives
    `|Rform N| ≤ (C + 1) N`. -/
theorem selberg_R_form (C : ℝ)
    (hpsi : ∀ N : ℕ, 1 ≤ N → |Psiform N - 2 * N * Real.log N| ≤ C * N) (N : ℕ) (hN : 1 ≤ N) :
    |Rform N| ≤ (C + 1) * N := by
  have hid := selberg_identity N
  have hcl := Tlog_close N hN
  have hp := hpsi N hN
  have hR : Rform N = (Psiform N - 2 * N * Real.log N) + (N * Real.log N - Tlog N) := by
    linarith
  rw [hR]
  calc _ ≤ |Psiform N - 2 * N * Real.log N| + |N * Real.log N - Tlog N| := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## Repository ψ, and the standard form of Selberg's formula -/

theorem PNT_psi_div (N d : ℕ) : TDLean.PNT.psi ((N : ℝ) / d) = psi (N / d) := by
  rw [psi_eq_PNT_psi, TDLean.PNT.psi, TDLean.PNT.psi, Nat.floor_div_natCast, Nat.floor_natCast,
    Nat.floor_natCast]

/-- `Psiform` with the repository's `ψ = TDLean.PNT.psi` and real division. -/
theorem Psiform_eq_PNT (N : ℕ) :
    Psiform N = TDLean.PNT.psi N * Real.log N
      + ∑ d ∈ Icc 1 N, Λ d * TDLean.PNT.psi ((N : ℝ) / d) := by
  simp only [Psiform, psi_eq_PNT_psi, PNT_psi_div]

/-- `E N = Σ_{n≤N} Λ(n) log(N/n)`, the gap between the ψ-form and the standard form. -/
noncomputable def E (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n * Real.log ((N : ℝ) / n)

theorem E_eq_sub (N : ℕ) : E N = ∑ n ∈ Icc 1 N, Λ n * (Real.log N - Real.log n) := by
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_Icc.mp hn
  rw [Real.log_div (by exact_mod_cast (by omega : N ≠ 0)) (by exact_mod_cast (by omega : n ≠ 0))]

/-- Abel step: `E(N+1) = E(N) + ψ(N)(log(N+1) − log N)`. -/
theorem E_succ (N : ℕ) : E (N + 1) = E N + psi N * (Real.log (N + 1 : ℕ) - Real.log N) := by
  rw [E_eq_sub, E_eq_sub, sum_Icc_succ_top (by omega), sub_self, mul_zero, add_zero, psi,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => by ring

theorem E_nonneg (N : ℕ) : 0 ≤ E N := by
  refine sum_nonneg fun n hn => ?_
  have hn' := mem_Icc.mp hn
  refine mul_nonneg vonMangoldt_nonneg (Real.log_nonneg ?_)
  rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))]
  simpa using (show (n : ℝ) ≤ N by exact_mod_cast hn'.2)

/-- `0 ≤ Σ_{n≤N} Λ(n) log(N/n) ≤ (2 log 2 + 2) N`. -/
theorem sum_vonMangoldt_log_div_le (N : ℕ) : 0 ≤ E N ∧ E N ≤ Kup * N := by
  refine ⟨E_nonneg N, ?_⟩
  induction N with
  | zero => simp [E]
  | succ N ih =>
    rw [E_succ]
    have hstep : psi N * (Real.log (N + 1 : ℕ) - Real.log N) ≤ Kup := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have : Kup = 2 * Real.log 2 + 2 := rfl
        simp [psi]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hlog : Real.log (N + 1 : ℕ) - Real.log N ≤ 1 / N := by
        rw [← Real.log_div (by positivity) hNR.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        push_cast; field_simp; ring
      have hlog0 : 0 ≤ Real.log (N + 1 : ℕ) - Real.log N :=
        sub_nonneg.mpr (Real.log_le_log hNR (by push_cast; linarith))
      have hpsi := psi_upper N
      have hpsi0 : 0 ≤ psi N := SelbergEndgame.psi_nonneg N
      calc psi N * (Real.log (N + 1 : ℕ) - Real.log N) ≤ (N * Kup) * (1 / N) :=
            mul_le_mul hpsi hlog hlog0 (by linarith)
        _ = Kup := by field_simp
    push_cast at hstep ⊢; linarith

/-- The ψ-form is the standard form plus `E`:
`Psiform N = Σ_{n≤N} (Λ(n) log n + Σ_{d∣n} Λ(d)Λ(n/d)) + Σ_{n≤N} Λ(n) log(N/n)`. -/
theorem Psiform_eq_sum_Lam2 (N : ℕ) : Psiform N = ∑ n ∈ Icc 1 N, Lam2 n + E N := by
  rw [Psiform_eq_PNT, sum_Lam2_eq_psi, E_eq_sub, ← psi_eq_PNT_psi, psi, sum_mul]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- Selberg's symmetry formula (standard summatory form, integer `N ≥ 1`):
`|Σ_{n≤N} Λ(n) log n + Σ_{mn≤N} Λ(m)Λ(n) − 2N log N| ≤ C N` for some `C`.
Proved in `TDLean.Spectral.SumLogSq` (`selberg_symmetry_formula`); not in Rocq. -/
def SelbergSummatory : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ n ∈ Icc 1 N, (Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d))
      - 2 * N * Real.log N| ≤ C * N

/-- Selberg's formula in ψ-form, `ψ(N) log N + Σ_{d≤N} Λ(d) ψ(N/d) = 2N log N + O(N)`. -/
def SelbergPsiForm : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |Psiform N - 2 * N * Real.log N| ≤ C * N

theorem sum_Lam2_eq (N : ℕ) : ∑ n ∈ Icc 1 N, Lam2 n
    = ∑ n ∈ Icc 1 N, (Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d)) :=
  sum_congr rfl fun n _ => Lam2_eq n

/-- The two forms of Selberg's formula are equivalent (the gap `E N` is `O(N)`). -/
theorem selberg_forms_iff : SelbergSummatory ↔ SelbergPsiForm := by
  have hE := sum_vonMangoldt_log_div_le
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + Kup, fun N hN => ?_⟩
    have h := hC N hN
    rw [← sum_Lam2_eq] at h
    rw [Psiform_eq_sum_Lam2]
    obtain ⟨h0, h1⟩ := hE N
    rw [abs_le] at h ⊢; constructor <;> nlinarith
  · rintro ⟨C, hC⟩
    refine ⟨C + Kup, fun N hN => ?_⟩
    have h := hC N hN
    rw [Psiform_eq_sum_Lam2] at h
    rw [← sum_Lam2_eq]
    obtain ⟨h0, h1⟩ := hE N
    rw [abs_le] at h ⊢; constructor <;> nlinarith

/-- CONDITIONAL, standard form: Selberg's summatory formula with constant `C` gives
`|R(N) log N + Σ_{d≤N} Λ(d) R(N/d)| ≤ (C + Kup + 1) N`. -/
theorem selberg_R_form_of_summatory (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, (Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d))
        - 2 * N * Real.log N| ≤ C * N)
    (N : ℕ) (hN : 1 ≤ N) : |Rform N| ≤ (C + Kup + 1) * N := by
  refine selberg_R_form (C + Kup) (fun M hM => ?_) N hN
  have h := hC M hM
  rw [← sum_Lam2_eq] at h
  rw [Psiform_eq_sum_Lam2]
  obtain ⟨h0, h1⟩ := sum_vonMangoldt_log_div_le M
  rw [abs_le] at h ⊢; constructor <;> nlinarith

end TDLean.Spectral.SelbergRForm
