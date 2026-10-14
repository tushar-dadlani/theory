/-
  TDLean.Spectral.SelbergPsiForm

  ORACLE: spectral-theory/SelbergPsiForm.v

  WHAT IS PROVED. All 6 Rocq results and both definitions. With `ψ(N) = Σ_{n≤N} Λ(n)`
  (`Chebyshev.psi`), `Llog N = Σ_{n≤N} Λ(n) log n` and `D N = ψ(N) log N − Llog N`:
  * `Llog_rec`, `D_rec`: `D(N+1) = D(N) + ψ(N)(log(N+1) − log N)` (Abel step);
  * `D_bound`: `0 ≤ D N ≤ Kup·N`, `Kup = 2 log 2 + 2`;
  * `HLam2`: `Σ_{n≤N} Λ₂(n) = Llog N + Σ_{d≤N} Λ(d) ψ(⌊N/d⌋)` (hyperbola swap);
  * `Psiform_eq`: `Psiform N = Σ_{n≤N} Λ₂(n) + D N`;
  * `Psiform_bound`: `|Psiform N − 2N log N| ≤ (88 + 3 Kup) N` for `N ≥ 1`;
  * `selberg_inequality`: `|R(N) log N + Σ_{d≤N} Λ(d) R(⌊N/d⌋)| ≤ (89 + 3 Kup) N`, `R = ψ − id`,
    unconditionally (discharging `SelbergRForm.selberg_R_form`'s hypothesis).

  REPOSITORY IDENTIFICATIONS. `D_eq_E`: `D` is `SelbergRForm.E N = Σ_{n≤N} Λ(n) log(N/n)`;
  Rocq `Lam` is mathlib's `ArithmeticFunction.vonMangoldt` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`),
  `Rls (seq 1 N)` is `∑ n ∈ Icc 1 N`.

  BEYOND ROCQ. `selberg_psi_form_rocq_route`: `SelbergRForm.SelbergPsiForm` along this route
  (a second proof besides `SumLogSq.selberg_psi_form`); `selberg_inequality_sharp`: the
  constant `55 + 4 log 2 + Kup` (from `SelbergMainTerm.lam2_sum_bound_sharp`).

  FINDINGS. All true as stated, none vacuous. `D_bound` also holds for `N = 0` (`D 0 = 0`),
  so its hypothesis `1 ≤ N` is unnecessary (`D_bound'`). The file reproves content already in
  `SelbergRForm` (`E_succ`, `sum_vonMangoldt_log_div_le`, `Psiform_eq_sum_Lam2`); here they are
  linked, not duplicated. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergMainTerm
import TDLean.Spectral.SelbergRForm

namespace TDLean.Spectral.SelbergPsiForm

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevBound (Kup psi_succ)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.SelbergRForm (Psiform Rform E E_eq_sub selberg_R_form)

/-- ORACLE (definition): spectral-theory/SelbergPsiForm.v : Llog. `Σ_{n≤N} Λ(n) log n`. -/
noncomputable def Llog (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n * Real.log n

/-- ORACLE (definition): spectral-theory/SelbergPsiForm.v : D. `ψ(N) log N − Llog N`. -/
noncomputable def D (N : ℕ) : ℝ := psi N * Real.log N - Llog N

/-- ORACLE: spectral-theory/SelbergPsiForm.v : Llog_rec. -/
theorem Llog_rec (N : ℕ) : Llog (N + 1) = Llog N + Λ (N + 1) * Real.log (N + 1 : ℕ) := by
  rw [Llog, Llog, sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/SelbergPsiForm.v : D_rec. -/
theorem D_rec (N : ℕ) :
    D (N + 1) = D N + psi N * (Real.log (N + 1 : ℕ) - Real.log N) := by
  rw [D, D, psi_succ, Llog_rec]; ring

/-- `D N = Σ_{n≤N} Λ(n) log(N/n)` (`SelbergRForm.E`). -/
theorem D_eq_E (N : ℕ) : D N = E N := by
  rw [D, E_eq_sub, Llog, psi, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- `0 ≤ D N ≤ Kup·N` for every `N` (including `N = 0`). -/
theorem D_bound' (N : ℕ) : 0 ≤ D N ∧ D N ≤ Kup * N := by
  rw [D_eq_E]; exact SelbergRForm.sum_vonMangoldt_log_div_le N

/-- ORACLE: spectral-theory/SelbergPsiForm.v : D_bound. `0 ≤ D N ≤ Kup·N`. -/
theorem D_bound (N : ℕ) (_hN : 1 ≤ N) : 0 ≤ D N ∧ D N ≤ Kup * N := D_bound' N

/-- ORACLE: spectral-theory/SelbergPsiForm.v : HLam2.
`Σ_{n≤N} Λ₂(n) = Llog N + Σ_{d≤N} Λ(d) ψ(⌊N/d⌋)`. -/
theorem HLam2 (N : ℕ) :
    Rls (List.range' 1 N) Lam2 = Llog N + ∑ d ∈ Icc 1 N, Λ d * psi (N / d) := by
  have h := SelbergRForm.Psiform_eq_sum_Lam2 N
  rw [← D_eq_E, Psiform, D] at h
  rw [Rls_seq]; linarith

/-- ORACLE: spectral-theory/SelbergPsiForm.v : Psiform_eq. -/
theorem Psiform_eq (N : ℕ) : Psiform N = Rls (List.range' 1 N) Lam2 + D N := by
  rw [HLam2, Psiform, D]; ring

/-- ORACLE: spectral-theory/SelbergPsiForm.v : Psiform_bound.
`|Psiform N − 2N log N| ≤ (88 + 3 Kup) N`. -/
theorem Psiform_bound (N : ℕ) (hN : 1 ≤ N) :
    |Psiform N - 2 * N * Real.log N| ≤ (88 + 3 * Kup) * N := by
  rw [Psiform_eq]
  have hL := SelbergMainTerm.lam2_sum_bound N hN
  obtain ⟨h0, h1⟩ := D_bound' N
  rw [abs_le] at hL ⊢; constructor <;> nlinarith

/-- ORACLE: spectral-theory/SelbergPsiForm.v : selberg_inequality.
**Unconditional** remainder form: `|R(N) log N + Σ_{d≤N} Λ(d) R(⌊N/d⌋)| ≤ (89 + 3 Kup) N`. -/
theorem selberg_inequality (N : ℕ) (hN : 1 ≤ N) :
    |Rform N| ≤ (88 + 3 * Kup + 1) * N :=
  selberg_R_form (88 + 3 * Kup) Psiform_bound N hN

/-- Beyond Rocq: Selberg's ψ-form (`SelbergRForm.SelbergPsiForm`) along this route. -/
theorem selberg_psi_form_rocq_route : SelbergRForm.SelbergPsiForm :=
  ⟨88 + 3 * Kup, Psiform_bound⟩

/-- Beyond Rocq: a sharper constant, from `SelbergMainTerm.lam2_sum_bound_sharp`. -/
theorem selberg_inequality_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Rform N| ≤ (54 + 4 * Real.log 2 + Kup + 1) * N := by
  refine selberg_R_form (54 + 4 * Real.log 2 + Kup) (fun M hM => ?_) N hN
  rw [Psiform_eq]
  have hL := SelbergMainTerm.lam2_sum_bound_sharp M hM
  obtain ⟨h0, h1⟩ := D_bound' M
  rw [abs_le] at hL ⊢; constructor <;> nlinarith

end TDLean.Spectral.SelbergPsiForm
