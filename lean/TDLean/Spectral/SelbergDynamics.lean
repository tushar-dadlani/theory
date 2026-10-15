/-
  TDLean.Spectral.SelbergDynamics

  ORACLE: spectral-theory/SelbergDynamics.v

  WHAT IS PROVED. All thirteen Rocq results. With `R(n) = ψ(n) − n` (`SelbergEndgame.Rem`) and
  `Vsig n = R(n)/n` (`SelbergAverageSigned.Vsig`):
  * dynamics: `Rem_step` (`R(N+1) = R(N) + Λ(N+1) − 1`), `Rem_gap`, `Rem_drift_lb`
    (`R` falls by at most `M − N` on `[N, M]`), `Rem_drift_eq`, `Rem_no_big_drop`;
  * plateaus: `plateau_pos`, `plateau_neg` (an excursion `Vsig y ≥ b` persists as
    `Vsig t ≥ b'` while `t(1+b') ≤ y(1+b)`, and symmetrically), from `ψ` monotone;
  * band occupancy: `crossing_band_d`, `crossing_band` (a downward crossing of level `L`
    visits `[L − 1, L)`), `band_witnesses` (`n` distinct visits of `[A, A+n)`),
    `sum_inv_ge`, `band_logmeasure` (`Σ 1/k ≥ n/M` over them), and
    **`sigma_crossing_dip`**: a crossing `R(N₁) ≥ cN₁ → R(N₂) < −cN₁` yields `n ≤ 2cN₁`
    distinct `k ∈ (N₁, N₂]` with `|Vsig k| < c` and `Σ 1/k ≥ n/N₂`.
  Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`); `NoDup`, `In`,
  `length`, `Rls` are `List.Nodup`, `∈`, `List.length`, `RealMobius.Rls`.

  BEYOND ROCQ.
  * `Rem_step_PNT`: the step for `TDLean.PNT.psi` at integers.
  * `Vsig_tendsto_zero`, `eventually_no_excursion`: by the repository's prime number theorem
    (`SelbergEndgame.Rem_div_tendsto_zero`) `Vsig → 0`, so for each `c > 0` only finitely
    many `N₁` satisfy the hypothesis `cN₁ ≤ R(N₁)` of `sigma_crossing_dip`.

  FINDINGS. All true as stated, none vacuous. The header calls the `α = 0` self-improvement
  "the one genuine gap": in this repository PNT is proved independently (Newman's route), so
  the gap concerns only the elementary Erdős–Selberg route. The "positive log-measure" of
  `sigma_crossing_dip` is `n/N₂ ≤ 2cN₁/N₂`, positive but not bounded below unless `N₂/N₁`
  is. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergAverageSigned

namespace TDLean.Spectral.SelbergDynamics

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevBound (psi_succ psi_mono)
open TDLean.Spectral.SelbergEndgame (Rem Rem_eq_PNT)
open TDLean.Spectral.SelbergAverageSigned (Vsig)

/-! ## 1. The exact discrete dynamics of `R = ψ − id` -/

/-- ORACLE: spectral-theory/SelbergDynamics.v : Rem_step. `R(N+1) = R(N) + Λ(N+1) − 1`. -/
theorem Rem_step (N : ℕ) : Rem (N + 1) = Rem N + Λ (N + 1) - 1 := by
  rw [Rem, Rem, psi_succ]; push_cast; ring

/-- ORACLE: spectral-theory/SelbergDynamics.v : Rem_gap. -/
theorem Rem_gap (N M : ℕ) : Rem M - Rem N = (psi M - psi N) - ((M : ℝ) - N) := by
  rw [Rem, Rem]; ring

/-- ORACLE: spectral-theory/SelbergDynamics.v : Rem_drift_lb. `R(N) − (M − N) ≤ R(M)`. -/
theorem Rem_drift_lb (N M : ℕ) (h : N ≤ M) : Rem N - ((M : ℝ) - N) ≤ Rem M := by
  have := psi_mono N M h; have := Rem_gap N M; linarith

/-- ORACLE: spectral-theory/SelbergDynamics.v : Rem_drift_eq.
If `ψ(M) = ψ(N)` then `R(M) = R(N) − (M − N)`. -/
theorem Rem_drift_eq (N M : ℕ) (h : psi M = psi N) : Rem M = Rem N - ((M : ℝ) - N) := by
  have := Rem_gap N M; linarith

/-! ## 2. Plateaus -/

/-- ORACLE: spectral-theory/SelbergDynamics.v : plateau_pos.
`b ≤ Vsig y`, `y ≤ t`, `t(1+b') ≤ y(1+b)` imply `b' ≤ Vsig t` (`y ≥ 1`). -/
theorem plateau_pos (y t : ℕ) (b b' : ℝ) (hy : 1 ≤ y) (hyt : y ≤ t) (hb : b ≤ Vsig y)
    (hc : (t : ℝ) * (1 + b') ≤ y * (1 + b)) : b' ≤ Vsig t := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hpsiy : (1 + b) * y ≤ psi y := by
    rw [Vsig, Rem, le_div_iff₀ hy0] at hb; linarith
  have hm := psi_mono y t hyt
  rw [Vsig, Rem, le_div_iff₀ ht0]
  nlinarith

/-- ORACLE: spectral-theory/SelbergDynamics.v : plateau_neg.
`Vsig y ≤ b`, `t ≤ y`, `y(1+b) ≤ t(1+b')` imply `Vsig t ≤ b'` (`t ≥ 1`). -/
theorem plateau_neg (y t : ℕ) (b b' : ℝ) (ht : 1 ≤ t) (hty : t ≤ y) (hb : Vsig y ≤ b)
    (hc : (y : ℝ) * (1 + b) ≤ t * (1 + b')) : Vsig t ≤ b' := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hpsiy : psi y ≤ (1 + b) * y := by
    rw [Vsig, Rem, div_le_iff₀ hy0] at hb; linarith
  have hm := psi_mono t y hty
  rw [Vsig, Rem, div_le_iff₀ ht0]
  nlinarith

/-! ## 3. Band occupancy -/

/-- ORACLE: spectral-theory/SelbergDynamics.v : Rem_no_big_drop. `R(N) − 1 ≤ R(N+1)`. -/
theorem Rem_no_big_drop (N : ℕ) : Rem N - 1 ≤ Rem (N + 1) := by
  have := Rem_step N; have : 0 ≤ Λ (N + 1) := vonMangoldt_nonneg; linarith

/-- ORACLE: spectral-theory/SelbergDynamics.v : crossing_band_d. -/
theorem crossing_band_d (d N : ℕ) (L : ℝ) (h0 : Rem N ≥ L) (hd : Rem (N + d) < L) :
    ∃ k, (N < k ∧ k ≤ N + d) ∧ L - 1 ≤ Rem k ∧ Rem k < L := by
  induction d generalizing N with
  | zero => simp at hd; linarith
  | succ d ih =>
    by_cases hge : L ≤ Rem (N + 1)
    · obtain ⟨k, hk, hk1, hk2⟩ := ih (N + 1) hge (by rwa [show N + 1 + d = N + (d + 1) by omega])
      exact ⟨k, by omega, hk1, hk2⟩
    · have := Rem_no_big_drop N
      exact ⟨N + 1, by omega, by linarith, by linarith⟩

/-- ORACLE: spectral-theory/SelbergDynamics.v : crossing_band.
If `N ≤ M`, `R(N) ≥ L > R(M)`, some `k ∈ (N, M]` has `R(k) ∈ [L − 1, L)`. -/
theorem crossing_band (N M : ℕ) (L : ℝ) (hNM : N ≤ M) (h0 : Rem N ≥ L) (hM : Rem M < L) :
    ∃ k, (N < k ∧ k ≤ M) ∧ L - 1 ≤ Rem k ∧ Rem k < L := by
  obtain ⟨k, hk, hr⟩ := crossing_band_d (M - N) N L h0 (by rwa [Nat.add_sub_cancel' hNM])
  exact ⟨k, by omega, hr⟩

/-! ## 4. Count to log-measure -/

/-- ORACLE: spectral-theory/SelbergDynamics.v : band_witnesses.
`n` distinct indices in `(N, M]` with `R` in `[A, A+n)`. -/
theorem band_witnesses (n N M : ℕ) (A : ℝ) (hNM : N ≤ M) (hN : Rem N ≥ A + n)
    (hM : Rem M < A) :
    ∃ l : List ℕ, l.Nodup ∧ l.length = n ∧
      ∀ k ∈ l, (N < k ∧ k ≤ M) ∧ A ≤ Rem k ∧ Rem k < A + n := by
  induction n with
  | zero => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | succ n ih =>
    push_cast at hN
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨k0, hk0, hk0a, hk0b⟩ := crossing_band N M (A + n + 1) hNM (by linarith) (by linarith)
    obtain ⟨l0, hnd, hlen, hp⟩ := ih (by linarith)
    refine ⟨k0 :: l0, List.nodup_cons.2 ⟨fun hin => ?_, hnd⟩, by simp [hlen], ?_⟩
    · have := (hp k0 hin).2.2; linarith
    · intro k hk
      push_cast
      rcases List.mem_cons.1 hk with rfl | hin
      · exact ⟨hk0, by linarith, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := hp k hin
        exact ⟨h1, h2, by linarith⟩

/-- ORACLE: spectral-theory/SelbergDynamics.v : sum_inv_ge.
Indices in `[1, M]`: `Σ_{k∈l} 1/k ≥ |l|/M`. -/
theorem sum_inv_ge (l : List ℕ) (M : ℕ) (hl : ∀ k ∈ l, 1 ≤ k ∧ k ≤ M) :
    Rls l (fun k => ((k : ℝ))⁻¹) ≥ (l.length : ℝ) * ((M : ℝ))⁻¹ := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih =>
    have ha := hl a (by simp)
    have haP : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hinv : ((M : ℝ))⁻¹ ≤ ((a : ℝ))⁻¹ :=
      inv_anti₀ haP (by exact_mod_cast ha.2)
    have hIH := ih fun k hk => hl k (by simp [hk])
    rw [Rls_cons, List.length_cons]
    push_cast
    linarith

/-- ORACLE: spectral-theory/SelbergDynamics.v : band_logmeasure.
A crossing of `[A, A+n)` over `(N, M]` (`N ≥ 1`) visits it on a set with `Σ 1/k ≥ n/M`. -/
theorem band_logmeasure (n N M : ℕ) (A : ℝ) (hN1 : 1 ≤ N) (hNM : N ≤ M)
    (hN : Rem N ≥ A + n) (hM : Rem M < A) :
    ∃ l : List ℕ, l.Nodup ∧
      (∀ k ∈ l, (N < k ∧ k ≤ M) ∧ A ≤ Rem k ∧ Rem k < A + n) ∧
      Rls l (fun k => ((k : ℝ))⁻¹) ≥ (n : ℝ) / M := by
  obtain ⟨l, hnd, hlen, hp⟩ := band_witnesses n N M A hNM hN hM
  refine ⟨l, hnd, hp, ?_⟩
  have hs := sum_inv_ge l M fun k hk => by have := (hp k hk).1; omega
  rwa [hlen, ← div_eq_mul_inv] at hs

/-! ## 5. Per-crossing dip -/

/-- ORACLE: spectral-theory/SelbergDynamics.v : sigma_crossing_dip.
If `cN₁ ≤ R(N₁)`, `R(N₂) < −cN₁`, `n ≤ 2cN₁`: `n` distinct `k ∈ (N₁, N₂]` with
`|Vsig k| < c` and `Σ 1/k ≥ n/N₂`. -/
theorem sigma_crossing_dip (N1 N2 n : ℕ) (c : ℝ) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hc : 0 < c)
    (hr1 : c * N1 ≤ Rem N1) (hr2 : Rem N2 < -(c * N1)) (hn : (n : ℝ) ≤ 2 * (c * N1)) :
    ∃ l : List ℕ, l.Nodup ∧
      (∀ k ∈ l, (N1 < k ∧ k ≤ N2) ∧ |Vsig k| < c) ∧
      Rls l (fun k => ((k : ℝ))⁻¹) ≥ (n : ℝ) / N2 := by
  obtain ⟨l, hnd, hp, hs⟩ :=
    band_logmeasure n N1 N2 (-(c * N1)) hN1 hN12 (by linarith) hr2
  refine ⟨l, hnd, fun k hk => ?_, hs⟩
  obtain ⟨hkr, hka, hkb⟩ := hp k hk
  refine ⟨hkr, ?_⟩
  have hkP : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkN : (N1 : ℝ) < k := by exact_mod_cast hkr.1
  have hremk : |Rem k| ≤ c * N1 := abs_le.2 ⟨hka, by linarith⟩
  rw [Vsig, abs_div, Nat.abs_cast, div_lt_iff₀ hkP]
  calc |Rem k| ≤ c * N1 := hremk
    _ < c * k := mul_lt_mul_of_pos_left hkN hc

/-! ## Beyond Rocq -/

/-- `Rem_step` for `TDLean.PNT.psi`: `ψ(N+1) − (N+1) = ψ(N) − N + Λ(N+1) − 1`. -/
theorem Rem_step_PNT (N : ℕ) :
    TDLean.PNT.psi ((N + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)
      = TDLean.PNT.psi (N : ℝ) - N + Λ (N + 1) - 1 := by
  rw [← Rem_eq_PNT, ← Rem_eq_PNT, Rem_step]

/-- `Vsig N → 0` (the repository's prime number theorem). -/
theorem Vsig_tendsto_zero : Tendsto Vsig atTop (𝓝 0) :=
  SelbergEndgame.Rem_div_tendsto_zero

/-- For each `c > 0`, eventually `|R(N)| < cN`: the excursions feeding `sigma_crossing_dip`
(`cN₁ ≤ R(N₁)`) occur for only finitely many `N₁`. -/
theorem eventually_no_excursion (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, |Rem N| < c * N := by
  have h := (Metric.tendsto_nhds.1 Vsig_tendsto_zero) c hc
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN0
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [Real.dist_eq, sub_zero, Vsig, abs_div, Nat.abs_cast, div_lt_iff₀ hN0'] at hN
  exact hN

end TDLean.Spectral.SelbergDynamics
