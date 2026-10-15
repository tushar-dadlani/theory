/-
  TDLean.Spectral.CLPhi0Lower

  ORACLE: spectral-theory/CLPhi0Lower.v

  WHAT IS PROVED. For a prime `p`, split the partial sums `PhiR σ N = Σ_{k ≤ N} Λ(k+1)(k+1)^{−σ}`
  into the part over `p ∣ k+1` (`ppart`) and the rest (`chi0part`, the principal-character
  part). The deleted part is at most `log p + Kpp` for `σ ≥ 1` (`ppart_bound`): the single term
  `n = p` is `≤ log p` (`single_bound`) and every other multiple of `p` is not prime
  (`mult_not_prime`), so its `Λ` is `bpp` and `CPPowTail.ppow_tail_bound` caps the lot by `Kpp`.
  Hence `PhiR σ N − (log p + Kpp) ≤ Σ chi0part` (`Phi0R_lower`) and, with
  `CPhiZetaLower.PhiR_unbounded`, the `χ₀` partial sums are unbounded uniformly on
  `σ ∈ [1, 1 + δ]` (`chi0part_unbounded`). All 11 Rocq results and the three definitions.

  TRANSCRIPTION. Rocq's `Lam` is `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`), `Rpower x y` is
  `x ^ y` for `x > 0`, `sum_f_R0 f N` is `Σ_{k ∈ range (N+1)} f k`, `prime (Z.of_nat p)` is
  `p.Prime`, `primeb n = false` is `¬ n.Prime` (`PrimePowerReindex.primeb`), `S k mod p =? 0`
  is `(k + 1) % p = 0`.

  BEYOND ROCQ. The statement the header means: `Σ_{p ∤ n} Λ(n) n^{−σ}` (the series of
  `−L'/L(σ, χ₀)`) converges for `σ > 1` (`summable_chi0part`) and tends to `+∞` as `σ → 1⁺`
  (`tsum_chi0part_tendsto_atTop`). `chi0part` is `Λ(n) n^{−σ}` on `Nat.Coprime n p`
  (`chi0part_eq_coprime`).

  FINDINGS. All true as stated, none vacuous. `ppart_le` holds for every `σ` (its `σ ≥ 1` is
  unused, kept as in Rocq); `split_sum` needs no primality.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPhiZetaLower
import TDLean.Spectral.CPPowTail

namespace TDLean.Spectral.CLPhi0Lower

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CPhiZetaLower (PhiR PhiR_unbounded hasSum_PhiR_term)
open TDLean.Spectral.CPPowTail (bpp bpp_nonneg bpp_eq_ite Kpp ppow_tail_bound)

/-! ## Part A — generic sum lemmas -/

/-- ORACLE: spectral-theory/CLPhi0Lower.v : sum_f_R0_plus. -/
theorem sum_f_R0_plus (f g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (f k + g k) = ∑ k ∈ range (N + 1), f k + ∑ k ∈ range (N + 1), g k :=
  sum_add_distrib

/-- ORACLE: spectral-theory/CLPhi0Lower.v : sum_zero_below. -/
theorem sum_zero_below (f : ℕ → ℝ) (N : ℕ) (H : ∀ k, k ≤ N → f k = 0) :
    ∑ k ∈ range (N + 1), f k = 0 :=
  sum_eq_zero fun k hk => H k (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- ORACLE: spectral-theory/CLPhi0Lower.v : sum_single_le. -/
theorem sum_single_le (f : ℕ → ℝ) (j : ℕ) (B : ℝ) (N : ℕ) (Hz : ∀ k, k ≠ j → f k = 0)
    (Hb : ∀ k, f k ≤ B) (HB : 0 ≤ B) : ∑ k ∈ range (N + 1), f k ≤ B := by
  by_cases hj : j ∈ range (N + 1)
  · rw [sum_eq_single_of_mem j hj fun k _ hk => Hz k hk]; exact Hb j
  · rw [sum_eq_zero fun k hk => Hz k fun h => hj (h ▸ hk)]; exact HB

/-! ## Part B — the split -/

variable {p : ℕ}

/-- ORACLE: spectral-theory/CLPhi0Lower.v : Hp2. -/
theorem Hp2 (hp : p.Prime) : 2 ≤ p := hp.two_le

variable (p)

/-- ORACLE: spectral-theory/CLPhi0Lower.v : ppart. The terms with `p ∣ k + 1`. -/
noncomputable def ppart (sig : ℝ) (k : ℕ) : ℝ :=
  if (k + 1) % p = 0 then Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) else 0

/-- ORACLE: spectral-theory/CLPhi0Lower.v : chi0part. The terms with `p ∤ k + 1`. -/
noncomputable def chi0part (sig : ℝ) (k : ℕ) : ℝ :=
  if (k + 1) % p = 0 then 0 else Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig)

/-- ORACLE: spectral-theory/CLPhi0Lower.v : single. The term `k + 1 = p`. -/
noncomputable def single (sig : ℝ) (k : ℕ) : ℝ :=
  if k + 1 = p then Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) else 0

/-- The literal Rocq `chi0part` (Rocq's `Lam`, `Rpower`) is `chi0part`. -/
theorem chi0part_eq_coq (sig : ℝ) (k : ℕ) :
    (if (k + 1) % p = 0 then 0
      else VonMangoldtGlobal.Lam (k + 1) * CoqReals.Rpower ((k + 1 : ℕ) : ℝ) (-sig))
      = chi0part p sig k := by
  rw [chi0part, VonMangoldtGlobal.Lam_eq_vonMangoldt, CoqReals.Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CLPhi0Lower.v : split_sum. -/
theorem split_sum (sig : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), ppart p sig k + ∑ k ∈ range (N + 1), chi0part p sig k = PhiR sig N := by
  rw [← sum_add_distrib, PhiR]
  refine sum_congr rfl fun k _ => ?_
  unfold ppart chi0part; split_ifs <;> ring

variable {p}

/-- ORACLE: spectral-theory/CLPhi0Lower.v : mult_not_prime.
A multiple of `p` other than `p` is not prime (Rocq: `primeb (S n) = false`). -/
theorem mult_not_prime (hp : p.Prime) (n : ℕ) (hmod : (n + 1) % p = 0) (hne : n + 1 ≠ p) :
    PrimePowerReindex.primeb (n + 1) = false := by
  rw [PrimePowerReindex.primeb, decide_eq_false_iff_not]
  intro hpr
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hpr).1 (Nat.dvd_of_mod_eq_zero hmod)).symm

/-- ORACLE: spectral-theory/CLPhi0Lower.v : ppart_le. -/
theorem ppart_le (hp : p.Prime) (sig : ℝ) (k : ℕ) (_hs : 1 ≤ sig) :
    ppart p sig k ≤ single p sig k + bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) := by
  have hR : 0 < ((k + 1 : ℕ) : ℝ) ^ (-sig) := by positivity
  have hB := bpp_nonneg (k + 1)
  have hL : 0 ≤ Λ (k + 1) := vonMangoldt_nonneg
  unfold ppart single
  split_ifs with h1 h2 h2
  · nlinarith
  · have hnp : ¬ (k + 1).Prime := by
      have := mult_not_prime hp k h1 h2
      rwa [PrimePowerReindex.primeb, decide_eq_false_iff_not] at this
    rw [bpp_eq_ite, if_neg hnp]; linarith
  · rw [h2, Nat.mod_self] at h1; exact absurd rfl h1
  · rw [zero_add]; positivity

/-- ORACLE: spectral-theory/CLPhi0Lower.v : single_bound. -/
theorem single_bound (hp : p.Prime) (sig : ℝ) (N : ℕ) (hs : 1 ≤ sig) :
    ∑ k ∈ range (N + 1), single p sig k ≤ Real.log p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hln : 0 ≤ Real.log p := Real.log_nonneg hp1
  refine sum_single_le _ (p - 1) _ N (fun k hk => ?_) (fun k => ?_) hln
  · rw [single, if_neg]; have := hp.two_le; omega
  · unfold single
    split_ifs with h
    · rw [h, vonMangoldt_apply_prime hp]
      have h1 : (p : ℝ) ^ (-sig) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      have h0 : 0 ≤ (p : ℝ) ^ (-sig) := by positivity
      nlinarith
    · exact hln

/-- ORACLE: spectral-theory/CLPhi0Lower.v : ppart_bound. -/
theorem ppart_bound (hp : p.Prime) (sig : ℝ) (N : ℕ) (hs : 1 ≤ sig) :
    ∑ k ∈ range (N + 1), ppart p sig k ≤ Real.log p + Kpp := by
  refine (sum_le_sum fun k _ => ppart_le hp sig k hs).trans ?_
  rw [sum_add_distrib]
  linarith [single_bound hp sig N hs, ppow_tail_bound sig N hs]

/-- ORACLE: spectral-theory/CLPhi0Lower.v : Phi0R_lower. **The lower bound.** -/
theorem Phi0R_lower (hp : p.Prime) (sig : ℝ) (N : ℕ) (hs : 1 ≤ sig) :
    PhiR sig N - (Real.log p + Kpp) ≤ ∑ k ∈ range (N + 1), chi0part p sig k := by
  linarith [split_sum p sig N, ppart_bound hp sig N hs]

/-- ORACLE: spectral-theory/CLPhi0Lower.v : chi0part_unbounded. -/
theorem chi0part_unbounded (hp : p.Prime) (M : ℝ) :
    ∃ (N : ℕ) (del : ℝ), 0 < del ∧
      ∀ sig, 1 ≤ sig → sig ≤ 1 + del → M ≤ ∑ k ∈ range (N + 1), chi0part p sig k := by
  obtain ⟨N, del, hdel, HP⟩ := PhiR_unbounded (M + (Real.log p + Kpp))
  exact ⟨N, del, hdel, fun sig h1 h2 => by linarith [HP sig h1 h2, Phi0R_lower hp sig N h1]⟩

/-! ## Beyond Rocq: the principal-character series diverges as `σ → 1⁺` -/

/-- `chi0part` is `Λ(n) n^{−σ}` restricted to `n = k + 1` coprime to `p`. -/
theorem chi0part_eq_coprime (hp : p.Prime) (sig : ℝ) (k : ℕ) :
    chi0part p sig k =
      if Nat.Coprime (k + 1) p then Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) else 0 := by
  have e : (k + 1) % p = 0 ↔ ¬ Nat.Coprime (k + 1) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, not_not, Nat.dvd_iff_mod_eq_zero]
  unfold chi0part
  by_cases h : (k + 1) % p = 0
  · rw [if_pos h, if_neg (e.1 h)]
  · rw [if_neg h, if_pos (not_not.1 (mt e.2 h))]

theorem chi0part_nonneg (sig : ℝ) (k : ℕ) : 0 ≤ chi0part p sig k := by
  unfold chi0part; split_ifs
  · exact le_rfl
  · exact mul_nonneg vonMangoldt_nonneg (by positivity)

/-- For `σ > 1` the principal-character series `Σ_{p ∤ n} Λ(n) n^{−σ}` converges. -/
theorem summable_chi0part (sig : ℝ) (hs : 1 < sig) : Summable (chi0part p sig) := by
  refine (hasSum_PhiR_term sig hs).summable.of_nonneg_of_le (chi0part_nonneg sig) fun k => ?_
  unfold chi0part; split_ifs
  · exact mul_nonneg vonMangoldt_nonneg (by positivity)
  · exact le_rfl

/-- **`Σ_{p ∤ n} Λ(n) n^{−σ} → +∞` as `σ → 1⁺`.** -/
theorem tsum_chi0part_tendsto_atTop (hp : p.Prime) :
    Tendsto (fun sig : ℝ => ∑' k, chi0part p sig k) (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, del, hdel, hM⟩ := chi0part_unbounded hp M
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + del by linarith)] with sig hsig
  exact (hM sig hsig.1.le hsig.2.le).trans
    ((summable_chi0part sig hsig.1).sum_le_tsum _ fun k _ => chi0part_nonneg sig k)

end TDLean.Spectral.CLPhi0Lower
