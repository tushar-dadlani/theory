/-
  TDLean.Spectral.CDirichletClass

  ORACLE: spectral-theory/CDirichletClass.v

  WHAT IS PROVED. All 8 Rocq results and the 4 definitions `inclass`, `Ares`, `CB`, `smallp`.
  The class of `n` is `inclass p m n := (n m mod p = 1)`, i.e. `n ≡ m⁻¹ (mod p)`
  (`inclass_iff`). `Ares σ k = [k+1 in class] Λ(k+1) (k+1)^{−σ}` is the class-weighted
  von Mangoldt sum. If every prime of the class is `≤ B`, then splitting `Λ` into its prime part
  (`≤ CB B = Σ_{n ≤ B+1} Λ(n)`, `smallp_bound`) and its prime-power part
  (`≤ Kpp`, `CPPowTail.ppow_tail_bound`) bounds the class sum at `σ = 1` by `CB B + Kpp`
  (`Ares_split`, `Ares_bounded`). Hence divergence of the class sum gives a prime of the class
  beyond every bound (`class_has_large_prime`). Pure bookkeeping, no analysis.

  TRANSCRIPTION. Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`);
  `Rpower (INR (S k)) (−σ)` is `((k+1 : ℕ) : ℝ) ^ (−σ)` (`CoqReals.Rpower_eq_rpow`);
  `sum_f_R0 f N` is `Σ_{k ∈ range (N+1)} f k`; `primeb` is `PrimePowerReindex.primeb`
  (`= decide (Nat.Prime ·)`). `Ares_eq_coq` is the literal Rocq `Ares`.

  BEYOND ROCQ. `inclass_iff`: for `p ≠ 1`, `inclass p m n ↔ (n : ZMod p) * m = 1`.
  `class_primes_infinite`: the honest form of the conclusion, under the hypothesis actually
  used (unboundedness at `σ = 1` only): `{q | q.Prime ∧ inclass p m q}` is infinite.

  FINDINGS. All true as stated, none vacuous. The section hypothesis `2 ≤ p` (`Hp2`) is used
  by no result (Rocq drops it). As the header says, `class_has_large_prime` only uses the
  divergence hypothesis at `σ = 1` (the `δ` and `σ ∈ [1, 1+δ]` are idle). If `gcd(m, p) ≠ 1`
  (or `p = 1`) the class has no member at all, so the divergence hypothesis is false there;
  the theorem is then true but empty.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.Ell2Primes
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.CPPowTail
import TDLean.Spectral.CPhiZetaLower
import TDLean.Spectral.CLPhi0Lower
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.CLWeightAnti
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Spectral.CDirichletClass

open Finset ArithmeticFunction
open TDLean.Spectral.CPPowTail (bpp bpp_nonneg bpp_eq_ite Kpp ppow_tail_bound)
open TDLean.Spectral.PrimePowerReindex (primeb)

/-! ## A. generic sum lemmas -/

/-- ORACLE: spectral-theory/CDirichletClass.v : sum_stab. -/
theorem sum_stab (f : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) (h : ∀ k, M < k → f k = 0) :
    ∑ k ∈ range (N + 1), f k = ∑ k ∈ range (M + 1), f k := by
  refine (sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => h k ?_).symm
  simp only [mem_range] at hk hk'; omega

/-- ORACLE: spectral-theory/CDirichletClass.v : sum_mono. -/
theorem sum_mono (f : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) (h : ∀ k, 0 ≤ f k) :
    ∑ k ∈ range (M + 1), f k ≤ ∑ k ∈ range (N + 1), f k :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => h k

/-! ## B. the class sum and its two parts -/

/-- ORACLE: spectral-theory/CDirichletClass.v : inclass. `n m ≡ 1 (mod p)`. -/
def inclass (p m n : ℕ) : Bool := (n * m) % p == 1

/-- `inclass` is membership in the residue class `m⁻¹` of `ZMod p` (for `p ≠ 1`). -/
theorem inclass_iff {p : ℕ} (hp : p ≠ 1) (m n : ℕ) :
    inclass p m n = true ↔ (n : ZMod p) * m = 1 := by
  have h1 : 1 % p = 1 := by
    rcases p with _ | _ | p
    · rfl
    · exact absurd rfl hp
    · exact Nat.mod_eq_of_lt (by omega)
  rw [inclass, beq_iff_eq, ← Nat.cast_mul,
    show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
    TDLean.NumberTheory.ZModChoiceFree.natCast_eq_natCast_iff', h1]

variable (p m : ℕ)

/-- ORACLE: spectral-theory/CDirichletClass.v : Ares.
`[k+1 in class] Λ(k+1) (k+1)^{−σ}`. -/
noncomputable def Ares (sig : ℝ) (k : ℕ) : ℝ :=
  if inclass p m (k + 1) then Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) else 0

/-- The literal Rocq `Ares` (Rocq's `Lam`, `Rpower`) is `Ares`. -/
theorem Ares_eq_coq (sig : ℝ) (k : ℕ) :
    (if inclass p m (k + 1) then VonMangoldtGlobal.Lam (k + 1) *
      CoqReals.Rpower ((k + 1 : ℕ) : ℝ) (-sig) else 0) = Ares p m sig k := by
  rw [Ares, VonMangoldtGlobal.Lam_eq_vonMangoldt, CoqReals.Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CDirichletClass.v : CB. `Σ_{k ≤ B} Λ(k+1)`. -/
noncomputable def CB (B : ℕ) : ℝ := ∑ k ∈ range (B + 1), Λ (k + 1)

/-- ORACLE: spectral-theory/CDirichletClass.v : CB_nonneg. -/
theorem CB_nonneg (B : ℕ) : 0 ≤ CB B :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- ORACLE: spectral-theory/CDirichletClass.v : smallp. The small-prime part at `σ = 1`. -/
noncomputable def smallp (B k : ℕ) : ℝ := if k + 1 ≤ B then Λ (k + 1) else 0

/-- ORACLE: spectral-theory/CDirichletClass.v : smallp_nonneg. -/
theorem smallp_nonneg (B k : ℕ) : 0 ≤ smallp B k := by
  unfold smallp; split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

/-- ORACLE: spectral-theory/CDirichletClass.v : smallp_bound. -/
theorem smallp_bound (B N : ℕ) : ∑ k ∈ range (N + 1), smallp B k ≤ CB B := by
  have hstep : ∑ k ∈ range (B + 1), smallp B k ≤ CB B :=
    sum_le_sum fun k _ => by
      unfold smallp; split_ifs
      · exact le_rfl
      · exact vonMangoldt_nonneg
  rcases le_or_gt N B with h | h
  · exact (sum_mono _ N B h (smallp_nonneg B)).trans hstep
  · rw [sum_stab _ B N h.le fun k hk => by unfold smallp; rw [if_neg (by omega)]]
    exact hstep

/-- ORACLE: spectral-theory/CDirichletClass.v : Ares_split.
If no prime `> B` is in the class, `Ares 1 k ≤ smallp B k + bpp(k+1) (k+1)^{−1}`. -/
theorem Ares_split (B k : ℕ)
    (hno : ∀ q, B < q → primeb q = true → inclass p m q = false) :
    Ares p m 1 k ≤ smallp B k + bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hR0 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by positivity
  have hR1 : ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hB0 : 0 ≤ bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := mul_nonneg (bpp_nonneg _) hR0
  have hL := (vonMangoldt_nonneg : 0 ≤ Λ (k + 1))
  unfold Ares
  split_ifs with hc
  · by_cases hpr : (k + 1).Prime
    · have hle : k + 1 ≤ B := by
        by_contra hlt
        have := hno (k + 1) (by omega) (by simpa [primeb] using hpr)
        rw [hc] at this; exact Bool.noConfusion this
      rw [smallp, if_pos hle]
      have : Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ Λ (k + 1) := mul_le_of_le_one_right hL hR1
      linarith
    · rw [bpp_eq_ite, if_neg hpr]
      linarith [smallp_nonneg B k]
  · linarith [smallp_nonneg B k]

/-- ORACLE: spectral-theory/CDirichletClass.v : Ares_bounded.
If no prime `> B` is in the class, the class sum at `σ = 1` is `≤ CB B + Kpp` for every `N`. -/
theorem Ares_bounded (B N : ℕ)
    (hno : ∀ q, B < q → primeb q = true → inclass p m q = false) :
    ∑ k ∈ range (N + 1), Ares p m 1 k ≤ CB B + Kpp := by
  refine (sum_le_sum fun k _ => Ares_split p m B k hno).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (smallp_bound B N) (ppow_tail_bound 1 N le_rfl)

/-- ORACLE: spectral-theory/CDirichletClass.v : class_has_large_prime.
**If the class sum diverges as `σ → 1⁺`, the class contains primes beyond every bound.** -/
theorem class_has_large_prime
    (hdiv : ∀ M : ℝ, ∃ (N : ℕ) (del : ℝ), 0 < del ∧ ∀ sig : ℝ, 1 ≤ sig → sig ≤ 1 + del →
      M ≤ ∑ k ∈ range (N + 1), Ares p m sig k) :
    ∀ B, ∃ q, B < q ∧ primeb q = true ∧ inclass p m q = true := by
  intro B
  by_contra hcon
  push_neg at hcon
  have hno : ∀ q, B < q → primeb q = true → inclass p m q = false := fun q hq hpq => by
    simpa using hcon q hq hpq
  obtain ⟨N, del, hdel, hM⟩ := hdiv (CB B + Kpp + 1)
  have h1 := hM 1 le_rfl (by linarith)
  have h2 := Ares_bounded p m B N hno
  linarith

/-- **Honest form.** Unboundedness of the class sum at `σ = 1` alone forces infinitely many
primes `q` with `q m ≡ 1 (mod p)`. -/
theorem class_primes_infinite
    (hdiv : ∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ k ∈ range (N + 1), Ares p m 1 k) :
    {q : ℕ | q.Prime ∧ inclass p m q = true}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  by_contra hcon
  push_neg at hcon
  have hno : ∀ q, B < q → primeb q = true → inclass p m q = false := fun q hq hpq => by
    by_contra h
    have := hcon q ⟨by simpa [primeb] using hpq, by simpa using h⟩
    omega
  obtain ⟨N, hN⟩ := hdiv (CB B + Kpp + 1)
  linarith [Ares_bounded p m B N hno]

end TDLean.Spectral.CDirichletClass
