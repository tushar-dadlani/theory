/-
  TDLean.Spectral.MertensThird

  ORACLE: spectral-theory/MertensThird.v

  WHAT IS PROVED. All five Rocq lemmas and the three definitions. With `N_k = primorial k`
  (the product of the first `k+1` primes) and `p_k = kth_prime k`:
  * `MertProd k = φ(N_k)/N_k` is positive (`phi_ge_1`, `primorial_pos`, `MertProd_pos`) and
    equals `Π_{i≤k} (1 − 1/p_i)` (`MertProd_is_product`, from
    `NicolasCriterion.reduced_residue_density`); `0 < log p_k` (`ln_kth_prime_pos`).
  * `MertensThird` (`MertProd k · log p_k → e^{−γ}`) and `Nicolas_asymptotic`
    (`(N_k/φ(N_k)) / log p_k → e^γ`) are Rocq `Definition`s of `Prop`s, stated, not asserted.

  TRANSCRIPTION. `Un_cv` is `Tendsto … atTop (𝓝 ·)`; Rocq's `ln` is `Real.log` (the argument
  `p_k ≥ 2` is positive): `MertensThird_coq_iff`, `Nicolas_asymptotic_coq_iff` check the
  literal forms (`CoqReals.Un_cv`, `CoqReals.ln`). `/ egamma` is `egamma⁻¹ = e^{−γ}`.
  `prime (Z.of_nat p)` is `p.Prime`.

  BEYOND ROCQ.
  * `MertensThird_iff_Nicolas_asymptotic`: the two targets are equivalent (the Rocq comment
    claims this without proof).
  * `MertProd_eq_prod`: `MertProd k = Π_{p ≤ p_k prime} (1 − 1/p)` (a `Finset` product over
    `(Icc 1 p_k).filter Nat.Prime`); `MertProd_is_product'` drops the hypotheses.
  * **`MertProd_log_converges`**: `∃ c > 0, MertProd k · log p_k → c` (unconditional, from
    `MertensThirdThm.mertens_third_converges` along `p_k → ∞`).
  * **`MertensThird_iff_product`**: `MertensThird ↔ (Π_{p≤N} (1 − 1/p)) · log N → e^{−γ}`
    over all `N` (the primorial subsequence loses nothing: between consecutive primes the
    product is constant and Bertrand gives `log N / log p_k → 1`), hence
    `MertensThird_iff_deep_input`: `MertensThird ↔ MertensThirdReduction.mertens_deep_input`.

  FINDINGS. All proved results true and none vacuous. `MertProd_is_product`'s hypotheses
  (distinctness and primality of `primorial_primes k`) always hold
  (`NicolasCriterion.primorial_primes_nodup/_prime`). `MertensThird` is Mertens' third theorem
  with the constant `e^{−γ}` (true); it is NOT proved, in Rocq or here: what is proved is the
  limit with an unidentified constant `c > 0`, and that `MertensThird` is exactly
  `mertens_deep_input`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Totient
import TDLean.Spectral.PrimorialSpectralTheory
import TDLean.Spectral.NicolasCriterion
import TDLean.Spectral.EulerMascheroni
import TDLean.Spectral.MertensThirdReduction
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.MertensThird

open Finset Filter Topology
open TDLean.Spectral.Totient (phi phi_eq_totient)
open TDLean.Spectral.PrimorialSpectralTheory (kth_prime kth_prime_ge_2 primorial_primes
  kth_prime_eq_nth)
open TDLean.Spectral.PrimorialSpectralTheory renaming primorial → primorialN
open TDLean.Spectral.NicolasCriterion (prodR prodR_eq_prod one_lt_INR_ge2)
open TDLean.Spectral.EulerMascheroni (egamma egamma_eq egamma_pos)

/-! ## The finite Mertens product -/

/-- ORACLE (definition): spectral-theory/MertensThird.v : MertProd. `φ(N_k)/N_k`. -/
noncomputable def MertProd (k : ℕ) : ℝ := (phi (primorialN k) : ℝ) / (primorialN k : ℝ)

/-- ORACLE: spectral-theory/MertensThird.v : phi_ge_1. -/
theorem phi_ge_1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ phi n := by
  rw [phi_eq_totient]; exact Nat.totient_pos.2 hn

/-- ORACLE: spectral-theory/MertensThird.v : primorial_pos. -/
theorem primorial_pos (k : ℕ) : 1 ≤ primorialN k := PrimorialSpectralTheory.primorial_pos k

/-- ORACLE: spectral-theory/MertensThird.v : MertProd_pos. -/
theorem MertProd_pos (k : ℕ) : 0 < MertProd k := by
  have h1 : (1 : ℝ) ≤ phi (primorialN k) := by exact_mod_cast phi_ge_1 _ (primorial_pos k)
  have h2 : (1 : ℝ) ≤ primorialN k := by exact_mod_cast primorial_pos k
  exact div_pos (by linarith) (by linarith)

/-- ORACLE: spectral-theory/MertensThird.v : MertProd_is_product.
For distinct primes, `φ(N_k)/N_k = Π_{p ∈ primorial_primes k} (1 − 1/p)`. -/
theorem MertProd_is_product (k : ℕ) (Hnd : (primorial_primes k).Nodup)
    (Hpr : ∀ p ∈ primorial_primes k, p.Prime) :
    MertProd k = prodR ((primorial_primes k).map fun p : ℕ => 1 - ((p : ℝ))⁻¹) := by
  rw [MertProd, NicolasCriterion.primorial_eq_prodl]
  exact NicolasCriterion.reduced_residue_density _ Hnd Hpr

/-- `MertProd_is_product` without hypotheses (they always hold). -/
theorem MertProd_is_product' (k : ℕ) :
    MertProd k = prodR ((primorial_primes k).map fun p : ℕ => 1 - ((p : ℝ))⁻¹) :=
  MertProd_is_product k (NicolasCriterion.primorial_primes_nodup k)
    (NicolasCriterion.primorial_primes_prime k)

/-- ORACLE: spectral-theory/MertensThird.v : ln_kth_prime_pos. -/
theorem ln_kth_prime_pos (k : ℕ) : 0 < Real.log (kth_prime k) :=
  Real.log_pos (one_lt_INR_ge2 _ (kth_prime_ge_2 k))

/-! ## The targets (stated, not proved) -/

set_option linter.dupNamespace false in
/-- ORACLE (definition): spectral-theory/MertensThird.v : MertensThird.
`Π_{p ≤ p_k} (1 − 1/p) · log p_k → e^{−γ}`. Not proved (see header). -/
def MertensThird : Prop :=
  Tendsto (fun k => MertProd k * Real.log (kth_prime k)) atTop (𝓝 egamma⁻¹)

/-- ORACLE (definition): spectral-theory/MertensThird.v : Nicolas_asymptotic.
`(N_k/φ(N_k)) / log p_k → e^γ`. Not proved (see header). -/
def Nicolas_asymptotic : Prop :=
  Tendsto (fun k => ((primorialN k : ℝ) / (phi (primorialN k) : ℝ)) / Real.log (kth_prime k))
    atTop (𝓝 egamma)

/-- The literal Rocq `MertensThird` (`Un_cv`, Rocq's `ln`). -/
def MertensThird_coq : Prop :=
  CoqReals.Un_cv (fun k => MertProd k * CoqReals.ln (kth_prime k)) egamma⁻¹

/-- The literal Rocq `Nicolas_asymptotic`. -/
def Nicolas_asymptotic_coq : Prop :=
  CoqReals.Un_cv (fun k => ((primorialN k : ℝ) / (phi (primorialN k) : ℝ))
    / CoqReals.ln (kth_prime k)) egamma

private theorem ln_kth (k : ℕ) : CoqReals.ln (kth_prime k) = Real.log (kth_prime k) :=
  CoqReals.ln_of_pos (by linarith [one_lt_INR_ge2 _ (kth_prime_ge_2 k)])

theorem MertensThird_coq_iff : MertensThird_coq ↔ MertensThird := by
  simp only [MertensThird_coq, MertensThird, CoqReals.Un_cv_iff, ln_kth]

theorem Nicolas_asymptotic_coq_iff : Nicolas_asymptotic_coq ↔ Nicolas_asymptotic := by
  simp only [Nicolas_asymptotic_coq, Nicolas_asymptotic, CoqReals.Un_cv_iff, ln_kth]

/-! ## Beyond Rocq -/

/-- The two Rocq targets are equivalent (reciprocals). -/
theorem MertensThird_iff_Nicolas_asymptotic : MertensThird ↔ Nicolas_asymptotic := by
  have key : ∀ k, ((primorialN k : ℝ) / (phi (primorialN k) : ℝ)) / Real.log (kth_prime k)
      = (MertProd k * Real.log (kth_prime k))⁻¹ := fun k => by
    rw [MertProd, mul_inv, inv_div, div_eq_mul_inv]
  simp only [MertensThird, Nicolas_asymptotic, key]
  constructor
  · intro h; simpa using h.inv₀ (inv_ne_zero egamma_pos.ne')
  · intro h; exact h.inv₀ egamma_pos.ne' |>.congr fun k => inv_inv _

/-- The finite product over the primes up to `N`. -/
noncomputable def primeProd (N : ℕ) : ℝ := ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)

private theorem nth_inj : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

/-- A prime above `p_k` is at least `p_{k+1}`. -/
private theorem nth_succ_le {k q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime k < q) :
    Nat.nth Nat.Prime (k + 1) ≤ q := by
  have hc := Nat.nth_count hq
  have : k < Nat.count Nat.Prime q := nth_inj.lt_iff_lt.1 (hc.symm ▸ h)
  calc Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        nth_inj.monotone this
    _ = q := hc

/-- **`MertProd k = Π_{p ≤ p_k prime} (1 − 1/p)`**. -/
theorem MertProd_eq_prod (k : ℕ) : MertProd k = primeProd (kth_prime k) := by
  rw [MertProd_is_product', prodR_eq_prod, primorial_primes, List.map_map, primeProd,
    kth_prime_eq_nth]
  have himg : (Icc 1 (Nat.nth Nat.Prime k)).filter Nat.Prime
      = (range (k + 1)).image (Nat.nth Nat.Prime) := by
    ext q
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨-, hqk⟩, hq⟩
      refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq⟩
      by_contra hlt
      have h1 : Nat.nth Nat.Prime k < q := by
        rw [← Nat.nth_count hq]; exact nth_inj (by omega)
      omega
    · rintro ⟨i, hi, rfl⟩
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
      exact ⟨⟨hp.one_lt.le, nth_inj.monotone (by omega)⟩, hp⟩
  rw [himg, prod_image fun a _ b _ h => nth_inj.injective h, ← List.prod_toFinset]
  · simp only [List.toFinset_range, Function.comp_def, kth_prime_eq_nth]
  · exact List.nodup_range

/-- The general subsequence comparison: along `p_k` versus along all `N`. -/
private theorem tendsto_iff_subseq (L : ℝ) :
    Tendsto (fun k => MertProd k * Real.log (kth_prime k)) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => primeProd N * Real.log N) atTop (𝓝 L) := by
  have hnth : Tendsto (Nat.nth Nat.Prime) atTop atTop := nth_inj.tendsto_atTop
  constructor
  · intro h
    -- κ N: the index of the largest prime `≤ N`
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, ∀ N, κ N = Nat.count Nat.Prime (N + 1) - 1 :=
      ⟨_, fun _ => rfl⟩
    have hcount : ∀ N, 2 ≤ N → 1 ≤ Nat.count Nat.Prime (N + 1) := fun N hN => by
      have := Nat.count_strict_mono (p := Nat.Prime) Nat.prime_two (by omega : 2 < N + 1)
      omega
    have hlo : ∀ N, 2 ≤ N → Nat.nth Nat.Prime (κ N) ≤ N := fun N hN => by
      have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := N + 1) (k := κ N)
        (by have := hcount N hN; have := hκ N; omega)
      omega
    have hhi : ∀ N, 2 ≤ N → N < Nat.nth Nat.Prime (κ N + 1) := fun N hN => by
      have h1 := Nat.le_nth_count (p := Nat.Prime) Nat.infinite_setOf_prime (N + 1)
      have h2 : κ N + 1 = Nat.count Nat.Prime (N + 1) := by
        have := hcount N hN; have := hκ N; omega
      rw [h2]; omega
    have hbert : ∀ k, Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := fun k => by
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
      obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
      exact (nth_succ_le hq h1).trans h2
    have hκtop : Tendsto κ atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime m)] with N hN
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime m
      have := Nat.count_strict_mono hp (by omega : Nat.nth Nat.Prime m < N + 1)
      rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime] at this
      have := hκ N; omega
    have hprod : ∀ N, 2 ≤ N → primeProd N = MertProd (κ N) := fun N hN => by
      rw [MertProd_eq_prod, kth_prime_eq_nth, primeProd, primeProd]
      congr 1
      ext q
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, hqN⟩, hq⟩
        refine ⟨⟨h1, ?_⟩, hq⟩
        by_contra hc
        have := nth_succ_le (k := κ N) hq (by omega)
        have := hhi N hN
        omega
      · rintro ⟨⟨h1, hq⟩, hp⟩
        exact ⟨⟨h1, hq.trans (hlo N hN)⟩, hp⟩
    -- the log ratio
    set r : ℕ → ℝ := fun N => Real.log N / Real.log (Nat.nth Nat.Prime (κ N))
    have hlogpos : ∀ N, 0 < Real.log (Nat.nth Nat.Prime (κ N)) := fun N => by
      rw [← kth_prime_eq_nth]; exact ln_kth_prime_pos _
    have hlogtop : Tendsto (fun N => Real.log (Nat.nth Nat.Prime (κ N))) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (hnth.comp hκtop))
    have hr : Tendsto r atTop (𝓝 1) := by
      have hup : Tendsto (fun N => 1 + Real.log 2 / Real.log (Nat.nth Nat.Prime (κ N)))
          atTop (𝓝 1) := by
        simpa using (hlogtop.const_div_atTop (Real.log 2)).const_add 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with N hN
        rw [le_div_iff₀ (hlogpos N), one_mul]
        have h0 : (0 : ℝ) < Nat.nth Nat.Prime (κ N) := by
          exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _).pos
        exact Real.log_le_log h0 (by exact_mod_cast hlo N hN)
      · filter_upwards [eventually_ge_atTop 2] with N hN
        rw [div_le_iff₀ (hlogpos N), add_mul, one_mul, div_mul_cancel₀ _ (hlogpos N).ne',
          ← Real.log_mul (by exact_mod_cast
            (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (κ N)).ne_zero) (by norm_num)]
        have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        refine Real.log_le_log hN0 ?_
        have h1 := hhi N hN
        have h2 := hbert (κ N)
        exact_mod_cast (by omega : N ≤ Nat.nth Nat.Prime (κ N) * 2)
    have hcomp := (h.comp hκtop).mul hr
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_apply, r, hprod N hN, kth_prime_eq_nth]
    field_simp [(hlogpos N).ne']
  · intro h
    refine (h.comp hnth).congr fun k => ?_
    simp only [Function.comp_apply, MertProd_eq_prod, kth_prime_eq_nth]

/-- **The Mertens product along the primes converges** (unconditionally):
`∃ c > 0, MertProd k · log p_k → c`. (`c = e^{−γ}` is `MertensThird`, not proved.) -/
theorem MertProd_log_converges :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k => MertProd k * Real.log (kth_prime k)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := MertensThirdThm.mertens_third_converges
  exact ⟨c, hc, (tendsto_iff_subseq c).2 h⟩

/-- **`MertensThird` is Mertens' third theorem over all `N`**:
`↔ (Π_{p≤N} (1 − 1/p)) · log N → exp (−γ)`, `γ = Real.eulerMascheroniConstant`. -/
theorem MertensThird_iff_product : MertensThird ↔
    Tendsto (fun N : ℕ => (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  rw [MertensThird, egamma_eq, ← Real.exp_neg]
  exact tendsto_iff_subseq _

/-- `MertensThird ↔ MertensThirdReduction.mertens_deep_input`. -/
theorem MertensThird_iff_deep_input :
    MertensThird ↔ MertensThirdReduction.mertens_deep_input := by
  rw [MertensThird_iff_product, MertensThirdReduction.mertens_deep_input_iff_product]

end TDLean.Spectral.MertensThird
