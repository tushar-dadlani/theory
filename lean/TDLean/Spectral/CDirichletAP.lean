/-
  TDLean.Spectral.CDirichletAP

  ORACLE: spectral-theory/CDirichletAP.v

  WHAT THE ROCQ FILE PROVES. Dirichlet's theorem for a PRIME modulus `p`, with a primitive root
  `g` (`1 ≤ g ≤ p − 1`, `ord p g = p − 1`) and `p ∤ m` as section hypotheses:
  * `pchi0_bridge`: at real `σ` the `k`-th term of `Phi(σ, χ₀)` is the real `chi0part p σ k`;
  * `chi0part_nonneg`, `chi0part_le_Phi` (partial sums of `chi0part` are `≤ Re Phi(σ, χ₀)`);
  * `Ares_anti`: each class term `Λ(n) n^{−σ}` decreases in `σ`;
  * `class_sum_diverges`: for every `M` there are `N`, `δ > 0` with
    `M ≤ Σ_{k ≤ N} Ares p m σ k` for all `σ ∈ [1, 1 + δ]`;
  * `dirichlet_arithmetic_progression`: for every `B` a prime `q > B` with `q m ≡ 1 (mod p)`.
  All 7 Rocq results are ported with their names.

  TRANSCRIPTION. `sum_f_R0 f N` is `Σ_{k ∈ range (N+1)} f k`; `SC σ = CClassPartial.sc σ`
  `= (σ : ℂ)`; `Phichi` takes no proof argument (the hypothesis `1 < Re (sc σ)` is explicit);
  `primeb` is `PrimePowerReindex.primeb`; `Hm : m mod p ≠ 0` is kept literally.

  PROOF. `class_sum_diverges` is not proved along Rocq's route (`class_lower` +
  `chi0part_unbounded` + `Phi_bounded_uniform`) but from the divergence already in the
  repository, `CClassLimit.Cinf_tendsto_atTop` (`Cinf σ → +∞` as `σ → 1⁺`), then `class_cv`
  at one `σ₀ > 1` and `Ares_anti` down to `σ ∈ [1, σ₀]` (exactly Rocq's final move).

  BEYOND ROCQ. `dirichlet_ap_noroot` drops the primitive-root hypotheses
  (`PrimitiveRoot.units_cyclic`); `dirichlet_ap_infinite`: `{q | q.Prime ∧ q m ≡ 1 (p)}` is
  infinite, in `ZMod p` form `(q : ZMod p) = m⁻¹`; `dirichlet_ap_modEq` restates
  `CClassPartial.primes_modEq_infinite` (`p ∤ a ⇒ {q prime, q ≡ a [MOD p]}` infinite), the
  capstone this file's statement is equivalent to; `class_sum_diverges_and_tendsto`: the
  `class_sum_diverges_and_tendsto`: the `tsum` divergence and the Rocq form, no `g` needed.

  FINDINGS. All true as stated, none vacuous (for `p ∤ m` the class `m⁻¹` is a genuine unit
  class). The title "Dirichlet's theorem on arithmetic progressions" claims more than the file
  proves: the modulus is a PRIME `p` only; composite moduli are not proved here or anywhere in
  the repository. The primitive-root hypotheses `g`, `Hg`, `Hord` are superfluous (every prime
  has one). In `Ares_anti` the hypothesis `1 ≤ σ₁` is not needed (`n ≥ 1` suffices).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CClassLimit

namespace TDLean.Spectral.CDirichletAP

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CVonMangoldtChi (pchi Phichi)
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.CClassPartial (sc)
open TDLean.Spectral.CDirichletClass (Ares inclass)
open TDLean.Spectral.CLPhi0Lower (chi0part)
open TDLean.Spectral.PrimePowerReindex (primeb)

/-! ## A. the principal part -/

/-- ORACLE: spectral-theory/CDirichletAP.v : Hp2'. -/
theorem Hp2' {p : ℕ} (Hp : p.Prime) : 2 ≤ p := Hp.two_le

/-- ORACLE: spectral-theory/CDirichletAP.v : pchi0_bridge.
At real `σ`, the `k`-th term of `Phi(σ, χ₀)` is the real `chi0part p σ k`. -/
theorem pchi0_bridge (p g : ℕ) (sig : ℝ) (k : ℕ) :
    pchi p g 0 (sc sig) k = (chi0part p sig k : ℂ) := by
  rw [CLPrincipalLogDeriv.pchi0_val, chi0part, sc, CPhiZetaLower.pterm_ofReal]
  split_ifs <;> simp

/-- ORACLE: spectral-theory/CDirichletAP.v : chi0part_nonneg. -/
theorem chi0part_nonneg (p : ℕ) (sig : ℝ) (k : ℕ) : 0 ≤ chi0part p sig k :=
  CLPhi0Lower.chi0part_nonneg sig k

/-- ORACLE: spectral-theory/CDirichletAP.v : chi0part_le_Phi.
For `σ > 1`: `Σ_{k ≤ N} chi0part p σ k ≤ Re Phi(σ, χ₀)`. -/
theorem chi0part_le_Phi (p g : ℕ) (sig : ℝ) (Hs : 1 < (sc sig).re) (N : ℕ) :
    ∑ k ∈ range (N + 1), chi0part p sig k ≤ (Phichi p g 0 (sc sig)).re := by
  have hs : 1 < sig := by simpa [sc] using Hs
  rw [CClassPartial.Phichi_zero_ofReal, Complex.ofReal_re]
  exact (CLPhi0Lower.summable_chi0part sig hs).sum_le_tsum _
    fun k _ => CLPhi0Lower.chi0part_nonneg sig k

/-! ## B. the class terms decrease in `σ` -/

/-- ORACLE: spectral-theory/CDirichletAP.v : Ares_anti.
`σ₁ ≤ σ₂ ⇒ Ares p m σ₂ k ≤ Ares p m σ₁ k` (the Rocq hypothesis `1 ≤ σ₁` is kept, unused). -/
theorem Ares_anti (p m : ℕ) (sig1 sig2 : ℝ) (k : ℕ) (_Hs1 : 1 ≤ sig1) (Hs12 : sig1 ≤ sig2) :
    Ares p m sig2 k ≤ Ares p m sig1 k := by
  unfold Ares
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
  · exact le_rfl

/-! ## C. the divergence and Dirichlet's theorem (prime modulus) -/

section AP

variable {p g m : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (Hm : m % p ≠ 0)

include Hp Hg Hord Hm in
/-- ORACLE: spectral-theory/CDirichletAP.v : class_sum_diverges.
For every `M` there are `N` and `δ > 0` with `M ≤ Σ_{k ≤ N} Ares p m σ k` for all
`σ ∈ [1, 1 + δ]`. -/
theorem class_sum_diverges (M : ℝ) : ∃ (N : ℕ) (del : ℝ), 0 < del ∧
    ∀ sig : ℝ, 1 ≤ sig → sig ≤ 1 + del → M ≤ ∑ k ∈ range (N + 1), Ares p m sig k := by
  have hm : ¬ p ∣ m := fun h => Hm (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨sig0, hge, hs⟩ := ((CClassLimit.Cinf_tendsto_atTop Hp Hg Hord hm).eventually
    (eventually_ge_atTop (M + 1))).and self_mem_nhdsWithin |>.exists
  have hs0 : 1 < sig0 := hs
  have hcv := CClassLimit.class_cv (m := m) Hp Hg Hord sig0 (by simpa [sc] using hs0)
  obtain ⟨N, hN⟩ := (hcv.eventually (eventually_gt_nhds (show M < _ by linarith))).exists
  refine ⟨N, sig0 - 1, by linarith, fun sig h1 h2 => hN.le.trans ?_⟩
  exact sum_le_sum fun k _ => Ares_anti p m sig sig0 k h1 (by linarith)

include Hp Hg Hord Hm in
/-- ORACLE: spectral-theory/CDirichletAP.v : dirichlet_arithmetic_progression.
**Dirichlet's theorem for a prime modulus `p`**: for `p ∤ m` and every `B` there is a prime
`q > B` with `q m ≡ 1 (mod p)`. Prime moduli only. -/
theorem dirichlet_arithmetic_progression (B : ℕ) :
    ∃ q, B < q ∧ primeb q = true ∧ (q * m) % p = 1 := by
  obtain ⟨q, h1, h2, h3⟩ := CDirichletClass.class_has_large_prime p m
    (class_sum_diverges Hp Hg Hord Hm) B
  exact ⟨q, h1, h2, by simpa [inclass] using h3⟩

end AP

/-! ## D. Beyond Rocq -/

/-- `dirichlet_arithmetic_progression` with no primitive-root hypothesis. -/
theorem dirichlet_ap_noroot {p m : ℕ} (Hp : p.Prime) (Hm : m % p ≠ 0) (B : ℕ) :
    ∃ q, B < q ∧ q.Prime ∧ (q * m) % p = 1 := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p Hp
  obtain ⟨q, h1, h2, h3⟩ := dirichlet_arithmetic_progression Hp hg hord Hm B
  exact ⟨q, h1, by simpa [primeb] using h2, h3⟩

/-- **Infinitely many primes in the class `m⁻¹` of `ZMod p`** (`p` prime, `p ∤ m`). -/
theorem dirichlet_ap_infinite {p m : ℕ} (Hp : p.Prime) (Hm : m % p ≠ 0) :
    {q : ℕ | q.Prime ∧ (q : ZMod p) = (m : ZMod p)⁻¹}.Infinite := by
  haveI := Fact.mk Hp
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨q, h1, h2, h3⟩ := dirichlet_ap_noroot Hp Hm B
  have hc := (CDirichletClass.inclass_iff Hp.one_lt.ne' m q).1 (by simp [inclass, h3])
  exact ⟨q, ⟨h2, eq_inv_of_mul_eq_one_left hc⟩, h1⟩

/-- The capstone this file is equivalent to: `CClassPartial.primes_modEq_infinite`, Dirichlet's
theorem for a prime modulus `p`: `p ∤ a ⇒ {q | q.Prime ∧ q ≡ a [MOD p]}` is infinite. -/
theorem dirichlet_ap_modEq {p : ℕ} (Hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) :
    {q : ℕ | q.Prime ∧ q ≡ a [MOD p]}.Infinite :=
  CClassPartial.primes_modEq_infinite Hp a ha

/-- Both forms of the divergence, primitive-root free: `Σ' Ares p m σ → +∞` as `σ → 1⁺`
(`CClassPartial.class_sum_tendsto_atTop`) and the Rocq uniform form `class_sum_diverges`. -/
theorem class_sum_diverges_and_tendsto {p m : ℕ} (Hp : p.Prime) (Hm : m % p ≠ 0) :
    Tendsto (fun sig : ℝ => ∑' k, Ares p m sig k) (𝓝[>] 1) atTop ∧
    ∀ M : ℝ, ∃ (N : ℕ) (del : ℝ), 0 < del ∧
      ∀ sig : ℝ, 1 ≤ sig → sig ≤ 1 + del → M ≤ ∑ k ∈ range (N + 1), Ares p m sig k := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p Hp
  exact ⟨CClassPartial.class_sum_tendsto_atTop Hp m (fun h => Hm (Nat.mod_eq_zero_of_dvd h)),
    class_sum_diverges Hp hg hord Hm⟩

end TDLean.Spectral.CDirichletAP
