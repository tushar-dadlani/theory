/-
  TDLean.Spectral.CZetaMod3

  ORACLE: spectral-theory/CZetaMod3.v

  WHAT IS PROVED. All fifteen Rocq results and the two definitions. With `ω = om = e^{2πi/3}`
  (`COmega`), `cterm s k = (k+1)^{-s}` (`CDirichlet`), the twisted term
  `ztw s a r k = ω^{a(k+1+2r)} (k+1)^{-s}` and the residue-restricted term
  `zres s r k = [k+1 ≡ r (mod 3)] (k+1)^{-s}`:
  * `‖1‖ = 1`, `‖ω‖ = 1`, `‖ω^m‖ = 1` (`Cmod_C1'`, `Cmod_om`, `Cmod_om_pow`), so
    `‖ztw‖ = ‖cterm‖`, `‖zres‖ ≤ ‖cterm‖` (`Cmod_ztw`, `Cmod_zres`) and both series converge on
    `Re s > 1` (`ztw_cv`, `zres_cv`);
  * the index shift `[k+1 ≡ r] = [k ≡ r+2]`, `ω^{a(k+2(r+2))} = ω^{a(k+1+2r)}` (`eq3_S`,
    `om_idx_S`);
  * the finite split `3 Σ_{k<N} zres = Σ_{a<3} Σ_{k<N} ztw a` (`zeta_split_finite`, from wave
    15's `COmegaOrth.residue_split`, as in Rocq), its partial-sum form (`split_pointwise`, with
    `Csum_3`, `Cpsum_Csum`, `CUn_cv_scal3`), and the split of the convergent series,
    `3 Σ zres = Σ ztw 0 + Σ ztw 1 + Σ ztw 2` for `Re s > 1` (`zeta_mod3_split`).

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` the norm, `Cpow`/`Csum` are `^`/`∑ range`
  (`RootsOfUnity.Cpow_eq`, `Csum_eq`), `RtoC (INR 3)` is `3`, `Cpsum`/`Cseries_cv`/`CUn_cv` as
  in `CSeries` (`CUn_cv` stated as `Tendsto`). Rocq's `{ L | … }` is `∃ L`; Rocq's
  `proj1_sig (ztw_cv s a r H)` is the sum `∑' k, ztw s a r k` (the limit is unique, and the
  series is absolutely summable), so `zeta_mod3_split` is stated with `tsum`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `ω` is a primitive cube root of unity, so
  `‖ω‖ = 1` is `IsPrimitiveRoot.norm'_eq_one`. The `a = 0` series is exactly ζ's:
  `ztw s 0 r = cterm s` (`ztw_zero`), summing to the repository's `TDLean.Zeta.zetaSeries s`
  (`ztw_zero_hasSum`). The residue series is the sum over the class:
  `Σ zres s r = Σ_{n ≡ r (mod 3)} n^{-s}` (`zres_hasSum_filter`, an `ℕ`-indexed series with the
  other terms zero). The twists are by the additive characters `n ↦ ω^{an}` of `ℤ/3`, up to the
  constant phase `ω^{2ar} = conj(ω^{ar})` (`ztw_eq_char`, `COmegaOrth.om_pow_two_mul`). Headline
  in this vocabulary: `zeta_mod3_split_zeta`,
  `3 Σ_{n ≡ r} n^{-s} = ζ(s) + Σ_a≠0 ω^{2ar} Σ_n ω^{an} n^{-s}` (`a = 1, 2`).

  FINDINGS. All true as stated, none vacuous. Nothing here is about zeros, Dirichlet
  `L`-functions with multiplicative characters, or analytic continuation: the identity is the
  finite Fourier projector on `ℤ/3` applied termwise to an absolutely convergent series.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.COmegaOrth
import TDLean.Spectral.CDirichlet

namespace TDLean.Spectral.CZetaMod3

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CDirichlet
open TDLean.Spectral.COmega (om om_pow3 om_isPrimitiveRoot)
open TDLean.Spectral.COmegaOrth (eq3 om_pow_mod residue_split)

/-! ## A. The twist has modulus one -/

/-- ORACLE: spectral-theory/CZetaMod3.v : Cmod_C1'. -/
theorem Cmod_C1' : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/CZetaMod3.v : Cmod_om. -/
theorem Cmod_om : ‖om‖ = 1 := om_isPrimitiveRoot.norm'_eq_one (by norm_num)

/-- ORACLE: spectral-theory/CZetaMod3.v : Cmod_om_pow. -/
theorem Cmod_om_pow (m : ℕ) : ‖om ^ m‖ = 1 := by rw [norm_pow, Cmod_om, one_pow]

/-! ## B. The twisted and residue-restricted terms -/

/-- ORACLE: spectral-theory/CZetaMod3.v : ztw. `ω^{a(k+1+2r)}·(k+1)^{-s}`. -/
noncomputable def ztw (s : ℂ) (a r k : ℕ) : ℂ := om ^ (a * (k + 1 + 2 * r)) * cterm s k

/-- ORACLE: spectral-theory/CZetaMod3.v : zres. `[k+1 ≡ r (mod 3)]·(k+1)^{-s}`. -/
noncomputable def zres (s : ℂ) (r k : ℕ) : ℂ := eq3 (k + 1) r * cterm s k

/-- ORACLE: spectral-theory/CZetaMod3.v : Cmod_ztw. -/
theorem Cmod_ztw (s : ℂ) (a r k : ℕ) : ‖ztw s a r k‖ = ‖cterm s k‖ := by
  rw [ztw, norm_mul, Cmod_om_pow, one_mul]

/-- ORACLE: spectral-theory/CZetaMod3.v : Cmod_zres. -/
theorem Cmod_zres (s : ℂ) (r k : ℕ) : ‖zres s r k‖ ≤ ‖cterm s k‖ := by
  rw [zres, eq3, norm_mul]
  split_ifs <;> simp

theorem summable_cterm (s : ℂ) (hs : 1 < s.re) : Summable (cterm s) :=
  (hasSum_cterm_zetaSeries s hs).summable

theorem summable_ztw (s : ℂ) (a r : ℕ) (hs : 1 < s.re) : Summable (ztw s a r) :=
  Summable.of_norm_bounded (summable_cterm s hs).norm fun k => (Cmod_ztw s a r k).le

theorem summable_zres (s : ℂ) (r : ℕ) (hs : 1 < s.re) : Summable (zres s r) :=
  Summable.of_norm_bounded (summable_cterm s hs).norm fun k => Cmod_zres s r k

/-- ORACLE: spectral-theory/CZetaMod3.v : ztw_cv. -/
theorem ztw_cv (s : ℂ) (a r : ℕ) (hs : 1 < s.re) : ∃ L, CSeries.Cseries_cv (ztw s a r) L :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_ztw s a r hs).hasSum⟩

/-- ORACLE: spectral-theory/CZetaMod3.v : zres_cv. -/
theorem zres_cv (s : ℂ) (r : ℕ) (hs : 1 < s.re) : ∃ L, CSeries.Cseries_cv (zres s r) L :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_zres s r hs).hasSum⟩

/-! ## C. Moving the split from `k` to `n = k + 1` -/

/-- ORACLE: spectral-theory/CZetaMod3.v : eq3_S. -/
theorem eq3_S (k r : ℕ) : eq3 (k + 1) r = eq3 k (r + 2) := by
  simp only [eq3]
  congr 1
  apply propext; omega

/-- ORACLE: spectral-theory/CZetaMod3.v : om_idx_S. -/
theorem om_idx_S (a k r : ℕ) : om ^ (a * (k + 2 * (r + 2))) = om ^ (a * (k + 1 + 2 * r)) := by
  rw [om_pow_mod (a * (k + 2 * (r + 2))), om_pow_mod (a * (k + 1 + 2 * r))]
  congr 1
  have : a * (k + 2 * (r + 2)) = a * (k + 1 + 2 * r) + 3 * a := by ring
  rw [this]; omega

/-! ## D. The finite split -/

/-- ORACLE: spectral-theory/CZetaMod3.v : zeta_split_finite. -/
theorem zeta_split_finite (s : ℂ) (N r : ℕ) :
    3 * ∑ k ∈ range N, zres s r k = ∑ a ∈ range 3, ∑ k ∈ range N, ztw s a r k := by
  have HL : ∑ k ∈ range N, zres s r k = ∑ k ∈ range N, eq3 k (r + 2) * cterm s k :=
    sum_congr rfl fun k _ => by rw [zres, eq3_S]
  have HR : ∑ a ∈ range 3, ∑ k ∈ range N, ztw s a r k
      = ∑ a ∈ range 3, ∑ k ∈ range N, om ^ (a * (k + 2 * (r + 2))) * cterm s k :=
    sum_congr rfl fun a _ => sum_congr rfl fun k _ => by rw [ztw, om_idx_S]
  rw [HL, HR, residue_split]

/-! ## E. And for the convergent series -/

/-- ORACLE: spectral-theory/CZetaMod3.v : Csum_3. -/
theorem Csum_3 (g : ℕ → ℂ) : ∑ k ∈ range 3, g k = g 0 + (g 1 + g 2) := by
  simp [sum_range_succ, add_assoc]

/-- ORACLE: spectral-theory/CZetaMod3.v : Cpsum_Csum. -/
theorem Cpsum_Csum (a : ℕ → ℂ) (N : ℕ) :
    CSeries.Cpsum a N = RootsOfUnity.Csum a (N + 1) := by
  rw [CSeries.Cpsum_eq, RootsOfUnity.Csum_eq]

/-- ORACLE: spectral-theory/CZetaMod3.v : split_pointwise. -/
theorem split_pointwise (s : ℂ) (N r : ℕ) :
    3 * CSeries.Cpsum (zres s r) N
      = CSeries.Cpsum (ztw s 0 r) N
        + (CSeries.Cpsum (ztw s 1 r) N + CSeries.Cpsum (ztw s 2 r) N) := by
  simp only [CSeries.Cpsum_eq]
  rw [zeta_split_finite, Csum_3 fun a => ∑ k ∈ range (N + 1), ztw s a r k]

/-- ORACLE: spectral-theory/CZetaMod3.v : CUn_cv_scal3. -/
theorem CUn_cv_scal3 (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => 3 * u n) atTop (𝓝 (3 * l)) :=
  h.const_mul 3

/-- ORACLE: spectral-theory/CZetaMod3.v : zeta_mod3_split.
For `Re s > 1`: `3 Σ_k zres s r k = Σ_k ztw s 0 r k + Σ_k ztw s 1 r k + Σ_k ztw s 2 r k`. -/
theorem zeta_mod3_split (s : ℂ) (r : ℕ) (H : 1 < s.re) :
    3 * ∑' k, zres s r k = ∑' k, ztw s 0 r k + (∑' k, ztw s 1 r k + ∑' k, ztw s 2 r k) := by
  have h := (summable_zres s r H).hasSum.mul_left 3
  have h' := (summable_ztw s 0 r H).hasSum.add
    ((summable_ztw s 1 r H).hasSum.add (summable_ztw s 2 r H).hasSum)
  refine h.unique (h'.congr_fun fun k => ?_)
  have := COmegaOrth.om_orth3_shift (k + 1) r
  rw [Csum_3] at this
  simp only [ztw, zres]
  linear_combination (cterm s k) * this.symm

/-- `zeta_mod3_split` in Rocq's partial-sum form: both sides are limits of the same sequence. -/
theorem zeta_mod3_split_Cseries (s : ℂ) (r : ℕ) (H : 1 < s.re) {L L0 L1 L2 : ℂ}
    (hL : CSeries.Cseries_cv (zres s r) L) (h0 : CSeries.Cseries_cv (ztw s 0 r) L0)
    (h1 : CSeries.Cseries_cv (ztw s 1 r) L1) (h2 : CSeries.Cseries_cv (ztw s 2 r) L2) :
    3 * L = L0 + (L1 + L2) := by
  have e : ∀ {f : ℕ → ℂ} {M : ℂ}, Summable f → CSeries.Cseries_cv f M → M = ∑' k, f k :=
    fun hf hM => ((CSeries.Cseries_cv_iff_hasSum hf _).1 hM).tsum_eq.symm
  rw [e (summable_zres s r H) hL, e (summable_ztw s 0 r H) h0, e (summable_ztw s 1 r H) h1,
    e (summable_ztw s 2 r H) h2, zeta_mod3_split s r H]

/-! ## Identifications -/

/-- The `a = 0` twist is ζ's own term. -/
theorem ztw_zero (s : ℂ) (r : ℕ) : ztw s 0 r = cterm s := by
  funext k; simp [ztw]

/-- The `a = 0` series sums to the repository's `ζ(s) = zetaSeries s`. -/
theorem ztw_zero_hasSum (s : ℂ) (r : ℕ) (hs : 1 < s.re) :
    HasSum (ztw s 0 r) (TDLean.Zeta.zetaSeries s) := by
  rw [ztw_zero]; exact hasSum_cterm_zetaSeries s hs

/-- The twists are additive characters of `ℤ/3` times a constant phase:
`ztw s a r k = ω^{2ar} · ω^{a(k+1)} (k+1)^{-s}`, with `ω^{2ar} = conj (ω^{ar})`. -/
theorem ztw_eq_char (s : ℂ) (a r k : ℕ) :
    ztw s a r k = om ^ (2 * (a * r)) * (om ^ (a * (k + 1)) * cterm s k) := by
  rw [ztw, ← mul_assoc, ← pow_add]; ring_nf

/-- The residue series is the sum of `n^{-s}` over `n ≥ 1`, `n ≡ r (mod 3)`. -/
theorem zres_hasSum_filter (s : ℂ) (r : ℕ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => if n ≡ r [MOD 3] ∧ n ≠ 0 then 1 / (n : ℂ) ^ s else 0)
      (∑' k, zres s r k) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    sub_zero]
  refine (summable_zres s r hs).hasSum.congr_fun fun k => ?_
  rw [zres, eq3, cterm_eq]
  simp only [Nat.ModEq, Nat.add_one_ne_zero, not_false_eq_true, and_true]
  split_ifs <;> simp

/-- **The mod-3 split of ζ** (`Re s > 1`): `3 Σ_{n ≡ r (mod 3)} n^{-s}` equals `ζ(s)` plus its
two twists by the characters `n ↦ ω^{an}` (`a = 1, 2`), each with phase `ω^{2ar}`. -/
theorem zeta_mod3_split_zeta (s : ℂ) (r : ℕ) (hs : 1 < s.re) :
    3 * ∑' n : ℕ, (if n ≡ r [MOD 3] ∧ n ≠ 0 then 1 / (n : ℂ) ^ s else 0)
      = TDLean.Zeta.zetaSeries s
        + (om ^ (2 * r) * ∑' k, om ^ (k + 1) * cterm s k
          + om ^ (2 * (2 * r)) * ∑' k, om ^ (2 * (k + 1)) * cterm s k) := by
  rw [(zres_hasSum_filter s r hs).tsum_eq, zeta_mod3_split s r hs,
    (ztw_zero_hasSum s r hs).tsum_eq]
  congr 2
  · rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [ztw_eq_char]; ring_nf
  · rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [ztw_eq_char]

end TDLean.Spectral.CZetaMod3
