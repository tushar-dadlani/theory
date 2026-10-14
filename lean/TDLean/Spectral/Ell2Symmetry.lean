/-
  TDLean.Spectral.Ell2Symmetry

  ORACLE: spectral-theory/Ell2Symmetry.v

  WHAT IS PROVED. For a real symbol `χ : ℕ → ℝ` with `χ 1 = 1`, `χ (m n) = χ m χ n` and
  `|χ n| ≤ 1` (the Rocq section hypotheses), the diagonal operator `U_χ = Dmul χ`
  (`sym`) satisfies:
  * `D U_χ = U_χ D` for `D = Dop = diag(log n)` (`sym_commute_D`; any two diagonal operators
    commute, no hypothesis used);
  * `U_χ (a_p† e_m) = χ(p) · a_p† (U_χ e_m)` for `p ≥ 1` (`sym_crea_equivariant`; uses only
    `χ (m n) = χ m χ n`);
  * `U_c U_d = U_{c d}`, `U_1 = I` (`sym_compose`, `sym_trivial`);
  * the twisted partial traces `Σ_{n≤N} χ(n) n^{−b}` converge for `b > 1`
    (`twisted_partition_is_L`, via `trace_twist_shift` and the comparison test against
    `Σ n^{−b}`); for `χ ≡ 1` this is the ζ trace (`twisted_partition_zeta_when_trivial`);
    `character_symmetry` bundles the three. Helper: `diag_trace_succ`.
  All 9 Rocq results are ported (and the definition `sym`).

  TRANSCRIPTION. The section variable `χ` and the hypotheses become explicit arguments, kept
  only where a proof uses them (unused section hypotheses are dropped: strictly stronger).
  Rocq's `{ L | Un_cv … }` is `∃ L, Tendsto … atTop (𝓝 L)` (`DICTIONARY.md`); `sum_f_R0 u N`
  is `∑ k ∈ range (N+1), u k`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `U_χ` on `ℓ²` is `Ell2Operator.DmulL χ 1 _ : ℓ² →L[ℝ] ℓ²` (`symL`), self-adjoint
    (`symL_isSelfAdjoint`), `‖U_χ‖ ≤ 1`, with spectrum `closure (range χ)`
    (`spectrum_symL`, from `Ell2Spectral.spectrum_DmulL`).
  * `χ ↦ U_χ` is multiplicative into the operator monoid: `symL_mul`, `symL_one`.
  * The twisted trace converges to `∑' n, χ n · n^{−b}` (`twisted_partition_tendsto_tsum`),
    and for `χ ≡ 1` to `Re ζ(b)` (`TDLean.Zeta.zetaSeries`; `twisted_trivial_tendsto_zeta`).
  * Equivariance holds for every sequence, not only basis vectors
    (`sym_crea_equivariant_all`).

  FINDINGS (be exact about "symmetry").
  * The hypotheses describe real, completely multiplicative, bounded-by-one symbols. That is
    more than the real Dirichlet characters (e.g. Liouville's `λ`, or `n ↦ 2^{−Ω(n)}`) and
    excludes every non-real Dirichlet character; "unimodular" in the header is `|χ| ≤ 1`.
  * `U_χ` is self-adjoint, but is a unitary symmetry only when `|χ n| = 1` for all `n ≥ 1`.
    For a Dirichlet character mod `q > 1` it vanishes on `e_n`, `gcd(n, q) > 1`, so it is not
    invertible: the "symmetries compose as a group" claim is only a monoid homomorphism.
    Proved: the principal character mod 2 satisfies all three hypotheses and kills `e 2`
    (`sym_not_injective_example`).
  * "Commutes with D" holds for every diagonal operator; it says nothing about `χ`.
  * "The twisted partition function is the L-series": Rocq proves only that the partial
    traces converge; the limit is identified here as `∑' χ(n) n^{−b}`. Nothing about zeros.
  All true as stated. AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2SpectralTriple
import TDLean.Spectral.Ell2Spectral
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.Ell2Symmetry

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
  TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2Fock
  TDLean.Spectral.Ell2SpectralTriple TDLean.Spectral.Ell2ZetaConverge

/-! ## The monoid structure of the diagonal symmetries -/

/-- ORACLE: spectral-theory/Ell2Symmetry.v : sym_compose. `U_{c d} = U_c U_d`. -/
theorem sym_compose (c d f : ℕ → ℝ) (n : ℕ) :
    Dmul (fun k => c k * d k) f n = Dmul c (Dmul d f) n := by
  simp only [Dmul]; ring

/-- ORACLE: spectral-theory/Ell2Symmetry.v : sym_trivial. `U_1 = I`. -/
theorem sym_trivial (f : ℕ → ℝ) : Dmul (fun _ => 1) f = f := by
  funext n; simp [Dmul]

/-- ORACLE: spectral-theory/Ell2Symmetry.v : diag_trace_succ. -/
theorem diag_trace_succ (a : ℕ → ℝ) (N : ℕ) :
    diag_trace a (N + 1) = diag_trace a N + a (N + 1) := by
  rw [diag_trace_eq, diag_trace_eq, sum_Icc_succ_top (by omega)]

/-! ## The character section -/

/-- ORACLE (definition): spectral-theory/Ell2Symmetry.v : sym. `U_χ = Dmul χ`. -/
def sym (chi : ℕ → ℝ) (f : ℕ → ℝ) : ℕ → ℝ := Dmul chi f

/-- ORACLE: spectral-theory/Ell2Symmetry.v : sym_commute_D.
`D U_χ = U_χ D` (every diagonal operator commutes with `D`; no hypothesis on `χ`). -/
theorem sym_commute_D (chi f : ℕ → ℝ) (n : ℕ) : Dop (sym chi f) n = sym chi (Dop f) n :=
  Dop_diag_commute chi f n

/-- Equivariance for every sequence `f`: `U_χ (a_p† f) = χ(p) · a_p† (U_χ f)`. -/
theorem sym_crea_equivariant_all (chi : ℕ → ℝ) (chi_mult : ∀ m n, chi (m * n) = chi m * chi n)
    (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℝ) (n : ℕ) :
    sym chi (crea p f) n = chi p * crea p (sym chi f) n := by
  simp only [sym, Dmul]
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [crea_mul p hp, crea_mul p hp, chi_mult]; simp only [Dmul]; ring
  · rw [crea_of_not_dvd p _ h, crea_of_not_dvd p _ h]; ring

/-- ORACLE: spectral-theory/Ell2Symmetry.v : sym_crea_equivariant.
`U_χ (a_p† e_m) = χ(p) · a_p† (U_χ e_m)` (uses only complete multiplicativity). -/
theorem sym_crea_equivariant (chi : ℕ → ℝ) (chi_mult : ∀ m n, chi (m * n) = chi m * chi n)
    (p m n : ℕ) (hp : 1 ≤ p) :
    sym chi (crea p (e m)) n = chi p * crea p (sym chi (e m)) n :=
  sym_crea_equivariant_all chi chi_mult p hp (e m) n

/-- ORACLE: spectral-theory/Ell2Symmetry.v : trace_twist_shift. -/
theorem trace_twist_shift (chi : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    diag_trace (fun n => chi n * z b n) (N + 1)
      = ∑ k ∈ range (N + 1), chi (k + 1) * z b (k + 1) := by
  induction N with
  | zero => rw [diag_trace_succ]; simp [diag_trace]
  | succ N ih => rw [diag_trace_succ, ih, sum_range_succ _ (N + 1)]

/-- The twisted symbol is summable for `b > 1`. -/
theorem summable_twist (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) {b : ℝ} (hb : 1 < b) :
    Summable fun n => chi n * z b n :=
  Summable.of_norm_bounded ((summable_z_iff b).2 hb) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (z_nonneg b n)]
    exact mul_le_of_le_one_left (z_nonneg b n) (chi_unimod n)

/-- Beyond Rocq: the twisted partial traces converge to `∑' n, χ(n) n^{−b}`. -/
theorem twisted_partition_tendsto_tsum (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1)
    {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => chi n * z b n) N) atTop
      (𝓝 (∑' n, chi n * z b n)) := by
  refine (tendsto_range_succ_of_summable (summable_twist chi chi_unimod hb)).congr fun N => ?_
  rw [diag_trace_eq, sum_Icc_eq_sum_range _ (by simp [z])]

/-- ORACLE: spectral-theory/Ell2Symmetry.v : twisted_partition_is_L.
For `b > 1` the twisted partial traces `Σ_{n≤N} χ(n) n^{−b}` converge (the limit is
`twisted_partition_tendsto_tsum`). -/
theorem twisted_partition_is_L (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) (b : ℝ)
    (hb : 1 < b) : ∃ L : ℝ, Tendsto (fun N => diag_trace (fun n => chi n * z b n) N) atTop (𝓝 L) :=
  ⟨_, twisted_partition_tendsto_tsum chi chi_unimod hb⟩

/-- ORACLE: spectral-theory/Ell2Symmetry.v : twisted_partition_zeta_when_trivial.
(The conclusion does not involve `χ`: it is the ζ trace's convergence.) -/
theorem twisted_partition_zeta_when_trivial (chi : ℕ → ℝ) (_Htriv : ∀ n, chi n = 1) (b : ℝ)
    (hb : 1 < b) : ∃ L : ℝ, Tendsto (fun N => diag_trace (z b) N) atTop (𝓝 L) :=
  ⟨_, zeta_partition_tendsto hb⟩

/-- Beyond Rocq: for `χ ≡ 1` the twisted trace tends to `Re ζ(b)`. -/
theorem twisted_trivial_tendsto_zeta {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => (fun _ => (1 : ℝ)) n * z b n) N) atTop
      (𝓝 (TDLean.Zeta.zetaSeries b).re) := by
  simpa using zeta_partition_tendsto hb

/-- ORACLE: spectral-theory/Ell2Symmetry.v : character_symmetry. The three properties,
bundled. -/
theorem character_symmetry (chi : ℕ → ℝ) (chi_mult : ∀ m n, chi (m * n) = chi m * chi n)
    (chi_unimod : ∀ n, |chi n| ≤ 1) (b : ℝ) (hb : 1 < b) :
    (∀ f n, Dop (sym chi f) n = sym chi (Dop f) n) ∧
    (∀ p m n, 1 ≤ p → sym chi (crea p (e m)) n = chi p * crea p (sym chi (e m)) n) ∧
    ∃ L : ℝ, Tendsto (fun N => diag_trace (fun n => chi n * z b n) N) atTop (𝓝 L) :=
  ⟨sym_commute_D chi, fun p m n hp => sym_crea_equivariant chi chi_mult p m n hp,
    twisted_partition_is_L chi chi_unimod b hb⟩

/-! ## The bounded operator on `ℓ²` -/

/-- `U_χ` as a continuous linear operator on mathlib's `ℓ²(ℕ, ℝ)`. -/
noncomputable def symL (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  DmulL chi 1 chi_unimod

theorem symL_apply (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) (F : lp (fun _ : ℕ => ℝ) 2) :
    ⇑(symL chi chi_unimod F) = sym chi ⇑F := rfl

/-- `U_χ` is self-adjoint (a real diagonal operator), with `‖U_χ‖ ≤ 1`. -/
theorem symL_isSelfAdjoint (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) :
    IsSelfAdjoint (symL chi chi_unimod) ∧ ‖symL chi chi_unimod‖ ≤ 1 :=
  ⟨DmulL_isSelfAdjoint _ _ _, DmulL_opNorm_le _ _ _⟩

/-- The spectrum of `U_χ` is the closure of the range of `χ`. -/
theorem spectrum_symL (chi : ℕ → ℝ) (chi_unimod : ∀ n, |chi n| ≤ 1) :
    spectrum ℝ (symL chi chi_unimod) = closure (Set.range chi) :=
  Ell2Spectral.spectrum_DmulL chi 1 chi_unimod

theorem abs_mul_le_one {c d : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (hd : ∀ n, |d n| ≤ 1) (n : ℕ) :
    |c n * d n| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg (c n), abs_nonneg (d n), hc n, hd n]

/-- `χ ↦ U_χ` is multiplicative: `U_{c d} = U_c U_d` as operators on `ℓ²`. -/
theorem symL_mul (c d : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (hd : ∀ n, |d n| ≤ 1) :
    symL (fun n => c n * d n) (abs_mul_le_one hc hd) = symL c hc * symL d hd := by
  ext F n
  simp only [ContinuousLinearMap.mul_apply, symL_apply, sym]
  exact sym_compose c d F n

/-- `U_1 = 1`. -/
theorem symL_one : symL (fun _ => 1) (fun _ => by simp) = 1 := by
  ext F n
  simp [symL_apply, sym, Dmul]

/-- The principal character mod 2: `1` on odd `n`, `0` on even `n`. -/
def chi2 (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

/-- `chi2` satisfies all three Rocq hypotheses, yet `U_{chi2}` kills `e 2`: it is not
injective, so the "symmetries" form a monoid, not a group of invertible operators. -/
theorem sym_not_injective_example :
    chi2 1 = 1 ∧ (∀ m n, chi2 (m * n) = chi2 m * chi2 n) ∧ (∀ n, |chi2 n| ≤ 1) ∧
      sym chi2 (e 2) = 0 ∧ e 2 ≠ 0 := by
  refine ⟨by simp [chi2], fun m n => ?_, fun n => ?_, ?_, ?_⟩
  · simp only [chi2]; rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hm, hn]
  · unfold chi2; split_ifs <;> simp
  · funext n; simp only [sym, Dmul, Pi.zero_apply, e]
    split_ifs with h <;> simp [h, chi2]
  · intro h; have := congrFun h 2; simp [e] at this

end TDLean.Spectral.Ell2Symmetry
