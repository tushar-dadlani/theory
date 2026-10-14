/-
  TDLean.Spectral.ZetaMasterConstructive

  ORACLE: spectral-theory/ZetaMasterConstructive.v

  WHAT IS PROVED. The Rocq umbrella `zeta_arc_constructive` over ζ(2) = `zeta2c`:
  (I) `zpartQ N = ∑_{k≤N} 1/(k+1)² → zeta2c` (`ZetaConstructive.zeta2c_cv`);
  (II) for a duplicate-free list `L` of positive integers, `∑_{m∈L} 1/m² ≤ zeta2c`
  (`recip_sq_le_zeta2c`, new in this file); and the hyperbola results of
  `ZetaSquareConstructive`: `SpartQ N = DpartQ N`, both `→ zeta2c²`, i.e.
  `∑_{n≤N} τ(n)/n² → ζ(2)²`. The new pieces for (II): `remove_nodup_nat`,
  `qsum_remove_qw`, `qsum_incl_le_qw` (a duplicate-free list contained in `Rs` has smaller
  `∑ 1/m²`), `recip_sq_partial_bound` (`≤ SMQ (list_max L + 1)`), `SMQ_mono`,
  `SMQ_le_zeta2c` (monotone limit, `CRealCv.cvQ_term_le`). All 8 Rocq results are ported.

  AXIOM ASYMMETRY (LEDGER.md §2, recorded honestly). In Rocq `zeta2c` is a constructive real
  (`CReal`), `cvQ` and `≤` are `CReal` notions, and `Print Assumptions zeta_arc_constructive`
  is "Closed under the global context". **The Rocq result is strictly stronger on axioms than
  anything here.** In Lean `CReal ↦ ℝ`, `cvQ` is wave 4's `CRealCv.cvQ` (`= Tendsto` of the
  casts, `cvQ_iff_tendsto`), and every result, including the purely list/ℚ lemmas (through
  mathlib's list and order API), reports `[propext, Classical.choice, Quot.sound]`. What the
  Lean port adds is the identification of the constructive limits below, not axiom strength.

  TRANSCRIPTION. `Q` ↦ `ℚ` (setoid `==` ↦ `=`); `inject_Q` ↦ the cast `ℚ → ℝ`; `NoDup`,
  `In`, `incl` ↦ `List.Nodup`, `∈`, `⊆`; Rocq's `remove Nat.eq_dec x l` (delete every `x`)
  ↦ `removeNat x l := l.filter (· != x)`; `list_max l = fold_right max 0 l` ↦
  `l.foldr max 0`. `qw`, `SMQ`, `SpartQ`, `DpartQ` are `ZetaSquareConstructive`'s, `qsum` is
  `PrimonGas.qsum`, `zpartQ`, `zeta2c` are `ZetaConstructive`'s.

  REPOSITORY / MATHLIB IDENTIFICATIONS. Each constructive limit is a named real:
  * `zeta2c = Re (TDLean.Zeta.zetaSeries 2) = Re (TDLean.Zeta.zetaCont 2) = π²/6`
    (`zeta2c_eq_zetaSeries`, `zeta2c_eq_zetaCont`, `zeta2c_eq_pi_sq_div_six`, via wave 4's
    from-scratch Basel `BaselZeta.zetaSeries_two`), so the master result reads, over ℝ,
    `∑ 1/(k+1)² = π²/6`, every finite `∑_{m∈S} 1/m² < π²/6`, and
    `∑ σ₀(n)/n² = π⁴/36` with mathlib's `ArithmeticFunction.sigma 0` (`zeta_arc_pi`);
  * the finite bound is `∑_{m∈S} 1/m² ≤ ζ(2)` for a `Finset` of positive integers
    (`finset_recip_sq_le`).

  FINDINGS. All true as stated; nothing vacuous. (II) holds strictly: `∑_{m∈L} 1/m² <
  zeta2c` (`recip_sq_lt_zeta2c`), since a later term of the series is left out. The Rocq
  header calls (II) "the STRICT `≤ ζ(2)` form" (meaning: against the limit, not a partial
  sum) and its closing comment lists "the strict ≤ ζ(2) bound" among results that "remain to
  port", though the file proves it. Movements (III) the Euler product and (IV) the primorial
  tower are not in this file (the header says so); the umbrella is about ζ(2) only, nothing
  about ζ's zeros.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.CRealCv
import TDLean.Spectral.ZetaConstructive
import TDLean.Spectral.ZetaSquareConstructive
import TDLean.Spectral.BaselZeta
import TDLean.Zeta.Telescope

namespace TDLean.Spectral.ZetaMasterConstructive

open Filter Topology TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv
  TDLean.Spectral.ZetaConstructive TDLean.Spectral.ZetaSquareConstructive

/-! ## Movement II — finite reciprocal-square sums (over ℚ) -/

/-- Rocq's `remove Nat.eq_dec x l`: delete every occurrence of `x`. -/
def removeNat (x : ℕ) (l : List ℕ) : List ℕ := l.filter fun y => y != x

/-- Rocq's `list_max l = fold_right max 0 l`. -/
def list_max (l : List ℕ) : ℕ := l.foldr max 0

theorem le_list_max {m : ℕ} {l : List ℕ} (h : m ∈ l) : m ≤ list_max l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [list_max, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : remove_nodup_nat. -/
theorem remove_nodup_nat (x : ℕ) (l : List ℕ) (H : l.Nodup) : (removeNat x l).Nodup :=
  H.filter _

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : qsum_remove_qw. -/
theorem qsum_remove_qw (r : ℕ) (l : List ℕ) (hin : r ∈ l) (hnd : l.Nodup) :
    qsum (l.map qw) = qw r + qsum ((removeNat r l).map qw) := by
  have hp : l.Perm (r :: removeNat r l) := by
    have := List.perm_cons_erase hin
    rwa [hnd.erase_eq_filter] at this
  rw [qsum_perm _ _ (hp.map qw), List.map_cons, qsum]

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : qsum_incl_le_qw.
A duplicate-free list contained in `Rs` has `∑ 1/m²` at most that of `Rs`. -/
theorem qsum_incl_le_qw (Rs L : List ℕ) (hnd : L.Nodup) (hincl : L ⊆ Rs) :
    qsum (L.map qw) ≤ qsum (Rs.map qw) := by
  obtain ⟨l', hperm, hsub⟩ := List.subperm_of_subset hnd hincl
  rw [← qsum_perm _ _ (hperm.map qw), qsum_eq_sum, qsum_eq_sum]
  exact (hsub.map qw).sum_le_sum
    (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact qw_nonneg x)

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : recip_sq_partial_bound.
`∑_{m∈L} 1/m² ≤ SMQ (list_max L + 1)` for `L` duplicate-free with positive entries. -/
theorem recip_sq_partial_bound (L : List ℕ) (hnd : L.Nodup) (hpos : ∀ m ∈ L, 1 ≤ m) :
    qsum (L.map qw) ≤ SMQ (list_max L + 1) := by
  refine qsum_incl_le_qw _ L hnd fun m hm => ?_
  rw [mem_range'_one]
  exact ⟨hpos m hm, (le_list_max hm).trans (Nat.le_succ _)⟩

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : SMQ_mono. -/
theorem SMQ_mono (m n : ℕ) (h : m ≤ n) : SMQ m ≤ SMQ n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [SMQ_S]; linarith [ih (by omega), qw_nonneg (n + 1)]

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : SMQ_le_zeta2c.
Each partial sum is below the limit (over ℝ; over `CReal` in Rocq). -/
theorem SMQ_le_zeta2c (M : ℕ) : ((SMQ M : ℚ) : ℝ) ≤ zeta2c :=
  cvQ_term_le SMQ zeta2c SMQ_cv SMQ_mono M

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : recip_sq_le_zeta2c.
Movement II: `∑_{m∈L} 1/m² ≤ ζ(2)` for `L` duplicate-free with positive entries. -/
theorem recip_sq_le_zeta2c (L : List ℕ) (hnd : L.Nodup) (hpos : ∀ m ∈ L, 1 ≤ m) :
    ((qsum (L.map qw) : ℚ) : ℝ) ≤ zeta2c :=
  (Rat.cast_le.2 (recip_sq_partial_bound L hnd hpos)).trans (SMQ_le_zeta2c _)

/-- Beyond Rocq: the inequality is strict, `∑_{m∈L} 1/m² < ζ(2)`. -/
theorem recip_sq_lt_zeta2c (L : List ℕ) (hnd : L.Nodup) (hpos : ∀ m ∈ L, 1 ≤ m) :
    ((qsum (L.map qw) : ℚ) : ℝ) < zeta2c := by
  set M := list_max L + 1
  have h1 := recip_sq_partial_bound L hnd hpos
  have h2 : SMQ M < SMQ (M + 1) := by
    have : 0 < qw (M + 1) := by unfold qw qN; positivity
    linarith [SMQ_S M]
  have h3 := SMQ_le_zeta2c (M + 1)
  have h4 : ((qsum (L.map qw) : ℚ) : ℝ) < ((SMQ (M + 1) : ℚ) : ℝ) := by
    exact_mod_cast h1.trans_lt h2
  linarith

/-! ## The umbrella -/

/-- ORACLE: spectral-theory/ZetaMasterConstructive.v : zeta_arc_constructive.
(I) `∑ 1/n² → ζ(2)`; (II) finite reciprocal-square sums are `≤ ζ(2)`; the hyperbola sum
converges to `ζ(2)²` and equals the `τ` Dirichlet sum; (V) `∑ τ(n)/n² → ζ(2)²`.
Over ℝ (Rocq: over the constructive `CReal`, axiom-free). -/
theorem zeta_arc_constructive :
    cvQ zpartQ zeta2c ∧
      (∀ L : List ℕ, L.Nodup → (∀ m ∈ L, 1 ≤ m) → ((qsum (L.map qw) : ℚ) : ℝ) ≤ zeta2c) ∧
      cvQ SpartQ (zeta2c * zeta2c) ∧
      (∀ N, SpartQ N = DpartQ N) ∧
      cvQ DpartQ (zeta2c * zeta2c) :=
  ⟨zeta2c_cv, recip_sq_le_zeta2c, SpartQ_cv, Spart_eq_Dpart, zeta_two_sq_tau_constructive⟩

/-! ## Identification of the constructive limit -/

/-- `zeta2c = π²/6`, through the repository's from-scratch Basel (`BaselZeta`). -/
theorem zeta2c_eq_pi_sq_div_six : zeta2c = Real.pi ^ 2 / 6 := by
  rw [zeta2c_eq_zetaSeries, BaselZeta.zetaSeries_two, Complex.ofReal_re]

/-- `zeta2c = Re ζ(2)` for the repository's continuation `TDLean.Zeta.zetaCont`. -/
theorem zeta2c_eq_zetaCont : zeta2c = (TDLean.Zeta.zetaCont 2).re := by
  rw [TDLean.Zeta.zetaCont_eq_zetaSeries (by norm_num), zeta2c_eq_zetaSeries]

/-- Movement II for a `Finset` of positive integers: `∑_{m∈S} 1/m² < π²/6`. -/
theorem finset_recip_sq_lt (S : Finset ℕ) (hpos : ∀ m ∈ S, 1 ≤ m) :
    ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ < Real.pi ^ 2 / 6 := by
  have h := recip_sq_lt_zeta2c S.toList S.nodup_toList (fun m hm => hpos m (by simpa using hm))
  rw [zeta2c_eq_pi_sq_div_six, qsum_eq_sum, Rat.cast_list_sum, List.map_map] at h
  have e : (List.map (Rat.cast ∘ qw) S.toList).sum = ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp [qw, qN, sq]
  rwa [e] at h

/-- The `≤` form, `ζ(2)` named: `∑_{m∈S} 1/m² ≤ ζ(2)`. -/
theorem finset_recip_sq_le (S : Finset ℕ) (hpos : ∀ m ∈ S, 1 ≤ m) :
    ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ ≤ (TDLean.Zeta.zetaSeries 2).re := by
  rw [← zeta2c_eq_zetaSeries, zeta2c_eq_pi_sq_div_six]
  exact (finset_recip_sq_lt S hpos).le

/-- **The master result over ℝ, with every limit named.** `∑ 1/(k+1)² = π²/6`; every finite
`∑_{m∈S} 1/m²` over positive integers is `< π²/6`; `∑ σ₀(n)/n² = (π²/6)² = π⁴/36`. -/
theorem zeta_arc_pi :
    HasSum (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (Real.pi ^ 2 / 6) ∧
      (∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) → ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ < Real.pi ^ 2 / 6) ∧
      HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
        (Real.pi ^ 4 / 36) := by
  refine ⟨?_, finset_recip_sq_lt, ?_⟩
  · have h := ZetaConverge.summable_zterm.hasSum
    rw [← zeta2c_eq_tsum, zeta2c_eq_pi_sq_div_six] at h
    exact h
  · have h := hasSum_sigma_zero_div_sq
    rw [zeta2c_eq_pi_sq_div_six] at h
    convert h using 1; ring

end TDLean.Spectral.ZetaMasterConstructive
