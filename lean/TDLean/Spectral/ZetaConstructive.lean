/-
  TDLean.Spectral.ZetaConstructive

  ORACLE: spectral-theory/ZetaConstructive.v

  WHAT IS PROVED. The rational partial sums `zpartQ N = ∑_{k ≤ N} 1/(k+1)²` satisfy
  `|zpartQ i − zpartQ j| ≤ 1/(min i j + 1)` (telescoping `1/(j+2)² ≤ 1/(j+1) − 1/(j+2)`),
  hence have the explicit Cauchy modulus `N(p) = p` at precision `1/p`
  (`zpartQ_cauchymod`), and converge, at that rate, to `zeta2c` (`zeta2c_cv`, in the
  `CRealCv.cvQ` sense). Rational helper lemmas (`qN`, `Qinv_le`, monotonicity) as stated.

  AXIOM ASYMMETRY (LEDGER.md §2, recorded honestly). The Coq file builds `zeta2c` as a
  constructive real (`CReal`) and `Print Assumptions zeta2c_cv` is "Closed under the global
  context". No Lean counterpart can match this: here `CReal ↦ ℝ`, the limit is mathlib's
  real number, and `zeta2c_cv` reports `[propext, Classical.choice, Quot.sound]`. The Coq
  version is strictly stronger on axioms. On the Lean side the modulus `N(p) = p` is at
  least an explicit witness rather than an `∃` (`zpartQ_cauchymod`), though even this purely
  rational lemma reports the three axioms (through mathlib's ordered-field API).

  TRANSCRIPTION. `Q` ↦ `ℚ` (Coq's `==` setoid equality ↦ `=`); `qN k = inject_Z k` ↦
  `(k : ℚ)`; `qsum` ↦ `PrimonGas.qsum`; `seq 0 (S N)` ↦ `List.range (N+1)`; `1 # p` ↦
  `1/(p : ℚ)` with `p : ℕ+`; Coq's `sig`/`sigT` ↦ explicit witness / definition.

  IDENTIFICATIONS. `zeta2c := ∑' k, 1/(k+1)²` over `ℝ`; `zpartQ N` cast to `ℝ` is
  `ZetaConverge.zpart N` (`zpartQ_cast`); `zeta2c` is the limit of `zpart` and equals
  `Re (TDLean.Zeta.zetaSeries 2)` (`zeta2c_eq_zetaSeries`). The value `π²/6` is not proved in
  this file (mathlib's is in the banned `ZetaValues`); it is proved from scratch downstream,
  `ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six` (via `BaselZeta`).

  FINDINGS. All statements true as stated.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (see asymmetry above).
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.CRealCv
import TDLean.Spectral.ZetaConverge

namespace TDLean.Spectral.ZetaConstructive

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv

/-- ORACLE: spectral-theory/ZetaConstructive.v : qN. -/
def qN (k : ℕ) : ℚ := (k : ℚ)

/-- ORACLE: spectral-theory/ZetaConstructive.v : qN_pos. -/
theorem qN_pos (k : ℕ) (hk : 1 ≤ k) : 0 < qN k := by unfold qN; exact_mod_cast hk

/-- ORACLE: spectral-theory/ZetaConstructive.v : qN_mono. -/
theorem qN_mono (a b : ℕ) (h : a ≤ b) : qN a ≤ qN b := by unfold qN; exact_mod_cast h

/-- ORACLE: spectral-theory/ZetaConstructive.v : qN_succ. -/
theorem qN_succ (k : ℕ) : qN (k + 1) = qN k + 1 := by unfold qN; push_cast; rfl

/-- ORACLE: spectral-theory/ZetaConstructive.v : Qinv_le. -/
theorem Qinv_le (a b : ℚ) (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab

/-- ORACLE: spectral-theory/ZetaConstructive.v : qterm. `1/(k+1)²`. -/
def qterm (k : ℕ) : ℚ := (qN (k + 1) * qN (k + 1))⁻¹

/-- ORACLE: spectral-theory/ZetaConstructive.v : qterm_pos. -/
theorem qterm_pos (k : ℕ) : 0 ≤ qterm k := by
  unfold qterm qN; positivity

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ. -/
def zpartQ (N : ℕ) : ℚ := qsum ((List.range (N + 1)).map qterm)

theorem zpartQ_eq_sum (N : ℕ) : zpartQ N = ∑ k ∈ range (N + 1), qterm k := by
  rw [zpartQ, qsum_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_S. -/
theorem zpartQ_S (N : ℕ) : zpartQ (N + 1) = zpartQ N + qterm (N + 1) := by
  rw [zpartQ_eq_sum, zpartQ_eq_sum, sum_range_succ]

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_mono. -/
theorem zpartQ_mono (m n : ℕ) (h : m ≤ n) : zpartQ m ≤ zpartQ n := by
  rw [zpartQ_eq_sum, zpartQ_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    fun k _ _ => qterm_pos k

/-- ORACLE: spectral-theory/ZetaConstructive.v : inv_np. `1/(k+1)`. -/
def inv_np (k : ℕ) : ℚ := (qN (k + 1))⁻¹

/-- ORACLE: spectral-theory/ZetaConstructive.v : inv_np_nonneg. -/
theorem inv_np_nonneg (k : ℕ) : 0 ≤ inv_np k := by unfold inv_np qN; positivity

/-- ORACLE: spectral-theory/ZetaConstructive.v : inv_np_antitone. -/
theorem inv_np_antitone (a b : ℕ) (h : a ≤ b) : inv_np b ≤ inv_np a :=
  Qinv_le _ _ (qN_pos _ (by omega)) (qN_mono _ _ (by omega))

/-- ORACLE: spectral-theory/ZetaConstructive.v : pterm. -/
theorem pterm (j : ℕ) : qterm (j + 1) ≤ inv_np j - inv_np (j + 1) := by
  unfold qterm inv_np qN
  push_cast
  have ha : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  rw [inv_sub_inv (by positivity) (by positivity), div_eq_mul_inv,
    show (j : ℚ) + 1 + 1 - ((j : ℚ) + 1) = 1 by ring, one_mul]
  apply inv_anti₀ (by positivity)
  nlinarith

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_tele. -/
theorem zpartQ_tele (m n : ℕ) (h : m ≤ n) : zpartQ n - zpartQ m ≤ inv_np m - inv_np n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have := ih (by omega)
      have := pterm n
      rw [zpartQ_S]
      linarith

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_tail. -/
theorem zpartQ_tail (m n : ℕ) (h : m ≤ n) : zpartQ n - zpartQ m ≤ inv_np m := by
  have := zpartQ_tele m n h; have := inv_np_nonneg n; linarith

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_close. -/
theorem zpartQ_close (i j : ℕ) (h : i ≤ j) : |zpartQ i - zpartQ j| ≤ inv_np i := by
  rw [abs_le]
  have := zpartQ_tail i j h; have := zpartQ_mono i j h; have := inv_np_nonneg i
  constructor <;> linarith

/-- ORACLE: spectral-theory/ZetaConstructive.v : inv_np_Pos. -/
theorem inv_np_Pos (p : ℕ+) : inv_np (p : ℕ) ≤ 1 / (p : ℚ) := by
  rw [one_div]
  exact Qinv_le _ _ (by exact_mod_cast p.pos) (by unfold qN; push_cast; linarith)

/-- ORACLE: spectral-theory/ZetaConstructive.v : zpartQ_cauchymod. The modulus is the
  explicit `N(p) = p` (Coq's `sig` witness), stated as such. -/
theorem zpartQ_cauchymod (p : ℕ+) (i j : ℕ) (hi : (p : ℕ) ≤ i) (hj : (p : ℕ) ≤ j) :
    |zpartQ i - zpartQ j| ≤ 1 / (p : ℚ) := by
  refine le_trans ?_ (inv_np_Pos p)
  rcases le_total i j with hle | hge
  · exact (zpartQ_close i j hle).trans (inv_np_antitone _ _ hi)
  · rw [abs_sub_comm]; exact (zpartQ_close j i hge).trans (inv_np_antitone _ _ hj)

/-- ORACLE: spectral-theory/ZetaConstructive.v : zeta2c. Over `ℝ` (Coq: a `CReal`). -/
noncomputable def zeta2c : ℝ := ∑' k, ((qterm k : ℚ) : ℝ)

theorem qterm_cast (k : ℕ) : ((qterm k : ℚ) : ℝ) = ZetaConverge.zterm k := by
  simp [qterm, qN, ZetaConverge.zterm, sq]

theorem zpartQ_cast (N : ℕ) : ((zpartQ N : ℚ) : ℝ) = ZetaConverge.zpart N := by
  rw [zpartQ_eq_sum, ZetaConverge.zpart]; push_cast
  exact sum_congr rfl fun k _ => qterm_cast k

theorem zeta2c_eq_tsum : zeta2c = ∑' k, ZetaConverge.zterm k := by
  simp only [zeta2c, qterm_cast]

theorem zpart_tendsto_zeta2c : Tendsto ZetaConverge.zpart atTop (𝓝 zeta2c) := by
  rw [zeta2c_eq_tsum]
  exact (ZetaConverge.summable_zterm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/ZetaConstructive.v : zeta2c_cv. -/
theorem zeta2c_cv : cvQ zpartQ zeta2c := by
  rw [cvQ_iff_tendsto]
  exact zpart_tendsto_zeta2c.congr fun N => (zpartQ_cast N).symm

/-- `zeta2c_cv` with the rate made explicit: `|zpartQ n − ζ(2)| ≤ 1/p` for `n ≥ p`. -/
theorem zeta2c_rate (p : ℕ+) (n : ℕ) (hn : (p : ℕ) ≤ n) :
    |((zpartQ n : ℚ) : ℝ) - zeta2c| ≤ 1 / (p : ℝ) := by
  have h : Tendsto (fun m => |((zpartQ n : ℚ) : ℝ) - ((zpartQ (n + m) : ℚ) : ℝ)|) atTop
      (𝓝 |((zpartQ n : ℚ) : ℝ) - zeta2c|) := by
    refine (tendsto_const_nhds.sub ?_).abs
    have := (cvQ_iff_tendsto _ _).mp zeta2c_cv
    exact ((tendsto_add_atTop_iff_nat n).mpr this).congr fun m => by rw [add_comm]
  refine le_of_tendsto' h fun m => ?_
  have := zpartQ_cauchymod p n (n + m) hn (by omega)
  have h' : ((|zpartQ n - zpartQ (n + m)| : ℚ) : ℝ) ≤ ((1 / (p : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast this
  push_cast at h'
  exact h'

/-- `zeta2c = Re ζ(2)` for the repo's from-scratch Dirichlet series. -/
theorem zeta2c_eq_zetaSeries : zeta2c = (TDLean.Zeta.zetaSeries 2).re :=
  tendsto_nhds_unique zpart_tendsto_zeta2c ZetaConverge.zpart_tendsto_zetaSeries_two

end TDLean.Spectral.ZetaConstructive
