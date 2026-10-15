/-
  TDLean.Spectral.PsiXDeriv

  ORACLE: spectral-theory/PsiXDeriv.v

  WHAT THE ROCQ FILE PROVES. For `ψ = RiemannPsi.Psi`, the x-space function
  `GPsi x = ψ(eˣ)` and `DG x = DPsi(eˣ) eˣ` on `x ≥ 0`:
    `GPsi_deriv   : HasDerivAt GPsi (DG x) x`,
    `DG_bound     : |DG x| ≤ Kg1`,          `DG_Qe_bound : |DG x · e^{x/4}| ≤ Kg1`,
    `DG_lipschitz : |DG x − DG y| ≤ Kg2 |x − y|`,
  with the sharp constants `Kg1 = πe^{−π} + 4πe^{−4π} + 2 Ktail`,
  `Kg2 = (π² + π)e^{−π} + (16π² + 4π)e^{−4π} + 18 Ktail`, `Ktail = e^{−9π/2}/(1 − e^{−π})`
  (first two terms exact, geometric tail after). The route: partial sums
  `gpartial x N = Σ_{n≤N} πk²eˣ e^{−πk²eˣ}` (`k = n + 1`) converge to `−DG x`, are bounded by
  `Kg1` uniformly (`sharp_sum_bound`), and are `Kg2`-Lipschitz by the mean value theorem
  (`gpartial_lip`); the bounds pass to the limit. All 33 Rocq results and the 10 definitions
  are ported with their names.

  TRANSCRIPTION. `sum_f_R0 f N` is `∑ i ∈ range (N + 1), f i`, `Un_cv` is `Tendsto`,
  `derivable_pt_lim f x l` is `HasDerivAt f l x`, `INR (S n)` is `((n + 1 : ℕ) : ℝ)`, `/ 4 * x`
  is `4⁻¹ * x`, `PI` is `π`. `DPsi` is `ThetaDeriv.DPsi`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `GPsi_deriv_of_gt`, `deriv_GPsi`: `GPsi` is differentiable at every `x` with `eˣ > 1/2`
    (i.e. `x > −log 2`), `deriv GPsi x = DG x`.
  * `hasSum_gterm`: `HasSum (gterm x) (−DG x)` for `eˣ ≥ 1/2`.
  * `DG_lipschitzOnWith`: `LipschitzOnWith Kg2 DG [0, ∞)`.
  * `Kg1_lt`, `Kg2_lt`: `Kg1 < 1/5`, `Kg2 < 1`.

  FINDINGS. All true as stated, none vacuous. The Rocq header advertises the cruder
  constants `2/(1 − q)` and `18/(1 − q)`; the theorems actually prove the sharp `Kg1`, `Kg2`
  (`Kg1 < 1/5`, `Kg2 < 1`, here). `gterm_head0`, `gterm_head1`, `gterm_tail` are proved but
  unused in Rocq (`sharp_sum_bound` re-derives them). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ThetaDeriv2
import TDLean.Spectral.CertifiedPi

namespace TDLean.Spectral.PsiXDeriv

open Real Filter Topology Finset Set
open TDLean.Spectral.RiemannPsi (Psi)
open TDLean.Spectral.ThetaDeriv (dtheta_term dtheta_partial DPsi DPsi_spec)

/-! ## Definitions -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : GPsi. `ψ(eˣ)`. -/
noncomputable def GPsi (x : ℝ) : ℝ := Psi (Real.exp x)

/-- ORACLE: spectral-theory/PsiXDeriv.v : DG. `DPsi(eˣ) eˣ`. -/
noncomputable def DG (x : ℝ) : ℝ := DPsi (Real.exp x) * Real.exp x

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm. `πk²eˣ e^{−πk²eˣ}`, `k = n + 1`. -/
noncomputable def gterm (x : ℝ) (n : ℕ) : ℝ :=
  π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x))

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial. -/
noncomputable def gpartial (x : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), gterm x i

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm'. `(w − w²) e^{−w}`, `w = πk²eˣ`. -/
noncomputable def gterm' (x : ℝ) (n : ℕ) : ℝ :=
  (π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x - (π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x) ^ 2)
    * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x))

/-- ORACLE: spectral-theory/PsiXDeriv.v : g2partial. -/
noncomputable def g2partial (x : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), gterm' x i

/-- ORACLE: spectral-theory/PsiXDeriv.v : qt. `e^{−π}`. -/
noncomputable def qt : ℝ := Real.exp (-π)

/-- ORACLE: spectral-theory/PsiXDeriv.v : Ktail. `e^{−9π/2}/(1 − e^{−π})`. -/
noncomputable def Ktail : ℝ := Real.exp (-(9 * π / 2)) / (1 - qt)

/-- ORACLE: spectral-theory/PsiXDeriv.v : Kg1. -/
noncomputable def Kg1 : ℝ := π * Real.exp (-π) + 4 * π * Real.exp (-(4 * π)) + 2 * Ktail

/-- ORACLE: spectral-theory/PsiXDeriv.v : Kg2. -/
noncomputable def Kg2 : ℝ :=
  (π ^ 2 + π) * Real.exp (-π) + (16 * π ^ 2 + 4 * π) * Real.exp (-(4 * π)) + 18 * Ktail

/-! ## Constants -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : qt_bounds. -/
theorem qt_bounds : 0 < qt ∧ qt < 1 :=
  ⟨Real.exp_pos _, ThetaTailBounds.exp_neg_pi_lt_one⟩

/-- ORACLE: spectral-theory/PsiXDeriv.v : Ktail_nonneg. -/
theorem Ktail_nonneg : 0 ≤ Ktail :=
  div_nonneg (Real.exp_pos _).le (by linarith [qt_bounds.2])

/-- ORACLE: spectral-theory/PsiXDeriv.v : INR_S0. -/
theorem INR_S0 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one

/-- ORACLE: spectral-theory/PsiXDeriv.v : INR_S1. -/
theorem INR_S1 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat

/-- ORACLE: spectral-theory/PsiXDeriv.v : exp_ge_1. -/
theorem exp_ge_1 (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.exp x := Real.one_le_exp hx

/-- ORACLE: spectral-theory/PsiXDeriv.v : Kg1_nonneg. -/
theorem Kg1_nonneg : 0 ≤ Kg1 := by
  have := Real.pi_pos; have := Ktail_nonneg
  unfold Kg1; positivity

/-- ORACLE: spectral-theory/PsiXDeriv.v : Kg2_nonneg. -/
theorem Kg2_nonneg : 0 ≤ Kg2 := by
  have := Real.pi_pos; have := Ktail_nonneg
  unfold Kg2; positivity

/-! ## Termwise majorants -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_at1. Each term is largest at `x = 0`. -/
theorem gterm_at1 (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    gterm x n ≤ π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
  ThetaDerivMajorant.xterm_at1 (Real.exp x) n (exp_ge_1 x hx)

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_head0. -/
theorem gterm_head0 (x : ℝ) (hx : 0 ≤ x) : gterm x 0 ≤ π * Real.exp (-π) := by
  have := gterm_at1 x 0 hx
  simpa using this

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_head1. -/
theorem gterm_head1 (x : ℝ) (hx : 0 ≤ x) : gterm x 1 ≤ 4 * π * Real.exp (-(4 * π)) := by
  have := gterm_at1 x 1 hx
  norm_num at this
  rwa [mul_comm π 4] at this

theorem cast_tail (i : ℕ) : ((2 + i + 1 : ℕ) : ℝ) = (i : ℝ) + 3 := by push_cast; ring

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_tail. -/
theorem gterm_tail (x : ℝ) (i : ℕ) (hx : 0 ≤ x) :
    gterm x (2 + i) ≤ 2 * Real.exp (-(9 * π / 2)) * qt ^ i := by
  have h := gterm_at1 x (2 + i) hx
  rw [cast_tail] at h
  exact h.trans (ThetaDerivMajorant.sharp_tail1 i)

/-! ## A. The partials and their limit -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_eq. -/
theorem gpartial_eq (x : ℝ) (N : ℕ) :
    gpartial x N = dtheta_partial (Real.exp x) N * Real.exp x := by
  rw [gpartial, dtheta_partial, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [gterm, dtheta_term]; ring

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_cv. `gpartial x N → −DG x`. -/
theorem gpartial_cv (x : ℝ) (hx : 0 ≤ x) : Tendsto (gpartial x) atTop (𝓝 (-DG x)) := by
  have hu : 2⁻¹ ≤ Real.exp x := by linarith [exp_ge_1 x hx]
  have h := (DPsi_spec (Real.exp x) hu).mul_const (Real.exp x)
  rw [show -DG x = -DPsi (Real.exp x) * Real.exp x by rw [DG]; ring]
  rw [show gpartial x = fun N => dtheta_partial (Real.exp x) N * Real.exp x from
    funext (gpartial_eq x)]
  exact h

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_nonneg. -/
theorem gterm_nonneg (x : ℝ) (n : ℕ) : 0 ≤ gterm x n := by
  have := Real.pi_pos
  unfold gterm; positivity

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_nonneg. -/
theorem gpartial_nonneg (x : ℝ) (N : ℕ) : 0 ≤ gpartial x N :=
  sum_nonneg fun i _ => gterm_nonneg x i

/-- The majorant sequence `A, B, C, Cq, Cq², …`. -/
noncomputable def maj (A B C : ℝ) : ℕ → ℝ
  | 0 => A
  | 1 => B
  | (i + 2) => C * qt ^ i

theorem summable_maj (A B C : ℝ) : Summable (maj A B C) := by
  rw [← summable_nat_add_iff 2]
  exact (summable_geometric_of_lt_one qt_bounds.1.le qt_bounds.2).mul_left C

theorem tsum_maj (A B C : ℝ) : ∑' n, maj A B C n = A + B + C / (1 - qt) := by
  rw [← (summable_maj A B C).sum_add_tsum_nat_add 2]
  simp only [maj, sum_range_succ, sum_range_zero, zero_add]
  rw [tsum_mul_left, tsum_geometric_of_lt_one qt_bounds.1.le qt_bounds.2, div_eq_mul_inv]

/-- A nonnegative sequence dominated by `A, B, C qtⁱ` has partial sums `≤ A + B + C/(1 − qt)`. -/
theorem sum_le_maj (f : ℕ → ℝ) (A B C : ℝ) (N : ℕ) (hpos : ∀ n, 0 ≤ f n) (hA : f 0 ≤ A)
    (hB : f 1 ≤ B) (hC : ∀ i, f (2 + i) ≤ C * qt ^ i) :
    ∑ i ∈ range (N + 1), f i ≤ A + B + C / (1 - qt) := by
  have hdom : ∀ n, f n ≤ maj A B C n := fun n => by
    match n with
    | 0 => exact hA
    | 1 => exact hB
    | (i + 2) => simpa [maj, add_comm] using hC i
  rw [← tsum_maj]
  exact (sum_le_sum fun i _ => hdom i).trans
    ((summable_maj A B C).sum_le_tsum _ fun i _ => (hpos i).trans (hdom i))

/-- ORACLE: spectral-theory/PsiXDeriv.v : sharp_sum_bound.
Any nonnegative sequence dominated termwise by `πk² e^{−πk²}` has partial sums `≤ Kg1`. -/
theorem sharp_sum_bound (f : ℕ → ℝ) (N : ℕ) (hpos : ∀ n, 0 ≤ f n)
    (hdom : ∀ n, f n ≤ π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2))) :
    ∑ i ∈ range (N + 1), f i ≤ Kg1 := by
  have h := sum_le_maj f (π * Real.exp (-π)) (4 * π * Real.exp (-(4 * π)))
    (2 * Real.exp (-(9 * π / 2))) N hpos (by simpa using hdom 0)
    (by have := hdom 1; norm_num at this; rwa [mul_comm π 4] at this)
    (fun i => by have := hdom (2 + i); rw [cast_tail] at this
                 exact this.trans (ThetaDerivMajorant.sharp_tail1 i))
  rwa [mul_div_assoc] at h

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_bound. -/
theorem gpartial_bound (x : ℝ) (N : ℕ) (hx : 0 ≤ x) : gpartial x N ≤ Kg1 :=
  sharp_sum_bound _ N (gterm_nonneg x) fun n => gterm_at1 x n hx

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_Qe_at1.
The weighted term `gterm x n · e^{x/4}` is still largest at `x = 0`. -/
theorem gterm_Qe_at1 (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    gterm x n * Real.exp (4⁻¹ * x)
      ≤ π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨hk1, hk2⟩ := ThetaDerivMajorant.k_facts n
  have hpi := Real.pi_gt_three
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 3 ≤ a := by nlinarith
  have hex : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have E : Real.exp x * Real.exp (-(a * Real.exp x)) * Real.exp (4⁻¹ * x)
      = Real.exp (x + -(a * Real.exp x) + 4⁻¹ * x) := by
    rw [Real.exp_add, Real.exp_add]
  have hle : x + -(a * Real.exp x) + 4⁻¹ * x ≤ -a := by nlinarith
  have hmono := Real.exp_le_exp.2 hle
  have hchain : gterm x n * Real.exp (4⁻¹ * x)
      = a * (Real.exp x * Real.exp (-(a * Real.exp x)) * Real.exp (4⁻¹ * x)) := by
    simp only [gterm, ha_def]; ring
  rw [hchain, E]
  exact mul_le_mul_of_nonneg_left hmono (by linarith)

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_Qe_bound. -/
theorem gpartial_Qe_bound (x : ℝ) (N : ℕ) (hx : 0 ≤ x) :
    gpartial x N * Real.exp (4⁻¹ * x) ≤ Kg1 := by
  rw [gpartial, sum_mul]
  exact sharp_sum_bound _ N (fun n => mul_nonneg (gterm_nonneg x n) (Real.exp_pos _).le)
    fun n => gterm_Qe_at1 x n hx

/-- ORACLE: spectral-theory/PsiXDeriv.v : DG_nonpos. -/
theorem DG_nonpos (x : ℝ) (hx : 0 ≤ x) : DG x ≤ 0 := by
  have := ge_of_tendsto' (gpartial_cv x hx) (gpartial_nonneg x)
  linarith

/-- ORACLE: spectral-theory/PsiXDeriv.v : DG_bound. **`|DG x| ≤ Kg1`** for `x ≥ 0`. -/
theorem DG_bound (x : ℝ) (hx : 0 ≤ x) : |DG x| ≤ Kg1 := by
  have hhi := le_of_tendsto' (gpartial_cv x hx) fun N => gpartial_bound x N hx
  rw [abs_of_nonpos (DG_nonpos x hx)]; exact hhi

/-- ORACLE: spectral-theory/PsiXDeriv.v : DG_Qe_bound. `|DG x · e^{x/4}| ≤ Kg1` for `x ≥ 0`. -/
theorem DG_Qe_bound (x : ℝ) (hx : 0 ≤ x) : |DG x * Real.exp (4⁻¹ * x)| ≤ Kg1 := by
  have hcv := (gpartial_cv x hx).mul_const (Real.exp (4⁻¹ * x))
  have hhi := le_of_tendsto' hcv fun N => gpartial_Qe_bound x N hx
  have hq := Real.exp_pos (4⁻¹ * x)
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (DG_nonpos x hx) hq.le)]
  linarith

/-! ## B. Differentiating the partials in `x` -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm_deriv. -/
theorem gterm_deriv (n : ℕ) (x : ℝ) : HasDerivAt (fun s => gterm s n) (gterm' x n) x := by
  set c := π * ((n + 1 : ℕ) : ℝ) ^ 2
  have H1 : HasDerivAt (fun s => c * Real.exp s) (c * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul c
  have H2 : HasDerivAt (fun s => Real.exp (-(c * Real.exp s)))
      (Real.exp (-(c * Real.exp x)) * -(c * Real.exp x)) x := H1.neg.exp
  have Hm := H1.mul H2
  convert Hm using 1
  simp only [gterm', c]; ring

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_deriv. -/
theorem gpartial_deriv (N : ℕ) (x : ℝ) :
    HasDerivAt (fun s => gpartial s N) (g2partial x N) x :=
  ThetaDeriv.deriv_sum (fun k s => gterm s k) (fun k s => gterm' s k) N x
    fun k => gterm_deriv k x

/-- ORACLE: spectral-theory/PsiXDeriv.v : sum_f_R0_abs. -/
theorem sum_f_R0_abs (A : ℕ → ℝ) (N : ℕ) :
    |∑ i ∈ range (N + 1), A i| ≤ ∑ i ∈ range (N + 1), |A i| := abs_sum_le_sum_abs _ _

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm'_abs_at1. -/
theorem gterm'_abs_at1 (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    |gterm' x n| ≤ (π * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2))
      + π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have He1 := exp_ge_1 x hx
  have A1 := ThetaDerivMajorant.xterm_at1 (Real.exp x) n He1
  have A2 := ThetaDerivMajorant.xterm2_at1 (Real.exp x) n He1
  set w := π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x with hw_def
  have hw : 0 ≤ w := by have := Real.pi_pos; positivity
  have He : 0 < Real.exp (-w) := Real.exp_pos _
  unfold gterm'
  rw [← hw_def, abs_le]
  constructor <;> nlinarith

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm'_head0. -/
theorem gterm'_head0 (x : ℝ) (hx : 0 ≤ x) : |gterm' x 0| ≤ (π ^ 2 + π) * Real.exp (-π) := by
  have := gterm'_abs_at1 x 0 hx
  norm_num at this
  linarith

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm'_head1. -/
theorem gterm'_head1 (x : ℝ) (hx : 0 ≤ x) :
    |gterm' x 1| ≤ (16 * π ^ 2 + 4 * π) * Real.exp (-(4 * π)) := by
  have := gterm'_abs_at1 x 1 hx
  norm_num at this
  rw [mul_comm π 4] at this
  linarith

/-- ORACLE: spectral-theory/PsiXDeriv.v : gterm'_tail. -/
theorem gterm'_tail (x : ℝ) (i : ℕ) (hx : 0 ≤ x) :
    |gterm' x (2 + i)| ≤ 18 * Real.exp (-(9 * π / 2)) * qt ^ i := by
  have h := gterm'_abs_at1 x (2 + i) hx
  rw [cast_tail] at h
  refine h.trans (le_of_eq_of_le ?_ (ThetaDerivMajorant.sharp_tail2 i))
  ring

/-- ORACLE: spectral-theory/PsiXDeriv.v : g2partial_abs_bound. -/
theorem g2partial_abs_bound (x : ℝ) (N : ℕ) (hx : 0 ≤ x) : |g2partial x N| ≤ Kg2 := by
  refine (sum_f_R0_abs _ N).trans ?_
  have h := sum_le_maj (fun i => |gterm' x i|) _ _ (18 * Real.exp (-(9 * π / 2))) N
    (fun n => abs_nonneg _) (gterm'_head0 x hx) (gterm'_head1 x hx) fun i => gterm'_tail x i hx
  rwa [mul_div_assoc] at h

/-! ## C. Lipschitz, uniformly in `N`, then in the limit -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : gpartial_lip. -/
theorem gpartial_lip (N : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |gpartial x N - gpartial y N| ≤ Kg2 * |x - y| := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => gpartial u N) (f' := fun u => g2partial u N) (C := Kg2)
    (fun u _ => (gpartial_deriv N u).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact g2partial_abs_bound u N hu)
    (mem_Ici.2 hy) (mem_Ici.2 hx)
  simpa only [Real.norm_eq_abs] using h

/-- ORACLE: spectral-theory/PsiXDeriv.v : DG_lipschitz.
**`|DG x − DG y| ≤ Kg2 |x − y|`** for `x, y ≥ 0`. -/
theorem DG_lipschitz (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |DG x - DG y| ≤ Kg2 * |x - y| := by
  have hcv := ((gpartial_cv x hx).sub (gpartial_cv y hy)).abs
  have e : |-DG x - -DG y| = |DG x - DG y| := by
    rw [show -DG x - -DG y = -(DG x - DG y) by ring, abs_neg]
  rw [← e]
  exact le_of_tendsto' hcv fun N => gpartial_lip N x y hx hy

/-- `DG_lipschitz` as mathlib's `LipschitzOnWith` on `[0, ∞)`. -/
theorem DG_lipschitzOnWith : LipschitzOnWith (Real.toNNReal Kg2) DG (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ Kg2_nonneg]
  exact DG_lipschitz x y hx hy

/-! ## D. The chain rule -/

/-- ORACLE: spectral-theory/PsiXDeriv.v : GPsi_deriv. **`(ψ(eˣ))' = DG x`** for `x ≥ 0`. -/
theorem GPsi_deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt GPsi (DG x) x :=
  (ThetaDeriv.Psi_derivable (Real.exp x) (exp_ge_1 x hx)).comp x (Real.hasDerivAt_exp x)

/-- `GPsi` is differentiable wherever `eˣ > 1/2`. -/
theorem GPsi_deriv_of_gt (x : ℝ) (hx : 2⁻¹ < Real.exp x) : HasDerivAt GPsi (DG x) x :=
  (ThetaDeriv.Psi_derivable_of_gt (Real.exp x) hx).comp x (Real.hasDerivAt_exp x)

/-- `deriv GPsi x = DG x` wherever `eˣ > 1/2`. -/
theorem deriv_GPsi (x : ℝ) (hx : 2⁻¹ < Real.exp x) : deriv GPsi x = DG x :=
  (GPsi_deriv_of_gt x hx).deriv

/-- `HasSum (gterm x) (−DG x)` wherever `eˣ ≥ 1/2`. -/
theorem hasSum_gterm (x : ℝ) (hx : 2⁻¹ ≤ Real.exp x) : HasSum (gterm x) (-DG x) := by
  have h := (ThetaDeriv.hasSum_dtheta (Real.exp x) hx).mul_right (Real.exp x)
  convert h using 1
  · funext n; simp only [gterm, dtheta_term]; ring
  · rw [DG]; ring

/-! ## The constants numerically -/

theorem exp_four_pi : Real.exp (-(4 * π)) = qt ^ 4 := by
  rw [qt, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_nine_half_le : Real.exp (-(9 * π / 2)) ≤ qt ^ 4 := by
  rw [← exp_four_pi]; exact Real.exp_le_exp.2 (by linarith [Real.pi_pos])

theorem Ktail_le : Ktail ≤ qt ^ 4 * (20 / 19) := by
  have hq := ThetaTailBounds.exp_neg_pi_lt
  have hq0 := qt_bounds.1
  rw [Ktail, div_le_iff₀ (by unfold qt at *; linarith)]
  have h4 : 0 ≤ qt ^ 4 := by positivity
  have := exp_nine_half_le
  unfold qt at *
  nlinarith

/-- `Kg1 < 1/5` (true value `≈ 0.1358`; the Rocq header's crude constant is `≈ 3.68`). -/
theorem Kg1_lt : Kg1 < 1 / 5 := by
  have hq : qt < 1 / 20 := ThetaTailBounds.exp_neg_pi_lt
  have hq0 := qt_bounds.1
  have hK := Ktail_le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h4 : qt ^ 4 ≤ (1 / 20) ^ 4 := pow_le_pow_left₀ hq0.le hq.le 4
  rw [Kg1, show Real.exp (-π) = qt from rfl, exp_four_pi]
  nlinarith [mul_le_mul_of_nonneg_left h4 hpi0.le, mul_lt_mul_of_pos_left hq hpi0]

/-- `Kg2 < 1` (true value `≈ 0.5623`; the Rocq header's crude constant is `≈ 33.1`). -/
theorem Kg2_lt : Kg2 < 1 := by
  have hq : qt < 1 / 20 := ThetaTailBounds.exp_neg_pi_lt
  have hq0 := qt_bounds.1
  have hK := Ktail_le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h4 : qt ^ 4 ≤ (1 / 20) ^ 4 := pow_le_pow_left₀ hq0.le hq.le 4
  have hP : π ^ 2 + π < 14 := by nlinarith
  have hP2 : 16 * π ^ 2 + 4 * π < 200 := by nlinarith
  rw [Kg2, show Real.exp (-π) = qt from rfl, exp_four_pi]
  have hP0 : 0 ≤ π ^ 2 + π := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 16 * π ^ 2 + 4 * π),
    mul_lt_mul_of_pos_left hq (by positivity : (0 : ℝ) < π ^ 2 + π)]

end TDLean.Spectral.PsiXDeriv
