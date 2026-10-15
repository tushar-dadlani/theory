/-
  TDLean.Spectral.XiProdFactor

  ORACLE: spectral-theory/XiProdFactor.v

  WHAT THE ROCQ FILE PROVES. Finite identities only:
  * `is_Cderiv_val2`; `Wlist l z = ∏_{ρ ∈ l} Efac z ρ`, `Slist l = ∑_{ρ ∈ l} ρ⁻¹`;
  * `prodfac_Wlist`: `∏ (z − ρ) = [∏ (−ρ)] · Wlist l z · e^{−z Slist l}` (all `ρ ≠ 0`);
  * `Wlist_app`, `Wlist_takeN` (`Wlist (takeN ρ (N+1)) = Pprod_N`), `Cexpf_lin_holo`;
  * `xi_prod_factor`: for `ZeroEnum ρ` and every `N`, `ξ = H_N · ∏_{n ≤ N} Efac z ρₙ` with
    `H_N = [∏(−ρ)] e^{−z S_N} G_N` entire (the divergent constant and linear term absorbed).
  All 6 results and the definitions `Wlist`, `Slist` are ported with their names.
  `Cexpf = Complex.exp`, `is_Cderiv = HasDerivAt`, `ptcont`/`disk_holo` as in
  `CZeroListFactor`.

  FINDINGS. All true as stated, none vacuous. The header's claim that `H_N` "is forced to
  converge" and gives the `b` of `e^{a+bz}` is not proved in the Rocq file.

  BEYOND ROCQ: HADAMARD'S FACTORISATION OF `ξ`, unconditionally (`xi_hadamard`):
  for every enumeration `ρ` of the zeros of `ξ` with multiplicity (`ZeroEnum ρ`, which
  exists: `XiZeroEnum.zeroEnum_exists`) there are `A B : ℂ` with
      `ξ z = exp (A + B z) · ∏'ₙ (1 − z/ρₙ) e^{z/ρₙ}`   for all `z`.
  The cofactor `H` of `XiHadamardProd.xi_eq_hadProd_mul` is `A e^{Bz}`
  (`cofactor_exp_affine`). The missing step was `SubQuadLog H` (`cofactor_subQuadLog`); it is
  proved WITHOUT a minimum-modulus estimate for the infinite product, by splitting the zeros
  at `2R` for each `R`: with `S = {n : ‖ρₙ‖ < 2R}` and `T_S = ∏'_{n ∉ S} Efac`,
  `Q = e^{z Σ_S ρ⁻¹} T_S H` is entire and `ξ = ∏_S (1 − z/ρ) · Q`, so `‖Q‖ ≤ ‖ξ‖` on
  `‖z‖ = 4R` (each `‖1 − z/ρ‖ ≥ 1` there) and by the maximum principle on `‖z‖ ≤ 4R`; on
  `‖z‖ ≤ R` the tail factors have `‖z/ρ‖ ≤ ½`, so `‖T_S‖ ≥ exp(−R² Σ_{‖ρ‖ ≥ 2R} ‖ρ‖⁻²)`
  (`Complex.norm_log_one_add_sub_self_le`), and `R ‖Σ_S ρ⁻¹‖ = o(R²)`, `R² Σ_{‖ρ‖≥2R}‖ρ‖⁻² =
  o(R²)` by dominated convergence. Then `COrderOne.order_one_mathlib` (Borel–Carathéodory).
  Nothing here concerns where the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardProd
import TDLean.Spectral.COrderOne
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.RSubQuad
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery

namespace TDLean.Spectral.XiProdFactor

open Finset Filter Topology Metric
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff disk_holo)
open TDLean.Spectral.XiHadamardProd (Efac hadProd HadSeq)

/-- ORACLE: spectral-theory/XiProdFactor.v : is_Cderiv_val2. -/
theorem is_Cderiv_val2 (F : ℂ → ℂ) (z d d' : ℂ) (h : HasDerivAt F d z) (e : d = d') :
    HasDerivAt F d' z := e ▸ h

/-! ## A. The Weierstrass list product and the reciprocal sum -/

/-- ORACLE (definition): spectral-theory/XiProdFactor.v : Wlist. `∏_{ρ ∈ l} Efac z ρ`. -/
noncomputable def Wlist : List ℂ → ℂ → ℂ
  | [], _ => 1
  | r :: t, z => Efac z r * Wlist t z

/-- ORACLE (definition): spectral-theory/XiProdFactor.v : Slist. `∑_{ρ ∈ l} ρ⁻¹`. -/
noncomputable def Slist : List ℂ → ℂ
  | [] => 0
  | r :: t => r⁻¹ + Slist t

/-! ## B. The absorption identity -/

/-- ORACLE: spectral-theory/XiProdFactor.v : prodfac_Wlist.
`∏ (z − ρ) = [∏ (−ρ)] · ∏ Efac z ρ · e^{−z ∑ ρ⁻¹}` when no `ρ ∈ l` is `0`. -/
theorem prodfac_Wlist (l : List ℂ) (z : ℂ) (Hne : ∀ r ∈ l, r ≠ 0) :
    prodfac l z = prodfac l 0 * Wlist l z * Complex.exp (-(z * Slist l)) := by
  induction l with
  | nil => simp [prodfac, Wlist, Slist]
  | cons r t ih =>
    have hr : r ≠ 0 := Hne r (by simp)
    simp only [prodfac, Wlist, Slist]
    rw [ih fun x hx => Hne x (by simp [hx])]
    simp only [Efac]
    have hexp : Complex.exp (-(z * (r⁻¹ + Slist t)))
        = Complex.exp (-(z * Slist t)) * Complex.exp (-(z * r⁻¹)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp]
    have hee : Complex.exp (z * r⁻¹) * Complex.exp (-(z * r⁻¹)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hzr : (0 - r) * (1 - z * r⁻¹) = z - r := by field_simp; ring
    calc (z - r) * (prodfac t 0 * Wlist t z * Complex.exp (-(z * Slist t)))
        = (0 - r) * (1 - z * r⁻¹) * (Complex.exp (z * r⁻¹) * Complex.exp (-(z * r⁻¹)))
          * (prodfac t 0 * Wlist t z * Complex.exp (-(z * Slist t))) := by rw [hee, hzr]; ring
      _ = _ := by ring

/-! ## C. The list product is the partial product -/

/-- ORACLE: spectral-theory/XiProdFactor.v : Wlist_app. -/
theorem Wlist_app (l1 l2 : List ℂ) (z : ℂ) : Wlist (l1 ++ l2) z = Wlist l1 z * Wlist l2 z := by
  induction l1 with
  | nil => simp [Wlist]
  | cons x l ih => simp only [List.cons_append, Wlist, ih]; ring

/-- ORACLE: spectral-theory/XiProdFactor.v : Wlist_takeN.
`Wlist (takeN ρ (N+1)) z = ∏_{k ≤ N} Efac z ρₖ`. -/
theorem Wlist_takeN (rho : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    Wlist (takeN rho (N + 1)) z = Pprod (fun k => Efac z (rho k)) N := by
  induction N with
  | zero => simp [takeN, Wlist, Pprod]
  | succ N ih =>
    rw [XiHadamardProd.takeN_succ, Wlist_app, ih]
    simp [Wlist, Pprod, prod_range_succ _ (N + 1)]

/-! ## D. `e^{−z S}` is entire -/

/-- ORACLE: spectral-theory/XiProdFactor.v : Cexpf_lin_holo. -/
theorem Cexpf_lin_holo (S z : ℂ) : ∃ d, HasDerivAt (fun w => Complex.exp (-(w * S))) d z :=
  ⟨_, ((by fun_prop : Differentiable ℂ fun w => Complex.exp (-(w * S))) z).hasDerivAt⟩

/-! ## E. The factorisation -/

/-- ORACLE: spectral-theory/XiProdFactor.v : xi_prod_factor.
For an enumeration of the zeros of `ξ` and every `N`, `ξ = H_N · ∏_{k ≤ N} Efac z ρₖ` with
`H_N` entire. -/
theorem xi_prod_factor (rho : ℕ → ℂ) (h : ZeroEnum rho) (N : ℕ) :
    ∃ H : ℂ → ℂ, (∀ z, XiC z = H z * Pprod (fun k => Efac z (rho k)) N) ∧
      ptcont H ∧ ∀ R2, disk_holo H R2 := by
  obtain ⟨G, hG, hid⟩ := (XiZeroDensity.XiPeel_iff _).1 (h.2.2.1 (N + 1))
  have hlne : ∀ r ∈ takeN rho (N + 1), r ≠ 0 := fun r hr => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hr; exact h.1 n
  set l := takeN rho (N + 1)
  set H : ℂ → ℂ := fun z => prodfac l 0 * Complex.exp (-(z * Slist l)) * G z
  have hH : Differentiable ℂ H := by fun_prop
  refine ⟨H, fun z => ?_, (ptcont_iff H).2 hH.continuous, fun R2 z _ => ⟨_, (hH z).hasDerivAt⟩⟩
  rw [hid z, prodfac_Wlist l z hlne, Wlist_takeN]
  simp only [H]; ring

/-! ## Beyond Rocq: Hadamard's factorisation `ξ = e^{A + Bz} ∏' Efac` -/

section Hadamard

variable {rho : ℕ → ℂ}

/-- The factors outside `S` (those with index in `S` replaced by `1`). -/
noncomputable def tailF (rho : ℕ → ℂ) (S : Finset ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if n ∈ S then 1 else Efac z (rho n)

/-- The tail product `∏'_{n ∉ S} Efac z ρₙ`. -/
noncomputable def tailProd (rho : ℕ → ℂ) (S : Finset ℕ) (z : ℂ) : ℂ := ∏' n, tailF rho S z n

theorem tailF_dev (hs : HadSeq rho) (S : Finset ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖tailF rho S z n - 1‖ ≤ XiHadamardProd.KR R * (‖rho n‖ ^ 2)⁻¹ := by
  unfold tailF
  split_ifs
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (XiHadamardProd.KR_nonneg R ((norm_nonneg z).trans hz)) (by positivity)
  · exact hs.dev_bound hz n

theorem tailProd_hasProd (hs : HadSeq rho) (S : Finset ℕ) (z : ℂ) :
    HasProd (tailF rho S z) (tailProd rho S z) := by
  have hm : Multipliable fun n => 1 + (tailF rho S z n - 1) :=
    multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (tailF_dev hs S le_rfl) (hs.2.mul_left _))
  simp only [add_sub_cancel] at hm
  exact hm.hasProd

theorem differentiable_tailF (S : Finset ℕ) (n : ℕ) :
    Differentiable ℂ fun z => tailF rho S z n := by
  unfold tailF
  split_ifs
  · exact differentiable_const _
  · exact XiHadamardProd.differentiable_Efac _

/-- The tail product is entire. -/
theorem tailProd_differentiable (hs : HadSeq rho) (S : Finset ℕ) :
    Differentiable ℂ (tailProd rho S) := by
  have hU : ∀ R : ℝ, HasProdUniformlyOn (fun n z => tailF rho S z n) (tailProd rho S)
      (closedBall 0 R) := fun R => by
    have := Summable.hasProdUniformlyOn_nat_one_add (f := fun n z => tailF rho S z n - 1)
      (isCompact_closedBall 0 R) (hs.2.mul_left (XiHadamardProd.KR R))
      (Eventually.of_forall fun n z hz => tailF_dev hs S (by simpa using hz) n)
      (fun n => ((differentiable_tailF S n).continuous.sub continuous_const).continuousOn)
    simpa only [add_sub_cancel] using this
  have hL : HasProdLocallyUniformlyOn (fun n z => tailF rho S z n) (tailProd rho S)
      Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (hU R).mono hR
  rw [← differentiableOn_univ]
  refine ((hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn).1 hL).differentiableOn
    (Eventually.of_forall fun s => ?_) isOpen_univ
  exact (Differentiable.fun_finset_prod fun i _ => differentiable_tailF S i).differentiableOn

/-- Splitting the canonical product along a finite set of indices. -/
theorem hadProd_split_finset (hs : HadSeq rho) (S : Finset ℕ) (z : ℂ) :
    hadProd rho z = (∏ n ∈ S, Efac z (rho n)) * tailProd rho S z := by
  have h1 : HasProd (fun n => if n ∈ S then Efac z (rho n) else 1)
      (∏ n ∈ S, Efac z (rho n)) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (s := S)
      (f := fun n => if n ∈ S then Efac z (rho n) else 1) (fun b hb => if_neg hb)
    rwa [Finset.prod_congr rfl fun n hn => if_pos hn] at this
  have h2 := h1.mul (tailProd_hasProd hs S z)
  have he : (fun n => (if n ∈ S then Efac z (rho n) else 1) * tailF rho S z n)
      = fun n => Efac z (rho n) := by
    funext n; unfold tailF; split_ifs <;> simp
  rw [he] at h2
  exact (XiHadamardProd.hadProd_hasProd hs z).unique h2

theorem prod_Efac_finset (S : Finset ℕ) (z : ℂ) :
    ∏ n ∈ S, Efac z (rho n)
      = (∏ n ∈ S, (1 - z * (rho n)⁻¹)) * Complex.exp (z * ∑ n ∈ S, (rho n)⁻¹) := by
  simp only [Efac, prod_mul_distrib, mul_sum, Complex.exp_sum]

/-- `‖(1 − w) eʷ‖ ≥ e^{−‖w‖²}` for `‖w‖ ≤ ½`. -/
theorem norm_one_sub_mul_exp_ge (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    Real.exp (-‖w‖ ^ 2) ≤ ‖(1 - w) * Complex.exp w‖ := by
  set u := -w with hu_def
  have hnu : ‖u‖ = ‖w‖ := norm_neg w
  have hu : ‖u‖ < 1 := by rw [hnu]; linarith
  have hne : 1 + u ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu
    exact lt_irrefl _ hu
  have heq : (1 - w) * Complex.exp w = Complex.exp (Complex.log (1 + u) - u) := by
    rw [Complex.exp_sub, Complex.exp_log hne, hu_def, Complex.exp_neg, div_inv_eq_mul]
    ring
  have hb := Complex.norm_log_one_add_sub_self_le hu
  rw [heq, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : -‖Complex.log (1 + u) - u‖ ≤ (Complex.log (1 + u) - u).re := by
    have := Complex.abs_re_le_norm (Complex.log (1 + u) - u)
    linarith [neg_abs_le (Complex.log (1 + u) - u).re]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 := by
    rw [hnu]
    have := mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖w‖)
    linarith
  linarith

/-- `τ R = ∑_{‖ρₙ‖ ≥ 2R} ‖ρₙ‖⁻²`. -/
noncomputable def tau (rho : ℕ → ℂ) (R : ℝ) : ℝ :=
  ∑' n, if 2 * R ≤ ‖rho n‖ then (‖rho n‖ ^ 2)⁻¹ else 0

/-- `σ R = ∑_{‖ρₙ‖ < 2R} ‖ρₙ‖⁻¹`. -/
noncomputable def sig (rho : ℕ → ℂ) (R : ℝ) : ℝ :=
  ∑' n, if ‖rho n‖ < 2 * R then ‖rho n‖⁻¹ else 0

theorem tau_summable (hs : HadSeq rho) (R : ℝ) :
    Summable fun n => if 2 * R ≤ ‖rho n‖ then (‖rho n‖ ^ 2)⁻¹ else 0 :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> [exact le_rfl; positivity]) hs.2

theorem tau_nonneg (R : ℝ) : 0 ≤ tau rho R :=
  tsum_nonneg fun n => by split_ifs <;> positivity

theorem sig_term_le (hs : HadSeq rho) (R : ℝ) (n : ℕ) :
    (if ‖rho n‖ < 2 * R then ‖rho n‖⁻¹ else 0) ≤ (2 * |R|) * (‖rho n‖ ^ 2)⁻¹ := by
  have h1 := hs.1 n
  split_ifs with h
  · have : ‖rho n‖⁻¹ = ‖rho n‖ * (‖rho n‖ ^ 2)⁻¹ := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self R]) (by positivity)
  · positivity

theorem sig_summable (hs : HadSeq rho) (R : ℝ) :
    Summable fun n => if ‖rho n‖ < 2 * R then ‖rho n‖⁻¹ else 0 :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (sig_term_le hs R)
    (hs.2.mul_left _)

theorem sig_nonneg (R : ℝ) : 0 ≤ sig rho R :=
  tsum_nonneg fun n => by split_ifs <;> positivity

/-- On `‖z‖ ≤ R`, the factors with `‖ρₙ‖ ≥ 2R` multiply to at least `e^{−R² τ R}`. -/
theorem tailProd_lower (hs : HadSeq rho) (S : Finset ℕ) {R : ℝ} (hR : 0 < R)
    (hS : ∀ n ∉ S, 2 * R ≤ ‖rho n‖) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Real.exp (-(R ^ 2 * tau rho R)) ≤ ‖tailProd rho S z‖ := by
  set c : ℕ → ℝ := fun n => if 2 * R ≤ ‖rho n‖ then (‖rho n‖ ^ 2)⁻¹ else 0
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [c]; split_ifs <;> positivity
  have hfac : ∀ n, Real.exp (-(R ^ 2 * c n)) ≤ ‖tailF rho S z n‖ := by
    intro n
    unfold tailF
    split_ifs with hn
    · rw [norm_one, Real.exp_le_one_iff]
      have := hc0 n
      have : 0 ≤ R ^ 2 * c n := by positivity
      linarith
    · have h2 := hS n hn
      have hcn : c n = (‖rho n‖ ^ 2)⁻¹ := if_pos h2
      have hr0 : 0 < ‖rho n‖ := by linarith
      have hw : ‖z * (rho n)⁻¹‖ = ‖z‖ / ‖rho n‖ := by rw [norm_mul, norm_inv, div_eq_mul_inv]
      have hw2 : ‖z * (rho n)⁻¹‖ ≤ 1 / 2 := by
        rw [hw, div_le_iff₀ hr0]; linarith
      refine le_trans ?_ (norm_one_sub_mul_exp_ge _ hw2)
      apply Real.exp_le_exp.2
      rw [hcn, hw, div_pow, div_eq_mul_inv]
      have : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (‖rho n‖ ^ 2)⁻¹)
      linarith
  have hlim := ((tailProd_hasProd hs S z).tendsto_prod_nat).norm
  refine ge_of_tendsto hlim (Eventually.of_forall fun m => ?_)
  rw [norm_prod]
  calc Real.exp (-(R ^ 2 * tau rho R))
      ≤ Real.exp (∑ i ∈ range m, -(R ^ 2 * c i)) := by
        apply Real.exp_le_exp.2
        rw [sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          ((tau_summable hs R).sum_le_tsum _ fun i _ => hc0 i) (sq_nonneg R)
    _ = ∏ i ∈ range m, Real.exp (-(R ^ 2 * c i)) := Real.exp_sum _ _
    _ ≤ ∏ i ∈ range m, ‖tailF rho S z i‖ :=
        prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => hfac i

theorem tau_tendsto (hs : HadSeq rho) : Tendsto (tau rho) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun R n => if 2 * R ≤ ‖rho n‖ then (‖rho n‖ ^ 2)⁻¹ else 0)
    (g := fun _ => (0 : ℝ)) hs.2 (fun n => ?_) (Eventually.of_forall fun R n => ?_)
  · simpa [tau] using this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖rho n‖] with R hR
    have := hs.1 n
    rw [if_neg (by linarith)]
  · dsimp only
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]; positivity

theorem sig_div_tendsto (hs : HadSeq rho) : Tendsto (fun R => sig rho R / R) atTop (𝓝 0) := by
  have hrw : ∀ R, sig rho R / R
      = ∑' n, (if ‖rho n‖ < 2 * R then ‖rho n‖⁻¹ else 0) / R := fun R => by
    rw [sig, tsum_div_const]
  simp only [hrw]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun R n => (if ‖rho n‖ < 2 * R then ‖rho n‖⁻¹ else 0) / R)
    (g := fun _ => (0 : ℝ)) (bound := fun n => 2 * (‖rho n‖ ^ 2)⁻¹) (hs.2.mul_left 2)
    (fun n => ?_) ?_
  · simpa using this
  · have hup : Tendsto (fun R : ℝ => ‖rho n‖⁻¹ * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul ‖rho n‖⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact div_nonneg (by split_ifs <;> positivity) hR.le
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by split_ifs <;> [exact le_rfl; positivity])
        (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with R hR n
    have h1 := hs.1 n
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by split_ifs <;> positivity) hR.le)]
    split_ifs with h
    · rw [div_le_iff₀ hR]
      have : ‖rho n‖⁻¹ = ‖rho n‖ * (‖rho n‖ ^ 2)⁻¹ := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ (‖rho n‖ ^ 2)⁻¹)
      linarith
    · simp only [zero_div]; positivity

/-- The bound `B R = 4 (4R + 2) log (4R + 2) + R σ R + R² τ R`. -/
noncomputable def Bnd (rho : ℕ → ℂ) (R : ℝ) : ℝ :=
  4 * (4 * R + 2) * Real.log (4 * R + 2) + R * sig rho R + R ^ 2 * tau rho R

theorem Bnd_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ Bnd rho R := by
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * R + 2)
  have := sig_nonneg (rho := rho) R
  have := tau_nonneg (rho := rho) R
  unfold Bnd; positivity

/-- `B R = o(R²)`. -/
theorem Bnd_isLittleO (hs : HadSeq rho) : Bnd rho =o[atTop] fun r => r ^ 2 := by
  have hsq : (fun r : ℝ => r * r) = fun r => r ^ 2 := by funext r; ring
  have hg : Tendsto (fun r : ℝ => 4 * r + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_id.const_mul_atTop (by norm_num))
  have hlog : (fun r : ℝ => Real.log (4 * r + 2)) =o[atTop] fun r => 4 * r + 2 :=
    Real.isLittleO_log_id_atTop.comp_tendsto hg
  have hO : (fun r : ℝ => 4 * r + 2) =O[atTop] fun r => r := by
    refine Asymptotics.IsBigO.of_bound 6 ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; linarith
  have h1 : (fun r : ℝ => 4 * (4 * r + 2) * Real.log (4 * r + 2)) =o[atTop] fun r => r ^ 2 := by
    rw [← hsq]
    have := (hO.mul_isLittleO (hlog.trans_isBigO hO)).const_mul_left 4
    refine this.congr' (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
    simp only; ring
  have hsig : (sig rho) =o[atTop] fun r => r := by
    rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun r hr => ?_)]
    · exact sig_div_tendsto hs
    · have h0 : (fun n => if ‖rho n‖ < 2 * r then ‖rho n‖⁻¹ else 0) = fun _ => 0 := by
        funext n; rw [if_neg]; rw [hr, mul_zero]; exact not_lt.2 (norm_nonneg _)
      simp only [sig, h0, tsum_zero]
  have h2 : (fun r : ℝ => r * sig rho r) =o[atTop] fun r => r ^ 2 := by
    rw [← hsq]; exact (Asymptotics.isBigO_refl (fun r : ℝ => r) atTop).mul_isLittleO hsig
  have h3 : (fun r : ℝ => r ^ 2 * tau rho r) =o[atTop] fun r => r ^ 2 := by
    have := (Asymptotics.isBigO_refl (fun r : ℝ => r ^ 2) atTop).mul_isLittleO
      (Asymptotics.isLittleO_one_iff ℝ |>.2 (tau_tendsto hs))
    simpa using this
  exact (h1.add h2).add h3

/-- **The growth bound for the Hadamard cofactor.** If `ξ = hadProd ρ · H` with `H` entire
and zero-free, then `log ‖H z‖ ≤ B R` whenever `1 ≤ R` and `‖z‖ ≤ R`. -/
theorem log_norm_cofactor_le (h : ZeroEnum rho) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : ∀ z, H z ≠ 0) (hid : ∀ z, XiC z = hadProd rho z * H z) (z : ℂ) (R : ℝ)
    (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) : Real.log ‖H z‖ ≤ Bnd rho R := by
  have hs := XiHadamardProd.zeroEnum_hadSeq h
  obtain ⟨N, hN⟩ := h.2.1 (2 * R)
  set S := (range N).filter fun n => ‖rho n‖ < 2 * R
  have hSin : ∀ n ∈ S, ‖rho n‖ < 2 * R := fun n hn => (mem_filter.1 hn).2
  have hSout : ∀ n ∉ S, 2 * R ≤ ‖rho n‖ := by
    intro n hn
    by_cases hnN : N ≤ n
    · exact hN n hnN
    · by_contra hc
      exact hn (mem_filter.2 ⟨mem_range.2 (by omega), lt_of_not_ge hc⟩)
  set Sg := ∑ n ∈ S, (rho n)⁻¹
  set P : ℂ → ℂ := fun w => ∏ n ∈ S, (1 - w * (rho n)⁻¹)
  set Q : ℂ → ℂ := fun w => Complex.exp (w * Sg) * tailProd rho S w * H w
  have hQd : Differentiable ℂ Q :=
    ((by fun_prop : Differentiable ℂ fun w => Complex.exp (w * Sg)).mul
      (tailProd_differentiable hs S)).mul hH
  have hxi : ∀ w, XiC w = P w * Q w := fun w => by
    rw [hid, hadProd_split_finset hs S, prod_Efac_finset]; simp only [P, Q, Sg]; ring
  -- on the circle `‖w‖ = 4R`, each factor of `P` has modulus `≥ 1`
  have hP1 : ∀ w : ℂ, ‖w‖ = 4 * R → 1 ≤ ‖P w‖ := by
    intro w hw
    simp only [P, norm_prod]
    refine le_trans (by rw [prod_const_one]) (prod_le_prod (fun _ _ => zero_le_one) fun n hn => ?_)
    have h1 := hs.1 n
    have h2 := hSin n hn
    have hr0 : 0 < ‖rho n‖ := by linarith
    have he : 1 - w * (rho n)⁻¹ = (rho n - w) * (rho n)⁻¹ := by
      field_simp [norm_pos_iff.1 hr0]
    rw [he, norm_mul, norm_inv, ← div_eq_mul_inv, le_div_iff₀ hr0, one_mul]
    have := norm_sub_norm_le w (rho n)
    rw [norm_sub_rev] at this
    linarith
  set E := 4 * (4 * R + 2) * Real.log (4 * R + 2)
  have hcirc : ∀ w ∈ frontier (ball (0 : ℂ) (4 * R)), ‖Q w‖ ≤ Real.exp E := by
    intro w hw
    rw [frontier_ball _ (by linarith), mem_sphere_zero_iff_norm] at hw
    have hX := XiGrowthBound.XiC_order1_bound w
    rw [hxi, norm_mul, hw] at hX
    have := hP1 w hw
    nlinarith [norm_nonneg (Q w)]
  have hQz : ‖Q z‖ ≤ Real.exp E :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQd.diffContOnCl hcirc
      (by rw [closure_ball _ (by linarith), mem_closedBall_zero_iff]; linarith)
  -- lower bounds for the other two factors
  have hT := tailProd_lower hs S (by linarith) hSout hz
  have hSg : ‖Sg‖ ≤ sig rho R := by
    refine (norm_sum_le _ _).trans ?_
    have := (sig_summable hs R).sum_le_tsum S (fun n _ => by split_ifs <;> positivity)
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) this
    rw [norm_inv, if_pos (hSin n hn)]
  have hexp : -(R * sig rho R) ≤ Real.log ‖Complex.exp (z * Sg)‖ := by
    rw [Complex.norm_exp, Real.log_exp]
    have h1 := Complex.abs_re_le_norm (z * Sg)
    have h2 : ‖z * Sg‖ ≤ R * sig rho R := by
      rw [norm_mul]; exact mul_le_mul hz hSg (norm_nonneg _) (by linarith)
    linarith [neg_abs_le (z * Sg).re]
  have hTpos : 0 < ‖tailProd rho S z‖ := lt_of_lt_of_le (Real.exp_pos _) hT
  have hTlog : -(R ^ 2 * tau rho R) ≤ Real.log ‖tailProd rho S z‖ := by
    have := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at this
  have hHpos : 0 < ‖H z‖ := norm_pos_iff.2 (hne z)
  have hEpos : 0 < ‖Complex.exp (z * Sg)‖ := by rw [Complex.norm_exp]; exact Real.exp_pos _
  have hQlog : Real.log ‖Q z‖ ≤ E := by
    have hQpos : 0 < ‖Q z‖ := by simp only [Q, norm_mul]; positivity
    have := Real.log_le_log hQpos hQz
    rwa [Real.log_exp] at this
  have hsplit : Real.log ‖Q z‖ = Real.log ‖Complex.exp (z * Sg)‖
      + Real.log ‖tailProd rho S z‖ + Real.log ‖H z‖ := by
    simp only [Q, norm_mul]
    rw [Real.log_mul (by positivity) hHpos.ne', Real.log_mul hEpos.ne' hTpos.ne']
  unfold Bnd
  linarith

/-- **The Hadamard cofactor has sub-quadratic `log`.** -/
theorem cofactor_subQuadLog (h : ZeroEnum rho) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : ∀ z, H z ≠ 0) (hid : ∀ z, XiC z = hadProd rho z * H z) :
    COrderOne.SubQuadLog H := by
  have hs := XiHadamardProd.zeroEnum_hadSeq h
  set Mf : ℝ → ℝ := fun r => ⨅ R : {R : ℝ // max r 1 ≤ R}, Bnd rho R.1
  have hne' : ∀ r, Nonempty {R : ℝ // max r 1 ≤ R} := fun r => ⟨⟨max r 1, le_rfl⟩⟩
  have hbdd : ∀ r, BddBelow (Set.range fun R : {R : ℝ // max r 1 ≤ R} => Bnd rho R.1) :=
    fun r => ⟨0, by
      rintro _ ⟨R, rfl⟩
      exact Bnd_nonneg (by linarith [le_max_right r 1, R.2])⟩
  have hle : ∀ r, 1 ≤ r → Mf r ≤ Bnd rho r := fun r hr =>
    ciInf_le (hbdd r) ⟨r, by rw [max_eq_left hr]⟩
  refine ⟨Mf, fun r1 r2 h12 => ?_, fun z => ?_, fun ε hε => ?_⟩
  · haveI := hne' r2
    exact le_ciInf fun R => ciInf_le (hbdd r1)
      ⟨R.1, le_trans (max_le_max h12 le_rfl) R.2⟩
  · haveI := hne' ‖z‖
    exact le_ciInf fun R => log_norm_cofactor_le h hH hne hid z R.1
      (le_trans (le_max_right _ _) R.2) (le_trans (le_max_left _ _) R.2)
  · obtain ⟨R0, hR0, hB⟩ := RSubQuad.SubQuad_of_isLittleO _ (Bnd_isLittleO hs) ε hε
    refine ⟨max R0 1, by positivity, fun r hr => ?_⟩
    exact (hle r (le_trans (le_max_right _ _) hr)).trans
      (hB r (le_trans (le_max_left _ _) hr))

/-- **The Hadamard cofactor is `exp` of an affine function.** -/
theorem cofactor_exp_affine (h : ZeroEnum rho) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : ∀ z, H z ≠ 0) (hid : ∀ z, XiC z = hadProd rho z * H z) :
    ∃ A B : ℂ, ∀ z, H z = Complex.exp (A + B * z) := by
  obtain ⟨A, b, hA, hAb⟩ := COrderOne.order_one_mathlib hH hne (cofactor_subQuadLog h hH hne hid)
  exact ⟨Complex.log A, b, fun z => by rw [hAb, Complex.exp_add, Complex.exp_log hA]⟩

/-- **Hadamard's factorisation of `ξ`** (genus one), for every enumeration `ρ` of its zeros
with multiplicity: `ξ z = e^{A + Bz} ∏'ₙ (1 − z/ρₙ) e^{z/ρₙ}` for all `z`. -/
theorem xi_hadamard (h : ZeroEnum rho) :
    ∃ A B : ℂ, ∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z := by
  obtain ⟨H, hH, hne, hid⟩ := XiHadamardProd.xi_eq_hadProd_mul h
  obtain ⟨A, B, hAB⟩ := cofactor_exp_affine h hH hne hid
  exact ⟨A, B, fun z => by rw [hid, hAB, mul_comm]⟩

end Hadamard

/-- **Hadamard's factorisation of the repository's `ξ`** (`TDLean.FE.xi`), along the
enumeration of `XiZeroEnum.zeroEnum_exists` (sorted by modulus); the zeros of `ξ` are exactly
the `ρₙ`. -/
theorem xi_hadamard_exists :
    ∃ rho : ℕ → ℂ, ZeroEnum rho ∧ Monotone (fun n => ‖rho n‖) ∧
      (∀ z, TDLean.FE.xi z = 0 ↔ ∃ n, rho n = z) ∧
      ∃ A B : ℂ, ∀ z, TDLean.FE.xi z = Complex.exp (A + B * z) * hadProd rho z := by
  obtain ⟨rho, h, hm⟩ := XiZeroEnum.zeroEnum_exists
  obtain ⟨A, B, hAB⟩ := xi_hadamard h
  refine ⟨rho, h, hm, fun z => ?_, A, B, fun z => by rw [← RiemannXiEntire.XiC_eq_xi]; exact hAB z⟩
  rw [← RiemannXiEntire.XiC_eq_xi, hAB, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  exact XiHadamardProd.hadProd_eq_zero_iff (XiHadamardProd.zeroEnum_hadSeq h) z

end TDLean.Spectral.XiProdFactor
