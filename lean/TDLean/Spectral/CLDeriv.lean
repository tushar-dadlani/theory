/-
  TDLean.Spectral.CLDeriv

  ORACLE: spectral-theory/CLDeriv.v

  WHAT THE ROCQ FILE PROVES. For `χ = dchar p g A` non-principal mod a prime `p`, on `Re s > 1`:
  if the termwise-differentiated series `Σ Ldterm s k = −Σ χ(n) log n · n^{−s}` converges to
  `D`, then `D` is the complex derivative of `L(·, χ) = CLHolo1.LFun` at `s` (`LFun_deriv`).
  The proof is a direct second-order estimate:
  * Part A: `bl2 a n = log²(n+1) · (n+1)^{−a}` is nonnegative and summable for `a > 1`
    (`lnS_nonneg`, `bl2_nonneg`, `bl2_sum_cv`, via `log x ≤ x^c / c`);
  * Part B: `‖Lterm(s+h) − Lterm(s) − Ldterm(s)·h‖ ≤ 3‖h‖² · bl2 (Re s − ‖h‖) k`
    (`Lterm_second_order`, from `CexpRemainder.Cexpf_remainder_w`);
  * Part C: bookkeeping (`Cpsum_minus`, `Cpsum_scal_r`, `CUn_cv_scal_r`, `Rpower_exp_mono`)
    and the assembly `LFun_deriv`.
  All 9 Rocq results and the definition `bl2` are ported with the same statements.

  TRANSCRIPTION. `is_Cderiv F s D` is `HasDerivAt F D s`; `Rpower (INR (S n)) y` is
  `((n + 1 : ℕ) : ℝ) ^ y` (positive base, `CoqReals.Rpower_eq_rpow`), except in
  `Rpower_exp_mono`, which is about Rocq's `Rpower` itself (`CoqReals.Rpower`) and is stated
  with it. `Un_cv`, `sum_f_R0`, `Cpsum`, `CUn_cv`, `Cseries_cv` are the bridged
  `CoqReals`/`CSeries` notions. Rocq's `{ T | … }` (`bl2_sum_cv`) is `∃ T, …`.
  `LFun_deriv` is proved here from mathlib's Weierstrass theorem (below); Parts A–C are
  ported and proved, but the Lean `LFun_deriv` does not route through them.

  BEYOND ROCQ (mathlib identifications).
  * `Lpart_tendstoLocallyUniformlyOn`: the partial sums of `L(s, χ)` converge locally
    uniformly on `Re s > 0` (from `CLHolo2.L_tendstoUniformlyOn_box`).
  * **`Ldterm_series_deriv`: on all of `Re s > 0`, `Σ Ldterm s k` converges, to
    `deriv (LFun p g A) s`**, and `LFun_hasDerivAt`: `HasDerivAt LFun (deriv LFun s) s`
    (mathlib's `TendstoLocallyUniformlyOn.deriv`).
  * `LFun_deriv_halfplane`: `LFun_deriv` with `Re s > 0` in place of `Re s > 1`.
  * `hasSum_neg_deriv_LFun`: for `Re s > 1`, `−L'(s, χ) = Σ_{n ≥ 1} χ(n) log n · n^{−s}`
    as an absolutely convergent mathlib `HasSum` (the identity named in the Rocq header).

  FINDINGS. All true as stated, none vacuous. `LFun_deriv`'s convergence hypothesis is
  redundant: the series `Σ Ldterm s k` always converges on `Re s > 0` (conditionally on
  `0 < Re s ≤ 1`, absolutely on `Re s > 1`), and its sum is the derivative
  (`Ldterm_series_deriv`); so the restriction `Re s > 1` is also unnecessary
  (`LFun_deriv_halfplane`). `Lterm_second_order` uses neither `1 ≤ g ≤ p − 1` nor
  `ord p g = p − 1` (`‖χ(n)‖ ≤ 1` holds for every `dchar`, `CharModulus.Cmod_dchar_le`);
  they are kept as unused hypotheses.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLHolo2
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.CharModulus
import TDLean.Spectral.CZetaDerivDirichlet

namespace TDLean.Spectral.CLDeriv

open Filter Topology Finset
open TDLean.Spectral.CoqReals (Un_cv Un_cv_iff sum_f_R0 sum_f_R0_eq)
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq Cseries_cv Cseries_cv_iff CUn_cv CUn_cv_iff
  Un_cv_sum_f_R0_iff)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.CLHolo1 (LFun Lpart Ldpart Ldterm)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## Part A — the `(log n)²` majorant -/

/-- ORACLE (definition): spectral-theory/CLDeriv.v : bl2. `log²(n+1) · (n+1)^{−a}`. -/
noncomputable def bl2 (a : ℝ) (n : ℕ) : ℝ :=
  Real.log ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-a)

/-- ORACLE: spectral-theory/CLDeriv.v : lnS_nonneg. `0 ≤ log (n+1)`. -/
theorem lnS_nonneg (n : ℕ) : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

/-- ORACLE: spectral-theory/CLDeriv.v : bl2_nonneg. -/
theorem bl2_nonneg (a : ℝ) (n : ℕ) : 0 ≤ bl2 a n := by
  unfold bl2; positivity

/-- `bl2 a` is summable for `a > 1` (majorant `c⁻² (n+1)^{−(a−2c)}`, `c = (a−1)/4`). -/
theorem summable_bl2 (a : ℝ) (Ha : 1 < a) : Summable (bl2 a) := by
  set c := (a - 1) / 4 with hc
  have Hc : 0 < c := by rw [hc]; linarith
  have hmaj := (CLSeries.summable_majorant (sig := a - 2 * c) (by rw [hc]; linarith)).mul_left
    ((c⁻¹) ^ 2)
  refine Summable.of_nonneg_of_le (bl2_nonneg a) (fun n => ?_) hmaj
  set x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hln := Real.log_le_rpow_div hx.le Hc
  have hl0 := lnS_nonneg n
  have hsq : Real.log x ^ 2 ≤ (c⁻¹) ^ 2 * x ^ (2 * c) := by
    have : Real.log x ^ 2 ≤ (x ^ c / c) ^ 2 := pow_le_pow_left₀ hl0 hln 2
    refine this.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, mul_pow, ← Real.rpow_natCast (x ^ c), ← Real.rpow_mul hx.le]
    push_cast; ring_nf
  unfold bl2
  calc Real.log x ^ 2 * x ^ (-a) ≤ (c⁻¹) ^ 2 * x ^ (2 * c) * x ^ (-a) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (c⁻¹) ^ 2 * x ^ (-(a - 2 * c)) := by
        rw [mul_assoc, ← Real.rpow_add hx]; ring_nf

/-- ORACLE: spectral-theory/CLDeriv.v : bl2_sum_cv. `Σ bl2 a n` converges for `a > 1`. -/
theorem bl2_sum_cv (a : ℝ) (Ha : 1 < a) : ∃ T, Un_cv (sum_f_R0 (bl2 a)) T :=
  ⟨_, (Un_cv_sum_f_R0_iff _ _).2 (summable_bl2 a Ha).hasSum.tendsto_sum_nat⟩

/-! ## Part B — the per-term second-order estimate -/

/-- ORACLE: spectral-theory/CLDeriv.v : Lterm_second_order.
`‖Lterm(s+h) − Lterm(s) − Ldterm(s)·h‖ ≤ 3‖h‖² · bl2 (Re s − ‖h‖) k`. -/
theorem Lterm_second_order (p g A : ℕ) (_Hg : 1 ≤ g ∧ g ≤ p - 1) (_Hord : ord p g = p - 1)
    (s h : ℂ) (k : ℕ) :
    ‖Lterm p g A (s + h) k - Lterm p g A s k - Ldterm p g A s k * h‖ ≤
      3 * ‖h‖ ^ 2 * bl2 (s.re - ‖h‖) k := by
  have hxr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hL : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := lnS_nonneg k
  have hx0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  obtain ⟨xr, hxr_def⟩ : ∃ xr : ℝ, xr = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx_def⟩ : ∃ x : ℂ, x = ((k + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℂ, c = dchar p g A (k + 1) := ⟨_, rfl⟩
  have e1 : Lterm p g A (s + h) k = c * x ^ (-(s + h)) := by rw [hc_def, hx_def]; rfl
  have e2 : Lterm p g A s k = c * x ^ (-s) := by rw [hc_def, hx_def]; rfl
  have e3 : Ldterm p g A s k = c * (-1 * ((L : ℂ) * x ^ (-s))) := by
    rw [hc_def, hx_def, hL_def]; rfl
  rw [← hxr_def] at hxr; rw [← hL_def] at hL; rw [← hx_def] at hx0
  have hlog : Complex.log x = (L : ℂ) := by
    rw [hx_def, hL_def, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  set w : ℂ := -h * (L : ℂ) with hw
  have hpow : x ^ (-(s + h)) = x ^ (-s) * Complex.exp w := by
    rw [neg_add, Complex.cpow_add _ _ hx0, Complex.cpow_def_of_ne_zero hx0 (-h), hlog, hw]
    ring_nf
  have hkey : Lterm p g A (s + h) k - Lterm p g A s k - Ldterm p g A s k * h =
      c * (x ^ (-s) * (Complex.exp w - 1 - w)) := by
    rw [e1, e2, e3, hpow, hw]; ring
  rw [hkey, norm_mul, norm_mul]
  have hc1 : ‖c‖ ≤ 1 := hc_def ▸ CharModulus.Cmod_dchar_le p g A (k + 1)
  have hP : ‖x ^ (-s)‖ = xr ^ (-s.re) := by
    rw [hx_def, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), hxr_def, Complex.neg_re]
  have hmw : ‖w‖ = ‖h‖ * L := by
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL]
  have hR := CexpRemainder.Cexpf_remainder_w w
  have hexp : Real.exp ‖w‖ = xr ^ ‖h‖ := by
    rw [hmw, Real.rpow_def_of_pos hxr, hL_def, hxr_def]; ring_nf
  rw [hP]
  have hR' : ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖h‖ ^ 2 * (L ^ 2 * xr ^ ‖h‖) := by
    refine hR.trans (le_of_eq ?_); rw [hexp, hmw]; ring
  have hbl : bl2 (s.re - ‖h‖) k = L ^ 2 * (xr ^ (-s.re) * xr ^ ‖h‖) := by
    unfold bl2; rw [← hL_def, ← hxr_def, ← Real.rpow_add hxr]; ring_nf
  rw [hbl]
  calc ‖c‖ * (xr ^ (-s.re) * ‖Complex.exp w - 1 - w‖)
      ≤ 1 * (xr ^ (-s.re) * (3 * ‖h‖ ^ 2 * (L ^ 2 * xr ^ ‖h‖))) := by
        gcongr
    _ = 3 * ‖h‖ ^ 2 * (L ^ 2 * (xr ^ (-s.re) * xr ^ ‖h‖)) := by ring

/-! ## Part C — bookkeeping and assembly -/

/-- ORACLE: spectral-theory/CLDeriv.v : Cpsum_minus. -/
theorem Cpsum_minus (F G : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun k => F k - G k) N = Cpsum F N - Cpsum G N := by
  rw [Cpsum_eq, Cpsum_eq, Cpsum_eq, sum_sub_distrib]

/-- ORACLE: spectral-theory/CLDeriv.v : Cpsum_scal_r. -/
theorem Cpsum_scal_r (F : ℕ → ℂ) (c : ℂ) (N : ℕ) :
    Cpsum (fun k => F k * c) N = Cpsum F N * c := by
  rw [Cpsum_eq, Cpsum_eq, sum_mul]

/-- ORACLE: spectral-theory/CLDeriv.v : CUn_cv_scal_r. -/
theorem CUn_cv_scal_r (u : ℕ → ℂ) (l c : ℂ) (H : CUn_cv u l) :
    CUn_cv (fun n => u n * c) (l * c) := by
  rw [CUn_cv_iff] at *; exact H.mul_const c

/-- ORACLE: spectral-theory/CLDeriv.v : Rpower_exp_mono.
For Rocq's `Rpower`: `1 ≤ x`, `a ≤ b` give `Rpower x a ≤ Rpower x b`. -/
theorem Rpower_exp_mono (x a b : ℝ) (Hx : 1 ≤ x) (Hab : a ≤ b) :
    CoqReals.Rpower x a ≤ CoqReals.Rpower x b := by
  unfold CoqReals.Rpower
  have hl : 0 ≤ CoqReals.ln x := by
    rw [CoqReals.ln_of_pos (by linarith)]; exact Real.log_nonneg Hx
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right Hab hl)

/-! ### Weierstrass: locally uniform convergence and its derivatives -/

/-- The partial sums `Lpart N` converge to `L(·, χ)` locally uniformly on `Re s > 0`. -/
theorem Lpart_tendstoLocallyUniformlyOn {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) :
    TendstoLocallyUniformlyOn (fun N s => Lpart p g A N s) (LFun p g A) atTop
      {s : ℂ | 0 < s.re} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  have hx : 0 < x.re := hx
  refine ⟨{s : ℂ | x.re / 2 ≤ s.re ∧ ‖s‖ ≤ ‖x‖ + 1}, ?_,
    CLHolo2.L_tendstoUniformlyOn_box Hp Hg Hord HA (x.re / 2) (‖x‖ + 1) (by linarith)⟩
  apply mem_nhdsWithin_of_mem_nhds
  have h1 : ∀ᶠ y in 𝓝 x, x.re / 2 < y.re :=
    (Complex.continuous_re.tendsto x).eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    (continuous_norm.tendsto x).eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨hy1.le, hy2.le⟩

/-- **On all of `Re s > 0`, `Σ Ldterm s k` converges, to `L'(s, χ)`.** -/
theorem Ldterm_series_deriv {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 0 < s.re) :
    Cseries_cv (Ldterm p g A s) (deriv (LFun p g A) s) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := (Lpart_tendstoLocallyUniformlyOn Hp Hg Hord HA).deriv
    (Eventually.of_forall fun N => (CLHolo1.Lpart_differentiable p g A N).differentiableOn) hU
  have ht := h.tendsto_at (show s ∈ {s : ℂ | 0 < s.re} from Hs)
  rw [Cseries_cv, CUn_cv_iff]
  refine ht.congr fun N => ?_
  exact (CLHolo1.Lpart_holo p g A N s).deriv

/-- `L(·, χ)` has derivative `deriv (LFun p g A) s` at every `Re s > 0`. -/
theorem LFun_hasDerivAt {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 0 < s.re) :
    HasDerivAt (LFun p g A) (deriv (LFun p g A) s) s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((CLHolo2.LFun_differentiableOn Hp Hg Hord HA s Hs).differentiableAt
    (hU.mem_nhds Hs)).hasDerivAt

/-- `LFun_deriv` on the whole half-plane `Re s > 0`. -/
theorem LFun_deriv_halfplane {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 0 < s.re) (D : ℂ)
    (HD : Cseries_cv (Ldterm p g A s) D) : HasDerivAt (LFun p g A) D s := by
  have h1 := (Cseries_cv_iff _ _).1 HD
  have h2 := (Cseries_cv_iff _ _).1 (Ldterm_series_deriv Hp Hg Hord HA s Hs)
  rw [tendsto_nhds_unique h1 h2]
  exact LFun_hasDerivAt Hp Hg Hord HA s Hs

/-- ORACLE: spectral-theory/CLDeriv.v : LFun_deriv.
On `Re s > 1`, if `Σ Ldterm s k` converges to `D`, then `L'(s, χ) = D`. -/
theorem LFun_deriv {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 1 < s.re) (D : ℂ)
    (HD : Cseries_cv (Ldterm p g A s) D) : HasDerivAt (LFun p g A) D s :=
  LFun_deriv_halfplane Hp Hg Hord HA s (by linarith) D HD

/-- `‖Ldterm s k‖ ≤ bl2`-type bound: `log(k+1) (k+1)^{−Re s}`; summable for `Re s > 1`. -/
theorem summable_norm_Ldterm (p g A : ℕ) (s : ℂ) (Hs : 1 < s.re) :
    Summable fun k => ‖Ldterm p g A s k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (CVonMangoldtSeries.summable_blam s Hs)
  have hb : ‖Ldterm p g A s k‖ ≤ Real.log ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s.re) := by
    rw [Ldterm, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (lnS_nonneg k),
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Complex.neg_re]
    calc ‖dchar p g A (k + 1)‖ * (Real.log ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s.re))
        ≤ 1 * (Real.log ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s.re)) := by
          gcongr; exact CharModulus.Cmod_dchar_le p g A (k + 1)
      _ = _ := one_mul _
  refine hb.trans (le_of_eq ?_)
  rw [CVonMangoldtSeries.blam, CoqReals.Rpower_eq_rpow (by positivity)]
  push_cast; ring

/-- **`−L'(s, χ) = Σ_{n ≥ 1} χ(n) log n · n^{−s}`** for `Re s > 1` (absolute `HasSum`). -/
theorem hasSum_neg_deriv_LFun {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 1 < s.re) :
    HasSum (fun k : ℕ => dchar p g A (k + 1) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) *
      ((k + 1 : ℕ) : ℂ) ^ (-s)) (-deriv (LFun p g A) s) := by
  have hsum : Summable (Ldterm p g A s) :=
    Summable.of_norm (summable_norm_Ldterm p g A s Hs)
  have hcv := Ldterm_series_deriv Hp Hg Hord HA s (by linarith)
  have hS : HasSum (Ldterm p g A s) (deriv (LFun p g A) s) :=
    (CSeries.Cseries_cv_iff_hasSum hsum _).1 hcv
  convert hS.neg using 1
  funext k; simp only [Ldterm]; ring

end TDLean.Spectral.CLDeriv
