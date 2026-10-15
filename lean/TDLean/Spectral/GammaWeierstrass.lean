/-
  TDLean.Spectral.GammaWeierstrass

  ORACLE: spectral-theory/GammaWeierstrass.v

  WHAT THE ROCQ FILE PROVES (all 26 results and 11 definitions ported). For real `s > 0`:
  * the calculus input `x − x²/2 ≤ log(1 + x)` for `x ≥ 0` (`ln_lower_bound`, with the
    derivative helpers `affine_d`, `lnd`, `sq_d`);
  * `Wprod s N = ∏_{k=1}^N (1 + s/k) e^{−s/k} = exp(LW s N)` (`Wprod_expLW`) where
    `LW s N = ∑_{k ≤ N} (log(1 + s/k) − s/k)` is decreasing and `≥ −s²` (`LW_ge`, via
    `Lg_lower` and the telescoping majorant `MW_bound`), so it converges (`LW_cv`) to `Winf s`
    and `Wprod s N → e^{Winf s}` (`Wprod_cv`);
  * the regrouping `s(s+1)⋯(s+N) = s N! ∏(1 + s/k)` (`prodshift_RQ`) and
    `∏(1 + s/k) = Wprod s N · e^{s H_N}` (`RQ_Wprod`), so the reciprocal of the Gauss
    sequence `G s N = N^s N!/(s(s+1)⋯(s+N))` is `s · Wprod s N · e^{s(H_N − log N)}`
    (`recip_G_eq`, `N ≥ 1`);
  * **`real_weierstrass`: `Γ(s) · Pval s = 1`**, `Pval s = s e^{Winf s} e^{γ s}`, from the Gauss
    limit (`GammaGaussLimit.gauss_limit_fact`) and `H_N − log N → γ`; hence `Γ(s) ≠ 0`
    (`Gam_ne0`) and `Γ(s) > 0` (`Gam_pos`).

  TRANSCRIPTION (`DICTIONARY.md`). The section variable `s` is an explicit argument, the
  hypothesis `Hs : 0 < s` is passed where used. `INR` is the cast, `fact` is
  `Nat.factorial`, `ln` is `Real.log` (arguments positive), `Un_cv` is
  `Tendsto · atTop (𝓝 ·)`, `derivable_pt_lim` is `HasDerivAt`, `Harm`, `gseq`, `gamma`,
  `prodshift`, `Gam` are the repository's. `G` and `recipG` keep Rocq's `Rpower`
  (`CoqReals.Rpower`), so that `GtimesRecip` holds at `N = 0` as in Rocq (`Rpower 0 s = 1`,
  while `0 ^ s = 0` for mathlib's `rpow`). `Winf := proj1_sig LW_cv` is `⨅ N, LW s N` (the
  limit of a decreasing bounded sequence; `Winf_spec`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Pval_eq_inv_Gamma`: `Pval s = (Real.Gamma s)⁻¹`, `Gam_eq_Gamma`, `gamma` is
    `Real.eulerMascheroniConstant`.
  * `Wprod_eq_prod`: `Wprod s N = ∏_{k < N} (1 + s/(k+1)) e^{−s/(k+1)}` (a `Finset` product).
  * `weierstrass_tendsto`: the Weierstrass product
    `s e^{γ s} ∏_{k=1}^N (1 + s/k) e^{−s/k} → 1/Γ(s)` (`s > 0`).

  FINDINGS. All true as stated, none vacuous. `MW_bound`, `MW_le`, `prodshift_RQ`,
  `wq_rq_exp`, `RQ_Wprod` do not need `s > 0` (only `wq`, `Lg` estimates and the limits do).
  `Gam_pos` was already `GammaReal.Gam_pos` (via mathlib); here it gets the Rocq proof
  (`Gam ≥ 0` and `Gam ≠ 0`). The identity is the real Weierstrass product for `s > 0` only.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaGaussLimit
import TDLean.Spectral.EulerMascheroni
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.GammaWeierstrass

open Real Filter Topology Set
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma Gam_nonneg)
open TDLean.Spectral.GammaExtend (prodshift)
open TDLean.Spectral.HarmonicSum (Harm Harm_rec)
open TDLean.Spectral.EulerMascheroni (gseq gamma gamma_is_limit gamma_eq_eulerMascheroniConstant)

/-! ## The calculus input `x − x²/2 ≤ log(1 + x)` -/

/-- ORACLE: spectral-theory/GammaWeierstrass.v : affine_d. -/
theorem affine_d (c : ℝ) : HasDerivAt (fun t => 1 + t) 1 c := (hasDerivAt_id c).const_add 1

/-- ORACLE: spectral-theory/GammaWeierstrass.v : lnd. -/
theorem lnd (c : ℝ) (hc : 0 < 1 + c) : HasDerivAt (fun t => Real.log (1 + t)) (1 + c)⁻¹ c := by
  have := (affine_d c).log hc.ne'
  simpa [div_eq_mul_inv] using this

/-- ORACLE: spectral-theory/GammaWeierstrass.v : sq_d. -/
theorem sq_d (c : ℝ) : HasDerivAt (fun t => t * t) (1 * c + c * 1) c :=
  (hasDerivAt_id c).mul (hasDerivAt_id c)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : ln_lower_bound. `x − x²/2 ≤ log(1+x)`. -/
theorem ln_lower_bound (x : ℝ) (hx : 0 ≤ x) : x - x * x / 2 ≤ Real.log (1 + x) := by
  set φ : ℝ → ℝ := fun t => Real.log (1 + t) - t + 2⁻¹ * (t * t)
  have hd : ∀ c, 0 ≤ c → HasDerivAt φ ((1 + c)⁻¹ - 1 + 2⁻¹ * (1 * c + c * 1)) c := fun c hc =>
    (((lnd c (by linarith)).sub (hasDerivAt_id c)).add ((sq_d c).const_mul 2⁻¹))
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun c => (1 + c)⁻¹ - 1 + 2⁻¹ * (1 * c + c * 1))
      (fun c hc => (hd c hc).continuousAt.continuousWithinAt) (fun c hc => ?_) (fun c hc => ?_)
    · rw [interior_Ici] at hc
      exact (hd c (le_of_lt hc)).hasDerivWithinAt
    · rw [interior_Ici] at hc
      have hc' : (0 : ℝ) < c := hc
      have : (1 + c)⁻¹ - 1 + 2⁻¹ * (1 * c + c * 1) = c * c / (1 + c) := by
        field_simp; ring
      change 0 ≤ (1 + c)⁻¹ - 1 + 2⁻¹ * (1 * c + c * 1)
      rw [this]; positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [φ, add_zero, Real.log_one, mul_zero] at this
  linarith

/-! ## The partial products -/

section RealWeierstrass

variable (s : ℝ)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : wq. `(1 + s/k) e^{−s/k}`. -/
noncomputable def wq (k : ℕ) : ℝ := (1 + s / k) * Real.exp (-(s / k))

/-- ORACLE: spectral-theory/GammaWeierstrass.v : rq. `1 + s/k`. -/
noncomputable def rq (k : ℕ) : ℝ := 1 + s / k

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Lg. `log(1 + s/k) − s/k`. -/
noncomputable def Lg (k : ℕ) : ℝ := Real.log (1 + s / k) - s / k

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Wprod. `∏_{k=1}^N wq k`. -/
noncomputable def Wprod : ℕ → ℝ
  | 0 => 1
  | M + 1 => Wprod M * wq s (M + 1)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : RQ. `∏_{k=1}^N rq k`. -/
noncomputable def RQ : ℕ → ℝ
  | 0 => 1
  | M + 1 => RQ M * rq s (M + 1)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : LW. `∑_{k=1}^N Lg k`. -/
noncomputable def LW : ℕ → ℝ
  | 0 => 0
  | M + 1 => LW M + Lg s (M + 1)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : MW. `∑_{k=1}^N (s/k)²/2`. -/
noncomputable def MW : ℕ → ℝ
  | 0 => 0
  | M + 1 => MW M + 2⁻¹ * (s / ((M + 1 : ℕ) : ℝ)) ^ 2

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Snpos. -/
theorem Snpos (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity

variable {s}

theorem sdiv_nonneg (Hs : 0 < s) (n : ℕ) : 0 ≤ s / ((n + 1 : ℕ) : ℝ) :=
  div_nonneg Hs.le (Snpos n).le

/-- ORACLE: spectral-theory/GammaWeierstrass.v : rq_pos. -/
theorem rq_pos (Hs : 0 < s) (n : ℕ) : 0 < rq s (n + 1) := by
  have := sdiv_nonneg Hs n; unfold rq; linarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : wq_expLg. -/
theorem wq_expLg (Hs : 0 < s) (n : ℕ) : wq s (n + 1) = Real.exp (Lg s (n + 1)) := by
  have h := rq_pos Hs n
  unfold rq at h
  rw [wq, Lg, sub_eq_add_neg, Real.exp_add, Real.exp_log h]

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Wprod_expLW. -/
theorem Wprod_expLW (Hs : 0 < s) (N : ℕ) : Wprod s N = Real.exp (LW s N) := by
  induction N with
  | zero => simp [Wprod, LW]
  | succ N ih => rw [Wprod, LW, ih, wq_expLg Hs, Real.exp_add]

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Wprod_pos. -/
theorem Wprod_pos (Hs : 0 < s) (N : ℕ) : 0 < Wprod s N := by
  rw [Wprod_expLW Hs]; exact Real.exp_pos _

/-! ## Bounds on the log-terms -/

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Lg_nonpos. -/
theorem Lg_nonpos (Hs : 0 < s) (n : ℕ) : Lg s (n + 1) ≤ 0 := by
  have h := rq_pos Hs n
  unfold rq at h
  have := Real.log_le_sub_one_of_pos h
  unfold Lg; linarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Lg_lower. -/
theorem Lg_lower (Hs : 0 < s) (n : ℕ) :
    -(2⁻¹ * (s / ((n + 1 : ℕ) : ℝ)) ^ 2) ≤ Lg s (n + 1) := by
  have h := ln_lower_bound _ (sdiv_nonneg Hs n)
  unfold Lg; nlinarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : MW_bound. (`s > 0` not needed.) -/
theorem MW_bound (N : ℕ) : MW s N ≤ s * s - s * s / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp [MW]
  | succ N ih =>
    rw [MW]
    set a : ℝ := ((N + 1 : ℕ) : ℝ) with ha_def
    have ha1 : 1 ≤ a := by rw [ha_def]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    have hb : ((N + 1 + 1 : ℕ) : ℝ) = a + 1 := by rw [ha_def]; push_cast; ring
    rw [hb]
    have key : s * s / a - s * s / (a + 1) - 2⁻¹ * (s / a) ^ 2 =
        s ^ 2 * (a - 1) / (2 * a ^ 2 * (a + 1)) := by
      field_simp; ring
    have hnn : 0 ≤ s ^ 2 * (a - 1) / (2 * a ^ 2 * (a + 1)) :=
      div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (by positivity)
    linarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : MW_le. -/
theorem MW_le (N : ℕ) : MW s N ≤ s * s := by
  have := MW_bound (s := s) N
  have : 0 ≤ s * s / ((N + 1 : ℕ) : ℝ) := div_nonneg (mul_self_nonneg s) (Snpos N).le
  linarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : LW_lower. -/
theorem LW_lower (Hs : 0 < s) (N : ℕ) : -MW s N ≤ LW s N := by
  induction N with
  | zero => simp [MW, LW]
  | succ N ih => rw [MW, LW]; have := Lg_lower Hs N; linarith

/-- ORACLE: spectral-theory/GammaWeierstrass.v : LW_ge. -/
theorem LW_ge (Hs : 0 < s) (N : ℕ) : -(s * s) ≤ LW s N := by
  have := LW_lower Hs N; have := MW_le (s := s) N; linarith

theorem LW_anti (Hs : 0 < s) : Antitone (LW s) :=
  antitone_nat_of_succ_le fun N => by rw [LW]; linarith [Lg_nonpos Hs N]

/-! ## Convergence -/

variable (s) in
/-- ORACLE: spectral-theory/GammaWeierstrass.v : Winf. The limit of `LW s` (`⨅ N, LW s N`). -/
noncomputable def Winf : ℝ := ⨅ N, LW s N

theorem Winf_spec (Hs : 0 < s) : Tendsto (LW s) atTop (𝓝 (Winf s)) :=
  tendsto_atTop_ciInf (LW_anti Hs) ⟨-(s * s), by rintro _ ⟨N, rfl⟩; exact LW_ge Hs N⟩

/-- ORACLE: spectral-theory/GammaWeierstrass.v : LW_cv. -/
theorem LW_cv (Hs : 0 < s) : ∃ L, Tendsto (LW s) atTop (𝓝 L) := ⟨_, Winf_spec Hs⟩

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Wprod_cv. -/
theorem Wprod_cv (Hs : 0 < s) : Tendsto (Wprod s) atTop (𝓝 (Real.exp (Winf s))) :=
  ((Real.continuous_exp.tendsto _).comp (Winf_spec Hs)).congr fun N =>
    (Wprod_expLW Hs N).symm

/-! ## The regrouping -/

/-- ORACLE: spectral-theory/GammaWeierstrass.v : prodshift_RQ.
`s(s+1)⋯(s+N) = s · N! · ∏_{k=1}^N (1 + s/k)`. -/
theorem prodshift_RQ (N : ℕ) : prodshift s (N + 1) = s * (N.factorial : ℝ) * RQ s N := by
  induction N with
  | zero => simp [prodshift, RQ]
  | succ N ih =>
    have h : prodshift s (N + 1 + 1) = (s + ((N + 1 : ℕ) : ℝ)) * prodshift s (N + 1) := rfl
    have hN := Snpos N
    rw [h, ih, RQ, rq, Nat.factorial_succ]
    push_cast at hN ⊢
    field_simp
    ring

/-- ORACLE: spectral-theory/GammaWeierstrass.v : wq_rq_exp. -/
theorem wq_rq_exp (n : ℕ) : wq s (n + 1) * Real.exp (s / ((n + 1 : ℕ) : ℝ)) = rq s (n + 1) := by
  rw [wq, rq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- ORACLE: spectral-theory/GammaWeierstrass.v : RQ_Wprod. `∏(1 + s/k) = Wprod s N · e^{s H_N}`. -/
theorem RQ_Wprod (N : ℕ) : RQ s N = Wprod s N * Real.exp (s * Harm N) := by
  induction N with
  | zero => simp [RQ, Wprod, Harm, HarmonicSum.Rls_nil']
  | succ N ih =>
    rw [RQ, Wprod, ih, Harm_rec, mul_add, Real.exp_add, ← wq_rq_exp N, div_eq_mul_inv]
    ring

variable (s) in
/-- ORACLE: spectral-theory/GammaWeierstrass.v : G. `N^s N!/(s(s+1)⋯(s+N))` (Rocq `Rpower`). -/
noncomputable def G (N : ℕ) : ℝ :=
  CoqReals.Rpower (N : ℝ) s * ((N.factorial : ℝ) / prodshift s (N + 1))

variable (s) in
/-- ORACLE: spectral-theory/GammaWeierstrass.v : recipG. `s(s+1)⋯(s+N)/(N^s N!)`. -/
noncomputable def recipG (N : ℕ) : ℝ :=
  prodshift s (N + 1) / (CoqReals.Rpower (N : ℝ) s * (N.factorial : ℝ))

/-- ORACLE: spectral-theory/GammaWeierstrass.v : recip_G_eq.
`1/G_N(s) = s · Wprod s N · e^{s (H_N − log N)}` for `N ≥ 1`. -/
theorem recip_G_eq (N : ℕ) (HN : 1 ≤ N) :
    recipG s N = s * Wprod s N * Real.exp (s * gseq N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast HN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [recipG, prodshift_RQ, RQ_Wprod, gseq, CoqReals.Rpower, CoqReals.ln_of_pos hN, mul_sub,
    Real.exp_sub]
  field_simp

/-- ORACLE: spectral-theory/GammaWeierstrass.v : GtimesRecip. `G s N · recipG s N = 1`. -/
theorem GtimesRecip (Hs : 0 < s) (N : ℕ) : G s N * recipG s N = 1 := by
  have h1 := GammaGaussLimit.prodshift_pos s (N + 1) Hs
  have h2 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h3 := GammaGaussLimit.Rpower_pos (N : ℝ) s
  rw [G, recipG]
  field_simp

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Un_cv_shiftS. -/
theorem Un_cv_shiftS (u : ℕ → ℝ) (l : ℝ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => u (n + 1)) atTop (𝓝 l) :=
  h.comp (tendsto_add_atTop_nat 1)

/-! ## The real Weierstrass identity -/

variable (s) in
/-- ORACLE: spectral-theory/GammaWeierstrass.v : Pval. `s e^{Winf s} e^{γ s}`. -/
noncomputable def Pval : ℝ := s * Real.exp (Winf s) * Real.exp (s * gamma)

/-- ORACLE: spectral-theory/GammaWeierstrass.v : real_weierstrass.
**`Γ(s) · Pval s = 1`** for `s > 0`. -/
theorem real_weierstrass (Hs : 0 < s) : Gam s * Pval s = 1 := by
  have HG : Tendsto (fun n => G s (n + 1)) atTop (𝓝 (Gam s)) := by
    refine (Un_cv_shiftS _ _ (GammaGaussLimit.gauss_limit_fact s Hs)).congr fun n => ?_
    rw [G, CoqReals.Rpower_eq_rpow (by positivity)]
  have Hrecip : Tendsto (fun n => recipG s (n + 1)) atTop (𝓝 (Pval s)) := by
    have hW := (Un_cv_shiftS _ _ (Wprod_cv Hs)).const_mul s
    have hg := (Real.continuous_exp.tendsto _).comp (gamma_is_limit.const_mul s)
    refine (hW.mul hg).congr fun n => ?_
    rw [recip_G_eq (n + 1) (Nat.le_add_left 1 n)]
    simp only [Function.comp]
  have Hprod := HG.mul Hrecip
  have Hone : Tendsto (fun n => G s (n + 1) * recipG s (n + 1)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (GtimesRecip Hs (n + 1)).symm
  exact tendsto_nhds_unique Hprod Hone

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Gam_ne0. -/
theorem Gam_ne0 (Hs : 0 < s) : Gam s ≠ 0 := by
  intro hc; have := real_weierstrass Hs; rw [hc, zero_mul] at this; exact zero_ne_one this

/-- ORACLE: spectral-theory/GammaWeierstrass.v : Gam_pos. -/
theorem Gam_pos (Hs : 0 < s) : 0 < Gam s :=
  lt_of_le_of_ne (Gam_nonneg s) (Gam_ne0 Hs).symm

/-! ## Beyond Rocq: mathlib's language -/

/-- **`Pval s = 1/Γ(s)`** (mathlib's `Real.Gamma`), `s > 0`. -/
theorem Pval_eq_inv_Gamma (Hs : 0 < s) : Pval s = (Real.Gamma s)⁻¹ := by
  rw [← Gam_eq_Gamma s Hs]
  exact (eq_inv_of_mul_eq_one_right (real_weierstrass Hs))

/-- `Wprod` as a `Finset` product. -/
theorem Wprod_eq_prod (N : ℕ) :
    Wprod s N = ∏ k ∈ Finset.range N,
      (1 + s / ((k : ℝ) + 1)) * Real.exp (-(s / ((k : ℝ) + 1))) := by
  induction N with
  | zero => simp [Wprod]
  | succ N ih => rw [Wprod, ih, Finset.prod_range_succ, wq]; push_cast; rfl

/-- **The Weierstrass product.** `s e^{γ s} ∏_{k=1}^N (1 + s/k) e^{−s/k} → 1/Γ(s)` for
`s > 0` (`γ` is mathlib's `eulerMascheroniConstant`). -/
theorem weierstrass_tendsto (Hs : 0 < s) :
    Tendsto (fun N => s * Real.exp (eulerMascheroniConstant * s) *
      ∏ k ∈ Finset.range N, (1 + s / ((k : ℝ) + 1)) * Real.exp (-(s / ((k : ℝ) + 1))))
      atTop (𝓝 (Real.Gamma s)⁻¹) := by
  have hP : (Real.Gamma s)⁻¹ = s * Real.exp (gamma * s) * Real.exp (Winf s) := by
    rw [← Pval_eq_inv_Gamma Hs, Pval, mul_comm gamma s]; ring
  rw [hP, ← gamma_eq_eulerMascheroniConstant]
  exact ((Wprod_cv Hs).const_mul (s * Real.exp (gamma * s))).congr fun N => by
    rw [Wprod_eq_prod]

end RealWeierstrass

end TDLean.Spectral.GammaWeierstrass
