/-
  TDLean.Audit.BridgeBSDSexticAll -- **the functional equation of `y² = x³ + D` for every `D ≠ 0`**, at a
  global minimal model, with root number `±1` and an explicit conductor (classical; item F2 closed).

  * `toC_LB2`, **`FE_of_theta2`**: the theta transformation of the dilated series `c₂ = (aₙ)₂`
    (`c₂(2n) = aₙ`, `c₂(odd) = 0`) at a scale with `32 e^{2ℓ} = 4N` gives the completed `L(W, s)` with
    conductor `N` (`Σ c₂(n) n^{−s} = 2^{−s} L(W, s)`). This removes the condition `N ≥ 32` of `ScaleE`.
  * `scQ2`, `exists_sc2`: the dilated self-dual scale exists for every `Q ≥ 3`; `N_of_C2`, `N_of_K2`.
  * **`sextic_FE_X2`**: for every `k` with `4k + 1` sixth-power free at the tame primes, the FE of
    `L(y² + y = x³ + k, s)` with `N = 3Q²` / `Q²`, `Q = 3^{e₃} tcond|4k + 1|`, **no bound on `Q`**: this
    includes the two conductor-`27` curves `y² + y = x³` (`D = 16`) and `y² + y = x³ − 7` (`D = −432`,
    `x³ + y³ = 1`), the only sixth-power-free `D` with `Q < 6` (`Q = 3`, `ℓ = (1/2) log(27/32) < 0`).
  * `e2_ne_of_sf`: for `D` sixth-power free, `e₂(D) = 0 ⇔ D ≡ 16 (mod 64)` (the `⇒` half, from
    `e2_pow`); so the `y² = x³ + D` route (`sextic_FE`) covers exactly the non-`WX` classes, and there
    `Q = 2^{e₂} 3^{e₃} tcond ≥ 6` automatically.
  * **`sextic_FE_min`**: for every sixth-power-free `D₀ ≠ 0`, the FE of `L(WS D₀, s)` (`WS D₀` the global
    minimal model, `BSDSMinimal.WS_minimal`) with conductor **`NS D₀`** (computable) and `ε = ±1`.
  * **`sextic_FE_all`**: for **every** `D ≠ 0`: `D = u⁶D₀`, `WS D₀` is a global minimal model of
    `y² = x³ + D` (`EQ_change`), and its `L` has the FE with `N = NS D₀`; **`sextic_FE_every_min`**:
    the same for every global minimal model `W'` of `EQ D` (`L_eq_of_minimal`).
  * Ledger: **`ContFEHyp`** (continuation hypothesis *with* functional equation, root number `±1`,
    conductor `N > 0`), `contFE_imp_cont`, **`ledger_sextic_FE_every`**: `ContFEHyp (EQ D)` for every
    `D ≠ 0`; no exception.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDSexticFE
import TDLean.Audit.BridgeBSDSexticGap
import TDLean.Millennium.BSDAdelScale1

namespace TDLean.Audit.BridgeBSDSexticAll

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Audit.BridgeBSDSexticFE
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX.CS.AD (SF6 tcond tW lam3X lamTm s3X f3X k3X e3X k3 e3 s3 f3 lam2 lam3 e2
  thetaFE_X2 sp2_bdS)
open TDLean.Millennium.BSD.SX.CS (delC delK)

/-! ## 1. The dilated series: `Σ c₂(n) n^{−s} = 2^{−s} L(W, s)` and the FE -/

section Two

variable {a : ℕ → ℤ} {B B2 : ℕ} (ha : MCx.CBd a B) (hc2 : MCx.CBd (QG.sp2 a) B2) {W : WeierstrassCurve ℤ}
include ha

theorem toC_LB2 (hcf : ∀ m, a (m + 1) = CF.aN W (m + 1)) {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (QG.sp2 a) hc2 hσ) = (2 : ℂ) ^ (-toC s) * L W (toC s) := by
  set g : ℕ → ℂ := fun n => ((QG.sp2 a n : ℤ) : ℂ) with hg
  set f : ℕ → ℂ := LSeries.term g (toC s) with hf
  have ht : ∀ m, toC (Cx.ofZ (QG.sp2 a (m + 1)) * Cx.npow s m) = f (m + 1) := fun m => by
    rw [hf, LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
      div_eq_mul_inv, Complex.cpow_neg]
    push_cast; rfl
  have h1 := tendsto_dLim (MCx.npowB_dbound hc2 hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound hc2 hσ)
    simpa only [ht] using this
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [ht] at h1
  have hlim : toC (MCx.LB (QG.sp2 a) hc2 hσ) = ∑' n, f (n + 1) := tendsto_nhds_unique h1 h2
  rw [hlim]
  set fA : ℕ → ℂ := LSeries.term (fun n => (an W n : ℂ)) (toC s) with hfA
  have hA : Summable (fun n => fA (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound ha hσ)
    simpa only [toC_termEe hcf] using this
  have hL : L W (toC s) = ∑' n, fA (n + 1) := by
    unfold L LSeries
    change ∑' n, fA n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hA)]
    simp [fA, LSeries.term_zero]
  have hodd : ∀ k : ℕ, f (2 * k + 1 + 1) = (2 : ℂ) ^ (-toC s) * fA (k + 1) := fun k => by
    have e1 : g (2 * k + 1 + 1) = (an W (k + 1) : ℂ) := by
      simp only [hg, QG.sp2]
      rw [if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega, hcf k, aN_eq _ (Nat.succ_pos k)]
    rw [hf, hfA, LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (Nat.succ_ne_zero k), e1,
      show ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    push_cast
    ring
  have heven : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k => by
    rw [hf, LSeries.term_of_ne_zero (by omega)]
    have e0 : g (2 * k + 1) = 0 := by
      simp only [hg, QG.sp2]
      rw [if_neg (by omega)]; simp
    rw [e0, zero_div]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun x y h => by simp only at h; omega
  have hsupp : Function.support (fun n => f (n + 1)) ⊆ Set.range (fun k : ℕ => 2 * k + 1) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact absurd (heven k) hn
    · exact ⟨k, rfl⟩
  rw [← hinj.tsum_eq hsupp]
  simp only [hodd]
  rw [tsum_mul_left, hL]

/-- **The functional equation from the dilated theta transformation**: `Φ_{c₂}` self-dual at a scale with
`32 e^{2ℓ} = 4N`, `c₂ = (aₙ(W))₂`, gives an entire `Λ` with `Λ(2 − s) = ε Λ(s)` and
`Λ(s) = (√N/2π)^s Γ(s) L(W, s)` on `Re s > 3/2`. -/
theorem FE_of_theta2 (sc : MCx.ScaleE) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hcf : ∀ m, a (m + 1) = CF.aN W (m + 1))
    (F : MCx.ThetaFEPE sc ε (QG.sp2 a) hc2) {N : ℝ} (hN : 32 * Real.exp (2 * toReal sc.ℓ) = 4 * N) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hcont := MCx.LamP_continuationE sc ε (QG.sp2 a) hc2 hεε F
  have hdiff : Differentiable ℂ (Lcl sc ε hc2) :=
    differentiable_of_holo (LamEe_respects sc ε hc2) hcont.1
  set G : ℂ → ℂ := fun s => Lcl sc ε hc2 s * Complex.exp (s * BridgeBSDeL.kappaE sc) *
    (Complex.Gamma s)⁻¹ with hGdef
  have hGd : Differentiable ℂ G := (hdiff.mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma
  have hre4 : ∀ z : ℂ, 4 < z.re → G z = (2 : ℂ) ^ (-z) * L W z := fun z hz => by
    obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
    have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
    have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
    have hσ : MCx.SigB 0 (ofC z) := by
      change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
      rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
    have h := toC_respects (hcont.2.2 hσ hS')
    rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
      toC_LB2 ha hc2 hcf, toC_ofC] at h
    have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    simp only [hGdef]
    unfold Lcl
    rw [h]
    have e : Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.Gamma z * ((2 : ℂ) ^ (-z) * L W z) *
        Complex.exp (z * BridgeBSDeL.kappaE sc) * (Complex.Gamma z)⁻¹ =
        (Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.exp (z * BridgeBSDeL.kappaE sc)) *
          ((2 : ℂ) ^ (-z) * L W z) * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hG, mul_one, BridgeBSDeL.kappaE, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have h2d : Differentiable ℂ (fun s : ℂ => (2 : ℂ) ^ (-s)) := fun s =>
    (differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)
  have hAn : AnalyticOnNhd ℂ (fun s => (2 : ℂ) ^ (-s) * L W s) {s | 3 / 2 < s.re} := fun z hz =>
    (h2d.analyticAt z).mul (BridgeBSD800.L_analyticOnNhd W z hz)
  have hEq : ∀ s : ℂ, 3 / 2 < s.re → G s = (2 : ℂ) ^ (-s) * L W s := fun s hs => by
    have hU : G =ᶠ[𝓝 (5 : ℂ)] (fun s => (2 : ℂ) ^ (-s) * L W s) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
      exact hre4 z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hGd.analyticAt z) hAn
      (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
      (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs
  have hN0 : 0 < N := by
    have : 0 < 32 * Real.exp (2 * toReal sc.ℓ) := by positivity
    linarith
  set x : ℝ := Real.sqrt N / (2 * Real.pi) with hxd
  have hx0 : 0 < x := div_pos (Real.sqrt_pos.2 hN0) (by positivity)
  have hlog : Real.log x = toReal sc.ℓ - toReal MCx.lB - Real.log 2 := by
    have hN' : N = 8 * Real.exp (2 * toReal sc.ℓ) := by linarith
    rw [hxd, BridgeBSDCx.toReal_lB, Real.log_div (Real.sqrt_pos.2 hN0).ne' (by positivity),
      Real.log_sqrt hN0.le, hN', Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) Real.pi_pos.ne']
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [h8]
    ring
  refine ⟨Lcl sc ε hc2, hdiff, fun s => ?_, fun s hs => ?_⟩
  · have h := toC_respects (hcont.2.1 (ofC s))
    rw [toC_mul, BridgeBSD800.toC_ofZ] at h
    unfold Lcl
    rw [← h]
    refine toC_respects (LamEe_respects _ _ _ _ _ (cx_eqv_iff.2 ?_))
    rw [toC_ofC, toC_add, toC_neg, BridgeBSD800.toC_two, toC_ofC]
    ring
  · have h := hEq s hs
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    simp only [hGdef] at h
    have hl2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    have hx : ((x : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE sc) * (2 : ℂ) ^ s = 1 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx0.ne'),
        Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_log hx0.le, hlog, hl2,
        BridgeBSDeL.kappaE, toReal_add, toReal_neg, ← Complex.exp_add, ← Complex.exp_add]
      rw [← Complex.exp_zero]
      congr 1
      push_cast
      ring
    have h2s : (2 : ℂ) ^ s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx; exact zero_ne_one hx
    calc Lcl sc ε hc2 s
        = Lcl sc ε hc2 s * ((((x : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE sc) * (2 : ℂ) ^ s) *
            (Complex.Gamma s * (Complex.Gamma s)⁻¹)) := by rw [hx, mul_inv_cancel₀ hG]; ring
      _ = ((x : ℝ) : ℂ) ^ s * Complex.Gamma s * ((2 : ℂ) ^ s *
            (Lcl sc ε hc2 s * Complex.exp (s * BridgeBSDeL.kappaE sc) * (Complex.Gamma s)⁻¹)) := by ring
      _ = ((x : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s := by
          rw [h, Complex.cpow_neg, mul_inv_cancel_left₀ h2s]

end Two

/-! ## 2. The dilated self-dual scales: every `Q ≥ 3` -/

theorem toReal_lnat1 : toReal (R.lnat 1) = Real.log 2 := by
  rw [toReal_lnat]; norm_num

theorem toReal_lnat4 {Q : ℕ} (hQ : 1 ≤ Q) : toReal (R.lnat (4 * Q - 1)) = Real.log (4 * Q) := by
  rw [toReal_lnat]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

theorem log4Q {Q : ℕ} (hQ : 1 ≤ Q) : Real.log (4 * Q) = Real.log (2 * Q) + Real.log 2 := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [show (4 : ℝ) * Q = 2 * Q * 2 by ring]
  exact Real.log_mul (by linarith) (by norm_num)

/-- A scale `ℓ = log 2Q + δ + log 2` with `0 ≤ ℓ ≤ log 4Q`. -/
def scQ2 (Q : ℕ) (hQ : 1 ≤ Q) (d : R)
    (h0 : 0 ≤ toReal (R.lnat (2 * Q - 1)) + toReal d + toReal (R.lnat 1)) (hd : toReal d ≤ 0) :
    MCx.ScaleE where
  ℓ := R.lnat (2 * Q - 1) + d + R.lnat 1
  J := 4 * Q - 1
  K := 4 * Q - 1 + 1
  h0 := le_iff.2 (by
    have hq0 : qR (0 : TDLean.Constructive.Q) = 0 := by
      unfold qR; rw [show (0 : TDLean.Constructive.Q).num = 0 from rfl]; simp
    rw [toReal_ofQ, toReal_add, toReal_add, hq0]; exact h0)
  hJ := by
    refine R.le_trans (le_iff.2 ?_) (Cx.lnat_le_pow _)
    rw [toReal_add, toReal_add, toReal_lnat4 hQ, toReal_lnat2 hQ, toReal_lnat1, log4Q hQ]
    linarith
  hK := by
    refine le_iff.2 ?_
    rw [toReal_exp, toReal_ofQ, qR_mq', toReal_add, toReal_add]
    calc Real.exp (toReal (R.lnat (2 * Q - 1)) + toReal d + toReal (R.lnat 1))
          ≤ Real.exp (toReal (R.lnat (4 * Q - 1))) := by
          refine Real.exp_le_exp.2 ?_
          rw [toReal_lnat4 hQ, toReal_lnat2 hQ, toReal_lnat1, log4Q hQ]
          linarith
      _ = _ := by rw [toReal_lnat, Real.exp_log (by positivity)]; push_cast; ring

/-- **The dilated self-dual scale exists for every `Q ≥ 3`** (both `κ₃`). -/
theorem exists_sc2 (Q : ℕ) (hQ : 3 ≤ Q) (b : Bool) : ∃ sc : MCx.ScaleE,
    (b = false → R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC + R.lnat 1)) ∧
    (b = true → R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delK + R.lnat 1)) := by
  have hL := toReal_lnat2 (Q := Q) (by omega)
  have hQr : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have l128 : Real.log 128 ≤ Real.log ((4 * Q) ^ 2) := Real.log_le_log (by norm_num) (by nlinarith)
  rw [Real.log_pow] at l128
  push_cast at l128
  rw [log4Q (by omega)] at l128
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have l3' : Real.log 3 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
  have l0 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  cases b
  · refine ⟨scQ2 Q (by omega) delC (by rw [hL, toReal_delC, toReal_lnat1]; linarith)
      (by rw [toReal_delC]; linarith), fun _ => R.eqv_refl _, fun h => absurd h (by decide)⟩
  · refine ⟨scQ2 Q (by omega) delK (by rw [hL, toReal_delK, toReal_lnat1]; linarith)
      (by rw [toReal_delK]; linarith), fun h => absurd h (by decide), fun _ => R.eqv_refl _⟩

/-- `κ₃ = 1`, dilated: `32 e^{2ℓ} = 4 · 3Q²`. -/
theorem N_of_C2 {sc : MCx.ScaleE} {Q : ℕ} (hQ : 1 ≤ Q)
    (h : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC + R.lnat 1)) :
    32 * Real.exp (2 * toReal sc.ℓ) = 4 * (3 * (Q : ℝ) ^ 2) := by
  have e := eqv_iff.1 h
  rw [toReal_add, toReal_add, toReal_lnat2 hQ, toReal_delC, toReal_lnat1] at e
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [e, show 2 * (Real.log (2 * Q) + 1 / 2 * (Real.log 3 - Real.log 128) + Real.log 2) =
    ((Real.log ((2 * Q) ^ 2) + Real.log 3) + Real.log (2 ^ 2)) - Real.log 128 by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num),
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  ring

/-- `κ₃ = √−3`, dilated: `32 e^{2ℓ} = 4 · Q²`. -/
theorem N_of_K2 {sc : MCx.ScaleE} {Q : ℕ} (hQ : 1 ≤ Q)
    (h : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delK + R.lnat 1)) :
    32 * Real.exp (2 * toReal sc.ℓ) = 4 * (Q : ℝ) ^ 2 := by
  have e := eqv_iff.1 h
  rw [toReal_add, toReal_add, toReal_lnat2 hQ, toReal_delK, toReal_lnat1] at e
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [e, show 2 * (Real.log (2 * Q) + -(1 / 2 * Real.log 128) + Real.log 2) =
    (Real.log ((2 * Q) ^ 2) + Real.log (2 ^ 2)) - Real.log 128 by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)]
  ring

/-! ## 3. `y² + y = x³ + k` for every `k`, no bound on `Q` -/

theorem e3X_pos (E : ℤ) : 1 ≤ e3X E := by
  unfold e3X SX.CS.AD.e3c; split_ifs <;> norm_num

theorem e3_pos' (D : ℤ) : 1 ≤ e3 D := by
  unfold e3 SX.CS.AD.e3c; split_ifs <;> norm_num

theorem QX_ge3 (E : ℤ) : 3 ≤ QX E := by
  have h3 : 3 ^ 1 ≤ 3 ^ e3X E := Nat.pow_le_pow_right (by norm_num) (e3X_pos E)
  have ht := tcond_pos1 E.natAbs
  unfold QX
  calc 3 = 3 ^ 1 * 1 := by norm_num
    _ ≤ 3 ^ e3X E * tcond E.natAbs := Nat.mul_le_mul h3 ht

/-- **The functional equation of `y² + y = x³ + k`** for every `k` with `4k + 1` sixth-power free at the
tame primes, with no bound on `Q = 3^{e₃(E)} tcond|E|` (so including `Q = 3`, conductor `27`):
`Λ(s) = (√N/2π)^s Γ(s) L(W, s)` entire, `Λ(2 − s) = ε Λ(s)`, `N = 3Q²` (`κ₃ = 1`) or `Q²`,
`ε = s₃(E) λ̃₃(tcond|E|) λ_T(f₃(E)) = ±1`. -/
theorem sextic_FE_X2 (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : SX.ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (if k3X (4 * k + 1) then (QX (4 * k + 1) : ℝ) ^ 2 else 3 * (QX (4 * k + 1) : ℝ) ^ 2) /
            (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.WXc k) s := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_X2 k hsf
  have hQ3 := QX_ge3 (4 * k + 1)
  have hQ1 : 1 ≤ QX (4 * k + 1) := by omega
  obtain ⟨sc, h1, hK⟩ := exists_sc2 _ hQ3 (k3X (4 * k + 1))
  have FA0 := F sc h1 hK
  have hcf := (SXT.L_WX_cont k).1
  have ha := cbd_half (SXT.tX_bd k) hcf
  have h2 : ∀ m, QG.sp2 (SX.thetaG (SX.chiX (4 * k + 1))) (m + 1) =
      2 * QG.sp2 (CF.aN (SX.WXc k)) (m + 1) := fun m => by
    unfold QG.sp2
    by_cases h : (m + 1) % 2 = 0
    · rw [if_pos h, if_pos h]
      obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 2 = j + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
      rw [hj]; exact hcf j
    · rw [if_neg h, if_neg h]; ring
  have FA := SX.CS.thetaFE_two h2 (sp2_bdS (SXT.tX_bd k)) (sp2_bdS ha) FA0
  refine ⟨ε, hε, hεu, ?_⟩
  cases hk : k3X (4 * k + 1)
  · exact FE_of_theta2 ha (sp2_bdS ha) sc hε (fun _ => rfl) FA
      (by rw [if_neg (by decide)]; exact N_of_C2 hQ1 (h1 hk))
  · exact FE_of_theta2 ha (sp2_bdS ha) sc hε (fun _ => rfl) FA
      (by rw [if_pos rfl]; exact N_of_K2 hQ1 (hK hk))

/-! ## 4. The place `2`: `e₂(D) = 0` only in the `WX` class -/

theorem two_adic : ∀ (n : ℕ) (D : ℤ), D.natAbs = n → D ≠ 0 →
    ∃ v : ℕ, ∃ m : ℤ, m % 2 = 1 ∧ D = 2 ^ v * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD
    by_cases h : D % 2 = 1
    · exact ⟨0, D, h, by ring⟩
    · have h2 : D = 2 * (D / 2) := by omega
      have hq0 : D / 2 ≠ 0 := by omega
      have habs : D.natAbs = 2 * (D / 2).natAbs := by
        conv_lhs => rw [h2]
        rw [Int.natAbs_mul]; rfl
      have hpos := Int.natAbs_pos.2 hq0
      obtain ⟨v, m, hm, e⟩ := ih _ (by omega) (D / 2) rfl hq0
      exact ⟨v + 1, m, hm, by rw [h2, e]; ring⟩

/-- For `D` sixth-power free, `e₂(D) = 0` forces `D ≡ 16 (mod 64)` (`v₂(D) = 4`, `D/16 ≡ 1 mod 4`). -/
theorem e2_ne_of_sf {D : ℤ} (hD : D ≠ 0) (hs : BSDSMinimal.SixthPowerFree D) (hex : ¬ D % 64 = 16) :
    e2 D ≠ 0 := by
  obtain ⟨v, m, hm, e⟩ := two_adic _ D rfl hD
  have hv : v ≤ 5 := by
    by_contra hv
    obtain ⟨w, rfl⟩ : ∃ w, v = 6 + w := ⟨v - 6, by omega⟩
    exact hs 2 Nat.prime_two ⟨2 ^ w * m, by rw [e, pow_add]; push_cast; ring⟩
  rw [e, SX.CS.AD.e2_pow v hm]
  intro h
  split_ifs at h with h1 h2 h3
  have hv4 : v = 4 := by omega
  subst hv4
  apply hex
  rw [e]
  norm_num
  omega

/-! ## 5. The minimal model: every sixth-power-free `D₀`, and every `D ≠ 0` -/

/-- The box modulus `Q` of the minimal model of `y² = x³ + D` (`D` sixth-power free). -/
def QS (D : ℤ) : ℕ := if D % 64 = 16 then QX (D / 16) else 2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs)

/-- `κ₃ ≠ 1`? -/
def kS (D : ℤ) : Bool := if D % 64 = 16 then k3X (D / 16) else k3 D

/-- **The conductor** of `y² = x³ + D`, `D` sixth-power free: `Q²` if `κ₃ = √−3`, else `3Q²`
(`N = 3 N(f)`). E.g. `NS 16 = NS (−432) = 27`, `NS 1 = 36`, `NS 2 = 1728`. -/
def NS (D : ℤ) : ℕ := if kS D then QS D ^ 2 else 3 * QS D ^ 2

theorem NS_pos (D : ℤ) : 0 < NS D := by
  have hQ : 0 < QS D := by
    unfold QS
    split_ifs
    · exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (tcond_pos1 _)
    · exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.mul_pos (Nat.pow_pos (by norm_num)) (tcond_pos1 _))
  unfold NS
  split_ifs
  · exact Nat.pow_pos hQ
  · exact Nat.mul_pos (by norm_num) (Nat.pow_pos hQ)

theorem sf6_of {D : ℤ} (hs : BSDSMinimal.SixthPowerFree D) : SF6 D.natAbs := fun l hl _ hd =>
  hs l (Nat.prime_def.2 ⟨hl.1, hl.2⟩) (by
    rw [show (l : ℤ) ^ 6 = ((l ^ 6 : ℕ) : ℤ) by push_cast; ring]
    exact Int.ofNat_dvd_left.2 hd)

/-- **The functional equation at the global minimal model** `WS D₀`, every sixth-power-free `D₀ ≠ 0`,
conductor `NS D₀`, root number `±1`. -/
theorem sextic_FE_min (D₀ : ℤ) (hD₀ : D₀ ≠ 0) (hs : BSDSMinimal.SixthPowerFree D₀) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (NS D₀) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WS D₀) s := by
  by_cases hex : D₀ % 64 = 16
  · set k : ℤ := (D₀ - 16) / 64 with hkd
    have hE : D₀ / 16 = 4 * k + 1 := by omega
    have hsE : BSDSMinimal.SixthPowerFree (4 * k + 1) := fun p hp hd =>
      hs p hp (dvd_trans hd ⟨16, by omega⟩)
    obtain ⟨ε, hε, -, Λ, hd, hfe, hL⟩ := sextic_FE_X2 k (sf6_of hsE)
    refine ⟨ε, hε, Λ, hd, hfe, fun s hs' => ?_⟩
    rw [hL s hs']
    have hW : BSDSMinimal.WS D₀ = SX.WXc k := by
      unfold BSDSMinimal.WS; rw [if_pos hex]; rfl
    have hN : ((NS D₀ : ℕ) : ℝ) =
        (if k3X (4 * k + 1) then (QX (4 * k + 1) : ℝ) ^ 2 else 3 * (QX (4 * k + 1) : ℝ) ^ 2) := by
      unfold NS kS QS
      rw [if_pos hex, if_pos hex, hE]
      cases k3X (4 * k + 1) <;> simp
    rw [hW, hN]
  · have h0 := e2_ne_of_sf hD₀ hs hex
    have hQ6 : 6 ≤ 2 ^ e2 D₀ * (3 ^ e3 D₀ * tcond D₀.natAbs) := by
      have h2 : 2 ^ 1 ≤ 2 ^ e2 D₀ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 h0)
      have h3 : 3 ^ 1 ≤ 3 ^ e3 D₀ := Nat.pow_le_pow_right (by norm_num) (e3_pos' D₀)
      calc 6 = 2 ^ 1 * (3 ^ 1 * 1) := by norm_num
        _ ≤ _ := Nat.mul_le_mul h2 (Nat.mul_le_mul h3 (tcond_pos1 _))
    obtain ⟨ε, hε, -, Λ, hd, hfe, hL⟩ := sextic_FE hD₀ h0 (sf6_of hs) hQ6
    refine ⟨ε, hε, Λ, hd, hfe, fun s hs' => ?_⟩
    rw [hL s hs']
    have hW : BSDSMinimal.WS D₀ = SX.ED D₀ := by
      unfold BSDSMinimal.WS; rw [if_neg hex]
    have hN : ((NS D₀ : ℕ) : ℝ) = (if k3 D₀ then ((2 ^ e2 D₀ * (3 ^ e3 D₀ * tcond D₀.natAbs) : ℕ) : ℝ) ^ 2
        else 3 * ((2 ^ e2 D₀ * (3 ^ e3 D₀ * tcond D₀.natAbs) : ℕ) : ℝ) ^ 2) := by
      unfold NS kS QS
      rw [if_neg hex, if_neg hex]
      cases k3 D₀ <;> simp
    rw [hW, hN]

/-- **The functional equation of `y² = x³ + D` for every `D ≠ 0`**: `D = u⁶D₀` with `D₀` sixth-power free,
`W = WS D₀` is a global minimal model of `y² = x³ + D`, and `Λ(s) = (√N/2π)^s Γ(s) L(W, s)` (`N = NS D₀`)
is entire with `Λ(2 − s) = ε Λ(s)`, `ε = ±1`. No exception. -/
theorem sextic_FE_all (D : ℤ) (hD : D ≠ 0) :
    ∃ u D₀ : ℤ, u ≠ 0 ∧ D = u ^ 6 * D₀ ∧ BSDSMinimal.SixthPowerFree D₀ ∧
      ∃ W : WeierstrassCurve ℤ, W = BSDSMinimal.WS D₀ ∧ IsMinimalModel W (BSDSMinimal.EQ D) ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (NS D₀) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s := by
  obtain ⟨u, D₀, hu, hD₀, hs, e⟩ := BridgeBSDSexticGap.exists_sixth_free _ D rfl hD
  refine ⟨u, D₀, hu, e, hs, BSDSMinimal.WS D₀, rfl, ?_, sextic_FE_min D₀ hD₀ hs⟩
  rw [e, ← BridgeBSDSexticGap.EQ_change u hu D₀]
  exact (BridgeBSDSexticGap.isMinimalModel_smul _).2 (BSDSMinimal.WS_minimal D₀ hD₀ hs)

theorem EQ_elliptic {D : ℤ} (hD : D ≠ 0) : (BSDSMinimal.EQ D).IsElliptic :=
  ⟨by
    rw [BSDSMinimal.EQ_disc]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.2 hD)))⟩

/-- **The same for every global minimal model** `W'` of `y² = x³ + D` (all have the same `L`). -/
theorem sextic_FE_every_min (D : ℤ) (hD : D ≠ 0) (W' : WeierstrassCurve ℤ)
    (hW' : IsMinimalModel W' (BSDSMinimal.EQ D)) :
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧ ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W' s := by
  haveI := EQ_elliptic hD
  obtain ⟨u, D₀, -, -, -, W, -, hW, ε, hε, Λ, hd, hfe, hL⟩ := sextic_FE_all D hD
  refine ⟨NS D₀, NS_pos D₀, ε, hε, Λ, hd, hfe, fun s hs => ?_⟩
  rw [hL s hs, L_eq_of_minimal hW hW']

/-! ## 6. The ledger: continuation *with* functional equation -/

/-- **Continuation hypothesis with functional equation**: some global minimal model `W` of `E` has a
completed `L`-function `Λ(s) = (√N/2π)^s Γ(s) L(W, s)` (`N > 0`) that is entire with `Λ(2 − s) = ±Λ(s)`. -/
def ContFEHyp (E : WeierstrassCurve ℚ) : Prop :=
  ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ ∃ N : ℕ, 0 < N ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re → Λ s = ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s

/-- `ContFEHyp ⇒ ContinuationHyp`: `L(W, s) = Λ(s) (√N/2π)^{−s} / Γ(s)` is entire. -/
theorem contFE_imp_cont {E : WeierstrassCurve ℚ} (h : ContFEHyp E) : ContinuationHyp E := by
  obtain ⟨W, hW, N, hN, ε, -, Λ, hd, -, hL⟩ := h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := Real.sqrt N / (2 * Real.pi) with hxd
  have hx0 : 0 < x := div_pos (Real.sqrt_pos.2 hN0) (by positivity)
  have hxc : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  have hxd' : Differentiable ℂ (fun s : ℂ => ((x : ℝ) : ℂ) ^ (-s)) := fun s =>
    (differentiableAt_id.neg).const_cpow (Or.inl hxc)
  refine ⟨W, hW, fun s => Λ s * ((x : ℝ) : ℂ) ^ (-s) * (Complex.Gamma s)⁻¹,
    (hd.mul hxd').mul Complex.differentiable_one_div_Gamma, fun s hs => ?_⟩
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hxs : ((x : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hxc]; exact Complex.exp_ne_zero _
  show Λ s * ((x : ℝ) : ℂ) ^ (-s) * (Complex.Gamma s)⁻¹ = L W s
  rw [hL s hs, Complex.cpow_neg]
  field_simp

/-- **`ContFEHyp` for every sextic twist** `y² = x³ + D`, `D ≠ 0`: no exception. -/
theorem ledger_sextic_FE_every (D : ℤ) (hD : D ≠ 0) : ContFEHyp (BSDSMinimal.EQ D) := by
  obtain ⟨u, D₀, -, -, -, W, -, hW, ε, hε, Λ, hd, hfe, hL⟩ := sextic_FE_all D hD
  exact ⟨W, hW, NS D₀, NS_pos D₀, ε, hε, Λ, hd, hfe, hL⟩

/-- `ContinuationHyp` for every sextic twist, re-derived from the functional equation. -/
theorem ledger_sextic_cont_FE (D : ℤ) (hD : D ≠ 0) : ContinuationHyp (BSDSMinimal.EQ D) :=
  contFE_imp_cont (ledger_sextic_FE_every D hD)

/-! ## 7. Acceptance: the conductor-`27` curves -/

theorem NS_16 : NS 16 = 27 := by decide +kernel

theorem NS_m432 : NS (-432) = 27 := by decide +kernel

theorem NS_1 : NS 1 = 36 := by decide +kernel

end TDLean.Audit.BridgeBSDSexticAll

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.FE_of_theta2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.FE_of_theta2

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.sextic_FE_X2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.sextic_FE_X2

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.sextic_FE_min' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.sextic_FE_min

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.sextic_FE_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.sextic_FE_all

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.sextic_FE_every_min' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.sextic_FE_every_min

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.ledger_sextic_FE_every' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.ledger_sextic_FE_every

/-- info: 'TDLean.Audit.BridgeBSDSexticAll.NS_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticAll.NS_16
