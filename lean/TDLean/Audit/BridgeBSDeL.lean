/-
  TDLean.Audit.BridgeBSDeL -- **the tower's `Λ` at a general scale continues mathlib's `L(W, s)`; order `0`
  at `s = 1` when `Λ(1)` is apart from `0`; BSD (rank part) for `E_{2p}` and `E_{2pq}` given `Λ(1) # 0`**
  (classical).

  Generic in a `ScaleE` `ℓ` and an integer table `c` with the continuation package of
  `Millennium/BSDeMellin3` (`LamPE sc 1 c hc` entire, `= e^{−w(lB − ℓ)} Γ(w) Σ c(n) n^{−w}` on a right
  half-plane, `c(n) = aₙ(W)`), the argument of `BridgeBSDpL` with `κ = lB − ℓ`:

  * `FE_eq_L`: `F = BSD.L W` on `Re s > 3/2`, `F(s) = Λ(s) e^{sκ}/Γ(s)`;
  * **`BSDAt_of_apartE`**: `BSDAt W E` for any `E` of rank `0`, given `Apart0 (Λ(1))`;
  * **`BSD_E2p_of_apart`**, **`BSD_E2pq_of_apart`**: with `MCx.L_W2p_cf`, `MCx.L_W2pq_cf` (the continuation,
    unconditional) and `BridgeBSDeRank` (descent, minimal model):
    `Apart0 (Λ(1)) → ∃ W, IsMinimalModel W (Ep n) ∧ BSDAt W (Ep n)` for `n = 2p`, `n = 2pq`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDpL
import TDLean.Audit.BridgeBSDeRank
import TDLean.Millennium.BSDeTheta2

namespace TDLean.Audit.BridgeBSDeL

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)

/-- The continuation package of `LamPE sc 1 c hc` with coefficients `aₙ(W)`. -/
structure ContE (sc : MCx.ScaleE) (c : ℕ → ℤ) {B : ℕ} (hc : MCx.CBd c B) (W : WeierstrassCurve ℤ) :
    Prop where
  cf : ∀ m, c (m + 1) = CF.aN W (m + 1)
  holo : ∀ S : Nat, Cx.HoloOn (Cx.Ball S) (fun w _ => MCx.LamPE sc 1 c hc w)
  dir : ∀ {j S : Nat} {w : Cx} (hσ : MCx.SigB j w) (hS : R.Le (Cx.norm w) (R.ofQ (mq S))),
      Cx.Eqv (MCx.LamPE sc 1 c hc w)
        ((Cx.exp (-(w * Cx.ofR (MCx.lB + -sc.ℓ))) * Cx.Gam 1 S w (MCx.zstripB hσ) hS) * MCx.LB c hc hσ)

section

variable (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) {W : WeierstrassCurve ℤ}
  (hC : ContE sc c hc W)

theorem LamE_respects (z w : Cx) (e : Cx.Eqv z w) :
    Cx.Eqv (MCx.LamPE sc 1 c hc z) (MCx.LamPE sc 1 c hc w) :=
  Cx.add_respects (MCx.IvCP_respectsE sc c hc e)
    (Cx.mul_respects (Cx.eqv_refl _) (MCx.IvCP_respectsE sc c hc (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e))))

/-- `Λ` read on `ℂ`. -/
noncomputable def LclE (z : ℂ) : ℂ := toC (MCx.LamPE sc 1 c hc (ofC z))

include hC in
theorem differentiable_LclE : Differentiable ℂ (LclE sc hc) :=
  differentiable_of_holo (LamE_respects sc hc) hC.holo

theorem LclE_toC (w : Cx) : LclE sc hc (toC w) = toC (MCx.LamPE sc 1 c hc w) :=
  toC_respects (LamE_respects sc hc _ _ (cx_eqv_iff.2 (toC_ofC _)))

/-- `κ = lB − ℓ`. -/
noncomputable def kappaE : ℝ := toReal (MCx.lB + -sc.ℓ)

/-- **The classical continuation** `F(s) = Λ(s) e^{sκ} / Γ(s)`. -/
noncomputable def FE (s : ℂ) : ℂ := LclE sc hc s * Complex.exp (s * kappaE sc) * (Complex.Gamma s)⁻¹

include hC in
theorem differentiable_FE : Differentiable ℂ (FE sc hc) :=
  ((differentiable_LclE sc hc hC).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

include hC in
theorem toC_termE (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (c (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an W n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    hC.cf m, aN_eq _ (Nat.succ_pos m), div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

include hC in
theorem toC_LBE {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) : toC (MCx.LB c hc hσ) = L W (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an W n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound hc hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound hc hσ)
    simpa only [toC_termE sc hc hC] using this
  have hL : L W (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termE sc hc hC] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

include hC in
theorem FE_eq_of_re {z : ℂ} (hz : 4 < z.re) : FE sc hc z = L W z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects (hC.dir hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBE sc hc hC, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FE LclE
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.Gamma z * L W z *
      Complex.exp (z * kappaE sc) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.exp (z * kappaE sc)) * L W z *
        (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
  rw [e, mul_inv_cancel₀ hG, mul_one, kappaE, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

include hC in
/-- **`F = BSD.L W` on `Re s > 3/2`.** -/
theorem FE_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FE sc hc s = L W s := by
  have hU : FE sc hc =ᶠ[𝓝 (5 : ℂ)] L W := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FE_eq_of_re sc hc hC hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FE sc hc hC).analyticAt z) (BridgeBSD800.L_analyticOnNhd W)
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

theorem FE_one_ne_zero (a : Cx.Apart0 (MCx.LamPE sc 1 c hc MCx.oneB)) : FE sc hc 1 ≠ 0 := by
  rw [FE, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, LclE_toC]
  exact BridgeBSDpL.toC_ne_zero_of_apart a

include hC in
/-- **Rank-0 BSD at the model `W`**, given the continuation package and `Apart0 (Λ(1))`. -/
theorem BSDAt_of_apartE {E : WeierstrassCurve ℚ} (hE : Module.rank ℤ E.toAffine.Point = 0)
    (a : Cx.Apart0 (MCx.LamPE sc 1 c hc MCx.oneB)) : BSDAt W E :=
  ⟨FE sc hc, differentiable_FE sc hc hC, fun _ hs => FE_eq_L sc hc hC hs, 0, by rw [hE]; rfl,
    by rw [analyticOrderAt_eq_zero.mpr (Or.inr (FE_one_ne_zero sc hc a))]; rfl⟩

end

theorem cont_E2p {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) :
    ContE (MCx.sc2 p (by have := hp.1; omega)) (CF.c2P p) (MCx.c2P_bd (by have := hp.1; omega))
      (CF.Wp (2 * p)) :=
  by have h := MCx.L_W2p_cf hp h4; exact ⟨h.1, h.2.1, fun hσ hS => h.2.2.2 hσ hS⟩

theorem cont_E2pq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (hpq : p ≠ q) :
    ContE (MCx.sc2 (p * q) (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))) (CF.c2PQ p q)
      (MCx.c2PQ_bd (by have := hp.1; omega)) (CF.Wp (2 * (p * q))) :=
  by have h := MCx.L_W2pq_cf hp hq hp4 hq4 hpq; exact ⟨h.1, h.2.1, fun hσ hS => h.2.2.2 hσ hS⟩

/-- **BSD (rank part) for `y² = x³ − (2p)²x`**, `p ≡ 5 (mod 8)` prime, given `Λ_{2p}(1)` apart from `0`. -/
theorem BSD_E2p_of_apart (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 5)
    (a : Cx.Apart0 (MCx.LamE2P p (by have := hp.1; omega) MCx.oneB)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * p)) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * p)) :=
  ⟨CF.Wp (2 * p), BridgeBSDeRank.W2p_minimal hp (by omega),
    BSDAt_of_apartE _ _ (cont_E2p hp (by omega)) (BridgeBSDeRank.E2p_rank hp h8) a⟩

/-- **BSD (rank part) for `y² = x³ − (2pq)²x`**, `p ≠ q` primes `≡ 5 (mod 8)`, given `Λ_{2pq}(1)` apart
from `0`. -/
theorem BSD_E2pq_of_apart (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q)
    (a : Cx.Apart0 (MCx.LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))
      (by have := hp.1; omega) MCx.oneB)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * (p * q))) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * (p * q))) :=
  ⟨CF.Wp (2 * (p * q)), BridgeBSDeRank.W2pq_minimal hp hq (by omega) (by omega) hpq,
    BSDAt_of_apartE _ _ (cont_E2pq hp hq (by omega) (by omega) hpq) (BridgeBSDeRank.E2pq_rank hp hq hp8 hq8 hpq) a⟩

end TDLean.Audit.BridgeBSDeL

/-- info: 'TDLean.Audit.BridgeBSDeL.BSD_E2p_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeL.BSD_E2p_of_apart

/-- info: 'TDLean.Audit.BridgeBSDeL.BSD_E2pq_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeL.BSD_E2pq_of_apart
