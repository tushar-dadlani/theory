import TDLean.Millennium.BSDRVZR1
import TDLean.Millennium.BSDRVZP4
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxZetaPole
import TDLean.Constructive.CxTrigSmall

/-!
# Route T, M1, piece (b5), part 2: the Abel-regularised dual series of the real row is `cot πc/N`, choice-free

For a real class the row `y = 0` (row heights `α = 0`) has the trace-weighted Mellin integrand
`rpE(0, t) Ocl41 P c t = eᵗ Σ_{n ≡ c (N)} n e^{−πn²eᵗ}` (`N = P + 1`), whose dual series (`BSDRVZP1.rp_row`) is
`Σ_{m≥0} φ_m β_m f_{0, β_m}`, with `∫ β f_{0, β} = 1` and `φ_m = 2 sin 2π(m+1)c/N` **not** absolutely summable:
`rs_lim` does not apply. The row is reached as the limit `α → 0` of the rows `rpE(α, t) Ocl41 P c t`, whose
whole-line integrals are (`rs`, `rkK_lim`) the **Abel sums** `Σ_m φ_m e^{−2παβ_m}`. Here, with `α_K = N/(K+1)`
(`rrα`), so that `e^{−2πα_Kβ_m} = e^{−2π(m+1)/(K+1)}`:

* **`rr_term`**: `φ_m e^{−2πα_Kβ_m} = −i(u^{m+1} − v^{m+1})`, `u = e^{2πi(c/N + i/(K+1))}`,
  `v = e^{2πi(Pc/N + i/(K+1))}` (geometric);
* **`rr_dLim`**: `Σ_m φ_m e^{−2πα_Kβ_m} = −i(u S_u − v S_v)` for any `S_u = (1 − u)⁻¹`, `S_v = (1 − v)⁻¹`;
* **`rr_abel`** (the limit `K → ∞`, explicit threshold, via `rr_ue`: `‖u_K − e(c/N)‖ ≤ 16E₁/(K+1)`, stability of
  apartness `rr_apart_near` and `u S_u − e S_e = (u − e) S_u S_e`): `Σ_m φ_m e^{−2πα_Kβ_m} → V₀` for every
  `DBound` witness, with **`V₀ = −i(e S_e − e' S_{e'})`** (`rrV0`, `e = e(c/N)`, `e' = e(−c/N)`);
* **`rr_V0_cot`**: `π V₀ = rcCot(c/N)`, the cotangent of `BSDRVZR1` (`π V₀ sin πc/N = π cos πc/N`).

So the Abel sums of the real row converge to `(1/π)·π cot(πc/N)`; numerically (`scripts/explore/rvz/rvz_real.py`)
the real row integral is `(2/(cQ)) π cot(πā/Q)` and the whole class integral is `row₀ + Σ_{n≠0} rows` to `1e-14`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The regularised dual terms are geometric -/

/-- The point `w = x + i/(K+1)`. -/
abbrev rrW (K : Nat) (x : R) : Cx := ofR x + ofR (R.ofQ (invSucc K)) * I

/-- `α_K = N/(K+1)`, `N = P + 1`. -/
abbrev rrα (P K : Nat) : R := R.ofQ (mq (P + 1) * invSucc K)

/-- **The Abel-regularised dual term** `φ_m e^{−2πα_Kβ_m}` of the row `y = 0`, class `c mod N`. -/
def rrT (P c K m : Nat) : Cx := rpPh P c m * ofR (R.exp (-rkc (rrα P K) (rpB P m)))

theorem rr_ofR_neg (r : R) : Eqv (ofR (-r)) (-ofR r) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by hkq⟩

theorem rr_rkc (a b : Q) : Eqv (ofR (-rkc (R.ofQ a) (R.ofQ b)))
    (-(ofR (R.ofQ (mq 2)) * (piC * (ofR (R.ofQ a) * ofR (R.ofQ b))))) := by
  unfold rkc
  exact eqv_trans (rr_ofR_neg _) (neg_respects (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _)
    (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _))))))

theorem rr_im (K : Nat) (x : R) : R.Eqv (rrW K x).im (R.ofQ (invSucc K)) :=
  RE.eqv [x] (e1 := .add (.const 0) (.add (.mul (.const (invSucc K)) (.const 1)) (.mul (.const 0) (.const 0))))
    (e2 := .const (invSucc K)) fun _ => by hkq

theorem rr_geoH (K : Nat) (x : R) : hkGeoH (exp (c2pi * rrW K x)) 2 (K + 1) :=
  hkGeoH_up (R.le_of_eqv (R.eqv_symm (rr_im K x)))

/-- `u^{m+1} = e((m+1)q) e^{−2πα_Kβ_m}` for `u = e^{2πi(q + i/(K+1))}`. -/
theorem rr_pow (P K : Nat) (q : Q) (m : Nat) :
    Eqv (pow (exp (c2pi * rrW K (R.ofQ q))) (m + 1))
      (ee (R.ofQ (mq (m + 1) * q)) * ofR (R.exp (-rkc (rrα P K) (rpB P m)))) := by
  refine eqv_trans (pow_exp _ _) (eqv_trans (exp_respects ?_) (eqv_trans (exp_add _ _)
    (mul_respects (eqv_refl _) (exp_ofR _))))
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hk_c2pi (eqv_refl _))) ?_
  refine eqv_trans ?_ (eqv_symm (add_respects (mul_respects hk_c2pi (eqv_refl _)) (rr_rkc _ _)))
  exact CE.eqv [piC]
    (e1 := .mul (.const (mq (m + 1))) (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.add (.const q) (.mul (.const (invSucc K)) .ci))))
    (e2 := .add (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.const (mq (m + 1) * q)))
      (.neg (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.const (mq (P + 1) * invSucc K)) (.const (mq (m + 1) * invSucc P)))))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- The two geometric ratios: `u = e^{2πi(c/N + i/(K+1))}`, `v = e^{2πi(Pc/N + i/(K+1))}`. -/
abbrev rrU (P c K : Nat) : Cx := exp (c2pi * rrW K (R.ofQ (mq c * invSucc P)))
abbrev rrV (P c K : Nat) : Cx := exp (c2pi * rrW K (R.ofQ (mq (P * c) * invSucc P)))

/-- **The regularised dual terms are geometric**: `φ_m e^{−2πα_Kβ_m} = −i(u^{m+1} − v^{m+1})`. -/
theorem rr_term (P c K m : Nat) :
    Eqv (rrT P c K m) (-I * (pow (rrU P c K) (m + 1) + -pow (rrV P c K) (m + 1))) := by
  have hu := rr_pow P K (mq c * invSucc P) m
  have hv := rr_pow P K (mq (P * c) * invSucc P) m
  have eu : Eqv (ee (R.ofQ (mq (m + 1) * (mq c * invSucc P)))) (eQ P ((m + 1) * c)) :=
    ee_respects (RE.eqv [] (e1 := .const (mq (m + 1) * (mq c * invSucc P))) (e2 := .const (mq ((m + 1) * c) * invSucc P))
      fun _ => by hkq)
  have ev : Eqv (ee (R.ofQ (mq (m + 1) * (mq (P * c) * invSucc P)))) (eQ P (P * ((m + 1) * c))) :=
    ee_respects (RE.eqv [] (e1 := .const (mq (m + 1) * (mq (P * c) * invSucc P))) (e2 := .const (mq (P * ((m + 1) * c)) * invSucc P))
      fun _ => by hkq)
  refine eqv_trans ?_ (eqv_symm (mul_respects (eqv_refl _) (add_respects (eqv_trans hu (mul_respects eu (eqv_refl _)))
    (neg_respects (eqv_trans hv (mul_respects ev (eqv_refl _)))))))
  unfold rrT rpPh
  exact CE.eqv [eQ P ((m + 1) * c), eQ P (P * ((m + 1) * c)), ofR (R.exp (-rkc (rrα P K) (rpB P m)))]
    (e1 := .mul (.neg (.mul .ci (.add (.var 0) (.neg (.var 1))))) (.var 2))
    (e2 := .mul (.neg .ci) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))))
    (fun _ => by hkce) (fun _ => by hkce)

/-! ## 2. The geometric series -/

/-- `Σ_{m ≤ N} u^{m+1} = (u − u^{N+2}) S` for `(1 − u) S = 1`. -/
theorem rr_geo {u S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -u) * S) (ofR (R.ofQ 1))) :
    ∀ N, Eqv (dsum (fun m => pow u (m + 1)) N) ((u + -pow u (N + 2)) * S)
  | 0 => by
    show Eqv (ofR (R.ofQ 1) * u) ((u + -(ofR (R.ofQ 1) * u * u)) * S)
    refine eqv_trans (CE.eqv [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .mul (.var 0) (.const 1))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (mul_respects (eqv_refl u) (eqv_symm hS)) ?_
    exact CE.eqv [u, S] (e1 := .mul (.var 0) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
      (e2 := .mul (.add (.var 0) (.neg (.mul (.mul (.const 1) (.var 0)) (.var 0)))) (.var 1))
      (fun _ => by hkce) (fun _ => by hkce)
  | N + 1 => by
    show Eqv (dsum (fun m => pow u (m + 1)) N + pow u (N + 2)) ((u + -(pow u (N + 2) * u)) * S)
    have e1 : Eqv (pow u (N + 2)) (pow u (N + 2) * ((ofR (R.ofQ 1) + -u) * S)) :=
      eqv_trans (CE.eqv [pow u (N + 2)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun _ => by hkce) (fun _ => by hkce))
        (mul_respects (eqv_refl _) (eqv_symm hS))
    refine eqv_trans (add_respects (rr_geo hS N) e1) ?_
    exact CE.eqv [u, S, pow u (N + 2)]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)) (.mul (.var 2) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))))
      (e2 := .mul (.add (.var 0) (.neg (.mul (.var 2) (.var 0)))) (.var 1))
      (fun _ => by hkce) (fun _ => by hkce)

theorem rr_dsum_lin (a b : Nat → Cx) (c : Cx) :
    ∀ N, Eqv (dsum (fun m => c * (a m + -b m)) N) (c * (dsum a N + -dsum b N))
  | 0 => eqv_refl _
  | N + 1 => by
    show Eqv (dsum (fun m => c * (a m + -b m)) N + c * (a (N + 1) + -b (N + 1)))
      (c * ((dsum a N + a (N + 1)) + -(dsum b N + b (N + 1))))
    refine eqv_trans (add_respects (rr_dsum_lin a b c N) (eqv_refl _)) ?_
    exact CE.eqv [c, dsum a N, dsum b N, a (N + 1), b (N + 1)]
      (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.mul (.var 0) (.add (.var 3) (.neg (.var 4)))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 2) (.var 4)))))
      (fun _ => by hkce) (fun _ => by hkce)

theorem rr_mul_le {a b c d : R} (h1 : R.Le a b) (h2 : R.Le c d) (hb : R.Le (R.ofQ 0) b) (hc : R.Le (R.ofQ 0) c) :
    R.Le (a * c) (b * d) :=
  R.le_trans (R.mul_le_mul_nonneg h1 hc) (R.mul_le_mul_left' hb h2)

theorem rr_mq_nn (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq n)) := R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)

theorem rr_tail {u S : Cx} {M KS : Nat} (hu : hkGeoH u 2 M) (hn : R.Le (norm S) (R.ofQ (mq KS))) {k N : Nat}
    (hN : (M + 1) * (k + 1) ≤ N + 2) :
    R.Le (norm (pow u (N + 2) * S)) (R.ofQ (mq 2 * invSucc k) * R.ofQ (mq KS)) := by
  have pu : R.Le (norm (pow u (N + 2))) (R.ofQ (mq 2 * invSucc k)) :=
    R.le_trans (hk_pow_le hu _) (R.ofQ_le (Q.mul_le_mul (by unfold Q.Le mq ofInt; decide) (Q.le_refl _)
      (qpw_nonneg M _) (qpw_small M k (N + 2) hN)))
  exact R.le_trans (norm_mul_le _ _) (rr_mul_le pu hn (R.ofQ_le (Q.mul_le_mul (Q.le_refl 0) (by unfold Q.Le mq ofInt; decide)
    (Q.le_refl 0) (invSucc_nonneg k) |> fun h => Q.le_trans (by unfold Q.Le; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; decide) h)) (norm_nonneg _))

/-- **The Abel sum is a difference of geometric series**: if `φ_m e^{−2πα_Kβ_m} = −i(u^{m+1} − v^{m+1})` with
term bounds for `u, v` and inverses `S_u, S_v` of `1 − u, 1 − v`, then `Σ_m = −i(u S_u − v S_v)`. -/
theorem rr_dLim {u v Su Sv : Cx} {M KS : Nat} (hu : hkGeoH u 2 M) (hv : hkGeoH v 2 M)
    (hSu : Eqv ((ofR (R.ofQ 1) + -u) * Su) (ofR (R.ofQ 1))) (hSv : Eqv ((ofR (R.ofQ 1) + -v) * Sv) (ofR (R.ofQ 1)))
    (hnu : R.Le (norm Su) (R.ofQ (mq KS))) (hnv : R.Le (norm Sv) (R.ofQ (mq KS)))
    {f : Nat → Cx} {Kb j : Nat} (hf : DBound f Kb j) (hfe : ∀ m, Eqv (f m) (-I * (pow u (m + 1) + -pow v (m + 1)))) :
    Eqv (dLim f hf) (-I * (u * Su + -(v * Sv))) := by
  refine dLim_eqv_of hf (C := 4 * KS) (fun k => (M + 1) * (k + 1)) fun k N hN => ?_
  have hN0 : (M + 1) * (k + 1) ≤ N := hN
  have hN' : (M + 1) * (k + 1) ≤ N + 2 := Nat.le_trans hN0 (Nat.le_add_right _ _)
  have e : Eqv (dsum f N + -(-I * (u * Su + -(v * Sv)))) (-I * (-(pow u (N + 2) * Su) + pow v (N + 2) * Sv)) := by
    refine eqv_trans (add_respects (eqv_trans (dsum_respects hfe N) (eqv_trans (rr_dsum_lin _ _ _ N)
      (mul_respects (eqv_refl _) (add_respects (rr_geo hSu N) (neg_respects (rr_geo hSv N)))))) (eqv_refl _)) ?_
    exact CE.eqv [u, v, Su, Sv, pow u (N + 2), pow v (N + 2)]
      (e1 := .add (.mul (.neg .ci) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3)))))
        (.neg (.mul (.neg .ci) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
      (e2 := .mul (.neg .ci) (.add (.neg (.mul (.var 4) (.var 2))) (.mul (.var 5) (.var 3))))
      (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) ?_)
  have t := R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (rr_tail hu hnu hN')) (rr_tail hv hnv hN')
  refine R.le_trans (rr_mul_le norm_negI (R.le_trans (norm_add_le _ _) t) (rr_mq_nn 1) (norm_nonneg _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.add (.mul (.const (mq 2 * invSucc k)) (.const (mq KS)))
      (.mul (.const (mq 2 * invSucc k)) (.const (mq KS))))) (e2 := .const (ofInt ((4 * KS : Nat) : Int) * invSucc k))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; ring

/-! ## 3. The limit `K → ∞` -/

/-- `u S_u − e S_e = (u − e) S_u S_e` for inverses `S_u`, `S_e` of `1 − u`, `1 − e`. -/
theorem rr_conv {e u Se Su : Cx} (hSe : Eqv ((ofR (R.ofQ 1) + -e) * Se) (ofR (R.ofQ 1)))
    (hSu : Eqv ((ofR (R.ofQ 1) + -u) * Su) (ofR (R.ofQ 1))) :
    Eqv (u * Su + -(e * Se)) ((u + -e) * Su * Se) := by
  have l : Eqv (u * Su + -(e * Se)) (Su + -Se) := by
    refine eqv_trans (CE.eqv [u, e, Su, Se] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.add (.var 2) (.neg (.mul (.add (.const 1) (.neg (.var 0))) (.var 2))))
        (.neg (.add (.var 3) (.neg (.mul (.add (.const 1) (.neg (.var 1))) (.var 3))))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects hSu)) (neg_respects (add_respects (eqv_refl _) (neg_respects hSe)))) ?_
    exact CE.eqv [Su, Se] (e1 := .add (.add (.var 0) (.neg (.const 1))) (.neg (.add (.var 1) (.neg (.const 1)))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun _ => by hkce) (fun _ => by hkce)
  have r : Eqv ((u + -e) * Su * Se) (Su + -Se) := by
    refine eqv_trans (CE.eqv [u, e, Su, Se] (e1 := .mul (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
      (e2 := .add (.mul (.mul (.add (.const 1) (.neg (.var 1))) (.var 3)) (.var 2))
        (.neg (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.var 3))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (add_respects (mul_respects hSe (eqv_refl _)) (neg_respects (mul_respects hSu (eqv_refl _)))) ?_
    exact CE.eqv [Su, Se] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun _ => by hkce) (fun _ => by hkce)
  exact eqv_trans l (eqv_symm r)

/-- **Apartness is stable**: `‖1 − e‖ ≥ 1/(k+1)` and `‖u − e‖ ≤ 1/(2k+2)` give `‖1 − u‖ ≥ 1/(2k+2)`. -/
def rr_apart_near {e u : Cx} (A : Apart0 (ofR (R.ofQ 1) + -e))
    (h : R.Le (norm (u + -e)) (R.ofQ (invSucc (2 * A.k + 1)))) : Apart0 (ofR (R.ofQ 1) + -u) :=
  ⟨2 * A.k + 1, by
    have t : R.Le (norm (ofR (R.ofQ 1) + -e)) (norm (ofR (R.ofQ 1) + -u) + norm (u + -e)) :=
      R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [u, e] (e1 := .add (.const 1) (.neg (.var 1)))
        (e2 := .add (.add (.const 1) (.neg (.var 0))) (.add (.var 0) (.neg (.var 1)))) (fun _ => by hkce) (fun _ => by hkce))))
        (norm_add_le _ _)
    have t2 := R.le_trans A.bound (R.le_trans t (R.add_le_add (R.le_refl _) h))
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg t2) ?_)
    have : Q.Eqv (invSucc A.k + -invSucc (2 * A.k + 1)) (invSucc (2 * A.k + 1)) := by
      unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; ring
    exact R.eqv_trans (RE.eqv [norm (ofR (R.ofQ 1) + -u)]
      (e1 := .add (.add (.var 0) (.const (invSucc (2 * A.k + 1)))) (.neg (.const (invSucc A.k))))
      (e2 := .add (.var 0) (.neg (.const (invSucc (2 * A.k + 1))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; ring)
      (R.eqv_refl _)⟩

theorem rr_y_eq (P K : Nat) : R.Eqv (rkc (rrα P K) (rpB P 0)) (R.ofQ (mq 2 * invSucc K) * R.pi) := by
  unfold rkc rpB
  exact RE.eqv [R.pi] (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.const (mq (P + 1) * invSucc K)) (.const (mq (0 + 1) * invSucc P)))))
    (e2 := .mul (.const (mq 2 * invSucc K)) (.var 0)) fun _ => by hkq

theorem rr_q2K_nn (K : Nat) : Q.Le 0 (mq 2 * invSucc K) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem rr_y_nn (P K : Nat) : R.Le (R.ofQ 0) (rkc (rrα P K) (rpB P 0)) :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (rr_q2K_nn K)) rc_pi_nn) (R.eqv_symm (rr_y_eq P K))

theorem rr_y_le (P K : Nat) : R.Le (rkc (rrα P K) (rpB P 0)) (R.ofQ (mq 8 * invSucc K)) :=
  R.le_of_eqv_of_le (rr_y_eq P K) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (rr_q2K_nn K)) R.pi_le_four)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2 * invSucc K)) (.const 4)) (e2 := .const (mq 8 * invSucc K))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; ring)))

theorem rr_q8_le {K : Nat} (hK : 8 ≤ K) : Q.Le (mq 8 * invSucc K) (mq 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **`‖u_K − e‖ ≤ 16E/(K+1)`**: `u_K = e^{2πi(q + i/(K+1))}` against `e = e(q)`, given `|eˣ − 1| ≤ E|x|` on `[−1, 1]`. -/
theorem rr_ue {E : Nat}
    (hE : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq 1)) → R.Le (R.abs (R.exp x + -R.ofQ 1)) (R.ofQ (mq E) * R.abs x))
    (P K : Nat) (hK : 8 ≤ K) (q : Q) :
    R.Le (norm (exp (c2pi * rrW K (R.ofQ q)) + -ee (R.ofQ q))) (R.ofQ (mq (16 * E) * invSucc K)) := by
  have hp : Eqv (ofR (R.ofQ 1) * exp (c2pi * rrW K (R.ofQ q)))
      (ee (R.ofQ (mq (0 + 1) * q)) * ofR (R.exp (-rkc (rrα P K) (rpB P 0)))) := rr_pow P K q 0
  have hu : Eqv (exp (c2pi * rrW K (R.ofQ q))) (ee (R.ofQ q) * ofR (R.exp (-rkc (rrα P K) (rpB P 0)))) :=
    eqv_trans (CE.eqv [exp (c2pi * rrW K (R.ofQ q))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      (fun _ => by hkce) (fun _ => by hkce)) (eqv_trans hp (mul_respects (ee_respects (RE.eqv []
        (e1 := .const (mq (0 + 1) * q)) (e2 := .const q) fun _ => by hkq)) (eqv_refl _)))
  have e : Eqv (exp (c2pi * rrW K (R.ofQ q)) + -ee (R.ofQ q))
      (ee (R.ofQ q) * ofR (R.exp (-rkc (rrα P K) (rpB P 0)) + -R.ofQ 1)) := by
    refine eqv_trans (add_respects hu (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ee (R.ofQ q), ofR (R.exp (-rkc (rrα P K) (rpB P 0)))]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.const 1))))
      (fun _ => by hkce) (fun _ => by hkce)) (mul_respects (eqv_refl _) ?_)
    exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by hkq⟩
  have hy0 := rr_y_nn P K
  have hy1 := rr_y_le P K
  have hay : R.Eqv (R.abs (-rkc (rrα P K) (rpB P 0))) (rkc (rrα P K) (rpB P 0)) :=
    R.eqv_trans (TDLean.Constructive.R.abs_neg_eqv _) (R.abs_of_nonneg hy0)
  have hx1 : R.Le (R.abs (-rkc (rrα P K) (rpB P 0))) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le hay (R.le_trans hy1 (R.ofQ_le (rr_q8_le hK)))
  have hr : R.Le (norm (ofR (R.exp (-rkc (rrα P K) (rpB P 0)) + -R.ofQ 1))) (R.ofQ (mq E) * R.ofQ (mq 8 * invSucc K)) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (hE _ hx1) (R.mul_le_mul_left' (rr_mq_nn E) (R.le_of_eqv_of_le hay hy1)))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (rr_mul_le (norm_ee_le _) hr (rr_mq_nn 2) (norm_nonneg _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq E)) (.const (mq 8 * invSucc K))))
    (e2 := .const (mq (16 * E) * invSucc K)) fun _ => by hkq

theorem rr_q_small {n j K : Nat} (h : n * (j + 1) ≤ K + 1) : Q.Le (mq n * invSucc K) (invSucc j) := by
  have h' : ((n * (j + 1) : Nat) : Int) ≤ ((K + 1 : Nat) : Int) := Int.ofNat_le.2 h
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  rw [show (n : Int) * 1 * ((j : Int) + 1) = ((n * (j + 1) : Nat) : Int) from by push_cast; ring]
  omega

/-- **The Abel limit, generic form**: with `e = e(q)`, `e' = e(q')` (`1 − e`, `1 − e'` apart from `0`) and terms
`f_K(m) = −i(u_K^{m+1} − v_K^{m+1})`, `u_K = e^{2πi(q + i/(K+1))}`, `v_K = e^{2πi(q' + i/(K+1))}`:
`Σ_m f_K(m) → −i(e S_e − e' S_{e'})` as `K → ∞`, with an explicit threshold. -/
theorem rr_abel_gen {E : Nat}
    (hE : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq 1)) → R.Le (R.abs (R.exp x + -R.ofQ 1)) (R.ofQ (mq E) * R.abs x))
    (P : Nat) {q q' : Q} (A : Apart0 (ofR (R.ofQ 1) + -ee (R.ofQ q))) (A' : Apart0 (ofR (R.ofQ 1) + -ee (R.ofQ q')))
    (f : Nat → Nat → Cx)
    (hfe : ∀ K m, Eqv (f K m) (-I * (pow (exp (c2pi * rrW K (R.ofQ q))) (m + 1) + -pow (exp (c2pi * rrW K (R.ofQ q'))) (m + 1))))
    (k : Nat) : ∃ K0, ∀ K, K0 ≤ K → ∀ {Kb j : Nat} (hf : DBound (f K) Kb j),
      R.Le (norm (dLim (f K) hf + -(-I * (ee (R.ofQ q) * inv _ A + -(ee (R.ofQ q') * inv _ A')))))
        (R.ofQ (invSucc k)) := by
  refine ⟨8 + 16 * E * (2 * A.k + 2) + 16 * E * (2 * A'.k + 2) +
    16 * E * (2 * ((2 * (2 * A.k + 2) + 2 * (2 * A'.k + 2)) * (2 * (2 * A.k + 2) + 2 * (2 * A'.k + 2)))) * (k + 1),
    fun K hK Kb j hf => ?_⟩
  generalize hKS : 2 * (2 * A.k + 2) + 2 * (2 * A'.k + 2) = KS at hK
  have hK8 : 8 ≤ K := by omega
  have c1 : 16 * E * (2 * A.k + 1 + 1) ≤ K + 1 := by
    have : 16 * E * (2 * A.k + 2) ≤ K := by omega
    exact Nat.le_succ_of_le this
  have c2 : 16 * E * (2 * A'.k + 1 + 1) ≤ K + 1 := by
    have : 16 * E * (2 * A'.k + 2) ≤ K := by omega
    exact Nat.le_succ_of_le this
  have c3 : 16 * E * (2 * (KS * KS)) * (k + 1) ≤ K + 1 := by
    have : 16 * E * (2 * (KS * KS)) * (k + 1) ≤ K := by omega
    exact Nat.le_succ_of_le this
  have du := rr_ue hE P K hK8 q
  have dv := rr_ue hE P K hK8 q'
  let Au := rr_apart_near A (R.le_trans du (R.ofQ_le (rr_q_small c1)))
  let Av := rr_apart_near A' (R.le_trans dv (R.ofQ_le (rr_q_small c2)))
  have mono : ∀ {a b : Nat}, a ≤ b → R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) := fun h =>
    R.ofQ_le (by unfold Q.Le mq ofInt; simp only; push_cast; omega)
  have nu : R.Le (norm (inv _ Au)) (R.ofQ (mq KS)) := R.le_trans (norm_inv_le _ Au) (mono (show 2 * (2 * A.k + 1 + 1) ≤ KS by omega))
  have nv : R.Le (norm (inv _ Av)) (R.ofQ (mq KS)) := R.le_trans (norm_inv_le _ Av) (mono (show 2 * (2 * A'.k + 1 + 1) ≤ KS by omega))
  have ne : R.Le (norm (inv _ A)) (R.ofQ (mq KS)) := R.le_trans (norm_inv_le _ A) (mono (show 2 * (A.k + 1) ≤ KS by omega))
  have ne' : R.Le (norm (inv _ A')) (R.ofQ (mq KS)) := R.le_trans (norm_inv_le _ A') (mono (show 2 * (A'.k + 1) ≤ KS by omega))
  have hD := rr_dLim (rr_geoH K (R.ofQ q)) (rr_geoH K (R.ofQ q')) (mul_inv _ Au) (mul_inv _ Av) nu nv hf (hfe K)
  have e : Eqv (dLim (f K) hf + -(-I * (ee (R.ofQ q) * inv _ A + -(ee (R.ofQ q') * inv _ A'))))
      (-I * ((exp (c2pi * rrW K (R.ofQ q)) + -ee (R.ofQ q)) * inv _ Au * inv _ A
        + -((exp (c2pi * rrW K (R.ofQ q')) + -ee (R.ofQ q')) * inv _ Av * inv _ A'))) := by
    refine eqv_trans (add_respects hD (eqv_refl _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects (rr_conv (mul_inv _ A) (mul_inv _ Au))
      (neg_respects (rr_conv (mul_inv _ A') (mul_inv _ Av)))))
    exact CE.eqv [exp (c2pi * rrW K (R.ofQ q)), inv _ Au, ee (R.ofQ q), inv _ A,
        exp (c2pi * rrW K (R.ofQ q')), inv _ Av, ee (R.ofQ q'), inv _ A']
      (e1 := .add (.mul (.neg .ci) (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 4) (.var 5)))))
        (.neg (.mul (.neg .ci) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.var 6) (.var 7)))))))
      (e2 := .mul (.neg .ci) (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
        (.neg (.add (.mul (.var 4) (.var 5)) (.neg (.mul (.var 6) (.var 7)))))))
      (fun _ => by hkce) (fun _ => by hkce)
  have b3 : ∀ {X Y Z : Cx} {x : R}, R.Le (norm X) x → R.Le (norm Y) (R.ofQ (mq KS)) → R.Le (norm Z) (R.ofQ (mq KS)) →
      R.Le (R.ofQ 0) x → R.Le (norm (X * Y * Z)) (x * (R.ofQ (mq KS) * R.ofQ (mq KS))) := fun {X Y Z x} hX hY hZ hx =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (rr_mul_le (R.le_trans (norm_mul_le _ _) (rr_mul_le hX hY hx (norm_nonneg _)))
      hZ (R.mul_nonneg hx (rr_mq_nn _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [x]
        (e1 := .mul (.mul (.var 0) (.const (mq KS))) (.const (mq KS))) (e2 := .mul (.var 0) (.mul (.const (mq KS)) (.const (mq KS))))
        fun _ => by hkq)))
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (mq (16 * E) * invSucc K)) :=
    R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have t := R.add_le_add (b3 du nu ne hx0) (R.le_of_eqv_of_le (norm_neg _) (b3 dv nv ne' hx0))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (rr_mul_le norm_negI (R.le_trans (norm_add_le _ _) t) (rr_mq_nn 1) (norm_nonneg _)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.add (.mul (.const (mq (16 * E) * invSucc K)) (.mul (.const (mq KS)) (.const (mq KS))))
      (.mul (.const (mq (16 * E) * invSucc K)) (.mul (.const (mq KS)) (.const (mq KS))))))
    (e2 := .const (mq (16 * E * (2 * (KS * KS))) * invSucc K)) fun _ => by hkq)) (R.ofQ_le (rr_q_small c3))

/-! ## 4. The real row: `Σ_m φ_m e^{−2πα_Kβ_m} → cot(πc/N)` -/

theorem rr_xlo {P c : Nat} (hc0 : 0 < c) : R.Le (R.ofQ (invSucc P)) (R.ofQ (mq c * invSucc P)) :=
  R.ofQ_le (rc_q_lo (P := P) (a := c) hc0)

theorem rr_xhi {P c : Nat} (hc : c ≤ P) : R.Le (R.ofQ (mq c * invSucc P)) (R.ofQ 1 + -R.ofQ (invSucc P)) :=
  R.le_trans (R.ofQ_le (rc_q_hi (P := P) (a := c) hc))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -invSucc P)) (e2 := .add (.const 1) (.neg (.const (invSucc P))))
      fun _ => by hkq))

/-- `1 − e(c/N)` is apart from `0` (`0 < c < N`). -/
def rrA {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) : Apart0 (ofR (R.ofQ 1) + -ee (R.ofQ (mq c * invSucc P))) :=
  rc_apart (K := P) (by omega) (rr_xlo hc0) (rr_xhi (by omega))

theorem rr_xshift {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) :
    Eqv (ee (R.ofQ (mq (P * c) * invSucc P))) (ee (R.ofQ (mq (P + 1 - c) * invSucc P))) := by
  have hq : Q.Eqv (mq (P * c) * invSucc P) (mq (P + 1 - c) * invSucc P + mq (c - 1)) := by
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, P = c0 + d := ⟨P - c0, by omega⟩
    rw [show c0 + d + 1 - (c0 + 1) = d by omega, show c0 + 1 - 1 = c0 by omega]
    unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den]
    push_cast; ring
  refine eqv_trans (ee_respects (R.eqv_trans (R.ofQ_eqv hq) (RE.eqv [] (e1 := .const (mq (P + 1 - c) * invSucc P + mq (c - 1)))
    (e2 := .add (.const (mq (P + 1 - c) * invSucc P)) (.const (mq (c - 1)))) fun _ => Q.eqv_refl _))) ?_
  exact eqv_trans (eqv_symm (ee_add _ _)) (eqv_trans (mul_respects (eqv_refl _) (ee_nat _)) (mul_one_eqv' _))

/-- `1 − e(Pc/N) = 1 − e(−c/N)` is apart from `0`. -/
def rrA' {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) : Apart0 (ofR (R.ofQ 1) + -ee (R.ofQ (mq (P * c) * invSucc P))) :=
  Apart0.congr (rc_apart (K := P) (x := R.ofQ (mq (P + 1 - c) * invSucc P)) (by omega) (rr_xlo (by omega)) (rr_xhi (by omega)))
    (add_respects (eqv_refl _) (neg_respects (eqv_symm (rr_xshift hc0 hc))))

/-- **The value** `V₀ = −i(e S_e − e' S_{e'}) = cot(πc/N)`. -/
def rrV0 {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) : Cx :=
  -I * (ee (R.ofQ (mq c * invSucc P)) * inv _ (rrA hc0 hc) + -(ee (R.ofQ (mq (P * c) * invSucc P)) * inv _ (rrA' hc0 hc)))

/-- **The Abel limit of the real row**: `Σ_{m≥0} φ_m e^{−2πα_Kβ_m} → V₀` as `K → ∞`. -/
theorem rr_abel {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) (k : Nat) :
    ∃ K0, ∀ K, K0 ≤ K → ∀ {Kb j : Nat} (hf : DBound (rrT P c K) Kb j),
      R.Le (norm (dLim (rrT P c K) hf + -rrV0 hc0 hc)) (R.ofQ (invSucc k)) :=
  rr_abel_gen (E := Cx.E1) (fun _ hx => R.exp_sub_one_abs hx) P (rrA hc0 hc) (rrA' hc0 hc) (fun K m => rrT P c K m)
    (fun K m => rr_term P c K m) k

/-- `e' S_{e'} = −S_e` when `e e' = 1`. -/
theorem rr_neg_inv {e e' S S' : Cx} (hee : Eqv (e * e') (ofR (R.ofQ 1)))
    (hS : Eqv ((ofR (R.ofQ 1) + -e) * S) (ofR (R.ofQ 1))) (hS' : Eqv ((ofR (R.ofQ 1) + -e') * S') (ofR (R.ofQ 1))) :
    Eqv (e' * S') (-S) := by
  refine eqv_trans (CE.eqv [e' * S'] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm hS)) ?_
  refine eqv_trans (CE.eqv [e, e', S, S'] (e1 := .mul (.mul (.var 1) (.var 3)) (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)))
    (e2 := .mul (.mul (.add (.var 1) (.neg (.mul (.var 0) (.var 1)))) (.var 3)) (.var 2)) (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (mul_respects (add_respects (eqv_refl _) (neg_respects hee)) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [e', S, S'] (e1 := .mul (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.var 1))
    (e2 := .neg (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (neg_respects (mul_respects hS' (eqv_refl _))) ?_
  exact CE.eqv [S] (e1 := .neg (.mul (.const 1) (.var 0))) (e2 := .neg (.var 0)) (fun _ => by hkce) (fun _ => by hkce)

theorem rr_ee_prod (P c : Nat) :
    Eqv (ee (R.ofQ (mq c * invSucc P)) * ee (R.ofQ (mq (P * c) * invSucc P))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_add _ _) (eqv_trans (ee_respects (RE.eqv []
    (e1 := .add (.const (mq c * invSucc P)) (.const (mq (P * c) * invSucc P))) (e2 := .const (mq c)) fun _ => by hkq)) (ee_nat c))

theorem rr_V0_gen {e e' S S' : Cx} (hee : Eqv (e * e') (ofR (R.ofQ 1)))
    (hS : Eqv ((ofR (R.ofQ 1) + -e) * S) (ofR (R.ofQ 1))) (hS' : Eqv ((ofR (R.ofQ 1) + -e') * S') (ofR (R.ofQ 1))) :
    Eqv (piC * (-I * (e * S + -(e' * S')))) (-(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (e * S))) := by
  have hn := rr_neg_inv hee hS hS'
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hn)))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects hS (eqv_refl _)))
  exact CE.eqv [piC, e, S]
    (e1 := .mul (.var 0) (.mul (.neg .ci) (.add (.mul (.var 1) (.var 2)) (.neg (.neg (.var 2))))))
    (e2 := .mul (.neg (.mul .ci (.var 0))) (.add (.mul (.add (.const 1) (.neg (.var 1))) (.var 2)) (.mul (.const 2) (.mul (.var 1) (.var 2)))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **`π V₀ = π cot(πc/N)`**: `π V₀` is the explicit cotangent `rcCot (c/N)` of `BSDRVZR1`, so
`π V₀ sin(πc/N) = π cos(πc/N)` (`rc_cot`). -/
theorem rr_V0_cot {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) :
    Eqv (piC * rrV0 hc0 hc) (rcCot (R.ofQ (mq c * invSucc P)) (rrA hc0 hc)) :=
  rr_V0_gen (rr_ee_prod P c) (mul_inv _ (rrA hc0 hc)) (mul_inv _ (rrA' hc0 hc))

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rrT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rrT

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_ofR_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_ofR_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_rkc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_rkc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_geoH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_geoH

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_pow

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_term

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_geo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_dsum_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_dsum_lin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_mul_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_mq_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_mq_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_dLim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_conv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_apart_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_apart_near

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_y_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_y_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_q2K_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_q2K_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_y_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_y_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_y_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_y_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_q8_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_q8_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_ue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_ue

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_q_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_q_small

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_abel_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_abel_gen

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_xlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_xlo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_xhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_xhi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rrA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rrA

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_xshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_xshift

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rrA'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rrA'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rrV0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rrV0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_abel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_abel

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_neg_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_neg_inv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_ee_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_ee_prod

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_V0_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_V0_gen

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rr_V0_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rr_V0_cot
