import TDLean.Constructive.CxTheta1
import TDLean.Constructive.CxLineTrunc
import TDLean.Constructive.FTCReal
import TDLean.Constructive.MVI
import TDLean.Constructive.FTCPos
import TDLean.Constructive.Arctan
import TDLean.Constructive.DerivRules
import TDLean.Constructive.ExpUC
import Mathlib.Tactic.Ring

/-!
# Route T, M1, piece (b2), part 1: the Gaussian antiderivative at real points, choice-free

For the `K`-Bessel integral `∫₀^∞ T^{−3/2} e^{−π(α²T + β²/T)} dT = β^{−1} e^{−2παβ}` (`BSDRVZK2`) the
substitution `v = α e^{u/2} − β e^{−u/2}` (Cauchy–Schlömilch) is done through the fundamental theorem of
calculus: `u ↦ Φ(v(u))` has derivative `e^{−πv²} v'`, where `Φ(x) = ∫^x e^{−πt²} dt` at **real** `x`. This
file provides `Φ`:

* `rkG t = e^{−πt²}` and the bridge `gG 0 0 u = rkG u` to the library Gaussian (`Cx.gA_one : ∫_ℝ e^{−πu²} = 1`);
* **`rkPhi K x`** `= ∫_{−(K+1)}^x e^{−πt²} dt` (`R.Gr`), with `Φ' = e^{−πx²}` on `[−M, M]`, `2M + 4 ≤ K`
  (`rkPhi_deriv`);
* **monotonicity** `x ≤ y ⇒ Φ x ≤ Φ y` (`rkPhi_mono`, from the mean value inequality for `Φ(x) − x/2`,
  whose derivative lies in `[−1/2, 1/2]`);
* at rational points `Φ(b) − Φ(a) = ∫ₐᵇ e^{−πt²}` (`rkPhi_sub_ofQ`);
* **the Gaussian tails** (`rkPhi_tail`): for integers `T ≤ X`, `|Φ(T+1) − Φ(−(T+1)) − 1| ≤ 4/(k+1)` once
  `T ≥ T₀(k)` (`Cx.LInt_trunc` with `Cx.gA_one`), and hence for **real** `X ≥ T+1`, `Y ≤ −(T+1)`:
  `|Φ(X) − Φ(Y) − 1| ≤ 12/(k+1)`, and for real `X, Y ≥ T+1`: `|Φ(X) − Φ(Y)| ≤ 8/(k+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- Rational ring normalisation with `mq`, `ofInt`, `invSucc` and the numerals `0, 1, 2, 4`. -/
macro "rkq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; (try push_cast); (try ring)))

/-! ## 1. The Gaussian `e^{−πt²}` -/

/-- The Gaussian `e^{−πt²}`. -/
def rkG (t : R) : R := R.exp (-(R.pi * (t * t)))

theorem rkG_resp {x y : R} (h : R.Eqv x y) : R.Eqv (rkG x) (rkG y) :=
  R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects h h)))

theorem rkG_nonneg (t : R) : R.Le (R.ofQ 0) (rkG t) := R.exp_nonneg _

theorem rk_pi_nonneg : R.Le (R.ofQ 0) R.pi :=
  R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem rkG_le_one (t : R) : R.Le (rkG t) (R.ofQ 1) := by
  have h0 : R.Le (R.ofQ 0) (R.pi * (t * t)) := R.mul_nonneg rk_pi_nonneg (R.mul_self_nonneg t)
  have h1 : R.Le (-(R.pi * (t * t))) (R.ofQ 0) :=
    R.le_of_le_of_eqv (R.neg_le_neg h0) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)
  exact R.le_trans (R.exp_mono h1) (R.le_of_eqv R.exp_zero)

theorem rkG_abs_le (t : R) : R.Le (R.abs (rkG t)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (rkG_nonneg t))
    (R.le_trans (rkG_le_one t) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

/-- `−|x| ≤ x`. -/
theorem rk_neg_abs_le (x : R) : R.Le (-R.abs x) x :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))))
    (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc))

/-- **The bridge** to the library Gaussian: `gG 0 0 u = e^{−πu²}`. -/
theorem gG00_eqv (u : R) : Eqv (gG 0 0 u) (ofR (rkG u)) := by
  have hx1 : Q.Eqv (gx 0 0) 1 := by unfold gx qr Q.Eqv mq ofInt invSucc; decide
  refine eqv_trans (exp_respects ?_) (exp_ofR _)
  refine ⟨?_, ?_⟩
  · change R.Eqv (-((R.pi * R.ofQ (gx 0 0)) * (u * u + -(R.ofQ 0 * R.ofQ 0)) +
      -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u)))) (-(R.pi * (u * u)))
    refine R.eqv_trans (R.neg_respects (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.ofQ_eqv hx1)) (R.eqv_refl _)) (R.eqv_refl _))) ?_
    exact RE.eqv [R.pi, u] (e1 := .neg (.add (.mul (.mul (.var 0) (.const 1)) (.add (.mul (.var 1) (.var 1))
      (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0))
      (.mul (.const 0) (.var 1)))))))
      (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qringc
  · change R.Eqv (-((R.pi * R.ofQ (gx 0 0)) * (u * R.ofQ 0 + R.ofQ 0 * u) +
      R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0)))) (R.ofQ 0)
    exact RE.eqv [R.pi * R.ofQ (gx 0 0), u] (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0))
      (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1))
      (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := .const 0) fun v => by qringc

/-- Uniform continuity of `e^{−πt²}` on `[−M, M]`, inherited from the library Gaussian. -/
theorem rkG_ucOn (M : Nat) : R.UCOn rkG M (fun k => gLip (4 * (0 + 1)) (M + 0) * (k + 1)) := by
  intro k x y hx hy hxy
  have h : R.Le (norm (gG 0 0 x + -gG 0 0 y)) (R.ofQ (invSucc k)) := gG_locuc 0 0 M k x y hx hy hxy
  have h2 : R.Le (R.abs (gG 0 0 x + -gG 0 0 y).re) (norm (gG 0 0 x + -gG 0 0 y)) := Cx.abs_re_le _
  have e : R.Eqv (R.abs (gG 0 0 x + -gG 0 0 y).re) (R.abs (rkG x + -rkG y)) :=
    R.abs_respects (R.add_respects (gG00_eqv x).1 (R.neg_respects (gG00_eqv y).1))
  exact R.le_trans (R.le_of_eqv_of_le (R.eqv_symm e) h2) h

/-! ## 2. `Φ(x) = ∫_{−(K+1)}^x e^{−πt²} dt` at real `x` -/

/-- **`Φ_K(x) = ∫_{−(K+1)}^x e^{−πt²} dt`** at a real end point `x` (`R.Gr`). -/
def rkPhi (K : Nat) (x : R) : R :=
  R.Gr (rkG_ucOn (K + 1)) (fun _ _ h => rkG_resp h) (fun y _ => rkG_abs_le y) x

theorem rkPhi_resp (K : Nat) {x y : R} (h : R.Eqv x y) : R.Eqv (rkPhi K x) (rkPhi K y) :=
  R.Gr_respects _ _ _ h

/-- **`Φ' = e^{−πx²}`** on `[−M, M]`, `2M + 4 ≤ K`. -/
theorem rkPhi_deriv {K M : Nat} (hK : 2 * M + 4 ≤ K) :
    R.HasDerivOnR (rkPhi K) rkG M (fun k => 2 * ftcω (fun k => gLip (4 * (0 + 1)) (K + 1 + 0) * (k + 1)) (2 * k + 1) + 1) :=
  R.ftcR (rkG_ucOn (K + 1)) (fun _ _ h => rkG_resp h) (fun y _ => rkG_abs_le y) hK

/-- At rational points of `[−M, M]`: **`Φ(b) − Φ(a) = ∫ₐᵇ e^{−πt²}`**. -/
theorem rkPhi_sub_ofQ {K M : Nat} (hK : 2 * M + 4 ≤ K) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Eqv (rkPhi K (R.ofQ b) + -rkPhi K (R.ofQ a)) (R.integral (rkG_ucOn M) ha hb) :=
  R.eqv_symm (R.integral_eq_of_deriv (rkG_ucOn M) (rkPhi_deriv hK) (fun _ _ h => rkPhi_resp K h) hM ha hb)

theorem rk_half_abs (t : R) : R.Le (R.abs (rkG t + -R.ofQ (invSucc 1))) (R.ofQ (invSucc 1)) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add (rkG_le_one t) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const 1) (.neg (.const (invSucc 1)))) (e2 := .const (invSucc 1)) fun v => by rkq
  · refine R.le_trans (R.le_of_eqv (RE.eqv [rkG t] (e1 := .neg (.add (.var 0) (.neg (.const (invSucc 1)))))
      (e2 := .add (.const (invSucc 1)) (.neg (.var 0))) fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (rkG_nonneg t))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const 0))) (e2 := .const (invSucc 1)) fun v => by rkq

/-- **`Φ` is monotone** on `[−M, M]`: `Φ(x) − x/2` has derivative `e^{−πx²} − 1/2 ∈ [−1/2, 1/2]`. -/
theorem rkPhi_mono {K M : Nat} (hK : 2 * M + 4 ≤ K) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y) :
    R.Le (rkPhi K x) (rkPhi K y) := by
  have hD := R.HasDerivOnR.add (rkPhi_deriv hK)
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ (invSucc 1)) (R.HasDerivOnR.id M (fun k => k))))
  have hD' : R.HasDerivOnR (fun z => rkPhi K z + -(R.ofQ (invSucc 1) * z))
      (fun z => rkG z + -R.ofQ (invSucc 1)) M _ :=
    R.HasDerivOnR.congr hD fun t => R.add_respects (R.eqv_refl _) (R.neg_respects
      (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) fun v => by rkq))
  have m := R.mean_value_le hD' (fun {u v} h => R.add_respects (rkPhi_resp K h)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) h)))
    (fun z _ => rk_half_abs z) (invSucc_nonneg 1) hM hx hy
  have hA : R.Eqv (R.abs (y + -x)) (y + -x) := R.abs_of_nonneg (R.sub_nonneg hxy)
  refine R.le_of_sub_nonneg ?_
  generalize hDdef : (rkPhi K y + -(R.ofQ (invSucc 1) * y)) + -(rkPhi K x + -(R.ofQ (invSucc 1) * x)) = D at m
  have e1 : R.Eqv (rkPhi K y + -rkPhi K x) (D + R.ofQ (invSucc 1) * (y + -x)) := by
    rw [← hDdef]
    exact RE.eqv [rkPhi K y, rkPhi K x, y, x] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 2)))) (.neg (.add (.var 1)
        (.neg (.mul (.const (invSucc 1)) (.var 3)))))) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 3)))))
      fun v => by qring
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e1)
  have m' : R.Le (-(R.ofQ (invSucc 1) * (y + -x))) D :=
    R.le_trans (R.neg_le_neg (R.le_of_le_of_eqv m (R.mul_respects (R.eqv_refl _) hA))) (rk_neg_abs_le D)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add m' (R.le_refl (R.ofQ (invSucc 1) * (y + -x))))
  exact RE.eqv [R.ofQ (invSucc 1) * (y + -x)] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.var 0)) fun v => by qringc

/-! ## 3. The Gaussian total and tails -/

/-- The truncation threshold of the library Gaussian. -/
abbrev rkN0 (k : Nat) : Nat := dμ (2 * gHK (4 * (0 + 1)) 0 0) 0 k

/-- **`|∫_{−(N+1)}^{N+1} e^{−πt²} dt − 1| ≤ 4/(k+1)`** for `N ≥ rkN0 k` (`Cx.LInt_trunc`, `Cx.gA_one`). -/
theorem rkG_total {k N : Nat} (hN : rkN0 k ≤ N) :
    R.Le (R.abs (R.integral (rkG_ucOn (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) + -R.ofQ 1))
      (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) := by
  have hT := LInt_trunc (gG_locuc 0 0) (gG_tdecay 0 0) k N hN
  have h1 : Eqv (LInt (gG 0 0) (gG_locuc 0 0) (gG_tdecay 0 0)) (ofR (R.ofQ 1)) := gA_one
  generalize LInt (gG 0 0) (gG_locuc 0 0) (gG_tdecay 0 0) = L at hT h1
  generalize hIdef : intI (gG 0 0) (gG_locuc 0 0 (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = I at hT
  have hIre : R.Eqv I.re (R.integral (rkG_ucOn (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) := by
    rw [← hIdef]
    exact R.integral_unique (R.IsIntegralOn_congr (fun x => (gG00_eqv x).1)
      (R.integral_spec (reUCI (gG_locuc 0 0 (N + 1))) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))))
      (R.integral_spec (rkG_ucOn (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)))
  have hre : R.Le (R.abs (L + -I).re) (norm (L + -I)) := Cx.abs_re_le _
  have e : R.Eqv (R.abs (L + -I).re)
      (R.abs (R.integral (rkG_ucOn (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) + -R.ofQ 1)) := by
    refine R.eqv_trans (R.abs_respects (R.add_respects h1.1 (R.neg_respects hIre))) ?_
    exact R.abs_sub_comm' _ _
  exact R.le_trans (R.le_of_eqv_of_le (R.eqv_symm e) hre) hT

/-- **`|Φ(N+1) − Φ(−(N+1)) − 1| ≤ 4/(k+1)`** for `N ≥ rkN0 k`. -/
theorem rkPhi_total {k N K : Nat} (hN : rkN0 k ≤ N) (hK : 2 * (N + 1) + 4 ≤ K) :
    R.Le (R.abs (rkPhi K (R.ofQ (mq (N + 1))) + -rkPhi K (R.ofQ (-(mq (N + 1)))) + -R.ofQ 1))
      (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) :=
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (rkPhi_sub_ofQ hK (Nat.succ_le_succ (Nat.zero_le N))
    (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) (R.eqv_refl _))) (rkG_total hN)

theorem rk_le_of_abs {X : R} {M : Nat} (h : R.Le (R.abs X) (R.ofQ (mq M))) : R.Le X (R.ofQ (mq M)) :=
  R.le_trans (R.le_abs_self' X) h

theorem rk_ge_of_abs {X : R} {M : Nat} (h : R.Le (R.abs X) (R.ofQ (mq M))) : R.Le (R.ofQ (-(mq M))) X := by
  have h1 : R.Le (-X) (R.ofQ (mq M)) := R.le_trans (R.le_abs_self' (-X)) (R.le_of_eqv_of_le (R.abs_neg_eqv X) h)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq M))) (e2 := .neg (.const (mq M))) fun v => Q.eqv_refl _))
    (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [X] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc)))

theorem rk_mqN_le {N M : Nat} (h : N ≤ M) : R.Le (R.ofQ (mq N)) (R.ofQ (mq M)) :=
  R.ofQ_le (ofInt_le (Int.ofNat_le.2 h))

theorem rk_negmqN_le {N M : Nat} (h : N ≤ M) : R.Le (R.ofQ (-(mq M))) (R.ofQ (-(mq N))) :=
  R.ofQ_le (Q.neg_le_neg' (ofInt_le (Int.ofNat_le.2 h)))

theorem rk_abs_mq (N : Nat) : R.Le (R.abs (R.ofQ (mq N))) (R.ofQ (mq N)) := R.abs_ofQ_le (mq_abs_le N)

theorem rk_abs_negmq (N : Nat) : R.Le (R.abs (R.ofQ (-(mq N)))) (R.ofQ (mq N)) := R.abs_ofQ_le (negmq_abs_le N)

theorem rk_abs_mq_le {N M : Nat} (h : N ≤ M) : R.Le (R.abs (R.ofQ (mq N))) (R.ofQ (mq M)) :=
  R.le_trans (rk_abs_mq N) (rk_mqN_le h)

theorem rk_abs_negmq_le {N M : Nat} (h : N ≤ M) : R.Le (R.abs (R.ofQ (-(mq N)))) (R.ofQ (mq M)) :=
  R.le_trans (rk_abs_negmq N) (rk_mqN_le h)

/-- **The two-sided tail**: for real `X ≥ N + 1`, `Y ≤ −(N+1)` in `[−(M+1), M+1]`,
`|Φ(X) − Φ(Y) − 1| ≤ 4/(k+1)` once `N ≥ rkN0 k`. -/
theorem rkPhi_tail {k N M K : Nat} (hN : rkN0 k ≤ N) (hNM : N ≤ M) (hK : 2 * (M + 1) + 4 ≤ K) {X Y : R}
    (hX : R.Le (R.abs X) (R.ofQ (mq (M + 1)))) (hY : R.Le (R.abs Y) (R.ofQ (mq (M + 1))))
    (hXT : R.Le (R.ofQ (mq (N + 1))) X) (hYT : R.Le Y (R.ofQ (-(mq (N + 1))))) :
    R.Le (R.abs (rkPhi K X + -rkPhi K Y + -R.ofQ 1)) (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) := by
  have hM1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
  have t1 := rkPhi_total (K := K) hN (by omega)
  have t2 := rkPhi_total (K := K) (Nat.le_trans hN hNM) hK
  have m1 := rkPhi_mono hK hM1 (rk_abs_mq_le (Nat.succ_le_succ hNM)) hX hXT
  have m2 := rkPhi_mono hK hM1 hX (rk_abs_mq (M + 1)) (rk_le_of_abs hX)
  have m3 := rkPhi_mono hK hM1 hY (rk_abs_negmq_le (Nat.succ_le_succ hNM)) hYT
  have m4 := rkPhi_mono hK hM1 (rk_abs_negmq (M + 1)) hY (rk_ge_of_abs hY)
  generalize rkPhi K X = x at *
  generalize rkPhi K Y = y at *
  generalize rkPhi K (R.ofQ (mq (N + 1))) = a at *
  generalize rkPhi K (R.ofQ (-(mq (N + 1)))) = a' at *
  generalize rkPhi K (R.ofQ (mq (M + 1))) = b at *
  generalize rkPhi K (R.ofQ (-(mq (M + 1)))) = b' at *
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_trans (R.add_le_add (R.add_le_add m2 (R.neg_le_neg m4)) (R.le_refl _))
      (R.le_trans (R.le_abs_self' _) t2)
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 1))))
      (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.const 1)) fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.neg_le_neg m1) m3) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [a, a'] (e1 := .add (.add (.neg (.var 0)) (.var 1)) (.const 1))
      (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 1)))) fun v => by qring)) ?_
    exact R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) t1)

/-- **The one-sided tail**: for real `X, Y ≥ N + 1` in `[−(M+1), M+1]`, `|Φ(X) − Φ(Y)| ≤ 8/(k+1)` once
`N ≥ rkN0 k`. -/
theorem rkPhi_tail2 {k N M K : Nat} (hN : rkN0 k ≤ N) (hNM : N ≤ M) (hK : 2 * (M + 1) + 4 ≤ K) {X Y : R}
    (hX : R.Le (R.abs X) (R.ofQ (mq (M + 1)))) (hY : R.Le (R.abs Y) (R.ofQ (mq (M + 1))))
    (hXT : R.Le (R.ofQ (mq (N + 1))) X) (hYT : R.Le (R.ofQ (mq (N + 1))) Y) :
    R.Le (R.abs (rkPhi K X + -rkPhi K Y)) (R.ofQ (ofInt ((8 : Nat) : Int) * invSucc k)) := by
  have hM1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
  have t1 := rkPhi_total (K := K) hN (by omega)
  have t2 := rkPhi_total (K := K) (Nat.le_trans hN hNM) hK
  have m1 := rkPhi_mono hK hM1 (rk_abs_mq_le (Nat.succ_le_succ hNM)) hX hXT
  have m2 := rkPhi_mono hK hM1 hX (rk_abs_mq (M + 1)) (rk_le_of_abs hX)
  have m1' := rkPhi_mono hK hM1 (rk_abs_mq_le (Nat.succ_le_succ hNM)) hY hYT
  have m2' := rkPhi_mono hK hM1 hY (rk_abs_mq (M + 1)) (rk_le_of_abs hY)
  have m5 := rkPhi_mono hK hM1 (rk_abs_negmq (M + 1)) (rk_abs_negmq_le (Nat.succ_le_succ hNM))
    (rk_negmqN_le (Nat.succ_le_succ hNM))
  generalize rkPhi K X = x at *
  generalize rkPhi K Y = y at *
  generalize rkPhi K (R.ofQ (mq (N + 1))) = a at *
  generalize rkPhi K (R.ofQ (-(mq (N + 1)))) = a' at *
  generalize rkPhi K (R.ofQ (mq (M + 1))) = b at *
  generalize rkPhi K (R.ofQ (-(mq (M + 1)))) = b' at *
  -- `b − a = (b − b' − 1) − (a − a' − 1) − (a' − b') ≤ 8/(k+1)`
  have hba : R.Le (b + -a) (R.ofQ (ofInt ((8 : Nat) : Int) * invSucc k)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [a, a', b, b'] (e1 := .add (.var 2) (.neg (.var 0)))
      (e2 := .add (.add (.add (.add (.var 2) (.neg (.var 3))) (.neg (.const 1)))
        (.neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 1))))) (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_trans (R.le_abs_self' _) t2)
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) t1)))
      (R.neg_le_neg (R.sub_nonneg m5))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const (ofInt ((4 : Nat) : Int) * invSucc k))
      (.const (ofInt ((4 : Nat) : Int) * invSucc k))) (.neg (.const 0)))
      (e2 := .const (ofInt ((8 : Nat) : Int) * invSucc k)) fun v => by rkq
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_trans (R.add_le_add m2 (R.neg_le_neg m1')) hba
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring)) ?_
    exact R.le_trans (R.add_le_add m2' (R.neg_le_neg m1)) hba

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_pi_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_pi_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_le_one

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_abs_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_neg_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_neg_abs_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.gG00_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gG00_eqv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_ucOn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_sub_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_sub_ofQ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_half_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_half_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_mono

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_total

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_total

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_le_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_le_of_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ge_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ge_of_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_mqN_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rk_mqN_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_negmqN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_negmqN_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_abs_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_abs_mq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_abs_negmq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_abs_negmq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_abs_mq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_abs_mq_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_abs_negmq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_abs_negmq_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhi_tail2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhi_tail2
