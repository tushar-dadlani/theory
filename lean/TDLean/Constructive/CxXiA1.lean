/-
  TDLean.Constructive.CxXiA1 -- **A1 for `ξ` including the low region `|Im w| ≤ 2`.**

  W742 (`Cx.xi_A1RH`) bounds `1/ξ` on `2 ≤ |Im w| ≤ T`. Here the low region is added, from the same rate data. On
  `1/4 ≤ Re w`, `|Im w| ≤ 2`, `Re 2w ≤ 2`, `σ₀ + 1/(m₀+1) ≤ Re 2w`, the point `w` is either within `1/(N+1)` of `w = ½`
  (`s = 1`), where `ξ(w) = 2w(w − ½)Λ₀(w) + ½` and `|2w(w − ½)Λ₀(w)| ≤ 1/4` give `|ξ(w)| ≥ 1/4`
  (`Cx.xi_near_half`, `N = 48·(IB 4 + IB 4)` from the bound `IB` on the theta integral), or at least `1/(2N+2)` away
  from it, where `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` (the factor `w − ½` absorbed into `(s − 1)ζ(s)`) and the four
  factors are bounded below: `|w| ≥ 1/4`, `|π^{−w}|² ≥ E₁^{−24}` (`Cx.exp_lpi_low`), `|Γ(w)|² ≥ 1/(GLA 3 + 1)`
  (`Cx.gam_low_all`) and `|(s − 1)ζ(s)| ≥ 1/(k + 1)` with `k` the rate of the zero-free half-plane at the box
  `(m₀, 6)` (`Cx.xi_far_low`). A rational gap decides between the two cases (`R.Lt.cotrans`), so no decision on reals is
  needed. **`Cx.xi_lowD`**: `1 ≤ xiLowC · |ξ(w)|²` there; the mirror image in the critical line follows from
  `ξ(½ − w) = ξ(w)` (`Cx.xi_lowD_mirror`).

  Assembled with W742: **`Cx.xi_A1fullD`** and, under RH, **`Cx.xi_A1fullRH`**: `1 ≤ C(T)·|ξ(v)|²` for every `v` with
  `|Im v| ≤ T` in the band `sLo₃ ≤ Re 2v ≤ 2` or its mirror image, with `C(T) = xiCT + xiLowC` explicit in `T` and in
  finitely many rates of the zero-free half-plane.

  **δ-form** (`Cx.xi_A1deltaRH`): with `m₀ = m = 12d + 11` the band starts below `Re s = ½ + 1/(d+1)`
  (`Cx.sLo3_le12`), so under RH `|ξ(v)|² ≥ 1/xiDeltaRH(d, n, T)` for every `v` with `|Im v| ≤ T` and
  `½ + 1/(d+1) ≤ Re 2v ≤ 2` or the same for `½ − v`.

  Honest scope. (1) The low-region bound uses the rate data of the zero-free half-plane at one box, like the rest of
  A1; it is not the unconditional bound one could get from the zero-freeness of `ξ` below height 14. (2) Under RH the
  constants are computable relative to RH only (L1, W740). (3) The growth in `T` is that of W742, not the sharp
  `e^{πT/4}·poly(T)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiEpsD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Small tools -/

/-- A rational gap as a strict inequality of reals (local copy of `ltQ`). -/
def ltQa {a b : Q} (n : Nat) (h : Q.Lt (a + (invSucc n + invSucc n)) b) : R.Lt (R.ofQ a) (R.ofQ b) := ⟨n, h⟩

theorem a1_gap (k : Nat) : Q.Lt (invSucc (2 * k + 1) + (invSucc (8 * k + 7) + invSucc (8 * k + 7))) (invSucc k) := by
  unfold Q.Lt invSucc
  simp only [add_num, add_den]
  push_cast
  have hX : (0:Int) < ((k:Int) + 1) * ((k:Int) + 1) * ((k:Int) + 1) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have e : (1 * ((2 * (k:Int) + 1 + 1) * ((8 * ↑k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (8 * ↑k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))) -
      (1 * ((8 * (k:Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (8 * ↑k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) + (1 * (8 * ↑k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 * (8 * ↑k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) * (2 * ↑k + 1 + 1)) *
      (↑k + 1) = 32 * (((k:Int) + 1) * ((k:Int) + 1) * ((k:Int) + 1)) := by iring
  omega

/-- `1 ≤ (c+1)·x` from `1/(c+1) ≤ x`. -/
theorem one_le_of_inv {x : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) x) :
    R.Le (R.ofQ 1) (R.ofQ (mq (c + 1)) * x) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .mul (.const (mq (c + 1))) (.const (invSucc c))) fun _ => ?_))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h))
  simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- Enlarging the constant. -/
theorem one_le_mono {x : R} {a b : Nat} (hab : a ≤ b) (hx : R.Le (R.ofQ 0) x) (h : R.Le (R.ofQ 1) (R.ofQ (mq a) * x)) :
    R.Le (R.ofQ 1) (R.ofQ (mq b) * x) :=
  R.le_trans h (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)) hx)

/-- Multiplying two bounds of the form `1 ≤ c·x`. -/
theorem one_le_mul2 {x y : R} {a b : Nat} (hx : R.Le (R.ofQ 1) (R.ofQ (mq a) * x))
    (hy : R.Le (R.ofQ 1) (R.ofQ (mq b) * y)) : R.Le (R.ofQ 1) (R.ofQ (mq (a * b)) * (x * y)) := by
  have h := rmul_le2 hx hy (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) hx) (R.ofQ_le (by decide : Q.Le 0 1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide)) (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [x, y] (e1 := .mul (.mul (.const (mq a)) (.var 0)) (.mul (.const (mq b)) (.var 1)))
    (e2 := .mul (.const (mq (a * b))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem xa1_cancel_add_alg (a b : Cx) : Eqv ((a + b) + -a) b :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 0))) (e2 := .var 2)
      fun v => by qrh,
   RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.add (.var 1) (.var 3)) (.neg (.var 1))) (e2 := .var 3)
      fun v => by qrh⟩

macro "qr2a" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem two_mul_alg (x : Cx) : Eqv (ofR (R.ofQ 2) * x) (x + x) :=
  ⟨RE.eqv [x.re, x.im] (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .add (.var 0) (.var 0)) fun v => by qr2a,
   RE.eqv [x.re, x.im] (e1 := .add (.mul (.const 2) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .add (.var 1) (.var 1)) fun v => by qr2a⟩

/-- **`2w(w − ½) = w·(2w − 1)`.** -/
theorem pw_fact (w : Cx) : Eqv (ofR (R.ofQ 2) * (w * (w + -hf))) (w * ((w + w) + -ofR (R.ofQ 1))) :=
  eqv_trans (two_mul_alg _) (eqv_trans (eqv_symm (ldist_alg _ _ _)) (mul_respects (eqv_refl _) (eqv_symm (sh_dbl_alg w))))

/-- `(w·D)·(X·Z) = (w·X)·(D·Z)`. -/
theorem swap4 (w D X Z : Cx) : Eqv ((w * D) * (X * Z)) ((w * X) * (D * Z)) :=
  eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (mul_comm' _ _) (eqv_refl _)) (mul_assoc _ _ _)))) (eqv_symm (mul_assoc _ _ _)))

/-- `c ≤ X` from `a ≤ X + b` and `c = a − b`. -/
theorem le_of_add_le' {X : R} {a b c : Q} (h : R.Le (R.ofQ a) (X + R.ofQ b)) (hc : Q.Eqv c (a + -b)) :
    R.Le (R.ofQ c) X := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const c) (e2 := .add (.const a) (.neg (.const b)))
    fun _ => hc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [X] (e1 := .add (.add (.var 0) (.const b)) (.neg (.const b))) (e2 := .var 0) fun v => by qrh

/-! ## Near `w = ½` -/

/-- The radius of the near case: `N = 64·(IB 5 + IB 5)`. -/
abbrev nHalf : Nat := 64 * (IB 5 + IB 5)

theorem near_qa (N : Nat) : Q.Le (mq 2 * (mq 4 * invSucc (64 * N)) * mq N) (invSucc 3) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  omega

/-- **Near `w = ½`, `|ξ(w)| ≥ 1/4`**: `ξ(w) = 2w(w − ½)Λ₀(w) + ½` and the first term is at most `1/4`. -/
theorem xi_near_half {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq 4)))
    (hn : R.Le (norm (w + -hf)) (R.ofQ (invSucc nHalf))) : R.Le (R.ofQ (invSucc 3)) (norm (Xi w)) := by
  have hP : R.Le (norm (ofR (R.ofQ 2) * (w * (w + -hf))))
      (R.ofQ (mq 2) * (R.ofQ (mq 4) * R.ofQ (invSucc nHalf))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 norm_two_le (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hw hn (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hB5 : Ball 5 w := R.le_trans hw (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hB5' : Ball 5 (hf + -w) := norm_hfw hw
  have hL : R.Le (norm (Lz w)) (R.ofQ (mq (IB 5 + IB 5))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (Iw_bd hB5) (Iw_bd hB5')) (R.le_of_eqv (xe_add_mq _ _)))
  have hPL : R.Le (norm ((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w)) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hP hL ?_ (norm_nonneg _)) ?_)
    · exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.ofQ_le (invSucc_nonneg _)))
    · refine R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.mul (.const (mq 2)) (.mul (.const (mq 4)) (.const (invSucc nHalf)))) (.const (mq (IB 5 + IB 5))))
        (e2 := .const (mq 2 * (mq 4 * invSucc nHalf) * mq (IB 5 + IB 5))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
      exact near_qa (IB 5 + IB 5)
  have hX : Eqv (Xi w + -((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w)) hf :=
    xa1_cancel_add_alg ((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w) hf
  have t : R.Le (norm hf) (norm (Xi w) + R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm hX))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) hPL)))
  have t2 : R.Le (R.ofQ (invSucc 1)) (norm (Xi w) + R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))))) t
  exact le_of_add_le' t2 (by unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide)

/-! ## Away from `w = ½` -/

/-- The constant of the far case: the four factors `w`, `π^{−w}`, `Γ(w)` and `(s − 1)ζ(s)`. -/
def xiFarC {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 : Nat) : Nat :=
  (2 * (3 + 1) * (3 + 1) + 1) * ((E1 ^ (8 * 1) - 1 + 1) * (GLA 4 + 1)) *
    (2 * ((hD m0 8).1 + 1) * ((hD m0 8).1 + 1) + 1)

/-- **Away from `w = ½`**: `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` and each factor is bounded below. -/
theorem xi_far_low {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 : Nat) {k : Nat} {w : Cx}
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hre1 : R.Le w.re (R.ofQ (mq 1))) (hw : R.Le (norm w) (R.ofQ (mq 4)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)))
    (hσ : R.Le (R.ofQ σ0 + R.ofQ (invSucc m0)) (w + w).re) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiFarC hD m0)) * normSq (Xi w)) := by
  have hfd : FD 3 4 k w := ⟨hq, hw, hk⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨k, hc.2⟩
  have hX2 : Eqv (Xi w) ((w * (exp (-(w * ofR R.lpi)) * Gam 3 4 w hq hw)) *
      zeta1 3 (4 + 4) (w + w) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact w) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi w)) ((normSq w * (normSq (exp (-(w * ofR R.lpi))) * normSq (Gam 3 4 w hq hw))) *
      normSq (zeta1 3 (4 + 4) (w + w) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have b1 := one_le_nsq (k := 3) (R.le_trans hq (R.le_trans (R.le_abs_self' _) (abs_re_le w)))
  have b2 := one_le_of_inv (exp_lpi_low h0 hre1)
  have b3 := one_le_of_inv (gam_low_all hq hw)
  have hz : R.Le (R.ofQ (invSucc (hD m0 8).1)) (norm (zeta1 3 (4 + 4) (w + w) hc.1.1 hc.1.2)) :=
    (hD m0 8).2 3 (4 + 4) (w + w) hc.1.1 hc.1.2 hc.1.2 hσ
  have b4 := one_le_nsq hz
  have b := one_le_mul2 (one_le_mul2 b1 (one_le_mul2 b2 b3)) b4
  exact R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hN)))

/-! ## The low region -/

/-- **The low region** to the right of the critical line: `1/4 ≤ Re u`, `|Im u| ≤ 3`, `sLo₃ ≤ Re 2u ≤ 2`. -/
abbrev LowBox (σ0 : Q) (m0 m : Nat) (u : Cx) : Prop :=
  R.Le (R.ofQ (invSucc 3)) u.re ∧ R.Le (R.abs u.im) (R.ofQ (mq 3)) ∧
    R.Le (R.ofQ (sLo3 σ0 m0 m)) (u + u).re ∧ R.Le (u + u).re (R.ofQ 2)

/-- The constant of the low region. -/
def xiLowC {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 : Nat) : Nat := (2 * (3 + 1) * (3 + 1) + 1) + xiFarC hD m0

theorem sLo3_geA (σ0 : Q) (m0 m : Nat) : Q.Le (σ0 + invSucc m0) (sLo3 σ0 m0 m) := by
  have h4 : ∀ m', Q.Le 0 (mq 4 * rho m') := fun m' => mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hsl : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right (h4 m)) (le_add_of_nonneg_right (q_th_nn m))
  exact Q.le_trans hsl (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg m0)) (Q.le_trans
    (le_add_of_nonneg_right (h4 _)) (le_add_of_nonneg_right (q_th_nn _))))

theorem re_le_one {w : Cx} (h : R.Le (w + w).re (R.ofQ 2)) : R.Le w.re (R.ofQ (mq 1)) := by
  have hh := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hh (R.le_of_eqv ?_))
  · exact RE.eqv [w.re] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) fun v => by qrh
  · exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 2)) (e2 := .const (mq 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; decide

/-- **A1 in the low region**, from the rate data: `1 ≤ xiLowC · |ξ(w)|²`. -/
theorem xi_lowD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 m : Nat} {w : Cx} (hb : LowBox σ0 m0 m w) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiLowC hD m0)) * normSq (Xi w)) := by
  obtain ⟨hq, him, hre, hre2⟩ := hb
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have hre1 := re_le_one hre2
  have hw : R.Le (norm w) (R.ofQ (mq 4)) :=
    R.le_trans (R.add_le_add (xe_abs_of h0 hre1) him) (R.le_of_eqv (xe_add_mq 1 3))
  have hσ : R.Le (R.ofQ σ0 + R.ofQ (invSucc m0)) (w + w).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σ0) (.const (invSucc m0)))
      (e2 := .const (σ0 + invSucc m0)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (sLo3_geA σ0 m0 m)) hre)
  have hnn := normSq_nonneg' (Xi w)
  match R.Lt.cotrans (ltQa (8 * nHalf + 7) (a1_gap nHalf)) (norm (w + -hf)) with
  | .inl h =>
    exact one_le_mono (Nat.le_add_left _ _) hnn (xi_far_low hD m0 hq hre1 hw (R.le_of_lt h) hσ)
  | .inr h =>
    exact one_le_mono (Nat.le_add_right _ _) hnn (one_le_nsq (xi_near_half hw (R.le_of_lt h)))

/-- **The low region to the left of the critical line**, through `ξ(½ − w) = ξ(w)`. -/
theorem xi_lowD_mirror {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 m : Nat} {v : Cx}
    (hb : LowBox σ0 m0 m (hf + -v)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiLowC hD m0)) * normSq (Xi v)) :=
  R.le_trans (xi_lowD hD hb) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (normSq_respects (Xi_symm v))))

/-! ## The full A1 -/

/-- The band of A1 to the right of the critical line: `sLo₃ ≤ Re 2u ≤ 2`. -/
abbrev XiBand (σ0 : Q) (m0 m : Nat) (u : Cx) : Prop :=
  R.Le (R.ofQ (sLo3 σ0 m0 m)) (u + u).re ∧ R.Le (u + u).re (R.ofQ 2)

/-- The constant of the full A1 at height `T` (with `K = 1`). -/
def xiFullC {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 j m n T : Nat) : Nat :=
  xiCT hD m0 j m n 1 T + xiLowC hD m0

theorem gap23 : Q.Lt (mq 2 + (invSucc 4 + invSucc 4)) (mq 3) := by decide
theorem gapm32 : Q.Lt (-(mq 3) + (invSucc 4 + invSucc 4)) (-(mq 2)) := by decide

theorem neg_q_le {x : R} {c : Q} (h : R.Le x (R.ofQ (-c))) : R.Le (R.ofQ c) (-x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const c) (e2 := .neg (.const (-c))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)) (R.neg_le_neg h)

theorem le_neg_q {x : R} {c : Q} (h : R.Le (R.ofQ (-c)) x) : R.Le (-x) (R.ofQ c) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-c))) (e2 := .const c) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))

/-- **A1 for `ξ` to the right of the critical line, `|Im v| ≤ T`, from the rate data.** -/
theorem xi_A1rightD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx} (hq : R.Le (R.ofQ (invSucc 3)) v.re)
    (hb : XiBand σ0 m0 m v) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiFullC hD m0 j m n T)) * normSq (Xi v)) := by
  obtain ⟨hre, hre2⟩ := hb
  have hre1 := re_le_one hre2
  have hnn := normSq_nonneg' (Xi v)
  match R.Lt.cotrans (ltQa 4 gap23) v.im with
  | .inl h =>
    exact one_le_mono (Nat.le_add_right _ _) hnn (xi_epsT hD hj h0 h1 hm n
      ⟨hq, hre1, R.le_of_lt h, R.le_trans (R.le_abs_self' _) hT, hre, hre2⟩)
  | .inr h =>
    match R.Lt.cotrans (ltQa 4 gapm32) v.im with
    | .inl h' =>
      have him : R.Le (R.abs v.im) (R.ofQ (mq 3)) := R.abs_le_of_both (R.le_of_lt h) (le_neg_q (R.le_of_lt h'))
      exact one_le_mono (Nat.le_add_left _ _) hnn (xi_lowD hD ⟨hq, him, hre, hre2⟩)
    | .inr h' =>
      have hc2 : R.Le (R.ofQ (mq 2)) (conj v).im := neg_q_le (R.le_of_lt h')
      have hcT : R.Le (conj v).im (R.ofQ (mq T)) :=
        R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hT)
      exact one_le_mono (Nat.le_add_right _ _) hnn (xi_epsT_conj hD hj h0 h1 hm n
        ⟨hq, hre1, hc2, hcT, hre, hre2⟩)

theorem abs_im_mirror (v : Cx) : R.Eqv (R.abs (hf + -v).im) (R.abs v.im) :=
  R.eqv_trans (R.abs_respects (RE.eqv [v.im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    fun _ => by qrh)) (R.abs_neg_eqv _)

/-- **A1 for `ξ` to the left of the critical line**, through `ξ(½ − w) = ξ(w)`. -/
theorem xi_A1leftD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx} (hq : R.Le (R.ofQ (invSucc 3)) (hf + -v).re)
    (hb : XiBand σ0 m0 m (hf + -v)) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiFullC hD m0 j m n T)) * normSq (Xi v)) :=
  R.le_trans (xi_A1rightD hD hj h0 h1 hm n hq hb (R.le_of_eqv_of_le (abs_im_mirror v) hT))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (normSq_respects (Xi_symm v))))

/-- **The full A1 for `ξ` from the rate data**: for every `v` with `|Im v| ≤ T` in the band or its mirror image. -/
theorem xi_A1fullD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx}
    (hv : (R.Le (R.ofQ (invSucc 3)) v.re ∧ XiBand σ0 m0 m v) ∨
      (R.Le (R.ofQ (invSucc 3)) (hf + -v).re ∧ XiBand σ0 m0 m (hf + -v)))
    (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiFullC hD m0 j m n T)) * normSq (Xi v)) := by
  rcases hv with ⟨hq, hb⟩ | ⟨hq, hb⟩
  · exact xi_A1rightD hD hj h0 h1 hm n hq hb hT
  · exact xi_A1leftD hD hj h0 h1 hm n hq hb hT

/-- Under RH (`σ₀ = ½`) the band forces `Re u ≥ 1/4`. -/
theorem quarter_of_band {m0 m : Nat} {u : Cx} (hb : XiBand (invSucc 1) m0 m u) : R.Le (R.ofQ (invSucc 3)) u.re := by
  have hh : R.Le (R.ofQ (invSucc 1)) (u + u).re :=
    R.le_trans (R.ofQ_le (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg m0)) (sLo3_geA _ m0 m))) hb.1
  have hm := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hh
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hm (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; decide
  · exact RE.eqv [u.re] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by qrh

/-- The constant of the full A1 under RH (computable relative to RH). -/
def xiFullRH (hRH : RiemannHypothesis) (m0 j m n T : Nat) : Nat := xiFullC (rh_zfhpUD hRH) m0 j m n T

/-- **The full A1 for `ξ` under RH.** If RH holds then, for every `n` and `T` and every `v` with `|Im v| ≤ T` and
`sLo₃(½) ≤ Re 2v ≤ 2` (or the same for `½ − v`, the mirror image in the critical line):
**`|ξ(v)|² ≥ 1/xiFullRH(n, T)`**, the constant an explicit function of `T` and of finitely many rates of
`rh_zfhpUD hRH`, computable relative to RH only. -/
theorem xi_A1fullRH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx}
    (hv : XiBand (invSucc 1) m0 m v ∨ XiBand (invSucc 1) m0 m (hf + -v))
    (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiFullRH hRH m0 j m n T)) * normSq (Xi v)) := by
  rcases hv with hb | hb
  · exact xi_A1fullD (rh_zfhpUD hRH) hj h0 h1 hm n (Or.inl ⟨quarter_of_band hb, hb⟩) hT
  · exact xi_A1fullD (rh_zfhpUD hRH) hj h0 h1 hm n (Or.inr ⟨quarter_of_band hb, hb⟩) hT

/-! ## The δ-form -/

theorem thS_le (K : Nat) : Q.Le (thS K) (invSucc K) := by
  unfold thS Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem invS_8 (K : Nat) : Q.Le (invSucc (8 * K + 7)) (invSucc K) := by
  unfold Q.Le invSucc; push_cast; omega

/-- **`sLo₃(σ₀, K, K) ≤ σ₀ + 12/(K+1)`.** -/
theorem sLo3_le12 (σ0 : Q) (K : Nat) : Q.Le (sLo3 σ0 K K) (σ0 + mq 12 * invSucc K) := by
  have h4 : Q.Le (mq 4 * rho (8 * K + 7)) (mq 4 * invSucc K) :=
    Q.mul_le_mul (ofInt_nonneg 4) (Q.le_refl _) (invSucc_nonneg _) (invS_8 K)
  have hS3 : Q.Le (thS (8 * K + 7)) (invSucc K) := Q.le_trans (thS_le _) (invS_8 K)
  have hsum : Q.Le (sLo3 σ0 K K)
      ((((((σ0 + invSucc K) + mq 4 * invSucc K) + invSucc K) + invSucc K) + mq 4 * invSucc K) + invSucc K) :=
    Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.le_refl _)) (thS_le K))
      (Q.le_refl _)) h4) hS3
  refine Q.le_trans hsum (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem q12_eqv (d : Nat) : Q.Eqv (mq 12 * invSucc (12 * d + 11)) (invSucc d) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- The band `½ + 1/(d+1) ≤ Re 2u ≤ 2`, i.e. `Re s ≥ ½ + δ` with `δ = 1/(d+1)`. -/
abbrev XiBandD (d : Nat) (u : Cx) : Prop :=
  R.Le (R.ofQ (invSucc 1 + invSucc d)) (u + u).re ∧ R.Le (u + u).re (R.ofQ 2)

theorem band_of_bandD {d : Nat} {u : Cx} (h : XiBandD d u) : XiBand (invSucc 1) (12 * d + 11) (12 * d + 11) u :=
  ⟨R.le_trans (R.ofQ_le (Q.le_trans (sLo3_le12 _ _) (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (q12_eqv d))))) h.1, h.2⟩

/-- The constant of the δ-form under RH: `δ = 1/(d+1)`. -/
def xiDeltaRH (hRH : RiemannHypothesis) (d n T : Nat) : Nat :=
  xiFullRH hRH (12 * d + 11) 1 (12 * d + 11) n T

/-- **A1 for `ξ` under RH, δ-form.** If RH holds then, for every `d`, `n`, `T` and every `v` with `|Im v| ≤ T` and
`½ + 1/(d+1) ≤ Re 2v ≤ 2` (or the same for `½ − v`): **`|ξ(v)|² ≥ 1/xiDeltaRH(d, n, T)`**, the constant computable
relative to RH only. In `s = 2v`: `|ξ(s)|` is bounded below on `δ ≤ |Re s − ½|`, `Re s ∈ [−1, 2]`, `|Im s| ≤ 2T`. -/
theorem xi_A1deltaRH (hRH : RiemannHypothesis) (d n : Nat) {T : Nat} {v : Cx}
    (hv : XiBandD d v ∨ XiBandD d (hf + -v)) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiDeltaRH hRH d n T)) * normSq (Xi v)) := by
  have hj : Q.Le (invSucc 1) (invSucc 1 + invSucc (12 * d + 11)) := le_add_of_nonneg_right (invSucc_nonneg _)
  have h0 : Q.Le 0 (invSucc 1 + invSucc (12 * d + 11)) := Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have h1 : Q.Le (invSucc 1 + invSucc (12 * d + 11)) 1 := by
    unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hm : Q.Le (mq 4 * rho (12 * d + 11)) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  rcases hv with hb | hb
  · exact xi_A1fullRH hRH hj h0 h1 hm n (Or.inl (band_of_bandD hb)) hT
  · exact xi_A1fullRH hRH hj h0 h1 hm n (Or.inr (band_of_bandD hb)) hT

end Cx

end TDLean.Constructive
