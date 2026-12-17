/-
  TDLean.Constructive.CxPNTCont -- **W301a: the pieces of the contour identity for `ψ₁`**.

  * `Cx.rQ_Lam`: on a Newman region, **`Q + 1/(s−1) = L(s) = Σ Λ(n) n^{−s}`** where `Re s > 1`.
  * `Cx.pk2`: `1/(s(s+1))` exact on `|s| ≥ 1/2` (kernels of radius `1/2`); `Cx.gz N s = X·X^s/(s(s+1))`, `X = N+1`.
  * `Cx.holo_gz`: `gz` is holomorphic on the contour rectangle `Cx.zcR T j`.
  * `Cx.gz_one`: **`gz(1) = X²/2`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Q + 1/(s−1) = L(s)`** on `Re s > 1`. -/
theorem rQ_Lam (Rg : NReg) {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) :
    Eqv (rQ Rg s h + pinv j0 s (pdom_of_zhalf h0)) (Lam j0 s h0) := by
  have hP := PsiOne_eq h0 (Rg.edom s h) (Rg.rhalf s h) ⟨Rg.K, Rg.apart s h⟩
  exact eqv_trans (qr_alg _ (Rh 3 s (Rg.rhalf s h)) _) (eqv_trans (add_respects hP (eqv_refl _))
    (eqv_trans (add_respects (eqv_refl _) (eqv_trans (Rh_eqv _ _) (Rh_eq_Rs h0))) (Phi_R_eq_L h0)))

/-- `1/(s(s+1))`, exact where `|s|, |s+1| ≥ 1/2`. -/
def pk2 (z : Cx) : Cx := kern 0 0 (1 + 1) z * kern (-1) 0 (1 + 1) z

theorem pk2_respects {a b : Cx} (h : Eqv a b) : Eqv (pk2 a) (pk2 b) :=
  mul_respects (kern_respects _ _ _ h) (kern_respects _ _ _ h)

/-- `gz(s) = X · X^s · 1/(s(s+1))`. -/
def gz (N : Nat) (s : Cx) : Cx := ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) s * pk2 s

theorem gz_respects (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (gz N a) (gz N b) :=
  mul_respects (mul_respects (eqv_refl _) (ePow_respects _ h)) (pk2_respects h)

/-! ### Points of the contour rectangle are far from `0` and `−1` -/

theorem zcR_re_half {T j : Nat} {s : Cx} (hs : (zcR T j).In s) : R.Le (R.ofQ (invSucc 1)) s.re :=
  R.le_trans (R.ofQ_le (invSucc_anti (show 1 ≤ 1 by omega))) (zrg_edom (T + 3) (zcR_in hs)).1

theorem far0 {T j : Nat} {s : Cx} (hs : (zcR T j).In s) : Far 0 0 1 s :=
  Or.inl (farLo (show Q.Le (0 + invSucc 1) (invSucc 1) by unfold Q.Le invSucc; decide) (zcR_re_half hs))

theorem farm1 {T j : Nat} {s : Cx} (hs : (zcR T j).In s) : Far (-1) 0 1 s :=
  Or.inl (farLo (show Q.Le (-1 + invSucc 1) (invSucc 1) by unfold Q.Le invSucc; decide) (zcR_re_half hs))

theorem holo_gz (N T j : Nat) : HoloOn (zcR T j).In (fun z _ => gz N z) := by
  have hB : ∀ z, (zcR T j).In z → Ball (T + 4 + (T + 4)) z := fun z hz => in_ball (zcR_bd T j) hz
  have h0 : HoloOn (zcR T j).In (fun z hz => inv (z + -ctr 0 0) ⟨1, far_norm (far0 hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr 0 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (far0 hz))
  have h1 : HoloOn (zcR T j).In (fun z hz => inv (z + -ctr (-1) 0) ⟨1, far_norm (farm1 hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr (-1) 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (farm1 hz))
  have hk := holo_congr (holo_mul h0 h1) (F' := fun z _ => pk2 z) fun z hz =>
    eqv_symm (mul_respects (kern_eq_inv (far_dsq (Nat.le_refl 1) (far0 hz)) _)
      (kern_eq_inv (far_dsq (Nat.le_refl 1) (farm1 hz)) _))
  have he := holo_mono (D := Ball (T + 4 + (T + 4))) (F := fun s _ => ePow (R.lnat N) s) hB (holo_ePow _ (R.lnat N))
  exact holo_mul (holo_mul (holo_const _ (norm_le_cxM _)) he) hk

/-! ### The value at `1` -/

theorem ctr1_mul (L : R) : Eqv (ctr 1 0 * ofR L) (ofR L) := by
  constructor
  · change R.Eqv (R.ofQ 1 * L + -(R.ofQ 0 * R.ofQ 0)) L
    exact RE.eqv [L] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .var 0)
      fun v => by qr2
  · change R.Eqv (R.ofQ 1 * R.ofQ 0 + R.ofQ 0 * L) (R.ofQ 0)
    exact RE.eqv [L] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
      fun v => by qr2

theorem ePow_one (N : Nat) : Eqv (ePow (R.lnat N) (ctr 1 0)) (ofR (R.ofQ (mq (N + 1)))) :=
  eqv_trans (exp_respects (ctr1_mul _)) (eqv_trans (exp_ofR _) ⟨R.exp_lnat N, R.eqv_refl _⟩)

theorem cq_mul (a b : Q) : Eqv (ofR (R.ofQ a) * ofR (R.ofQ b)) (ofR (R.ofQ (a * b))) :=
  eqv_trans (ofR_mulR _ _) ⟨RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _,
    R.eqv_refl _⟩

theorem sub_ctr (p q : Q) : Eqv (ctr 1 0 + -ctr p 0) (ofR (R.ofQ (1 + -p))) :=
  ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const p))) (e2 := .const (1 + -p)) fun _ => Q.eqv_refl _,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

theorem far1_0 : Far 0 0 1 (ctr 1 0) :=
  Or.inl (farLo (show Q.Le (0 + invSucc 1) 1 by unfold Q.Le invSucc; decide) (R.le_refl _))
theorem far1_m1 : Far (-1) 0 1 (ctr 1 0) :=
  Or.inl (farLo (show Q.Le (-1 + invSucc 1) 1 by unfold Q.Le invSucc; decide) (R.le_refl _))

theorem pk2_one : Eqv (pk2 (ctr 1 0)) (ofR (R.ofQ (invSucc 1))) := by
  have a0 := kern_mul (far_dsq (Nat.le_refl 1) far1_0)
  have a1 := kern_mul (far_dsq (Nat.le_refl 1) far1_m1)
  have k0 : Eqv (kern 0 0 (1 + 1) (ctr 1 0)) (ofR (R.ofQ 1)) := by
    refine inv_unique a0 (eqv_trans (mul_respects (sub_ctr 0 0) (eqv_refl _)) (eqv_trans (cq_mul _ _) ?_))
    exact ⟨R.ofQ_eqv (by decide), R.eqv_refl _⟩
  have k1 : Eqv (kern (-1) 0 (1 + 1) (ctr 1 0)) (ofR (R.ofQ (invSucc 1))) := by
    refine inv_unique a1 (eqv_trans (mul_respects (sub_ctr (-1) 0) (eqv_refl _)) (eqv_trans (cq_mul _ _) ?_))
    exact ⟨R.ofQ_eqv (by decide), R.eqv_refl _⟩
  exact eqv_trans (mul_respects k0 k1) (eqv_trans (cq_mul _ _) ⟨R.ofQ_eqv (by decide), R.eqv_refl _⟩)

/-- **`gz(1) = X²/2`.** -/
theorem gz_one (N : Nat) : Eqv (gz N (ctr 1 0)) (ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) :=
  eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_refl _) (ePow_one N)) (cq_mul _ _)) pk2_one) (cq_mul _ _)

/-! ### The contour identity -/

/-- The kernel index for the pole at `1`. -/
abbrev pE1 (T j : Nat) : Nat := 4 * (zdT T).den + j + 4

/-- **The contour integrand** `(Q + 1/(s−1)) · X · X^s/(s(s+1))`. -/
def Fz (N T j : Nat) (z : Cx) : Cx := (qTot T z + kern 1 0 (pE1 T j + 1) z) * gz N z

theorem fz_alg (q k g : Cx) : Eqv ((q + k) * g) (q * g + g * k) :=
  ⟨RE.eqv [q.re, q.im, k.re, k.im, g.re, g.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3))
      (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var
      4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))))
    fun v => by qr2,
  RE.eqv [q.re, q.im, k.re, k.im, g.re, g.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var
      4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 4)
      (.var 3)) (.mul (.var 5) (.var 2)))))
    fun v => by qr2⟩

theorem holo_qTot (T j : Nat) : HoloOn (zcR T j).In (fun z _ => qTot T z) := by
  obtain ⟨G, ω, B', hd, hb⟩ := zq_deriv T j
  exact ⟨G, ω, QB T, B', hd, fun z hz => qTot_bd T j hz, hb⟩

theorem e1_x1 (T j : Nat) : Q.Lt (1 + -(invSucc 1 * zdT T)) (1 + -invSucc (pE1 T j)) := by
  have hn := zdT_num T
  unfold pE1
  generalize zdT T = d at hn ⊢
  have hd := d.den_pos
  unfold Q.Lt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
  have he : (1 : Int) ≤ d.den := Int.ofNat_le.2 hd
  generalize (d.den : Int) = e at *
  generalize d.num = n at *
  have hj : (0 : Int) ≤ j := Int.natCast_nonneg j
  generalize (j : Int) = y at *
  have h1 : e * 1 ≤ e * n := Int.mul_le_mul_of_nonneg_left hn (by omega)
  have h2 : 0 ≤ y * n := Int.mul_nonneg hj (by omega)
  have h3 : 0 ≤ e * y := Int.mul_nonneg (by omega) hj
  have h4 : e * e * 1 ≤ e * e * n := Int.mul_le_mul_of_nonneg_left hn (Int.mul_nonneg (by omega) (by omega))
  have h5 : 0 ≤ e * y * n := Int.mul_nonneg h3 (by omega)
  iring_nf; iring_nf at h1 h2 h3 h4 h5; omega

theorem e1_x2 (T j : Nat) : Q.Lt (1 + invSucc (pE1 T j)) (cj j) := by
  unfold pE1 cj
  generalize 4 * (zdT T).den = a
  unfold Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have ha : (0 : Int) ≤ a := Int.natCast_nonneg a
  have hj : (0 : Int) ≤ j := Int.natCast_nonneg j
  generalize (a : Int) = x at *
  generalize (j : Int) = y at *
  have h2 : 0 ≤ x * y := Int.mul_nonneg ha hj
  have h3 : 0 ≤ y * y := Int.mul_nonneg hj hj
  iring_nf; iring_nf at h2 h3; omega

theorem qneg_lt_inv (a b : Nat) (ha : 2 ≤ a) : Q.Lt (-mq a) (0 + -invSucc b) := by
  unfold Q.Lt invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
  have h : (0 : Int) ≤ a * b := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
  have h' : (0 : Int) ≤ b * a := Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg a)
  iring_nf; omega

theorem qinv_lt_pos (a b : Nat) (ha : 2 ≤ a) : Q.Lt (0 + invSucc b) (mq a) := by
  unfold Q.Lt invSucc mq ofInt; simp only [add_num, add_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
  have h : (0 : Int) ≤ a * b := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)
  have h' : (0 : Int) ≤ b * a := Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg a)
  iring_nf; omega

theorem e1_y1 (T j : Nat) : Q.Lt (-mq (T + 2)) (0 + -invSucc (pE1 T j)) := qneg_lt_inv _ _ (by omega)

theorem e1_y2 (T j : Nat) : Q.Lt (0 + invSucc (pE1 T j)) (mq (T + 2)) := qinv_lt_pos _ _ (by omega)

/-- **The contour identity**: `∮ (Q + 1/(s−1)) X·X^s/(s(s+1)) ds = 2πi · X²/2`. -/
theorem contour_val (N T j : Nat) {ω : Nat → Nat} (hF : UCS (zcR T j).In (Fz N T j) ω) :
    Eqv (rint (Fz N T j) (zcR T j) hF (zcR_bd T j)) (c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (zcR T j).In a → (zcR T j).In b := fun h ha => Rct.In_respects h ha
  -- the holomorphic part
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_qTot T j) (holo_gz N T j)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (qTot T a * gz N a) (qTot T b * gz N b) :=
    fun h => mul_respects (qTot_respects T h) (gz_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := T + 4) (by omega) (zcR T j) (fun _ h => h) (zcR_bd T j)
  -- the pole at `1`
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := holo_gz N T j
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (gz N a) (gz N b) := fun h => gz_respects N h
  have hG := ucs_of_deriv hDe hGe d2 b2'
  have hbox : ∀ z, (zcR T j).In z → PBox 1 0 (T + 4 + 1) z := fun z hz => in_pboxP (zcR_bd T j) hz q_abs1 q_abs0
  have hK := ucs_mul hG ((kern_ucs 1 0 (pE1 T j + 1) (T + 4 + 1)).mono hbox) (fun z hz => b2 z hz)
    (fun z hz => kern_bd_box (hbox z hz))
  have c2 := rect_cif hGe hG d2 (fun z hz => b2 z hz) b2' (M := T + 4) (by omega) q_abs1 q_abs0 (zcR T j)
    (fun _ h => h) (zcR_bd T j) hbox (e1_x1 T j) (e1_x2 T j) (e1_y1 T j) (e1_y2 T j) hK
  have hS := ucs_add hP1 hK
  have e1 := rint_congr hF hS (zcR_bd T j) (zcR_bd T j) fun z _ => fz_alg _ _ _
  have e2 := rint_add hP1 hK hS (zcR_bd T j)
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (gz_one N))))
    (zero_add' _)))

end Cx

end TDLean.Constructive
