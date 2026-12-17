/-
  TDLean.Constructive.CxUPsi1 -- **W374c: `ψ₁(X) = X²/2 + error` on the contour of width `c/log T`**.

  The W301–W302 contour (`Cx.contour_val`, `Cx.horiz_bd`, `Cx.left_bd`, `Cx.psi1_bound`) redone on the
  rectangle `Cx.ucR P T j` of `Cx.uR`, whose left side is at `1 − δ_U(T+3)/2`, `δ_U ≍ 1/log T`:
  * `Cx.contour_valP`: `∮ (Q + 1/(s−1)) X·X^s/(s(s+1)) ds = 2πi · X²/2`;
  * `Cx.psi1_boundU`: `‖2πi ψ₁(X) − 2πi X²/2‖ ≤ (W299 error) + (horizontal sides) + (left side)`,
    the left side now carrying `X^{1 − δ_U/2}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUDeriv
import TDLean.Constructive.CxPNTPsi1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx



/-! ### Points of the contour rectangle are far from `0` and `−1` -/

theorem ucR_re_half {P : UPar} {T j : Nat} {s : Cx} (hs : (ucR P T j).In s) : R.Le (R.ofQ (invSucc 1)) s.re :=
  R.le_trans (R.ofQ_le (invSucc_anti (show 1 ≤ 1 by omega))) (urg_edom (ucR_in hs)).1

theorem ufar0 {P : UPar} {T j : Nat} {s : Cx} (hs : (ucR P T j).In s) : Far 0 0 1 s :=
  Or.inl (farLo (show Q.Le (0 + invSucc 1) (invSucc 1) by unfold Q.Le invSucc; decide) (ucR_re_half hs))

theorem ufarm1 {P : UPar} {T j : Nat} {s : Cx} (hs : (ucR P T j).In s) : Far (-1) 0 1 s :=
  Or.inl (farLo (show Q.Le (-1 + invSucc 1) (invSucc 1) by unfold Q.Le invSucc; decide) (ucR_re_half hs))

theorem holo_gzU (N : Nat) (P : UPar) (T j : Nat) : HoloOn (ucR P T j).In (fun z _ => gz N z) := by
  have hB : ∀ z, (ucR P T j).In z → Ball (T + 4 + (T + 4)) z := fun z hz => in_ball (ucR_bd P T j) hz
  have h0 : HoloOn (ucR P T j).In (fun z hz => inv (z + -ctr 0 0) ⟨1, far_norm (ufar0 hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr 0 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (ufar0 hz))
  have h1 : HoloOn (ucR P T j).In (fun z hz => inv (z + -ctr (-1) 0) ⟨1, far_norm (ufarm1 hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr (-1) 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (ufarm1 hz))
  have hk := holo_congr (holo_mul h0 h1) (F' := fun z _ => pk2 z) fun z hz =>
    eqv_symm (mul_respects (kern_eq_inv (far_dsq (Nat.le_refl 1) (ufar0 hz)) _)
      (kern_eq_inv (far_dsq (Nat.le_refl 1) (ufarm1 hz)) _))
  have he := holo_mono (D := Ball (T + 4 + (T + 4))) (F := fun s _ => ePow (R.lnat N) s) hB (holo_ePow _ (R.lnat N))
  exact holo_mul (holo_mul (holo_const _ (norm_le_cxM _)) he) hk

/-! ### The value at `1` -/

/-! ### The contour identity -/

/-- The kernel index for the pole at `1`. -/
abbrev pE1U (P : UPar) (T j : Nat) : Nat := 4 * (udT P T).den + j + 4

/-- **The contour integrand** `(Q + 1/(s−1)) · X · X^s/(s(s+1))`. -/
def FzU (N : Nat) (P : UPar) (T j : Nat) (z : Cx) : Cx := (qTotU P T z + kern 1 0 (pE1U P T j + 1) z) * gz N z

theorem holo_qTotU (P : UPar) (T j : Nat) : HoloOn (ucR P T j).In (fun z _ => qTotU P T z) := by
  obtain ⟨G, ω, B', hd, hb⟩ := uq_deriv P T j
  exact ⟨G, ω, QBU P T, B', hd, fun z hz => qTotU_bd P T j hz, hb⟩

theorem u1_x1 (P : UPar) (T j : Nat) : Q.Lt (1 + -(invSucc 1 * udT P T)) (1 + -invSucc (pE1U P T j)) := by
  have hn := udT_num P T
  unfold pE1U
  generalize udT P T = d at hn ⊢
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

theorem u1_x2 (P : UPar) (T j : Nat) : Q.Lt (1 + invSucc (pE1U P T j)) (cj j) := by
  unfold pE1U cj
  generalize 4 * (udT P T).den = a
  unfold Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have ha : (0 : Int) ≤ a := Int.natCast_nonneg a
  have hj : (0 : Int) ≤ j := Int.natCast_nonneg j
  generalize (a : Int) = x at *
  generalize (j : Int) = y at *
  have h2 : 0 ≤ x * y := Int.mul_nonneg ha hj
  have h3 : 0 ≤ y * y := Int.mul_nonneg hj hj
  iring_nf; iring_nf at h2 h3; omega

theorem u1_y1 (P : UPar) (T j : Nat) : Q.Lt (-mq (T + 2)) (0 + -invSucc (pE1U P T j)) := qneg_lt_inv _ _ (by omega)

theorem u1_y2 (P : UPar) (T j : Nat) : Q.Lt (0 + invSucc (pE1U P T j)) (mq (T + 2)) := qinv_lt_pos _ _ (by omega)

/-- **The contour identity**: `∮ (Q + 1/(s−1)) X·X^s/(s(s+1)) ds = 2πi · X²/2`. -/
theorem contour_valP (N : Nat) (P : UPar) (T j : Nat) {ω : Nat → Nat} (hF : UCS (ucR P T j).In (FzU N P T j) ω) :
    Eqv (rint (FzU N P T j) (ucR P T j) hF (ucR_bd P T j)) (c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (ucR P T j).In a → (ucR P T j).In b := fun h ha => Rct.In_respects h ha
  -- the holomorphic part
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_qTotU P T j) (holo_gzU N P T j)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (qTotU P T a * gz N a) (qTotU P T b * gz N b) :=
    fun h => mul_respects (qTotU_respects P T h) (gz_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := T + 4) (by omega) (ucR P T j) (fun _ h => h) (ucR_bd P T j)
  -- the pole at `1`
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := holo_gzU N P T j
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (gz N a) (gz N b) := fun h => gz_respects N h
  have hG := ucs_of_deriv hDe hGe d2 b2'
  have hbox : ∀ z, (ucR P T j).In z → PBox 1 0 (T + 4 + 1) z := fun z hz => in_pboxP (ucR_bd P T j) hz q_abs1 q_abs0
  have hK := ucs_mul hG ((kern_ucs 1 0 (pE1U P T j + 1) (T + 4 + 1)).mono hbox) (fun z hz => b2 z hz)
    (fun z hz => kern_bd_box (hbox z hz))
  have c2 := rect_cif hGe hG d2 (fun z hz => b2 z hz) b2' (M := T + 4) (by omega) q_abs1 q_abs0 (ucR P T j)
    (fun _ h => h) (ucR_bd P T j) hbox (u1_x1 P T j) (u1_x2 P T j) (u1_y1 P T j) (u1_y2 P T j) hK
  have hS := ucs_add hP1 hK
  have e1 := rint_congr hF hS (ucR_bd P T j) (ucR_bd P T j) fun z _ => fz_alg _ _ _
  have e2 := rint_add hP1 hK hS (ucR_bd P T j)
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (gz_one N))))
    (zero_add' _)))



/-! ### Pointwise bounds on the sides -/

theorem FzU_bd (N : Nat) (P : UPar) (T j : Nat) {z : Cx} {A k : R} {σ : Q} (hq : R.Le (norm (qTotU P T z)) (R.ofQ (mq (QBU P T))))
    (hk1 : R.Le (norm (kern 1 0 (pE1U P T j + 1) z)) A)
    (hre : R.Le (z.re * R.lnat N) (R.ofQ σ * R.lnat N)) (hk : R.Le (norm (pk2 z)) k) :
    R.Le (norm (FzU N P T j z)) ((R.ofQ (mq (QBU P T)) + A) * gzB N σ k) := by
  unfold FzU
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_add_le _ _) (R.add_le_add hq hk1)) (gz_bd N hre hk)
    (R.le_trans (norm_nonneg _) (R.le_trans (norm_add_le _ _) (R.add_le_add hq hk1))) (norm_nonneg _))

/-- **A horizontal side**: `|Im z| = T+2`. -/
theorem horiz_bdP (N : Nat) (P : UPar) (T j : Nat) {z : Cx} (hz : (ucR P T j).In z)
    (him : R.Le (R.ofQ (mq (T + 2))) (R.abs (z.im + -R.ofQ 0))) :
    R.Le (norm (FzU N P T j z)) ((R.ofQ (mq (QBU P T)) + R.ofQ (tw T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))) :=
  FzU_bd N P T j (qTotU_bd P T j hz) (kern_far_gen (pE1U P T j) (by omega) (Or.inr him))
    (reℓ_le_pos (R.lnat_nonneg N) hz.1.2)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_far_gen 1 (by omega) (Or.inr him)) (kern_far_gen 1 (by omega) (Or.inr him))
      (R.ofQ_le (tw_nonneg T)) (norm_nonneg _)))

/-- **The left side**: `Re z = 1 − δ/2`. -/
theorem left_bdP (N : Nat) (P : UPar) (T j : Nat) {z : Cx} (hz : (ucR P T j).In z) (hre : R.Eqv z.re (R.ofQ (1 + -(invSucc 1 * udT P T)))) :
    R.Le (norm (FzU N P T j z)) ((R.ofQ (mq (QBU P T)) + R.ofQ (mq (2 * (pE1U P T j + 1)))) *
      gzB N (1 + -(invSucc 1 * udT P T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))) := by
  have hfar : Far 1 0 (pE1U P T j) z :=
    Or.inl (farHi (Q.le_of_lt (u1_x1 P T j)) (R.le_of_eqv hre))
  exact FzU_bd N P T j (qTotU_bd P T j hz) (kern_near_gen (Nat.le_refl _) hfar)
    (R.le_of_eqv (R.mul_respects hre (R.eqv_refl _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_near_gen (Nat.le_refl 1) (ufar0 hz))
      (kern_near_gen (Nat.le_refl 1) (ufarm1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))



/-! ### The line `Re s = c` -/

/-- `Φ = Q + 1/(s−1)` on the line. -/
def PhiLU (P : UPar) (T j : Nat) (t : R) : Cx := qTotU P T (pz (cj j) T t) + kern 1 0 (pE1U P T j + 1) (pz (cj j) T t)

theorem upz_in (P : UPar) (T j : Nat) (t : R) : (ucR P T j).In (pz (cj j) T t) :=
  vp_in (ucR P T j) (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _) t

theorem pE1U_ge (P : UPar) (T j : Nat) : j ≤ pE1U P T j := by unfold pE1U; omega

/-- **`Φ = −ζ'/ζ` on the line.** -/
theorem PhiLU_Lam (P : UPar) (T j : Nat) (t : R) : Eqv (PhiLU P T j t) (Lam j (pz (cj j) T t) (hzj j T t)) := by
  have hz := ucR_in (upz_in P T j t)
  have hfar : Far 1 0 j (pz (cj j) T t) :=
    Or.inl (farLo (show Q.Le (1 + invSucc j) (cj j) from Q.le_refl _) (R.le_refl _))
  have ek : Eqv (kern 1 0 (pE1U P T j + 1) (pz (cj j) T t)) (pinv j (pz (cj j) T t) (pdom_of_zhalf (hzj j T t))) :=
    eqv_trans (kern_eq_inv (far_dsq (pE1U_ge P T j) hfar) ⟨j, far_norm hfar⟩)
      (inv_respects (eqv_refl _) _ _)
  exact eqv_trans (add_respects (qTotU_eq hz) ek) (rQ_Lam (uR P (T + 3)) hz (hzj j T t))

/-- **The right side of the contour is the `ψ₁` integrand.** -/
theorem FzU_line (N : Nat) (P : UPar) (T j : Nat) (t : R) :
    Eqv (FzU N P T j (vp (ucR P T j).x2 (ucR P T j).y1 (ucR P T j).y2 t) * cI) (PhiLU P T j t * gfac N (cj j) T t) := by
  show Eqv ((PhiLU P T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk2 (pz (cj j) T t))) * cI)
    (PhiLU P T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk (pz (cj j) T t) * cI))
  exact eqv_trans (assoc3' _ _ _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
    (pk2_pk T j t)) (eqv_refl _)))

/-! ### The assembly -/

theorem FzU_ucs (N : Nat) (P : UPar) (T j : Nat) : ∃ ω, UCS (ucR P T j).In (FzU N P T j) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (ucR P T j).In a → (ucR P T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨ωq, hq⟩ := uq_ucs P T j
  have hbox : ∀ z, (ucR P T j).In z → PBox 1 0 (T + 4 + 1) z := fun z hz => in_pboxP (ucR_bd P T j) hz q_abs1 q_abs0
  have hk := (kern_ucs 1 0 (pE1U P T j + 1) (T + 4 + 1)).mono hbox
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := holo_gzU N P T j
  have hg := ucs_of_deriv hDe (fun h => gz_respects N h) d2 b2'
  exact ⟨_, ucs_mul (ucs_add hq hk) hg (fun z hz => bd_add (qTotU_bd P T j hz) (kern_bd_box (hbox z hz)))
    (fun z hz => b2 z hz)⟩

/-- The pointwise bound on the horizontal sides. -/
abbrev ehBU (N : Nat) (P : UPar) (T j : Nat) : R := (R.ofQ (mq (QBU P T)) + R.ofQ (tw T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))
/-- The pointwise bound on the left side. -/
abbrev evBU (N : Nat) (P : UPar) (T j : Nat) : R := (R.ofQ (mq (QBU P T)) + R.ofQ (mq (2 * (pE1U P T j + 1)))) *
  gzB N (1 + -(invSucc 1 * udT P T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))

theorem ehBU_nonneg (N : Nat) (P : UPar) (T j : Nat) : R.Le (R.ofQ 0) (ehBU N P T j) :=
  R.mul_nonneg (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (tw_nonneg T)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evBU_nonneg (N : Nat) (P : UPar) (T j : Nat) : R.Le (R.ofQ 0) (evBU N P T j) :=
  R.mul_nonneg (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

theorem wx_bdU (P : UPar) (T j : Nat) : Q.Le (Q.abs ((ucR P T j).x2 - (ucR P T j).x1)) (mq 2) := by
  have h0 : Q.Le 0 ((ucR P T j).x2 - (ucR P T j).x1) :=
    Q.le_of_eqv_of_le (Q.add_neg_self _) (Q.add_le_add (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _))
  have hx1 : Q.Le 0 (ucR P T j).x1 := zero_le_one_sub (uhalf_le_one P T)
  have hn : Q.Le (-(ucR P T j).x1) 0 := by
    unfold Q.Le at hx1 ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at hx1 ⊢; omega
  refine pabsQ_le h0 (Q.le_trans (Q.add_le_add (cj_le2 j) hn) ?_)
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; decide

/-- **`ψ₁(X) = X²/2 + error`**: `‖2πi ψ₁(X) − 2πi X²/2‖ ≤ (W299 error) + (horizontal sides) + (left side)`. -/
theorem psi1_boundU (N j : Nat) (P : UPar) (T : Nat) :
    R.Le (norm (c2pi * ofR (psi1 N) + -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))))
      (pB N (cj j) T * R.ofQ (SB j) +
        ((ehBU N P T j * R.ofQ (mq 2) + ehBU N P T j * R.ofQ (mq 2)) + (ehBU N P T j * R.ofQ (mq 2) + ehBU N P T j * R.ofQ (mq 2)) +
          (evBU N P T j * R.ofQ (mq (2 * T + 4)) + evBU N P T j * R.ofQ (mq (2 * T + 4))))) := by
  obtain ⟨ω, hF⟩ := FzU_ucs N P T j
  have cv := contour_valP N P T j hF
  have hb : ∀ t, R.Le (norm (FzU N P T j (hp (ucR P T j).y1 (ucR P T j).x1 (ucR P T j).x2 t))) (ehBU N P T j) ∧
      R.Le (norm (FzU N P T j (hp (ucR P T j).y2 (ucR P T j).x1 (ucR P T j).x2 t))) (ehBU N P T j) ∧
      R.Le (norm (FzU N P T j (vp (ucR P T j).x1 (ucR P T j).y1 (ucR P T j).y2 t))) (evBU N P T j) := fun t =>
    ⟨horiz_bdP N P T j (hp_in _ (Q.le_refl _) (Q.le_of_lt (ucR P T j).hy) t)
        (farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      horiz_bdP N P T j (hp_in _ (Q.le_of_lt (ucR P T j).hy) (Q.le_refl _) t)
        (farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      left_bdP N P T j (vp_in _ (Q.le_refl _) (Q.le_of_lt (ucR P T j).hx) t) (R.eqv_refl _)⟩
  have sides := rint_sub_right2 hF (ucR_bd P T j) (ehBU_nonneg N P T j) (evBU_nonneg N P T j) hb
  have hI := uci_congr (vp_uci hF (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _) (pM T T)) (fun t => FzU_line N P T j t)
  have p := psi1_perron N j T (PhiLU P T j) (PhiLU_Lam P T j) hI
  have eR := intI_congr (vp_uci hF (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _) (T + 4)) hI
    (ucR_bd P T j).y1 (ucR_bd P T j).y2 (pI_ha T) (pI_hb T) (fun t => FzU_line N P T j t)
  have tg := tri_gen (A := c2pi * ofR (psi1 N))
    (B := intI (fun t => PhiLU P T j t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T)) cv
  have hW := R.ofQ_le (wx_bdU P T j)
  have hY := R.ofQ_le (wA_y T)
  have e0 := ehBU_nonneg N P T j
  have v0 := evBU_nonneg N P T j
  refine R.le_trans tg (R.add_le_add p ?_)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eR))))
    (R.le_trans sides (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW))
      (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW)))
      (R.add_le_add (R.mul_le_mul_left' v0 hY) (R.mul_le_mul_left' v0 hY))))

end Cx

end TDLean.Constructive
