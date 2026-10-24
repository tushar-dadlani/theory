/-
  TDLean.Constructive.CxMuContour -- **W362: `M₁(X)` through the zero-free region**.

  `1/ζ = (s−1)/G` with `G = 1 + (s−1)η` apart from `0` on the Newman region of W300 (`Cx.zReg`); unlike `−ζ'/ζ`
  it has **no pole** at `s = 1`, so its contour integral against `g(s) = X·X^s/(s(s+1))` vanishes:
  * `Cx.rU`, `Cx.fam_rU`: `(s−1)/G` on the region, one derivative modulus for all disks (`fam_inv`);
  * `Cx.uTot`, `Cx.uTot_bd`: made total by clamping; **`|1/ζ| ≤ U_B(T) = (T+5)·2(K+1)`** on the contour rectangle;
  * `Cx.rU_mu`: **`(s−1)/G = Σ μ(n) n^{−s}`** on `Re s > 1` (`zeta_eqv_zetaC`, `G_zetaC`, `zeta_muSer`);
  * `Cx.contour_valU`: **`∮ (1/ζ)·g = 0`** on `[1 − δ/2, c] × [−(T+2), T+2]` (Cauchy's theorem);
  * **`Cx.mu1_bound`**: `‖2πi M₁(X)‖ ≤ (Perron, W361) + (horizontal sides) + (left side)`, the sides bounded by
    `U_B(T)·|g|` exactly as the `ψ₁` sides were by `Q_B(T)·|g|` (W302).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuPerron
import TDLean.Constructive.CxPNTPsi1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ru_alg (G U I : Cx) : Eqv ((G * U) * I) (U * (G * I)) :=
  ⟨RE.eqv [(G).re, (G).im, (U).re, (U).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
      fun v => by qr2,
   RE.eqv [(G).re, (G).im, (U).re, (U).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      fun v => by qr2⟩

theorem mone_alg (U : Cx) : Eqv (U * ofR (R.ofQ 1)) (U) :=
  ⟨RE.eqv [(U).re, (U).im]
      (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(U).re, (U).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (e2 := (.var 1))
      fun v => by qr2⟩


section
variable (Rg : NReg)

/-- **`1/ζ = (s−1)/G`** on the region. -/
def rU (s : Cx) (h : Rg.D s) : Cx :=
  (s + -ofR (R.ofQ 1)) * inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta Rg s h) ⟨Rg.K, Rg.apart s h⟩

theorem rU_resp {a b : Cx} (h : Eqv a b) (ha : Rg.D a) (hb : Rg.D b) : Eqv (rU Rg a ha) (rU Rg b hb) :=
  mul_respects (add_respects h (eqv_refl _)) (inv_resp (add_respects (eqv_refl _)
    (mul_respects (add_respects h (eqv_refl _)) (eta_eqv _ _ _ _ h))) _ _)

/-- **`(s−1)/G = Σ μ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j₀+1)`. -/
theorem rU_mu {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) : Eqv (rU Rg s h) (muSer j0 s h0) := by
  have hE := Rg.edom s h
  have hZ := zeta_eqv_zetaC h0 hE.1 hE.2 ⟨j0, pdom_of_zhalf h0⟩
  have hG := G_zetaC hE.1 hE.2 ⟨j0, pdom_of_zhalf h0⟩
  have hU := zeta_muSer h0
  have hGU : Eqv ((ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta Rg s h) * muSer j0 s h0) (s + -ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm hG) (eqv_refl _)) (eqv_trans (assoc3' _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm hZ) (eqv_refl _)) hU)) (mone_alg _)))
  unfold rU
  exact eqv_trans (mul_respects (eqv_symm hGU) (eqv_refl _)) (eqv_trans (ru_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (mone_alg _)))

section
variable {w : Q} (hw : Q.Le 0 w) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

include hw hDB in
/-- **`1/ζ` is holomorphic on all the disks with one modulus.** -/
theorem fam_rU : HoloFam (RDisk Rg (w := w) (m := m)) (fun i s hs => rU Rg s (rnd8 Rg hDB i hs)) :=
  fam_congr (fam_mul (fam_sub1 Rg hDB) (fam_inv (fam_add (fam_const _ one_le_mq1)
      (fam_mul (fam_sub1 Rg hDB) (fam_eT Rg hw hDB))) (rqden_apart Rg hw hDB)))
    fun i _ hs => mul_respects (eqv_refl _) (inv_resp (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (reT_eq Rg hw hDB i hs))) _ _)

end

end

/-- `U_B(T) = (T+5)·2(K+1)`. -/
abbrev UB (T : Nat) : Nat := (T + 5) * (2 * (zrK (T + 3) + 1))

theorem rU_bd (T : Nat) {w : Cx} (hw : ZRg (T + 3) w) : R.Le (norm (rU (zReg (T + 3)) w hw)) (R.ofQ (mq (UB T))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (w_sub1_bd T hw) (inv_bdK _ rfl) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (qb_gen (T + 5) (T + 5) _ (Nat.le_refl _)))

/-- `1/ζ` made total by clamping into the region. -/
def uTot (T : Nat) (s : Cx) : Cx := rU (zReg (T + 3)) (clampZ T s) (clampZ_in T s)

theorem uTot_respects (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (uTot T a) (uTot T b) :=
  rU_resp _ (clampZ_respects T h) _ _

theorem uTot_eq {T : Nat} {s : Cx} (h : ZRg (T + 3) s) : Eqv (uTot T s) (rU (zReg (T + 3)) s h) :=
  rU_resp _ (clampZ_eqv h) _ _

/-- **`|1/ζ| ≤ U_B(T)`** on the contour rectangle (everywhere, by clamping). -/
theorem uTot_bd (T : Nat) (s : Cx) : R.Le (norm (uTot T s)) (R.ofQ (mq (UB T))) := rU_bd T (clampZ_in T s)

/-- **One derivative modulus for `1/ζ` on the contour rectangle.** -/
theorem zu_deriv (T j : Nat) :
    ∃ (G : (z : Cx) → (zcR T j).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (zcR T j).In (fun z _ => uTot T z) G ω ∧ ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := fam_rU (zReg (T + 3)) (w4_nonneg (zmT T)) (m := zmT T) (Q.le_refl _)
  refine ⟨fun z hz => Gf (zIdx T j z hz) z (zIdx_mem T j z hz),
    fun k => ω k + (16 * zmT T + 15), B', ?_,
    fun z hz => (hf (zIdx T j z hz)).2.2 z (zIdx_mem T j z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (zIdx T j z hz)).1 k z h (zIdx_mem T j z hz) (zIdx_mem2 T j z h hz hh2) hh1
  have e1 : Eqv (uTot T (z + h)) (rU (zReg (T + 3)) (z + h)
      (rnd8 (zReg (T + 3)) (Q.le_refl _) (zIdx T j z hz) (zIdx_mem2 T j z h hz hh2))) :=
    uTot_eq (zcR_in hzh)
  have e0 : Eqv (uTot T z) (rU (zReg (T + 3)) z
      (rnd8 (zReg (T + 3)) (Q.le_refl _) (zIdx T j z hz) (zIdx_mem T j z hz))) :=
    uTot_eq (zcR_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem holo_uTot (T j : Nat) : HoloOn (zcR T j).In (fun z _ => uTot T z) := by
  obtain ⟨G, ω, B', hd, hb⟩ := zu_deriv T j
  exact ⟨G, ω, UB T, B', hd, fun z _ => uTot_bd T z, hb⟩

/-! ## The contour -/

/-- **The contour integrand** `(1/ζ) · X · X^s/(s(s+1))`. -/
def Fu (N T : Nat) (z : Cx) : Cx := uTot T z * gz N z

/-- **`∮ (1/ζ)·g = 0`**: no pole inside. -/
theorem contour_valU (N T j : Nat) {ω : Nat → Nat} (hF : UCS (zcR T j).In (Fu N T) ω) :
    Eqv (rint (Fu N T) (zcR T j) hF (zcR_bd T j)) (ofR (R.ofQ 0)) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (zcR T j).In a → (zcR T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_uTot T j) (holo_gz N T j)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (uTot T a * gz N a) (uTot T b * gz N b) :=
    fun h => mul_respects (uTot_respects T h) (gz_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := T + 4) (by omega) (zcR T j) (fun _ h => h) (zcR_bd T j)
  exact eqv_trans (rint_congr hF hP1 (zcR_bd T j) (zcR_bd T j) fun z _ => eqv_refl _) c1

theorem Fu_ucs (N T j : Nat) : ∃ ω, UCS (zcR T j).In (Fu N T) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (zcR T j).In a → (zcR T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_uTot T j) (holo_gz N T j)
  exact ⟨_, ucs_of_deriv hDe (fun h => mul_respects (uTot_respects T h) (gz_respects N h)) d1 b1'⟩

/-- `1/ζ` on the line. -/
abbrev PhiU (T j : Nat) (t : R) : Cx := uTot T (pz (cj j) T t)

/-- **`1/ζ = Σ μ(n) n^{−s}` on the line.** -/
theorem PhiU_mu (T j : Nat) (t : R) : Eqv (PhiU T j t) (muSer j (pz (cj j) T t) (hzj j T t)) :=
  eqv_trans (uTot_eq (zcR_in (pz_in T j t))) (rU_mu (zReg (T + 3)) (zcR_in (pz_in T j t)) (hzj j T t))

/-- **The right side of the contour is the `M₁` integrand.** -/
theorem Fu_line (N T j : Nat) (t : R) :
    Eqv (Fu N T (vp (zcR T j).x2 (zcR T j).y1 (zcR T j).y2 t) * cI) (PhiU T j t * gfac N (cj j) T t) := by
  show Eqv ((PhiU T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk2 (pz (cj j) T t))) * cI)
    (PhiU T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk (pz (cj j) T t) * cI))
  exact eqv_trans (assoc3' _ _ _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
    (pk2_pk T j t)) (eqv_refl _)))

/-! ## The sides -/

theorem Fu_bd (N T : Nat) {z : Cx} {k : R} {σ : Q}
    (hre : R.Le (z.re * R.lnat N) (R.ofQ σ * R.lnat N)) (hk : R.Le (norm (pk2 z)) k) :
    R.Le (norm (Fu N T z)) (R.ofQ (mq (UB T)) * gzB N σ k) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (uTot_bd T z) (gz_bd N hre hk) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))

/-- The pointwise bound on the horizontal sides. -/
abbrev ehU (N T j : Nat) : R := R.ofQ (mq (UB T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))
/-- The pointwise bound on the left side. -/
abbrev evU (N T : Nat) : R :=
  R.ofQ (mq (UB T)) * gzB N (1 + -(invSucc 1 * zdT T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))

theorem ehU_nonneg (N T j : Nat) : R.Le (R.ofQ 0) (ehU N T j) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evU_nonneg (N T : Nat) : R.Le (R.ofQ 0) (evU N T) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

theorem horiz_bdU (N T j : Nat) {z : Cx} (hz : (zcR T j).In z)
    (him : R.Le (R.ofQ (mq (T + 2))) (R.abs (z.im + -R.ofQ 0))) : R.Le (norm (Fu N T z)) (ehU N T j) :=
  Fu_bd N T (reℓ_le_pos (R.lnat_nonneg N) hz.1.2)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_far_gen 1 (by omega) (Or.inr him)) (kern_far_gen 1 (by omega) (Or.inr him))
      (R.ofQ_le (tw_nonneg T)) (norm_nonneg _)))

theorem left_bdU (N T j : Nat) {z : Cx} (hz : (zcR T j).In z) (hre : R.Eqv z.re (R.ofQ (1 + -(invSucc 1 * zdT T)))) :
    R.Le (norm (Fu N T z)) (evU N T) :=
  Fu_bd N T (R.le_of_eqv (R.mul_respects hre (R.eqv_refl _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_near_gen (Nat.le_refl 1) (far0 hz))
      (kern_near_gen (Nat.le_refl 1) (farm1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

/-- **`M₁(X)` is small**: `‖2πi M₁(X)‖ ≤ (W361 error) + (horizontal sides) + (left side)`. -/
theorem mu1_bound (N j T : Nat) :
    R.Le (norm (c2pi * ofR (mert1 N) + -ofR (R.ofQ 0)))
      (pB N (cj j) T * R.ofQ (SBM j) +
        ((ehU N T j * R.ofQ (mq 2) + ehU N T j * R.ofQ (mq 2)) + (ehU N T j * R.ofQ (mq 2) + ehU N T j * R.ofQ (mq 2)) +
          (evU N T * R.ofQ (mq (2 * T + 4)) + evU N T * R.ofQ (mq (2 * T + 4))))) := by
  obtain ⟨ω, hF⟩ := Fu_ucs N T j
  have cv := contour_valU N T j hF
  have hb : ∀ t, R.Le (norm (Fu N T (hp (zcR T j).y1 (zcR T j).x1 (zcR T j).x2 t))) (ehU N T j) ∧
      R.Le (norm (Fu N T (hp (zcR T j).y2 (zcR T j).x1 (zcR T j).x2 t))) (ehU N T j) ∧
      R.Le (norm (Fu N T (vp (zcR T j).x1 (zcR T j).y1 (zcR T j).y2 t))) (evU N T) := fun t =>
    ⟨horiz_bdU N T j (hp_in _ (Q.le_refl _) (Q.le_of_lt (zcR T j).hy) t)
        (farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      horiz_bdU N T j (hp_in _ (Q.le_of_lt (zcR T j).hy) (Q.le_refl _) t)
        (farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      left_bdU N T j (vp_in _ (Q.le_refl _) (Q.le_of_lt (zcR T j).hx) t) (R.eqv_refl _)⟩
  have sides := rint_sub_right2 hF (zcR_bd T j) (ehU_nonneg N T j) (evU_nonneg N T) hb
  have hI := uci_congr (vp_uci hF (Q.le_of_lt (zcR T j).hx) (Q.le_refl _) (pM T T)) (fun t => Fu_line N T j t)
  have p := mu1_perron N j T (PhiU T j) (PhiU_mu T j) hI
  have eR := intI_congr (vp_uci hF (Q.le_of_lt (zcR T j).hx) (Q.le_refl _) (T + 4)) hI
    (zcR_bd T j).y1 (zcR_bd T j).y2 (pI_ha T) (pI_hb T) (fun t => Fu_line N T j t)
  have tg := tri_gen (A := c2pi * ofR (mert1 N))
    (B := intI (fun t => PhiU T j t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T)) cv
  have hW := R.ofQ_le (wx_bd T j)
  have hY := R.ofQ_le (wA_y T)
  have e0 := ehU_nonneg N T j
  have v0 := evU_nonneg N T
  refine R.le_trans tg (R.add_le_add p ?_)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eR))))
    (R.le_trans sides (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW))
      (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW)))
      (R.add_le_add (R.mul_le_mul_left' v0 hY) (R.mul_le_mul_left' v0 hY))))

end Cx

end TDLean.Constructive
