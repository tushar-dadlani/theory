/-
  TDLean.Constructive.CxUMu -- **W376: `M(X) = O(X exp(−c √log X))`, explicit and unconditional**.

  The Mertens route of W362–W364 (`1/ζ = (s−1)/G` has no pole, so `∮ (1/ζ)·g = 0`) redone on the contour of
  width `δ_U ≍ 1/log T` (W374):
  * `Cx.uTotP`, `Cx.uTotP_bd`, `Cx.contour_valUP`, `Cx.mu1_boundP`: `|1/ζ| ≤ U_B(T) = (T+5)·2(K_U+1)` on the
    rectangle, the contour identity and the bound on `‖2πi M₁(X)‖`;
  * `Cx.UBP_le_QBU`, `Cx.mu1_paramU`, `Cx.mu1_rateU`: `|M₁(X)| ≤ X² E_U(T, j)`, the factor of `|ψ₁(X) − X²/2|`;
  * `Cx.mu_rateU`, `Cx.mu_XU`: **`|M(X)| ≤ X (48 K_E W + 1)/2^r`**, `W = blen(X+H)² + (m+1)³`, once
    `2^{12 K_d (m+1)²} ≤ X − H` — the same bound as `|ψ(X) − X|` in `Cx.psi_XU`;
  * **`Cx.mertens_sqrt`**: the bound for `TDLean.Factor.mertens`, with the parameters `Cx.uP0`.
  With `m + 1 ≍ √log X`: **`M(X) = O(X exp(−c √log X))`**. A power saving `O(X^{1−δ})` would need a zero-free
  half-plane, which is open (`Cx.no_mertens_below_half` rules out `δ > 1/2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUGrowth
import TDLean.Constructive.CxMertensX
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `U_B(T) = (T+5)·2(K+1)`. -/
abbrev UBP (P : UPar) (T : Nat) : Nat := (T + 5) * (2 * (KU P.a P.b P.T0 (T + 3) + 1))

theorem rU_bdP (P : UPar) (T : Nat) {w : Cx} (hw : URg P.a P.b P.T0 (T + 3) w) : R.Le (norm (rU (uR P (T + 3)) w hw)) (R.ofQ (mq (UBP P T))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (w_sub1_bdU P T hw) (inv_bdK _ rfl) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (qb_gen (T + 5) (T + 5) _ (Nat.le_refl _)))

/-- `1/ζ` made total by clamping into the region. -/
def uTotP (P : UPar) (T : Nat) (s : Cx) : Cx := rU (uR P (T + 3)) (clampU P T s) (clampU_in P T s)

theorem uTotP_respects (P : UPar) (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (uTotP P T a) (uTotP P T b) :=
  rU_resp _ (clampU_respects P T h) _ _

theorem uTotP_eq {P : UPar} {T : Nat} {s : Cx} (h : URg P.a P.b P.T0 (T + 3) s) : Eqv (uTotP P T s) (rU (uR P (T + 3)) s h) :=
  rU_resp _ (clampU_eqv h) _ _

/-- **`|1/ζ| ≤ U_B(T)`** on the contour rectangle (everywhere, by clamping). -/
theorem uTotP_bd (P : UPar) (T : Nat) (s : Cx) : R.Le (norm (uTotP P T s)) (R.ofQ (mq (UBP P T))) := rU_bdP P T (clampU_in P T s)

/-- **One derivative modulus for `1/ζ` on the contour rectangle.** -/
theorem zu_derivP (P : UPar) (T j : Nat) :
    ∃ (G : (z : Cx) → (ucR P T j).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (ucR P T j).In (fun z _ => uTotP P T z) G ω ∧ ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := fam_rU (uR P (T + 3)) (w4_nonneg (umT P T)) (m := umT P T) (Q.le_refl _)
  refine ⟨fun z hz => Gf (uIdx P T j z hz) z (uIdx_mem P T j z hz),
    fun k => ω k + (16 * umT P T + 15), B', ?_,
    fun z hz => (hf (uIdx P T j z hz)).2.2 z (uIdx_mem P T j z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (uIdx P T j z hz)).1 k z h (uIdx_mem P T j z hz) (uIdx_mem2 P T j z h hz hh2) hh1
  have e1 : Eqv (uTotP P T (z + h)) (rU (uR P (T + 3)) (z + h)
      (rnd8 (uR P (T + 3)) (Q.le_refl _) (uIdx P T j z hz) (uIdx_mem2 P T j z h hz hh2))) :=
    uTotP_eq (ucR_in hzh)
  have e0 : Eqv (uTotP P T z) (rU (uR P (T + 3)) z
      (rnd8 (uR P (T + 3)) (Q.le_refl _) (uIdx P T j z hz) (uIdx_mem P T j z hz))) :=
    uTotP_eq (ucR_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem holo_uTotP (P : UPar) (T j : Nat) : HoloOn (ucR P T j).In (fun z _ => uTotP P T z) := by
  obtain ⟨G, ω, B', hd, hb⟩ := zu_derivP P T j
  exact ⟨G, ω, UBP P T, B', hd, fun z _ => uTotP_bd P T z, hb⟩

/-! ## The contour -/

/-- **The contour integrand** `(1/ζ) · X · X^s/(s(s+1))`. -/
def FuP (N : Nat) (P : UPar) (T : Nat) (z : Cx) : Cx := uTotP P T z * gz N z

/-- **`∮ (1/ζ)·g = 0`**: no pole inside. -/
theorem contour_valUP (N : Nat) (P : UPar) (T j : Nat) {ω : Nat → Nat} (hF : UCS (ucR P T j).In (FuP N P T) ω) :
    Eqv (rint (FuP N P T) (ucR P T j) hF (ucR_bd P T j)) (ofR (R.ofQ 0)) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (ucR P T j).In a → (ucR P T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_uTotP P T j) (holo_gzU N P T j)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (uTotP P T a * gz N a) (uTotP P T b * gz N b) :=
    fun h => mul_respects (uTotP_respects P T h) (gz_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := T + 4) (by omega) (ucR P T j) (fun _ h => h) (ucR_bd P T j)
  exact eqv_trans (rint_congr hF hP1 (ucR_bd P T j) (ucR_bd P T j) fun z _ => eqv_refl _) c1

theorem FuP_ucs (N : Nat) (P : UPar) (T j : Nat) : ∃ ω, UCS (ucR P T j).In (FuP N P T) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (ucR P T j).In a → (ucR P T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_uTotP P T j) (holo_gzU N P T j)
  exact ⟨_, ucs_of_deriv hDe (fun h => mul_respects (uTotP_respects P T h) (gz_respects N h)) d1 b1'⟩

/-- `1/ζ` on the line. -/
abbrev PhiUP (P : UPar) (T j : Nat) (t : R) : Cx := uTotP P T (pz (cj j) T t)

/-- **`1/ζ = Σ μ(n) n^{−s}` on the line.** -/
theorem PhiUP_mu (P : UPar) (T j : Nat) (t : R) : Eqv (PhiUP P T j t) (muSer j (pz (cj j) T t) (hzj j T t)) :=
  eqv_trans (uTotP_eq (ucR_in (upz_in P T j t))) (rU_mu (uR P (T + 3)) (ucR_in (upz_in P T j t)) (hzj j T t))

/-- **The right side of the contour is the `M₁` integrand.** -/
theorem FuP_line (N : Nat) (P : UPar) (T j : Nat) (t : R) :
    Eqv (FuP N P T (vp (ucR P T j).x2 (ucR P T j).y1 (ucR P T j).y2 t) * cI) (PhiUP P T j t * gfac N (cj j) T t) := by
  show Eqv ((PhiUP P T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk2 (pz (cj j) T t))) * cI)
    (PhiUP P T j t * (ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) (pz (cj j) T t) * pk (pz (cj j) T t) * cI))
  exact eqv_trans (assoc3' _ _ _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
    (pk2_pk T j t)) (eqv_refl _)))

/-! ## The sides -/

theorem FuP_bd (N : Nat) (P : UPar) (T : Nat) {z : Cx} {k : R} {σ : Q}
    (hre : R.Le (z.re * R.lnat N) (R.ofQ σ * R.lnat N)) (hk : R.Le (norm (pk2 z)) k) :
    R.Le (norm (FuP N P T z)) (R.ofQ (mq (UBP P T)) * gzB N σ k) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (uTotP_bd P T z) (gz_bd N hre hk) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))

/-- The pointwise bound on the horizontal sides. -/
abbrev ehUP (N : Nat) (P : UPar) (T j : Nat) : R := R.ofQ (mq (UBP P T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))
/-- The pointwise bound on the left side. -/
abbrev evUP (N : Nat) (P : UPar) (T : Nat) : R :=
  R.ofQ (mq (UBP P T)) * gzB N (1 + -(invSucc 1 * udT P T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))

theorem ehUP_nonneg (N : Nat) (P : UPar) (T j : Nat) : R.Le (R.ofQ 0) (ehUP N P T j) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evUP_nonneg (N : Nat) (P : UPar) (T : Nat) : R.Le (R.ofQ 0) (evUP N P T) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

theorem horiz_bdUP (N : Nat) (P : UPar) (T j : Nat) {z : Cx} (hz : (ucR P T j).In z)
    (him : R.Le (R.ofQ (mq (T + 2))) (R.abs (z.im + -R.ofQ 0))) : R.Le (norm (FuP N P T z)) (ehUP N P T j) :=
  FuP_bd N P T (reℓ_le_pos (R.lnat_nonneg N) hz.1.2)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_far_gen 1 (by omega) (Or.inr him)) (kern_far_gen 1 (by omega) (Or.inr him))
      (R.ofQ_le (tw_nonneg T)) (norm_nonneg _)))

theorem left_bdUP (N : Nat) (P : UPar) (T j : Nat) {z : Cx} (hz : (ucR P T j).In z) (hre : R.Eqv z.re (R.ofQ (1 + -(invSucc 1 * udT P T)))) :
    R.Le (norm (FuP N P T z)) (evUP N P T) :=
  FuP_bd N P T (R.le_of_eqv (R.mul_respects hre (R.eqv_refl _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_near_gen (Nat.le_refl 1) (ufar0 hz))
      (kern_near_gen (Nat.le_refl 1) (ufarm1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

/-- **`M₁(X)` is small**: `‖2πi M₁(X)‖ ≤ (W361 error) + (horizontal sides) + (left side)`. -/
theorem mu1_boundP (N j : Nat) (P : UPar) (T : Nat) :
    R.Le (norm (c2pi * ofR (mert1 N) + -ofR (R.ofQ 0)))
      (pB N (cj j) T * R.ofQ (SBM j) +
        ((ehUP N P T j * R.ofQ (mq 2) + ehUP N P T j * R.ofQ (mq 2)) + (ehUP N P T j * R.ofQ (mq 2) + ehUP N P T j * R.ofQ (mq 2)) +
          (evUP N P T * R.ofQ (mq (2 * T + 4)) + evUP N P T * R.ofQ (mq (2 * T + 4))))) := by
  obtain ⟨ω, hF⟩ := FuP_ucs N P T j
  have cv := contour_valUP N P T j hF
  have hb : ∀ t, R.Le (norm (FuP N P T (hp (ucR P T j).y1 (ucR P T j).x1 (ucR P T j).x2 t))) (ehUP N P T j) ∧
      R.Le (norm (FuP N P T (hp (ucR P T j).y2 (ucR P T j).x1 (ucR P T j).x2 t))) (ehUP N P T j) ∧
      R.Le (norm (FuP N P T (vp (ucR P T j).x1 (ucR P T j).y1 (ucR P T j).y2 t))) (evUP N P T) := fun t =>
    ⟨horiz_bdUP N P T j (hp_in _ (Q.le_refl _) (Q.le_of_lt (ucR P T j).hy) t)
        (farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      horiz_bdUP N P T j (hp_in _ (Q.le_of_lt (ucR P T j).hy) (Q.le_refl _) t)
        (farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      left_bdUP N P T j (vp_in _ (Q.le_refl _) (Q.le_of_lt (ucR P T j).hx) t) (R.eqv_refl _)⟩
  have sides := rint_sub_right2 hF (ucR_bd P T j) (ehUP_nonneg N P T j) (evUP_nonneg N P T) hb
  have hI := uci_congr (vp_uci hF (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _) (pM T T)) (fun t => FuP_line N P T j t)
  have p := mu1_perron N j T (PhiUP P T j) (PhiUP_mu P T j) hI
  have eR := intI_congr (vp_uci hF (Q.le_of_lt (ucR P T j).hx) (Q.le_refl _) (T + 4)) hI
    (ucR_bd P T j).y1 (ucR_bd P T j).y2 (pI_ha T) (pI_hb T) (fun t => FuP_line N P T j t)
  have tg := tri_gen (A := c2pi * ofR (mert1 N))
    (B := intI (fun t => PhiUP P T j t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T)) cv
  have hW := R.ofQ_le (wx_bdU P T j)
  have hY := R.ofQ_le (wA_y T)
  have e0 := ehUP_nonneg N P T j
  have v0 := evUP_nonneg N P T
  refine R.le_trans tg (R.add_le_add p ?_)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eR))))
    (R.le_trans sides (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW))
      (R.add_le_add (R.mul_le_mul_left' e0 hW) (R.mul_le_mul_left' e0 hW)))
      (R.add_le_add (R.mul_le_mul_left' v0 hY) (R.mul_le_mul_left' v0 hY))))

theorem UBP_le_QBU (P : UPar) (T : Nat) : UBP P T ≤ QBU P T := by
  have h1 : T + 5 ≤ (T + 5) * zD (zaT T) := Nat.le_mul_of_pos_right _ (zD_pos _)
  have h2 : (T + 5) * zD (zaT T) ≤ (T + 5) * zD (zaT T) * (12 * (umT P T + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_right _ _))

theorem ehUP_le_ehBU (N : Nat) (P : UPar) (T j : Nat) : R.Le (ehUP N P T j) (ehBU N P T j) :=
  R.mul_le_mul_nonneg (R.le_trans (mq_cast_le (UBP_le_QBU P T)) (mq_le_add_nn (QBU P T) (tw_nonneg T)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evUP_le_evBU (N : Nat) (P : UPar) (T j : Nat) : R.Le (evUP N P T) (evBU N P T j) :=
  R.mul_le_mul_nonneg (R.le_trans (mq_cast_le (UBP_le_QBU P T)) (mq_le_add_nn (QBU P T) (ofInt_nonneg _)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

/-- **`|M₁(X)| ≤ X² E(T, j)`** (`X = N + 1`), under the hypotheses of `Cx.psi1_param`. -/
theorem mu1_paramU {N j : Nat} (P : UPar) {T : Nat} (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * (udT P T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.abs (mert1 N)) (R.ofQ (mq (N + 1) * mq (N + 1) * EbdU P T j)) := by
  have b := R.le_of_eqv_of_le (norm_respects (eqv_symm (c2pi_sub0 _))) (mu1_boundP N j P T)
  have mo := tot_mono (ofInt_nonneg (2 * T + 4))
    (R.mul_le_mul_left' (pB_nonneg N (cj j) T) (R.ofQ_le (SBM_le j))) (ehUP_le_ehBU N P T j) (evUP_le_evBU N P T j)
  have t := tot_le (ofInt_nonneg (2 * T + 4)) (pB_le T hj) (ehBU_le P T hj) (evBU_le (j := j) P hL)
  exact quarter_le (R.le_trans (c2pi_norm_ge _) (R.le_trans b (R.le_trans mo
    (R.le_of_le_of_eqv t (R.ofQ_eqv (prate_q (N + 1) eN1 (QBU P T) (pE1U P T j) j T))))))

/-- **`M₁(X) = O(X² ((j+1)² + (m+1)³)/T)`**, constants as in `Cx.psi1_rateU`. -/
theorem mu1_rateU (P : UPar) {N j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat N)) :
    R.Le (R.abs (mert1 N))
      (R.ofQ (mq (N + 1) * mq (N + 1) *
        EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)) := by
  have hXX : Q.Le 0 (mq (N + 1) * mq (N + 1)) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)
  exact R.le_trans (mu1_paramU P hj (hL_of_mU P hT hL)) (R.ofQ_le (Q.mul_le_mul hXX (Q.le_refl _)
    (EbdG_nonneg _ _ _ _ _) (EbdG_mono eN1 j T (QBU_le_m P hT) (pE1U_le_m P j hT))))

theorem mu1_atU (P : UPar) {Pn Bt Tp j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hPB : Bt ≤ Pn) (hPT : Pn ≤ Tp)
    (hj : R.Le (R.lnat Tp) (R.ofQ (mq (j + 1)))) (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat Bt)) :
    R.Le (R.abs (mert1 Pn))
      (R.ofQ (mq (Tp + 1) * mq (Tp + 1) *
        EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)) := by
  have hX : Q.Le (mq (Pn + 1) * mq (Pn + 1)) (mq (Tp + 1) * mq (Tp + 1)) :=
    Q.mul_le_mul (ofInt_nonneg _) (mq_le_of (by omega)) (ofInt_nonneg _) (mq_le_of (by omega))
  exact R.le_trans (mu1_rateU P hT (R.le_trans (R.lnat_le hPT) hj) (R.le_trans hL (R.lnat_le hPB)))
    (R.ofQ_le (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hX (EbdG_nonneg _ _ _ _ _) (Q.le_refl _)))

/-- **`M(X) = O(H + X² E/H)`** on the region of width `c/log T`, constants those of `Cx.psi_rateU`. -/
theorem mu_rateU (P : UPar) {B h j m T : Nat} (hT : T + 8 ≤ 2 ^ m)
    (hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat B)) :
    R.Le (R.abs (mertN (B + (h + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) +
        R.ofQ (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
          EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T)))) := by
  have hm := mu1_atU P (Pn := B) hT (Nat.le_refl _) (by omega) hj hL
  have h0 := mu1_atU P (Pn := B + (h + 1)) hT (by omega) (by omega) hj hL
  have hp := mu1_atU P (Pn := B + (h + 1) + (h + 1)) hT (by omega) (Nat.le_refl _) hj hL
  refine R.le_trans (mu_of_mu1 hm h0 hp) (R.mul_le_mul_ofQ (invSucc_nonneg h) (R.add_le_add (R.le_refl _)
    (R.le_of_eqv ?_)))
  generalize mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
    EbdG eN1 ((T + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + j + 4) j T = z
  exact RE.eqv [] (e1 := .add (.const z) (.add (.const z) (.const z))) (e2 := .const (mq 3 * z)) fun v => by qr2

/-- **`|M(X)| ≤ X (48 K_E W + 1)/2^r`**, `W = blen(X+H)² + (m+1)³`, under the hypotheses of `Cx.psi_XU`. -/
theorem mu_XU (P : UPar) {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKdU P * (m + 1) ^ 2) ≤ B + 1) :
    R.Le (R.abs (mertN (B + (h + 1))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKEU P * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have h16 : 16 ≤ 2 ^ m := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
  have hT : 2 ^ m - 8 + 8 ≤ 2 ^ m := by omega
  have hR : 2 ^ r * 2 ^ r ≤ 2 * (2 ^ m - 8 + 2) := by
    have : 2 ^ r * 2 ^ r ≤ 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (Nat.log2 (B + (h + 1) + (h + 1)) + 1))) :=
    lnat_le_pow2 (lt_blen _)
  have hL : R.Le (R.ofQ (mq (6 * gKdU P * (m + 1) ^ 2))) (R.lnat B) :=
    R.le_of_eqv_of_le (R.ofQ_eqv (half_eqv (gKdU P) ((m + 1) ^ 2))) (lnat_ge_half hB)
  have p := mu_rateU P (B := B) (h := h) (T := 2 ^ m - 8) hT hj hL
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hnum := num_gen eN1 (gKqU P) (gKdU P) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8) ((m + 1) ^ 3) (m + 1)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2) (SBn (Nat.log2 (B + (h + 1) + (h + 1))))
    (by have : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by iring
        have : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos hm1 hm1
        have : m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.le_mul_of_pos_right _ this
        omega) (Nat.pow_pos hm1)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j; unfold SBn; have : 2 * (8 * j + 8) * (2 * j + 3) + 16 * ((j + 1) * j) = 48 * (j + 1) ^ 2 := by iring
        omega)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j
        have : (j + 1) ^ 2 = (j + 1) * (j + 1) := by iring
        have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
        omega)
  have fq := fin_q h (B + h + 2) (B + (h + 1) + (h + 1) + 1) (2 ^ m - 8 + 2) (2 ^ r) (gKEU P)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2 + (m + 1) ^ 3) _ (by omega) hHX hXH hR hnum (Nat.two_pow_pos r)
    (Nat.mul_pos (by omega) (by omega))
  refine R.le_trans p (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le fq))
  exact RE.eqv [] (e1 := .mul (.const (invSucc h)) (.add (.const (mq (h + 1) * mq (h + 1) * invSucc 1))
      (.const (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
        EbdG eN1 ((2 ^ m - 8 + 5) * gKqU P * (m + 1) ^ 3) (4 * gKdU P * (m + 1) + Nat.log2 (B + (h + 1) + (h + 1)) + 4)
          (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8))))))
    (e2 := .const (invSucc h * (mq (h + 1) * mq (h + 1) * invSucc 1 + mq 3 * (mq (B + (h + 1) + (h + 1) + 1) *
      mq (B + (h + 1) + (h + 1) + 1) * EbdG eN1 ((2 ^ m - 8 + 5) * gKqU P * (m + 1) ^ 3)
        (4 * gKdU P * (m + 1) + Nat.log2 (B + (h + 1) + (h + 1)) + 4) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8)))))
    fun _ => Q.eqv_refl _

/-- **`M(X) = O(X exp(−c √log X))`, unconditionally**: `|M(X)| ≤ X (48 K_E W + 1)/2^r` for the Mertens function
  `M = TDLean.Factor.mertens`, `X = B + H + 1`, `W = blen(X+H)² + (m+1)³`, for `m ≥ 4`, `2r ≤ m`,
  `H·2^r ≤ X ≤ 2H·2^r` and `2^{12 K_d (m+1)²} ≤ X − H`, with `K_d = Cx.gKdU uP0`, `K_E = Cx.gKEU uP0`. -/
theorem mertens_sqrt {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKdU uP0 * (m + 1) ^ 2) ≤ B + 1) :
    R.Le (R.abs (R.ofQ (ofInt (TDLean.Factor.mertens (B + (h + 1) + 1)))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKEU uP0 * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (mertN_eq _))) (mu_XU uP0 hm hr hHX hXH hB)

end Cx

end TDLean.Constructive
