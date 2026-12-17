/-
  TDLean.Constructive.CxLindZeta -- **W424: the convexity rectangle for `ζ` at `1/2 + iy₀`**.

  Under a uniformly zero-free half-plane `Re s > 1/2`, with `H = G·1/(s−1) = ζ` on `[1/4, 1/2+δ] × [y₀−1, y₀+1]`,
  `δ = (1673/256)/(M+1)` (so `1/2 + δ = sLo₃(1/2, M, M)`):
  * `|H| ≤ P = 2A(y₀)` on the rectangle (`A` the polynomial bound `Cx.Gz_poly_bd`);
  * `|H| ≤ Q = 2C·2^{log₂(S+8)/(n+1)}` on the right side (`Cx.zeta_eps_upperB`);
  * **`Cx.lind_zeta`**: `|ζ(1/2 + iy₀)| ≤ (2Q e^{λ(δ²+δ)} + 2P e^{−3λ/16})·2(M+1)·(width + height)` for every `λ ≥ 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLindRect
import TDLean.Constructive.CxThreeUpperB
import TDLean.Constructive.CxZFHMuRate
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1673/256`. -/
abbrev q1673 : Q := ⟨1673, 256, by decide⟩

/-- `δ = (1673/256)/(M+1)`. -/
abbrev δM (M : Nat) : Q := q1673 * invSucc M

theorem sLo3_half (M : Nat) : Q.Eqv (sLo3 (invSucc 1) M M) (invSucc 1 + δM M) := by
  unfold δM sLo3 sLo thS mq ofInt rho invSucc
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show q1673.num = 1673 from rfl,
    show q1673.den = 256 from rfl]; push_cast; iring

theorem δM_nonneg (M : Nat) : Q.Le 0 (δM M) := Q.mul_nonneg (by decide) (invSucc_nonneg _)

theorem δM_le (M : Nat) (hM : 27 ≤ M) : Q.Le (δM M) (invSucc 3) := by
  unfold δM Q.Le invSucc; simp only [mul_num, mul_den, show q1673.num = 1673 from rfl, show q1673.den = 256 from rfl]
  push_cast; omega

theorem δM_gt (M : Nat) : Q.Lt (invSucc 1 + invSucc M) (invSucc 1 + δM M) := by
  unfold δM Q.Lt invSucc; simp only [add_num, add_den, mul_num, mul_den, show q1673.num = 1673 from rfl,
    show q1673.den = 256 from rfl]; push_cast; iring_nf; omega

/-- `H = G · 1/(s−1)`, with `G` on the strip piece `Re s ≥ 1/4` at height `y₀`. -/
abbrev Hz {y0 : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) (z : Cx) : Cx :=
  Gz (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3) (Q.le_trans (invSucc_le_one 3) (by decide)) hy z *
    kern 1 0 (0 + 1) z

theorem lrct_reg {y0 δ : Q} (hδ : Q.Le 0 δ) (hδ4 : Q.Le δ (invSucc 3)) {z : Cx} (hz : (lRct y0 δ hδ).In z) :
    Reg (invSucc 3) y0 z := by
  refine ⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) hδ4) (by decide))), ?_⟩
  refine R.abs_le_of_both (R.le_trans (R.add_le_add hz.2.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (y0 + 1)) (.neg (.const y0))) (e2 := .const 1) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .neg (.add (.var 0) (.neg (.const y0))))
    (e2 := .add (.const y0) (.neg (.var 0))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg hz.2.1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const y0) (.neg (.const (y0 + -1))))
        (e2 := .const 1) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring)))

theorem lrct_im {y0 δ : Q} (hδ : Q.Le 0 δ) (hy8 : Q.Le 8 y0) {z : Cx} (hz : (lRct y0 δ hδ).In z) :
    R.Le (R.ofQ 7) z.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 7 (8 + -1)) (Q.add_le_add hy8 (Q.le_refl _))))
  hz.2.1

theorem far_one {z : Cx} (h : R.Le (R.ofQ 7) z.im) : Far 1 0 0 z :=
  Or.inr (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) 7)) (R.le_trans (R.le_trans h (R.le_of_eqv
    (RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))) (R.le_abs_self' _)))

theorem holo_Hz {y0 δ : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) (hy8 : Q.Le 8 y0)
    (hδ : Q.Le 0 δ) (hδ4 : Q.Le δ (invSucc 3)) {M : Nat} (hM : (lRct y0 δ hδ).Bd M) :
    HoloOn (lRct y0 δ hδ).In (fun z _ => Hz hy z) := by
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 3 (Sy + 4)
  have hder := Gz_der (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
    (Q.le_trans (invSucc_le_one 3) (by decide)) hy hd
  have hG : HoloOn (Reg (invSucc 3) y0) (fun z _ => Gz (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
      (Q.le_trans (invSucc_le_one 3) (by decide)) hy z) :=
    ⟨_, _, _, _, hder, fun w _ => Gz_bd _ _ _ _ w, fun w _ => Gz'_bd _ _ _ _ w⟩
  have hB : ∀ z, (lRct y0 δ hδ).In z → Ball (M + M) z := fun z hz => in_ball hM hz
  have h0 : HoloOn (lRct y0 δ hδ).In (fun z hz => inv (z + -ctr 1 0) ⟨0, far_norm (far_one (lrct_im hδ hy8 hz))⟩) :=
    holo_inv (F := fun z _ => z + -ctr 1 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (far_one (lrct_im hδ hy8 hz)))
  have hk := holo_congr h0 (F' := fun z _ => kern 1 0 (0 + 1) z) fun z hz =>
    eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 0) (far_one (lrct_im hδ hy8 hz))) _)
  have hG' := holo_mono (fun z (hz : (lRct y0 δ hδ).In z) => lrct_reg hδ hδ4 hz) hG
  exact holo_mul hG' hk

theorem Hz_respects {y0 : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) {a b : Cx} (h : Eqv a b) :
    Eqv (Hz hy a) (Hz hy b) :=
  mul_respects (Gz_resp _ _ _ _ h) (kern_respects _ _ _ h)

theorem q_abs_y {y0 : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) (hy8 : Q.Le 8 y0) :
    Q.Le (Q.abs y0) (mq (Sy + 1)) ∧ Q.Le (Q.abs (y0 + -1)) (mq (Sy + 1)) ∧ Q.Le (Q.abs (y0 + 1)) (mq (Sy + 1)) := by
  have h0 : Q.Le 0 y0 := Q.le_trans (by decide) hy8
  have hS : Q.Le y0 (mq Sy) := Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.abs_of_nonneg h0))) hy
  have h1 : Q.Le 0 (y0 + -1) := Q.le_trans (by decide : Q.Le 0 (8 + -1)) (Q.add_le_add hy8 (Q.le_refl _))
  have h2 : Q.Le 0 (y0 + 1) := Q.add_nonneg h0 (by decide)
  refine ⟨Q.le_trans hy (ofInt_le (Int.ofNat_le.mpr (Nat.le_succ _))), Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h1)) ?_,
    Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h2)) ?_⟩
  · have := Q.add_le_add hS (by decide : Q.Le (-1) 1)
    refine Q.le_trans this (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  · refine Q.le_trans (Q.add_le_add hS (Q.le_refl 1)) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **The convexity rectangle for `ζ` at `1/2 + iy₀`**, under a uniformly zero-free half-plane `Re s > 1/2`. -/
theorem lind_zeta (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (n M : Nat) (hM : 27 ≤ M) :
    ∃ C : Nat, ∀ (Sy : Nat) (y0 : Q) (hy : Q.Le (Q.abs y0) (mq Sy)) (_hy8 : Q.Le 8 y0) (lam : R)
      (_hl : R.Le (R.ofQ 0) lam),
      R.Le (norm (Hz hy (ctr (invSucc 1) y0)))
        (((R.ofQ (mq (2 * (C * 2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1))))) *
            (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δM M * δM M + δM M))) +
          (R.ofQ (mq (Az 3 Sy)) * R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) *
            (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) * R.ofQ (mq (2 * (M + 1)))) *
          (R.ofQ (Q.abs ((lRct y0 (δM M) (δM_nonneg M)).x2 - (lRct y0 (δM M) (δM_nonneg M)).x1)) +
            R.ofQ (Q.abs ((lRct y0 (δM M) (δM_nonneg M)).y2 - (lRct y0 (δM M) (δM_nonneg M)).y1)))) := by
  have hj : Q.Le (invSucc 1) (invSucc 1 + invSucc M) := le_add_of_nonneg_right (invSucc_nonneg _)
  have h0 : Q.Le 0 (invSucc 1 + invSucc M) := Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have h1 : Q.Le (invSucc 1 + invSucc M) 1 := by
    unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring_nf; omega
  have hm : Q.Le (mq 4 * rho M) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  obtain ⟨C, hC⟩ := zeta_eps_upperB hz (j := 1) hj h0 h1 hm n
  refine ⟨C + 1, fun Sy y0 hy hy8 lam hl => ?_⟩
  have hδ := δM_nonneg M
  have hδ4 := δM_le M hM
  obtain ⟨b0, b1, b2⟩ := q_abs_y hy hy8
  have hBd : (lRct y0 (δM M) hδ).Bd (Sy + 1) :=
    ⟨Q.le_trans (by decide : Q.Le (Q.abs (invSucc 3)) 1) (one_le_mq_succ' Sy),
     Q.le_trans (Q.le_of_eqv_of_le (Q.abs_of_nonneg (Q.add_nonneg (invSucc_nonneg 1) hδ))
       (Q.le_trans (Q.add_le_add (Q.le_refl _) hδ4) (by decide))) (one_le_mq_succ' Sy), b1, b2⟩
  have hy2 : Q.Le 2 y0 := Q.le_trans (by decide) hy8
  -- the bound on the rectangle
  have hP : ∀ z, (lRct y0 (δM M) hδ).In z → R.Le (norm (Hz hy z))
      (R.ofQ (mq (Az 3 Sy)) * R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) := fun z hz =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (Gz_poly_bd _ _ _ hy hy2 (lrct_reg hδ hδ4 hz))
      (kern_bd_far (Nat.le_refl 1) (Or.inr (R.le_trans (R.ofQ_le (by decide : Q.Le (mq 1) 7))
        (R.le_trans (R.le_trans (lrct_im hδ hy8 hz) (R.le_of_eqv (RE.eqv [z.im] (e1 := .var 0)
          (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))) (R.le_abs_self' _)))))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  -- the bound on the right side
  have hQ : ∀ t, R.Le (norm (Hz hy (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t)))
      (R.ofQ (mq (2 * ((C + 1) * 2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1)))))) := fun t => by
    have hin : (lRct y0 (δM M) hδ).In (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t) :=
      vp_in _ (Q.le_of_lt (lRct y0 (δM M) hδ).hx) (Q.le_refl _) t
    have hreg := lrct_reg hδ hδ4 hin
    have hfar := far_one (lrct_im hδ hy8 hin)
    have e := reg_edom (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
      (Q.le_trans (invSucc_le_one 3) (by decide)) hy hreg
    have eG := Gz_eq (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
      (Q.le_trans (invSucc_le_one 3) (by decide)) hy hreg e.1 e.2
    have hsl : R.Le (R.ofQ (sLo3 (invSucc 1) M M)) (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t).re :=
      R.le_of_eqv (R.ofQ_eqv (sLo3_half M))
    have hre2 : R.Le (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t).re (R.ofQ 2) :=
      R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) hδ4) (by decide))
    have him : R.Le (R.ofQ 3) (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t).im :=
      R.le_trans (R.ofQ_le (by decide : Q.Le 3 7)) (lrct_im hδ hy8 hin)
    have him2 : R.Le (vp (invSucc 1 + δM M) (y0 + -1) (y0 + 1) t).im (R.ofQ (mq (Sy + 1))) :=
      R.le_trans hin.2.2 (R.ofQ_le (Q.le_trans (Q.le_abs_self _) b2))
    have hb := hC (Sy + 1) e.1 e.2 hsl hre2 him him2
    have hb' := R.le_of_eqv_of_le (normSq_respects eG) (R.le_trans hb (mq_mono_mul (Nat.mul_le_mul_right
      (2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1))) (Nat.le_succ C)) (nsq_nonneg _)))
    have ek := kern_eq_inv (far_dsq (Nat.le_refl 0) hfar) ⟨0, far_norm hfar⟩
    have hn := R.le_of_eqv_of_le (normSq_respects (mul_respects (eqv_refl _) ek)) (ZFC.nsq_div_le _ hb')
    have hA1 : 1 ≤ (C + 1) * 2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1)) := Nat.mul_pos (by omega) Nat.one_le_two_pow
    generalize (C + 1) * 2 ^ (Nat.log2 (Sy + 1 + 7) / (n + 1)) = A at hn hA1 ⊢
    have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (2 * A))) := R.ofQ_le (by
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
    refine R.le_of_sq_le_ge1 (norm_nonneg _) h1 (R.le_trans (norm_sq_le_two _) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hn) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 2)) (.const (mq A))) (e2 := .mul (.const (mq (2 * A))) (.const 1)) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring))
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1))))
  have hx1 : Q.Lt (invSucc 3) (invSucc 1 + -invSucc M) := by
    unfold Q.Lt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega
  have hpos : Q.Lt 0 (1 + -invSucc M) := by
    unfold Q.Lt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy1 : Q.Lt (y0 + -1) (y0 + -invSucc M) := Q.lt_of_lt_of_le (Q.lt_add_of_pos hpos) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
  have hy2 : Q.Lt (y0 + invSucc M) (y0 + 1) := Q.lt_of_lt_of_le (Q.lt_add_of_pos hpos) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
  have hP0 : R.Le (R.ofQ 0) (R.ofQ (mq (Az 3 Sy)) * R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by decide))
  exact lind_core (H := Hz hy) (fun h => Hz_respects hy h) hδ hδ4 hBd (by omega) (holo_Hz hy hy8 hδ hδ4 hBd)
    (E0 := M) (Q.le_trans (by decide : Q.Le (Q.abs (invSucc 1)) 1) (one_le_mq_succ' Sy)) b0 hx1 (δM_gt M) hy1 hy2
    hP0 (R.ofQ_le (ofInt_nonneg _)) hl hP hQ

end Cx

end TDLean.Constructive
