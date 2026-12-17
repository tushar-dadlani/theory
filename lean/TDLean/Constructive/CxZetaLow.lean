/-
  TDLean.Constructive.CxZetaLow -- **tools for bounding `ζ` below near `σ_c + iT₀`**.

  * `g² ≤ x² ⇒ g ≤ x` for rational `g > 0` (`R.ge_of_sq_ge_q`); sample points have `‖Rω^j‖ ≤ 2R`.
  * η-scaling: `‖ηP‖ ≤ X ⇒ |P|² ≤ ((K+1)X)²` and `Y ≤ ‖ηP‖ ⇒ ½((K+1)Y)² ≤ |P|²` (`Cx.eta_up`, `Cx.eta_low`).
  * At the centre `c = σ_c + iT₀`, `σ_c ≥ 9/8`, `T₀ ≥ 1`: `‖(c − 1)ζ_E(c)‖ ≥ 1/(2(z_K + 1))`
    (`Cx.zetaE_centre_low`, from `ζ_E = ζ_C = ζ` and `Cx.zeta_lower`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaTaylor
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`g² ≤ x² ⇒ g ≤ x`** for rational `g > 0`. -/
theorem R.ge_of_sq_ge_q {x : R} {g : Q} (hg : 0 < g.num) (hx : R.Le (R.ofQ 0) x)
    (h : R.Le (R.ofQ g * R.ofQ g) (x * x)) : R.Le (R.ofQ g) x :=
  R.le_of_le_imp fun hxg => cancel_qmul hg (R.le_trans h (R.mul_le_mul_nonneg hxg hx))

theorem norm_ωpt_le (m : Nat) {r : R} (hr : R.Le (R.ofQ 0) r) (j : Nat) :
    R.Le (norm (ofR r * pow (ωm m) j)) (R.ofQ (mq 2) * r) :=
  R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_of_eqv_of_le (R.mul_respects (R.abs_of_nonneg hr) (R.eqv_refl _))
    (R.le_of_le_of_eqv (R.mul_le_mul_left' hr (R.add_le_add (ωpow_re_le m j) (ωpow_im_le m j)))
      (RE.eqv [r] (e1 := .mul (.var 0) (.add (.const 1) (.const 1))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))

theorem eta_mul_eqv (Kη : Nat) (P : Cx) :
    Eqv (ofR (R.ofQ (mq (Kη + 1))) * (ofR (R.ofQ (invSucc Kη)) * P)) P :=
  eqv_trans (bc_assoc _ _ _) (eqv_trans (mul_respects (eqv_trans (mul_comm _ _) (eta_k Kη)) (eqv_refl _)) (one_mul_eqv' _))

theorem norm_eta (Kη : Nat) (P : Cx) :
    R.Eqv (norm P) (R.ofQ (mq (Kη + 1)) * norm (ofR (R.ofQ (invSucc Kη)) * P)) :=
  R.eqv_trans (norm_respects (eqv_symm (eta_mul_eqv Kη P))) (R.eqv_trans (norm_ofR_mulE _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))

theorem eta_up {Kη : Nat} {P : Cx} {X : R} (h : R.Le (norm (ofR (R.ofQ (invSucc Kη)) * P)) X) :
    R.Le (normSq P) ((R.ofQ (mq (Kη + 1)) * X) * (R.ofQ (mq (Kη + 1)) * X)) := by
  have h1 : R.Le (norm P) (R.ofQ (mq (Kη + 1)) * X) :=
    R.le_of_eqv_of_le (norm_eta Kη P) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h)
  exact R.le_trans (normSq_le_norm_sq P) (rmul_le2 h1 h1 (R.le_trans (norm_nonneg _) h1) (norm_nonneg _))

theorem eta_low {Kη : Nat} {P : Cx} {Y : R} (hY0 : R.Le (R.ofQ 0) Y) (h : R.Le Y (norm (ofR (R.ofQ (invSucc Kη)) * P))) :
    R.Le (R.ofQ (invSucc 1) * ((R.ofQ (mq (Kη + 1)) * Y) * (R.ofQ (mq (Kη + 1)) * Y))) (normSq P) := by
  have hm := R.ofQ_le (ofInt_nonneg (Kη + 1))
  have h1 : R.Le (R.ofQ (mq (Kη + 1)) * Y) (norm P) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' hm h) (R.eqv_symm (norm_eta Kη P))
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 h1 h1 (norm_nonneg _)
    (R.mul_nonneg hm hY0))) (normSq_ge_half P)

theorem ns_eta (Kη : Nat) (P : Cx) :
    R.Eqv (normSq (ofR (R.ofQ (invSucc Kη)) * P)) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * normSq P) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))

theorem negabs_le (x : R) : R.Le (-R.abs x) x :=
  R.le_of_le_of_eqv (R.neg_le_neg (R.neg_le_abs x)) (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun v => by qringc)

theorem im_cu1 (σ T0 : Q) (u : Cx) : R.Eqv (ctr σ T0 + u + -ofR (R.ofQ 1)).im (R.ofQ T0 + u.im) :=
  show R.Eqv (R.ofQ T0 + u.im + -R.ofQ 0) _ from
    RE.eqv [u.im] (e1 := .add (.add (.const T0) (.var 0)) (.neg (.const 0))) (e2 := .add (.const T0) (.var 0))
      fun v => by qringc

theorem re_cu (σ T0 : Q) (u : Cx) : R.Eqv (ctr σ T0 + u).re (R.ofQ σ + u.re) := R.eqv_refl _

/-- `|c + u − 1| ≥ 1` when `‖u‖ ≤ ρ` and `1 + ρ ≤ T₀`. -/
theorem box_im {σ T0 : Q} {u : Cx} {ρu : R} (hu : R.Le (norm u) ρu) (hT : R.Le (R.ofQ 1 + ρu) (R.ofQ T0)) :
    R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + u + -ofR (R.ofQ 1))) := by
  have a : R.Le (R.ofQ 1) (R.ofQ T0 + -norm u) :=
    R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.add_le_add (R.le_refl _) hu) hT))
      (RE.eqv [norm u] (e1 := .add (.const T0) (.neg (.add (.const 1) (.var 0))))
        (e2 := .add (.add (.const T0) (.neg (.var 0))) (.neg (.const 1))) fun v => by qringc))
  have b : R.Le (R.ofQ T0 + -norm u) (R.ofQ T0 + u.im) :=
    R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg (abs_im_le u)) (negabs_le _))
  have c : R.Le (R.ofQ T0 + u.im) (R.abs (ctr σ T0 + u + -ofR (R.ofQ 1)).im) :=
    R.le_of_eqv_of_le (R.eqv_symm (im_cu1 σ T0 u)) (R.le_abs_self' _)
  exact R.le_trans (R.ofQ_le (invSucc_le_one 0)) (R.le_trans a (R.le_trans b (R.le_trans c (abs_im_le _))))

/-- `Re(c + u) ≥ σ − ρ`. -/
theorem box_re {σ T0 : Q} {u : Cx} {ρu : R} (hu : R.Le (norm u) ρu) :
    R.Le (R.ofQ σ + -ρu) (ctr σ T0 + u).re :=
  R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le u) hu)) (negabs_le _))

/-- `‖c + u‖ ≤ |σ| + |T₀| + ρ`. -/
theorem box_norm {σ T0 : Q} {u : Cx} {ρu : R} (hu : R.Le (norm u) ρu) :
    R.Le (norm (ctr σ T0 + u)) (R.abs (R.ofQ σ) + R.abs (R.ofQ T0) + ρu) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) hu)

theorem g0_sq_le (z : Nat) : R.Le (R.ofQ (invSucc (2 * z + 1)) * R.ofQ (invSucc (2 * z + 1)))
    (R.ofQ (invSucc 1) * (R.ofQ (invSucc z) * R.ofQ (invSucc z))) := by
  refine R.le_of_eqv_of_le (ofQ_mulE _ _) (R.le_of_le_of_eqv (R.ofQ_le ?_) (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _))))
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast
  have : ((2 * (z : Int) + 1 + 1) * (2 * z + 1 + 1)) = 4 * ((z + 1) * (z + 1)) := by iring
  rw [this]
  have hP : (0 : Int) ≤ ((z : Int) + 1) * (z + 1) := Int.mul_nonneg (by omega) (by omega)
  generalize ((z : Int) + 1) * (z + 1) = P at *
  omega

/-- **The centre**: `‖(c − 1)ζ_E(c)‖ ≥ 1/(2(z_K + 1))` for `c = σ + iT₀`, `σ ≥ 9/8`, `T₀ ≥ 1`. -/
theorem zetaE_centre_low {σ T0 : Q} {N0 S j : Nat} (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (R.ofQ σ))
    (hT : R.Le (R.ofQ 1) (R.ofQ T0))
    (hS : R.Le (norm (ctr σ T0 + ofR (R.ofQ 0))) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + ofR (R.ofQ 0) + -ofR (R.ofQ 1)))) (hN0 : S + 2 ≤ N0 + 2)
    (hσj : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((ctr σ T0 + ofR (R.ofQ 0)).re + R.ofQ (mq 4))) :
    R.Le (R.ofQ (invSucc (2 * zK 7 + 1)))
      (norm ((ctr σ T0 + ofR (R.ofQ 0) + -ofR (R.ofQ 1)) * zetaE N0 (ctr σ T0 + ofR (R.ofQ 0)) ⟨0, hk⟩
        (emtail_dbound hS hk hN0 hσj))) := by
  have hre : R.Eqv (ctr σ T0 + ofR (R.ofQ 0)).re (R.ofQ σ) :=
    RE.eqv [] (e1 := .add (.const σ) (.const 0)) (e2 := .const σ) fun v => by first | qr2 | qrh2 | qringc
  have h7 : ZHalf 7 (ctr σ T0 + ofR (R.ofQ 0)) := R.le_of_le_of_eqv hσ (R.eqv_symm hre)
  have h0 : ZStrip 0 (ctr σ T0 + ofR (R.ofQ 0)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 7))))
      (R.le_of_le_of_eqv hσ (R.eqv_symm hre))
  have ez : Eqv (zetaE N0 (ctr σ T0 + ofR (R.ofQ 0)) ⟨0, hk⟩ (emtail_dbound hS hk hN0 hσj))
      (zeta 7 (ctr σ T0 + ofR (R.ofQ 0)) h7) :=
    eqv_trans (eqv_symm (zetaE_eqv_zetaC h0 hS ⟨0, hk⟩ _)) (eqv_symm (zeta_eqv_zetaC h7 h0 hS ⟨0, hk⟩))
  have hz := R.le_of_le_of_eqv (zeta_lower h7) (norm_respects (eqv_symm ez))
  have hz0 := R.ofQ_le (invSucc_nonneg (zK 7))
  have hns : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc (zK 7)) * R.ofQ (invSucc (zK 7))))
      (normSq (zetaE N0 (ctr σ T0 + ofR (R.ofQ 0)) ⟨0, hk⟩ (emtail_dbound hS hk hN0 hσj))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hz hz (R.le_trans hz0 hz) hz0))
      (normSq_ge_half _)
  have hc1 : R.Le (R.ofQ 1) (normSq (ctr σ T0 + ofR (R.ofQ 0) + -ofR (R.ofQ 1))) := by
    have hT0 : R.Le (R.ofQ 0) (R.ofQ T0) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hT
    refine R.le_trans ?_ (im_sq_le _)
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
      first | qr2 | qrh2 | qringc) (R.le_of_le_of_eqv (rmul_le2 hT hT hT0 (R.ofQ_le (by unfold Q.Le; decide)))
        (R.mul_respects (R.eqv_symm ?_) (R.eqv_symm ?_)))
    · exact R.eqv_trans (im_cu1 σ T0 _) (RE.eqv [] (e1 := .add (.const T0) (.const 0)) (e2 := .const T0) fun v => by
        first | qr2 | qrh2 | qringc)
    · exact R.eqv_trans (im_cu1 σ T0 _) (RE.eqv [] (e1 := .add (.const T0) (.const 0)) (e2 := .const T0) fun v => by
        first | qr2 | qrh2 | qringc)
  refine R.ge_of_sq_ge_q (by show (0 : Int) < 1; decide) (norm_nonneg _) (R.le_trans (g0_sq_le _)
    (R.le_trans ?_ (normSq_le_norm_sq _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * (R.ofQ (invSucc (zK 7)) * R.ofQ (invSucc (zK 7)))]
    (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.le_trans (rmul_le2 hc1 hns
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hc1) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
        (R.mul_nonneg hz0 hz0))) (R.le_of_eqv (R.eqv_symm (normSq_mul _ _))))

end Cx

end TDLean.Constructive
