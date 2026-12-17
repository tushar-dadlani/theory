/-
  TDLean.Constructive.CxBSD41Cls2 -- **BSD rank 2, `y² = x³ − 1681x`: from rational to real points for theta
  series with complex weights** (tools for the theta transformation of `Cx.Ecl41`, `Cx.Ocl41`).

  UNCONDITIONAL, generic. For weights `‖ω‖ ≤ W`, `‖ω'‖ ≤ W'`, `Ψ_ω(s) = Σ_m ω(m) e^{−π(m+1)²s}`,
  `Ψ₁_ω(s) = Σ_m ω(m)(m+1) e^{−π(m+1)²s}`, a modulus `N = P + 1`, and real `y ∈ [1/(L+1), L+1]`, `z = 1/y`:
  * **`Cx.realE41`**: if `r Ψ_ω(r²/N²) = b + Ψ_ω'(1/r²)` for every rational `r = (S+1)/(T+1)`, then
    `y Ψ_ω(y²/N²) = b + Ψ_ω'(z²)`;
  * **`Cx.realO41`**: if `r³ Ψ₁_ω(r²/N²) = κ Ψ₁_ω'(1/r²)` for every such `r` (`‖κ‖ ≤ Kκ`), then
    `y³ Ψ₁_ω(y²/N²) = κ Ψ₁_ω'(z²)`.
  The proofs are those of `Cx.theta_chi_real`, `Cx.theta_odd_real`, with the rational identity as a hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem norm_one_le41 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))
    (RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun v => by qrv)))

theorem addb_alg41 (b X Y : Cx) : Eqv ((b + X) + -(b + Y)) (X + -Y) :=
  CE.eqv [b, X, Y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) (fun v => by cering) (fun v => by cering)

/-- Constants of `realE41`. -/
abbrev reTB41 (L P W : Nat) : Nat := W * chKy L P * (0 + 2) + 2
abbrev reD41 (L P W W' k : Nat) : Nat :=
  psDW41 (W * chKy L P) 0 (thBL L * thBL L) W (thBL L * (k + 1)) +
    psDW41 (W' * thK0 L) 0 (thBL L * thBL L) W' (1 * (k + 1))
abbrev reE41 (L P W W' k : Nat) : Nat := eF (thBL L) (reD41 L P W W' k) (reTB41 L P W) k (2 * L + 2)

/-- **Even weighted theta identities pass from rational to real points.** -/
theorem realE41 (P L : Nat) {W W' : Nat} {ω ω' : Nat → Cx} (hω : ∀ i, R.Le (norm (ω i)) (R.ofQ (mq W)))
    (hω' : ∀ i, R.Le (norm (ω' i)) (R.ofQ (mq W'))) (b : Cx)
    (hrat : ∀ S T : Nat, ∀ {K j K' j' : Nat}
      (h1 : DBound (fun m => ω m * pt (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) m) K j)
      (h2 : DBound (fun m => ω' m * pt (R.ofQ (qr (T + 1) S * qr (T + 1) S)) m) K' j'),
      Eqv (ofR (R.ofQ (qr (S + 1) T)) * dLim _ h1) (b + dLim _ h2))
    {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z)
    (hy0 : R.Le (R.ofQ (invSucc L)) y) (hy1 : R.Le y (R.ofQ (mq (L + 1))))
    {K j K' j' : Nat} (h1 : DBound (fun m => ω m * pt (y * y * R.ofQ (invSucc P * invSucc P)) m) K j)
    (h2 : DBound (fun m => ω' m * pt (z * z) m) K' j') :
    Eqv (ofR y * dLim _ h1) (b + dLim _ h2) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (mq (thBL L))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (2 * L + 1))) (.const (mq (thBL L)))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc thBL; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := invSucc_anti (by omega)
  have hLB : Q.Le (mq (L + 1)) (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (by unfold thBL; omega))
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 11) fun k => ?_)
  obtain ⟨S, T, hρ⟩ := rat_near L (reE41 L P W W' k) (R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy0) hy1
  have hrr : R.Eqv (R.ofQ (qr (S + 1) T) * R.ofQ (qr (T + 1) S)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qr (S + 1) T)) (.const (qr (T + 1) S))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hη := R.le_trans hρ (R.ofQ_le (invSucc_anti (show 2 * L + 1 ≤ reE41 L P W W' k from
    Nat.le_trans (Nat.le_succ _) (eF_d (thBL_pos L) (Nat.succ_pos _)))))
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (mq (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (S + 1) T)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1))
      (invSucc L + -invSucc (2 * L + 1)) by
        unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)))
      (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (S + 1) T)) (R.ofQ (mq (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (show 1 ≤ L + 1 by omega)))))
      (Q.le_of_eqv (show Q.Eqv (mq (L + 1) + mq (L + 1)) (mq (thBL L)) by
        unfold Q.Eqv mq ofInt thBL; simp only [add_num, add_den]; push_cast; iring))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 := qr_nonneg' T S
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqbL L by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqbL L br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqbL L bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqbL L br'0 br'1
  have hsq1 : R.Eqv (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T) * R.ofQ (invSucc P * invSucc P)) :=
    RE.eqv [] (e1 := .const (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (e2 := .mul (.mul (.const (qr (S + 1) T)) (.const (qr (S + 1) T))) (.const (invSucc P * invSucc P)))
      fun _ => Q.eqv_refl _
  have hsq2 : R.Eqv (R.ofQ (qr (T + 1) S * qr (T + 1) S)) (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S)) :=
    RE.eqv [] (e1 := .const (qr (T + 1) S * qr (T + 1) S))
      (e2 := .mul (.const (qr (T + 1) S)) (.const (qr (T + 1) S))) fun _ => Q.eqv_refl _
  have hY := dbound_wmul41 hω (pt_dbound (chL0 L P) (low_scale L P sy0))
  have hR1 := dbound_wmul41 hω (pt_dbound (chL0 L P) (R.le_of_le_of_eqv (low_scale L P sr0) (R.eqv_symm hsq1)))
  have hZ := dbound_wmul41 hω' (pt_dbound (thL0 L) sz0)
  have hR2 := dbound_wmul41 hω' (pt_dbound (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2)))
  have hrat' : Eqv (ofR (R.ofQ (qr (S + 1) T)) * dLim _ hR1) (ofR (R.ofQ 1) * (b + dLim _ hR2)) :=
    eqv_trans (hrat S T hR1 hR2) (eqv_symm (one_mul_eqv' _))
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  have hsq_y : R.Le (R.abs (y * y + -(R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T))))
      (R.ofQ (invSucc (reD41 L P W W' k))) :=
    sq_near ay ar hρ (eF_a (thBL_pos L) (Nat.succ_pos _))
  have hsq_z : R.Le (R.abs (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (reD41 L P W W' k))) :=
    sq_near_inv hzy hrr az ar' hρ (eF_b (thBL_pos L) (Nat.succ_pos _))
  have hD1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P) +
      -R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (invSucc (psDW41 (W * chKy L P) 0 (thBL L * thBL L) W (thBL L * (k + 1))))) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hsq1)) (RE.eqv [y, R.ofQ (qr (S + 1) T)]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.const (invSucc P * invSucc P)))
          (.neg (.mul (.mul (.var 1) (.var 1)) (.const (invSucc P * invSucc P)))))
        (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
          (.const (invSucc P * invSucc P))) fun v => by qring)))
      (abs_scale_le (cq_nonneg P) (cq_le1 P) hsq_y)) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hD2 : R.Le (R.abs (R.ofQ (qr (T + 1) S * qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (psDW41 (W' * thK0 L) 0 (thBL L * thBL L) W' (1 * (k + 1))))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl _))) hsq_z)
      (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P))) (R.ofQ (mq (thBL L * thBL L))) :=
    abs_scale_le (cq_nonneg P) (cq_le1 P) sy1
  have hs2 : R.Le (R.abs (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (mq (thBL L * thBL L))) :=
    R.le_of_eqv_of_le (R.abs_respects hsq1) (abs_scale_le (cq_nonneg P) (cq_le1 P) sr1)
  have d1 := psiC_close41 hω hY hR1 hs1 hs2 hD1
  have d2 := psiC_close41 hω' hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  have d2' : R.Le (norm ((b + dLim _ hR2) + -(b + dLim _ hZ))) (R.ofQ (mq 5 * invSucc (1 * (k + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (addb_alg41 _ _ _)) d2
  have n1 : R.Le (R.abs (y + -R.ofQ (qr (S + 1) T)) * norm (dLim _ hY)) (R.ofQ (invSucc k)) :=
    lin_near hρ (norm_nonneg _) (dLim_bd hY) (eF_c (thBL_pos L) (Nat.succ_pos _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) c1)
    (neg_respects (eqv_trans (add_respects (eqv_refl _) c2) (eqv_symm (one_mul_eqv' _))))))
    (R.le_trans (theta_err_chi y _ _ _ _ _ _ hrat') ?_)
  exact sum11 n1 (prod5 ar (norm_nonneg _) d1) (prod5 norm_one_le41 (norm_nonneg _) d2')

/-- Constants of `realO41`. -/
abbrev roTB41 (L P W : Nat) : Nat := W * odK1 L P * (0 + 2) + 2
abbrev roD41 (L P W W' Kk k : Nat) : Nat :=
  psDW1_41 (W * odK1 L P) 0 (thBL L * thBL L) W (thBL L * thBL L * thBL L * (k + 1)) +
    psDW1_41 (W' * odK2 L) 0 (thBL L * thBL L) W' (Kk * (k + 1))
abbrev roE41 (L P W W' Kk k : Nat) : Nat := 3 * eF (thBL L) (roD41 L P W W' Kk k) (roTB41 L P W) k (2 * L + 2)

/-- **Odd weighted theta identities pass from rational to real points.** -/
theorem realO41 (P L : Nat) {W W' Kk : Nat} {ω ω' : Nat → Cx} (hω : ∀ i, R.Le (norm (ω i)) (R.ofQ (mq W)))
    (hω' : ∀ i, R.Le (norm (ω' i)) (R.ofQ (mq W'))) (κ : Cx) (hκ : R.Le (norm κ) (R.ofQ (mq Kk)))
    (hrat : ∀ S T : Nat, ∀ {K j K' j' : Nat}
      (h1 : DBound (fun m => ω m * pto (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) m) K j)
      (h2 : DBound (fun m => ω' m * pto (R.ofQ (qr (T + 1) S * qr (T + 1) S)) m) K' j'),
      Eqv (ofR (R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T))) * dLim _ h1)
        (κ * dLim _ h2))
    {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z)
    (hy0 : R.Le (R.ofQ (invSucc L)) y) (hy1 : R.Le y (R.ofQ (mq (L + 1))))
    {K j K' j' : Nat} (h1 : DBound (fun m => ω m * pto (y * y * R.ofQ (invSucc P * invSucc P)) m) K j)
    (h2 : DBound (fun m => ω' m * pto (z * z) m) K' j') :
    Eqv (ofR (y * (y * y)) * dLim _ h1) (κ * dLim _ h2) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (mq (thBL L))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (2 * L + 1))) (.const (mq (thBL L)))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc thBL; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := invSucc_anti (by omega)
  have hLB : Q.Le (mq (L + 1)) (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (by unfold thBL; omega))
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 11) fun k => ?_)
  obtain ⟨S, T, hρ0⟩ := rat_near L (roE41 L P W W' Kk k) (R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy0) hy1
  have hEF : eF (thBL L) (roD41 L P W W' Kk k) (roTB41 L P W) k (2 * L + 2) ≤ roE41 L P W W' Kk k := by
    unfold roE41; omega
  have hρ : R.Le (R.abs (y + -R.ofQ (qr (S + 1) T)))
      (R.ofQ (invSucc (eF (thBL L) (roD41 L P W W' Kk k) (roTB41 L P W) k (2 * L + 2)))) :=
    R.le_trans hρ0 (R.ofQ_le (invSucc_anti hEF))
  have hrr : R.Eqv (R.ofQ (qr (S + 1) T) * R.ofQ (qr (T + 1) S)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qr (S + 1) T)) (.const (qr (T + 1) S))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hη := R.le_trans hρ (R.ofQ_le (invSucc_anti (show 2 * L + 1 ≤
    eF (thBL L) (roD41 L P W W' Kk k) (roTB41 L P W) k (2 * L + 2) from
    Nat.le_trans (Nat.le_succ _) (eF_d (thBL_pos L) (Nat.succ_pos _)))))
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (mq (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (S + 1) T)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1))
      (invSucc L + -invSucc (2 * L + 1)) by
        unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)))
      (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (S + 1) T)) (R.ofQ (mq (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (show 1 ≤ L + 1 by omega)))))
      (Q.le_of_eqv (show Q.Eqv (mq (L + 1) + mq (L + 1)) (mq (thBL L)) by
        unfold Q.Eqv mq ofInt thBL; simp only [add_num, add_den]; push_cast; iring))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 := qr_nonneg' T S
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqbL L by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqbL L br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqbL L bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqbL L br'0 br'1
  have hsq1 : R.Eqv (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T) * R.ofQ (invSucc P * invSucc P)) :=
    RE.eqv [] (e1 := .const (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (e2 := .mul (.mul (.const (qr (S + 1) T)) (.const (qr (S + 1) T))) (.const (invSucc P * invSucc P)))
      fun _ => Q.eqv_refl _
  have hsq2 : R.Eqv (R.ofQ (qr (T + 1) S * qr (T + 1) S)) (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S)) :=
    RE.eqv [] (e1 := .const (qr (T + 1) S * qr (T + 1) S))
      (e2 := .mul (.const (qr (T + 1) S)) (.const (qr (T + 1) S))) fun _ => Q.eqv_refl _
  have hY := dbound_wmul41 hω (pto_dbound (chL0 L P) (low_scale L P sy0))
  have hR1 := dbound_wmul41 hω (pto_dbound (chL0 L P) (R.le_of_le_of_eqv (low_scale L P sr0) (R.eqv_symm hsq1)))
  have hZ := dbound_wmul41 hω' (pto_dbound (thL0 L) sz0)
  have hR2 := dbound_wmul41 hω' (pto_dbound (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2)))
  have hrat' := hrat S T hR1 hR2
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  have hsq_y : R.Le (R.abs (y * y + -(R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T))))
      (R.ofQ (invSucc (roD41 L P W W' Kk k))) :=
    sq_near ay ar hρ (eF_a (thBL_pos L) (Nat.succ_pos _))
  have hsq_z : R.Le (R.abs (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (roD41 L P W W' Kk k))) :=
    sq_near_inv hzy hrr az ar' hρ (eF_b (thBL_pos L) (Nat.succ_pos _))
  have hD1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P) +
      -R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (invSucc (psDW1_41 (W * odK1 L P) 0 (thBL L * thBL L) W (thBL L * thBL L * thBL L * (k + 1))))) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hsq1)) (RE.eqv [y, R.ofQ (qr (S + 1) T)]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.const (invSucc P * invSucc P)))
          (.neg (.mul (.mul (.var 1) (.var 1)) (.const (invSucc P * invSucc P)))))
        (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
          (.const (invSucc P * invSucc P))) fun v => by qring)))
      (abs_scale_le (cq_nonneg P) (cq_le1 P) hsq_y)) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hD2 : R.Le (R.abs (R.ofQ (qr (T + 1) S * qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (psDW1_41 (W' * odK2 L) 0 (thBL L * thBL L) W' (Kk * (k + 1))))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl _))) hsq_z)
      (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P))) (R.ofQ (mq (thBL L * thBL L))) :=
    abs_scale_le (cq_nonneg P) (cq_le1 P) sy1
  have hs2 : R.Le (R.abs (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (mq (thBL L * thBL L))) :=
    R.le_of_eqv_of_le (R.abs_respects hsq1) (abs_scale_le (cq_nonneg P) (cq_le1 P) sr1)
  have d1 := psiC1_close41 hω hY hR1 hs1 hs2 hD1
  have d2 := psiC1_close41 hω' hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  have hcube : R.Le (R.abs (y * (y * y) + -(R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))))
      (R.ofQ (invSucc (roTB41 L P W * (k + 1)))) :=
    R.le_trans (cube_close ay ar) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hρ0)
      (R.ofQ_le (qsmall' (odE_cube (thBL_pos L) (Nat.succ_pos _)))))
  have n1 : R.Le (R.abs (y * (y * y) + -(R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))) *
      norm (dLim _ hY)) (R.ofQ (invSucc k)) :=
    lin_near hcube (norm_nonneg _) (dLim_bd hY) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) c1)
    (neg_respects (mul_respects (eqv_refl _) c2)))) (R.le_trans (theta_err_chi _ _ _ _ _ _ _ hrat') ?_)
  exact sum11 n1 (prod5 (cube_bd ar) (norm_nonneg _) d1) (prod5 hκ (norm_nonneg _) d2)

end Cx

end TDLean.Constructive
