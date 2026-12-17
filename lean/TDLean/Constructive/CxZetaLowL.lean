/-
  TDLean.Constructive.CxZetaLowL -- **W339: EF10h, the pigeonhole `ζ` line at every height, with Landau's bound**.

  `Cx.zeta_below2` with every hypothesis discharged, as `Cx.zeta_lowT` does for the averaged line: the constants of
  `Cx.zeta_lowT` (`σ = 9/8`, `R₁ = 2`, `ρ = 33/20`, …), the pigeonhole with spacing `1/(S_h+1)`, `S_h = 2B + 1`
  (heights within `[−1/4, 1/4]`), `N₂ = F = 4S_h + 3` (gap exactly `1/(F+1)`, `Cx.dgap`), and the budget of
  `TDLean.Constructive.CxBudgetPig` with that `F` (`Cx.hdom_okF`, `Cx.hdomL`).
  * **`Cx.zeta_lowL`**: for every `T ≥ 5` there is a height `T − 1/4 + i/(S_h+1)`, `i ≤ B`, on which
    `1/A ≤ (T+7)|ζ_E|`, **`‖Σ_{model roots} 1/(x − a)‖ ≤ B·2(F+1) + 400(L₀+2) + tail`** (Landau), and
    every model root is separated from the line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudgetPig

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The domination inequality** from `4·3^B·8G²·(32E₁)^{2B}·32·E₁^{2n} ≤ (E+1)²`, `n = 40(L₀+2)` (with `λ₀ = L₀`, `n_θ = 9`). -/
theorem hdom_okF (F z : Nat) {Kη B Ee L0 : Nat}
    (hN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (((F + 1)) ^ B * ((F + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    R.Le (R.ofQ (mq 2 * invSucc Ee) * R.ofQ (mq 2 * invSucc Ee) * R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B))
      (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * ((R.pw (R.ofQ (invSucc ((F + 1) - 1))) B *
        R.pw (R.ofQ (invSucc ((F + 1) - 1))) B) * (R.ofQ (m0c z Kη) * zκ (R.ofQ (mq L0)) 9))) := by
  -- the exponential factor
  have hx : R.Eqv ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * R.ofQ (mq (9 + 1))) (R.ofQ (mq (40 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.const (mq (9 + 1))))
      (e2 := .const (mq (40 * (L0 + 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have hexp := R.le_of_le_of_eqv (exp_neg_ge (40 * (L0 + 2))) (R.exp_respects (R.neg_respects (R.eqv_symm hx)))
  have i3 := R.ofQ_le (invSucc_nonneg 3)
  have hA := R.mul_le_mul_left' i3 hexp
  have hAA := rmul_le2 hA hA (R.mul_nonneg i3 (R.exp_nonneg _)) (R.mul_nonneg i3 (R.ofQ_le (invSucc_nonneg _)))
  have hz := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hAA
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (m0c z Kη)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hm := R.mul_le_mul_left' hm0 hz
  have h32 : 1 ≤ (F + 1) := Nat.succ_pos F
  have hc := inv_pow ((F + 1) - 1) B
  rw [Nat.sub_add_cancel h32] at hc
  have hP := R.mul_le_mul_left' (R.mul_self_nonneg (R.ofQ (invSucc (((F + 1)) ^ B - 1)))) hm
  have hK := R.mul_le_mul_left' (R.mul_self_nonneg (R.ofQ (invSucc Kη))) hP
  refine R.le_trans ?_ (R.le_trans hK (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.eqv_symm hc) (R.eqv_symm hc)) (R.eqv_refl _)))))
  -- the left side
  have hr : R.Le (R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B)) (R.ofQ (mq (3 ^ B))) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ B)) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le ?_) (R.ofQ_le ?_) B) (R.eqv_symm (mq_pow 3 B)))
    · show Q.Le 0 (ρc * ρc); unfold ρc Q.Le; simp only [mul_num, mul_den]; decide
    · show Q.Le (ρc * ρc) (mq 3); unfold ρc Q.Le mq ofInt; simp only [mul_num, mul_den]; decide
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) hr) (R.le_trans (R.le_of_eqv
    (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_)
      (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc Kη * invSucc Kη * (invSucc (((F + 1)) ^ B - 1) * invSucc (((F + 1)) ^ B - 1) *
          (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1) * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1))))))))
        (e2 := .mul (.mul (.const (invSucc Kη)) (.const (invSucc Kη))) (.mul (.mul (.const (invSucc (((F + 1)) ^ B - 1)))
          (.const (invSucc (((F + 1)) ^ B - 1)))) (.mul (.const (m0c z Kη)) (.mul (.const (invSucc 1))
            (.mul (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1))))
              (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1)))))))))
        fun _ => Q.eqv_refl _)))))
  have hp1 : 1 ≤ ((F + 1)) ^ B := Nat.one_le_pow _ _ (Nat.succ_pos F)
  have hp2 : 1 ≤ E1 ^ (40 * (L0 + 2)) := Nat.one_le_pow _ _ (Nat.le_add_left 1 eN1)
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  have h2 := Int.ofNat_le.mpr (Nat.mul_le_mul_left ((Kη + 1) * (Kη + 1)) hN)
  generalize ((F + 1)) ^ B = P at hp1 h2 ⊢
  generalize E1 ^ (40 * (L0 + 2)) = W at hp2 h2 ⊢
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast at h2 ⊢
  rw [Int.natCast_sub hp1, Int.natCast_sub hp2, Int.natCast_sub hG]; push_cast
  exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans h2 (Int.le_of_eq (by iring)))


/-- The pigeonhole spacing. -/
def ShL (T : Nat) : Nat := 2 * bpB (zK 7) (T + 6) + 1
/-- The gap factor `F` (`F + 1 = 4(S_h+1)`). -/
def FL (T : Nat) : Nat := 4 * ShL T + 3
/-- The kernel clamp of the root sum. -/
def mwL (T : Nat) : Nat := 2 * FL T + 9
theorem dgap (Sh : Nat) :
    R.Eqv (R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc (4 * Sh + 3))) (R.ofQ (invSucc (4 * Sh + 3))) :=
  RE.eqv [] (e1 := .add (.const (invSucc 1 * invSucc Sh)) (.neg (.const (invSucc (4 * Sh + 3)))))
    (e2 := .const (invSucc (4 * Sh + 3))) fun v => by qrpr

theorem hmwc_ok (F : Nat) : Q.Le (invSucc 0) (mq ((2 * F + 9) * (2 * F + 9)) * (cfc * (invSucc 9 * invSucc 9))) := by
  have h : 81 ≤ (2 * F + 9) * (2 * F + 9) := Nat.mul_le_mul (show 9 ≤ 2 * F + 9 by omega) (show 9 ≤ 2 * F + 9 by omega)
  have h' : ((81 : Nat) : Int) ≤ (((2 * F + 9) * (2 * F + 9) : Nat) : Int) := Int.ofNat_le.2 h
  unfold cfc; simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; omega

theorem dgapL (T : Nat) :
    R.Eqv (R.ofQ (invSucc 1 * invSucc (ShL T)) + -R.ofQ (invSucc (FL T))) (R.ofQ (invSucc (FL T))) := by
  unfold FL; exact dgap _

theorem hmwc_okL (T : Nat) : Q.Le (invSucc 0) (mq (mwL T * mwL T) * (cfc * (invSucc 9 * invSucc 9))) := by
  unfold mwL; exact hmwc_ok _

theorem hmwL (T : Nat) : 2 * FL T + 2 ≤ mwL T := by unfold mwL; omega

theorem zk_nonneg (lam0 : R) (nθ : Nat) : R.Le (R.ofQ 0) (zκ lam0 nθ) :=
  R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _)))

theorem hdomL (T : Nat) :
    R.Le (R.ofQ (mq 2 * invSucc (bqA (FL T) (zK 7) (T + 6) - 1)) * R.ofQ (mq 2 * invSucc (bqA (FL T) (zK 7) (T + 6) - 1)) *
        R.ofQ (TDLean.Constructive.qpw (ρc * ρc) (bpB (zK 7) (T + 6))))
      (R.ofQ (invSucc (bqKη (FL T) (zK 7) (T + 6))) * R.ofQ (invSucc (bqKη (FL T) (zK 7) (T + 6))) *
        (R.pw ((R.ofQ (invSucc 1 * invSucc (ShL T)) + -R.ofQ (invSucc (FL T))) *
          (R.ofQ (invSucc 1 * invSucc (ShL T)) + -R.ofQ (invSucc (FL T)))) (bpB (zK 7) (T + 6)) *
          (R.ofQ (m0c (zK 7) (bqKη (FL T) (zK 7) (T + 6))) * zκ (R.ofQ (mq (bqL0 (FL T) (zK 7) (T + 6)))) 9))) := by
  have h := hdom_okF (FL T) (zK 7) (Kη := bqKη (FL T) (zK 7) (T + 6)) (B := bpB (zK 7) (T + 6))
    (Ee := bqA (FL T) (zK 7) (T + 6) - 1) (L0 := bqL0 (FL T) (zK 7) (T + 6)) (bq_hdom _ _ _)
  rw [Nat.add_sub_cancel] at h
  refine R.le_trans h (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.mul_le_mul_nonneg (R.le_of_eqv ?_)
    (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (zk_nonneg _ _))))
  exact R.eqv_trans (R.eqv_symm (R.pw_mul _ _ _)) (R.pw_respects (R.mul_respects (R.eqv_symm (dgapL T))
    (R.eqv_symm (dgapL T))) _)

set_option maxHeartbeats 4000000 in
theorem zeta_lowL (T : Nat) (hT : 5 ≤ T) :
    ∃ iy, iy ≤ bpB (zK 7) (T + 6) ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0c + mq iy * invSucc (ShL T))) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ (hS' : R.Le (norm (ctr σc (mq T) + x)) (R.ofQ (mq (T + 6))))
        (hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + x + -ofR (R.ofQ 1))))
        (hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr σc (mq T) + x).re + R.ofQ (mq 4))),
        R.Le (R.ofQ (invSucc (bqA (FL T) (zK 7) (T + 6) - 1))) (R.ofQ (mq (T + 6 + 1)) * norm (zetaE (bqN0 (FL T) (zK 7) (T + 6))
          (ctr σc (mq T) + x) ⟨0, hk'⟩ (emtail_dbound hS' hk' (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσx))) ∧
        R.Le (R.ofQ 1 * norm (wsumL (pfactor (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length (mon (bqKη (FL T) (zK 7) (T + 6)) (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))))
          (mon_length (bqKη (FL T) (zK 7) (T + 6)) _) (mon_lead (bqKη (FL T) (zK 7) (T + 6)) _)).1 (mwL T) x))
          (R.ofQ 1 * R.ofQ (mq (bpB (zK 7) (T + 6) * (2 * (FL T + 1)))) +
          ((R.ofQ (mq 4) * (R.ofQ (mq (bqL0 (FL T) (zK 7) (T + 6))) + R.ofQ 2)) * (R.ofQ (mq (9 + 1)) * R.ofQ (mq (9 + 1))) +
            R.ofQ 1 * (R.ofQ (mq (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length) *
              (R.ofQ (mq (2 * (0 + 1))) * (R.pw (R.ofQ q910) (bqK (FL T) (zK 7) (T + 6)) * R.ofQ (mq (2 * (9 + 1)))))))) ∧
        ∀ zr, zr ∈ (pfactor (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length (mon (bqKη (FL T) (zK 7) (T + 6)) (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))))
          (mon_length (bqKη (FL T) (zK 7) (T + 6)) _) (mon_lead (bqKη (FL T) (zK 7) (T + 6)) _)).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mwL T * mwL T)) * dsq 0 0 (x + -zr)) := by
  have hX : (T + 6 + 1) * zEB (T + 6) 0 15 (T + 6) + 1 ≤ bpX (T + 6) := Nat.le_refl _
  have hlen : (gpoly (ctr σc (mq T)) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length = bqD (FL T) (zK 7) (T + 6) + 3 :=
    gpoly_length _ _ _
  refine zeta_below2 (σ := σc) (T0 := mq T) (Rr := 4) (N0 := bqN0 (FL T) (zK 7) (T + 6)) (D := bqD (FL T) (zK 7) (T + 6))
    (Kη := bqKη (FL T) (zK 7) (T + 6)) (S := T + 6) (j := 15) (i := 15) (k' := bqk (FL T) (zK 7) (T + 6)) (R1 := mq 2)
    (e := invSucc (bqA (FL T) (zK 7) (T + 6) - 1)) (m := bqm (FL T) (zK 7) (T + 6)) (K := bqK (FL T) (zK 7) (T + 6)) (nθ := 9) (mq_ := 9)
    (k := 0) (N := 15) (B := bpB (zK 7) (T + 6)) (Sh := ShL T) (N2 := FL T) (mw := mwL T) (kd := FL T)
    (τ := τc) (ρn := ρc) (Rs := 1) (q := q910) (θ := q910) (cf := cfc) (m0 := m0c (zK 7) (bqKη (FL T) (zK 7) (T + 6))) (y0 := y0c)
    (lam0 := R.ofQ (mq (bqL0 (FL T) (zK 7) (T + 6))))
    (cle (a := 1 + invSucc 7) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (R.ofQ_le (by unfold Q.Le; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
    (cle (a := 0) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + -1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + 1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (by unfold Q.Le mq ofInt; decide) (by show (0 : Int) < 1; decide)
    (cle (a := mq 2 * mq 2) (b := mq 4) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide))
    (R.le_trans (R.add_le_add (R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T)) (R.le_refl _))
      (cle (a := mq 2 + mq T + mq 2 * mq 2) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) (by
        unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; omega)))
    (cle (a := 1 + mq 2 * mq 2) (b := mq T) (fun _ => rfl) (fun _ => rfl) (by
      unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))
    (cle (a := 1 + invSucc 15 + invSucc 15) (b := σc + -(mq 2 * mq 2) + mq 4) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (bq_hN0 _ _ _)
    (by rw [hlen]; exact zErr_le (Nat.le_of_eq (bq_hr _ _ _)) (bq_hD _ _ _) (bq_hD2 _ _ _) (bq_hr1 _ _ _) (bq_hT5 _ _ _) (bq_hk _ _ _) (bq_hKη _ _ _))
    (hge_ok _ (bq_hge _ _ _))
    (by rw [hlen]; exact bq_hM _ _ _)
    (by unfold mq ofInt; decide) (by unfold ρc; decide)
    (R.ofQ_le (by unfold ρc Q.Le mq ofInt; decide))
    (by unfold ρc; simp only [add_num, mul_num, neg_num, neg_den, mq, ofInt]; decide)
    (R.ofQ_le (by unfold ρc Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt]; decide))
    (cle (a := 1) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold ρc Q.Le; decide))
    (cle (a := τc + invSucc 15) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold τc ρc Q.Le; decide))
    (cle (a := cfc) (b := τc + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τc cfc Q.Le; decide))
    (by unfold Q.Le; decide)
    (cle (a := 1 * 1) (b := mq 2 * mq 2) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide))
    (by unfold cfc; decide) (by unfold q910; decide)
    (R.ofQ_le (by unfold cfc Q.Le invSucc; decide))
    (m0c_pos _ _)
    (hm0r_ok _ (bq_hge _ _ _))
    (hB_ok _ hX (bp_hB _ _))
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (by rw [hlen]; exact heps_ok (bq_hKw _ _ _) (bq_hw _ _ _))
    (bq_hK _ _ _)
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (cle (a := mq 2 * (1 * 1)) (b := q910 * q910 * cfc) (fun _ => rfl) (fun _ => rfl) (by unfold q910 cfc Q.Le; decide))
    (R.ofQ_le (ofInt_nonneg _))
    (hlam_ok _ hX (bq_hlam _ _ _))
    (R.le_of_le_of_eqv (R.ofQ_le (invSucc_nonneg _)) (R.eqv_symm (dgapL T)))
    (R.le_of_eqv_of_le (R.mul_respects (dgapL T) (dgapL T)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _))
      (R.ofQ_le (invSucc_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc (FL T))))
        (e2 := .const (invSucc (FL T))) fun v => by qrpr)) (R.ofQ_le (invSucc_le_one _)))))
    (cle (a := q910 * 1) (b := mq 2 * mq 2) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le mq ofInt; decide))
    (hdomL T) (hmwL T) (R.le_of_eqv (R.eqv_symm (dgapL T))) (by unfold q910 Q.Le invSucc; decide) (hmwc_okL T)

end Cx

end TDLean.Constructive
