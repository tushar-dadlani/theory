/-
  TDLean.Constructive.CxUDeriv -- **W374b: `|Q| ≤ QB_U(T)` on the contour rectangle of width `c/log T`**.

  The W300d bound redone on `Cx.uR`: `|ζ| ≤ zD(a)` on the region where `|t| ≥ 1` (`Cx.zeta_log_regU`, the
  condition `δ(a+1) ≤ 1` from `Cx.δU_le_a`), Cauchy's estimate for `G'` away from the real axis
  (`Cx.q_farU`), the disk `‖s‖ ≤ 5` near it (`Cx.q_nearU`), so **`|Q(s)| ≤ QB_U(T)`** (`Cx.qTotU_bd`), with
  `QB_U(T) = (GB_U + c)·2(K_U + 1)`, `K_U = O(log T)` the apartness constant of the region.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUQ
import TDLean.Constructive.CxZFDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrzfN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try iring))


theorem uedom (P : UPar) {T : Nat} {s : Cx} (h : URg P.a P.b P.T0 (T + 3) s) : EDom 1 (zS (T + 3)) s :=
  ⟨(urg_edom h).1, R.le_trans (urg_edom h).2 (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by unfold zS; omega))))⟩

theorem udT_le_eighth (P : UPar) (T : Nat) : Q.Le (udT P T) (invSucc 7) :=
  Q.le_trans (δU_le_z _ _ _ _) (zδ_le_eighth _)

/-- **`|ζ| ≤ zD(a)` on the region where `|t| ≥ 1`.** -/
theorem zeta_log_regU (P : UPar) (T : Nat) {w : Cx} (hw : URg P.a P.b P.T0 (T + 3) w) (ht : R.Le (R.ofQ 1) (R.abs w.im)) :
    R.Le (norm (zetaC 1 (zS (T + 3)) w (uedom P hw).1 (uedom P hw).2 (apart1 ht)))
      (R.ofQ (mq (zD (zaT T)))) := by
  obtain ⟨hSN, hNK, _, _⟩ := zA_good (T + 3)
  have hNK2 : (4 * Kb1 (zS (T + 3)) + 1) ^ (1 + 1) ≤ 2 ^ zA (T + 3) - 1 + 1 :=
    Nat.le_trans (Nat.pow_le_pow_left (by
      have := Nat.mul_le_mul_left (4 * Kb1 (zS (T + 3))) (show 1 ≤ zk (zA (T + 3)) + 1 by omega)
      rw [Nat.mul_one] at this; omega) _) hNK
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (udT P T)) := R.ofQ_le (δU_nonneg _ _ _ _)
  have hσ : R.Le (R.ofQ 1 + -R.ofQ (udT P T)) w.re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (udT P T))))
      (e2 := .const (1 + -udT P T)) fun _ => Q.eqv_refl _)) hw.1.1
  have hyL : R.Le (R.ofQ (udT P T) * R.lnat (2 ^ zA (T + 3) - 1 + 1)) (R.ofQ 1) := by
    refine R.le_trans (rmul_le2 (R.ofQ_le (δU_le_a _ _ _ _)) (lnat_bits_le1 _) (R.ofQ_le (invSucc_nonneg _))
      (R.lnat_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc (zA (T + 3)))) (.const (mq (zA (T + 3) + 1))))
        (e2 := .const (invSucc (zA (T + 3)) * mq (zA (T + 3) + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    generalize zA (T + 3) = a
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (zeta_log_bound (uedom P hw).1 (uedom P hw).2 hSN hNK2 ht hy0 hσ hyL)
    (logb_le _)

/-! ### Points of the rectangle -/

theorem w_sub1_bdU (P : UPar) (T : Nat) {w : Cx} (hw : URg P.a P.b P.T0 (T + 3) w) :
    R.Le (norm (w + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 5))) := by
  change R.Le (R.abs (w.re + -R.ofQ 1) + R.abs (w.im + -R.ofQ 0)) _
  have h1 : R.Le (R.abs (w.re + -R.ofQ 1)) (R.ofQ (mq 2)) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hw.1.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 3)) (.neg (.const 1))) (e2 := .const (mq 2)) fun v => by
        show Q.Eqv (mq 3 + -1) (mq 2); decide))) ?_
    refine R.le_trans (R.neg_le_neg (R.add_le_add hw.1.1 (R.le_refl _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.const (1 + -udT P T)) (.neg (.const 1)))) (e2 := .const (udT P T)) fun v => by qrzfN))
      (R.ofQ_le (Q.le_trans (udT_le_eighth P T) (by unfold Q.Le invSucc mq ofInt; decide))))
  have h2 : R.Le (R.abs (w.im + -R.ofQ 0)) (R.ofQ (mq (T + 3))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qr2))) hw.2
  exact R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq (T + 3))))
    (e2 := .const (mq (T + 5))) fun v => by qrzf))

/-! ### `Q = −G'/G` -/



/-- **Near the real axis**: `η, η'` of the disk `‖s‖ ≤ 5`. -/
theorem q_nearU (P : UPar) (T j : Nat) {s : Cx} (hs : (ucR P T j).In s) (him : R.Le (R.abs s.im) (R.ofQ (mq 2))) :
    R.Le (norm (qTotU P T s)) (R.ofQ (mq (etaB 1 5 + 3 * etaDB 1 5)) * R.ofQ (mq (2 * (KU P.a P.b P.T0 (T + 3) + 1)))) := by
  have hz := ucR_in hs
  have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) (urg_edom hz).1
  have hre2 : R.Le s.re (R.ofQ (mq 2)) := R.le_trans hs.1.2 (R.ofQ_le (cj_le2 j))
  have hS5 : R.Le (norm s) (R.ofQ (mq 5)) :=
    R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg hre0)) hre2) him)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4))
        fun v => by show Q.Eqv (mq 2 + mq 2) (mq 4); decide)) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
  have hs1 := (urg_edom hz).1
  have e1 := eta_eqv hs1 (urg_edom hz).2 hs1 hS5 (eqv_refl s)
  have e2 := etaD_eqv hs1 (urg_edom hz).2 hs1 hS5 (eqv_refl s)
  have hsub : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq 3)) := by
    change R.Le (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0)) _
    have h1 : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq 1)) :=
      R.abs_le_of_both (R.le_trans (R.add_le_add hre2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 2)) (.neg (.const 1))) (e2 := .const (mq 1)) fun v => by
          show Q.Eqv (mq 2 + -1) (mq 1); decide)))
        (R.le_trans (R.neg_le_neg (R.add_le_add hre0 (R.le_refl _))) (R.le_of_eqv (RE.eqv []
          (e1 := .neg (.add (.const 0) (.neg (.const 1)))) (e2 := .const (mq 1)) fun v => by
            show Q.Eqv (-(0 + -1)) (mq 1); decide)))
    have h2 : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq 2)) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qr2))) him
    exact R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq 2)))
      (e2 := .const (mq 3)) fun v => by show Q.Eqv (mq 1 + mq 2) (mq 3); decide))
  have hA : R.Le (norm (rEta (uR P (T + 3)) s hz + (s + -ofR (R.ofQ 1)) * rEtaD (uR P (T + 3)) s hz))
      (R.ofQ (mq (etaB 1 5 + 3 * etaDB 1 5))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_respects e1)
      (eta_norm_le hs1 hS5)) (R.le_trans (norm_mul_le _ _) (rmul_le2 hsub (R.le_of_eqv_of_le (norm_respects e2)
        (etaD_norm_le hs1 hS5)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (mq (etaB 1 5))) (.mul (.const (mq 3)) (.const (mq (etaDB 1 5)))))
      (e2 := .const (mq (etaB 1 5 + 3 * etaDB 1 5))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring
  exact R.le_of_eqv_of_le (norm_respects (qTotU_eq hz)) (rQ_bd' (uR P (T + 3)) s hz hA)

/-! ### Away from the real axis: Cauchy's estimate -/





theorem umT_ge (P : UPar) (T : Nat) : 10 ≤ umT P T := by
  unfold umT; have := (udT P T).den_pos; omega



















/-- The bound on `G'` away from the real axis. -/
abbrev GBU (P : UPar) (T : Nat) : Nat := (T + 5) * zD (zaT T) * (12 * (umT P T + 1))





/-- **Away from the real axis**: `|Q(s)| ≤ 12(m+1)(T+5) zD(a) · 2(K+1)`. -/
theorem q_farU (P : UPar) (T j : Nat) {s : Cx} (hs : (ucR P T j).In s) (hr : ¬ Q.Le (Q.abs (s.im.seq 9)) ⟨3, 2, by decide⟩) :
    R.Le (norm (qTotU P T s)) (R.ofQ (mq (GBU P T)) * R.ofQ (mq (2 * (KU P.a P.b P.T0 (T + 3) + 1)))) := by
  obtain ⟨hcov, hnear⟩ := ucover P T j hs
  have hz := ucR_in hs
  have hw := w4_nonneg (umT P T)
  have hbox : ∀ z, Box (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31)) (mq 4 * rho (umT P T)) z →
      EDom 1 (zS (T + 3)) z := fun z hb => uedom P (hcov z hb)
  have hDB : Q.Le (mq 4 * rho (umT P T)) (mq 4 * rho (umT P T)) := Q.le_refl _
  have hS1 : ∀ z, DB (ctr (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31))) (umT P T) z →
      R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 5))) := fun z hd => w_sub1_bdU P T (hcov z (DB_box hDB hd))
  have der := GT_der hw hbox hDB hS1
  have hF := cmulD der.2 (ofR (R.ofQ (ccq T))) (ccq_bd T)
  have hF1 : ∀ w, DS (ctr (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31))) (umT P T) w →
      R.Le (norm (ofR (R.ofQ (ccq T)) * GT hw hbox w)) (R.ofQ (mq 1)) := by
    intro w hd
    have hdb := DS_sub _ _ hd
    have hb := DB_box hDB hdb
    have hzw := hcov w hb
    have hsw : R.Le (norm (s + -w)) (R.ofQ (invSucc (16 * umT P T + 15) + mq 4 * rho (umT P T))) :=
      R.le_of_eqv_of_le (norm_respects (sw_alg s w _)) (R.le_trans (norm_add_le _ _) (R.le_trans
        (R.add_le_add hnear (R.le_of_eqv_of_le (norm_neg _) hdb)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc (16 * umT P T + 15))) (.const (mq 4 * rho (umT P T))))
          (e2 := .const (invSucc (16 * umT P T + 15) + mq 4 * rho (umT P T))) fun _ => Q.eqv_refl _))))
    have ht : R.Le (R.ofQ 1) (R.abs w.im) :=
      R.le_trans (R.ofQ_le (disk_q _ (umT_ge P T))) (im_far (im_lo75 hr) hsw)
    have eG : Eqv (GT hw hbox w) ((w + -ofR (R.ofQ 1)) *
        zetaC 1 (zS (T + 3)) w (uedom P hzw).1 (uedom P hzw).2 (apart1 ht)) :=
      eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eta_eqv _ _ (uedom P hzw).1 (uedom P hzw).2 (clampSq_eqv hb))))
        (eqv_symm (G_zetaC _ _ _))
    have hG : R.Le (norm (GT hw hbox w)) (R.ofQ (mq (T + 5)) * R.ofQ (mq (zD (zaT T)))) :=
      R.le_of_eqv_of_le (norm_respects eG) (R.le_trans (norm_mul_le _ _) (rmul_le2 (w_sub1_bdU P T hzw)
        (zeta_log_regU P T hzw ht) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
    refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.le_of_eqv (R.mul_respects
      (R.abs_of_nonneg (ccq_nonneg T)) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (ccq_nonneg T) hG) ?_))
    refine R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (ccq T)) (.mul (.const (mq (T + 5)))
      (.const (mq (zD (zaT T)))))) (e2 := .const (ccq T * mq ((T + 5) * zD (zaT T)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring) ?_)
    exact R.ofQ_eqv (Q.eqv_trans (ccq_mul T) (by decide))
  have d := cauchy_deriv (F := fun z => ofR (R.ofQ (ccq T)) * GT hw hbox z)
    (F' := fun z => ofR (R.ofQ (ccq T)) * GTD hw hbox z) hF
    (fun e => mul_respects (eqv_refl _) (GT_resp hw hbox e))
    (fun e => mul_respects (eqv_refl _) (GTD_resp hw hbox e))
    (fun w hw' => bd_mul (ccq_bd T) (GT_bd hw hbox hS1 w hw'))
    (fun w hw' => bd_mul (ccq_bd T) (GTD_bd hw hbox hS1 w hw')) hF1
    (r := invSucc (4 * umT P T + 3)) (Q.le_refl _) (invSucc_nonneg _) (α := 1) (β := mq (3 * (umT P T + 1)))
    (by decide) (ofInt_nonneg _) (hc1_q _) (hc2_q _) hnear (hj_q _)
  -- `‖G'(s)‖`
  have hGD : R.Le (norm (GTD hw hbox s)) (R.ofQ (mq (GBU P T))) := by
    have e1 : R.Eqv (norm (GTD hw hbox s)) (R.ofQ (mq ((T + 5) * zD (zaT T))) *
        (R.abs (R.ofQ (ccq T)) * norm (GTD hw hbox s))) :=
      R.eqv_trans (RE.eqv [norm (GTD hw hbox s)] (e1 := .var 0)
        (e2 := .mul (.mul (.const (mq ((T + 5) * zD (zaT T)))) (.const (ccq T))) (.var 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, ccq]; push_cast; iring)
        (R.eqv_trans (RE.eqv [norm (GTD hw hbox s), R.ofQ (ccq T)]
          (e1 := .mul (.mul (.const (mq ((T + 5) * zD (zaT T)))) (.var 1)) (.var 0))
          (e2 := .mul (.const (mq ((T + 5) * zD (zaT T)))) (.mul (.var 1) (.var 0))) fun v => by qr2)
          (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm (R.abs_of_nonneg (ccq_nonneg T))) (R.eqv_refl _))))
    refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR_mul _ _)) d)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq ((T + 5) * zD (zaT T)))) (.const (mq (2 * (1 * 2)) * mq (3 * (umT P T + 1)))))
      (e2 := .const (mq (GBU P T))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv GBU; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  -- `Q = −G'/G` at `s`
  have hbs : Box (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31)) (mq 4 * rho (umT P T)) s :=
    DB_box hDB (R.le_trans hnear (R.ofQ_le (near_le_db _)))
  have eA : Eqv (GTD hw hbox s) (rEta (uR P (T + 3)) s hz + (s + -ofR (R.ofQ 1)) * rEtaD (uR P (T + 3)) s hz) :=
    add_respects (eta_eqv _ _ _ _ (clampSq_eqv hbs)) (mul_respects (eqv_refl _) (etaD_eqv _ _ _ _ (clampSq_eqv hbs)))
  exact R.le_of_eqv_of_le (norm_respects (qTotU_eq hz)) (rQ_bd' (uR P (T + 3)) s hz
    (R.le_of_eqv_of_le (norm_respects (eqv_symm eA)) hGD))

/-- **The bound of `Q` on the contour rectangle.** -/
abbrev QBU (P : UPar) (T : Nat) : Nat := (GBU P T + (etaB 1 5 + 3 * etaDB 1 5)) * (2 * (KU P.a P.b P.T0 (T + 3) + 1))



/-- **`|Q| ≤ QBU(T)` on the whole contour rectangle**, `QBU(T) = O(T · polylog T)`. -/
theorem qTotU_bd (P : UPar) (T j : Nat) {s : Cx} (hs : (ucR P T j).In s) : R.Le (norm (qTotU P T s)) (R.ofQ (mq (QBU P T))) := by
  cases (inferInstance : Decidable (Q.Le (Q.abs (s.im.seq 9)) ⟨3, 2, by decide⟩)) with
  | isTrue hr => exact R.le_trans (q_nearU P T j hs (im_hi_of_read hr)) (qb_gen _ _ _ (Nat.le_add_left _ _))
  | isFalse hr => exact R.le_trans (q_farU P T j hs hr) (qb_gen _ _ _ (Nat.le_add_right _ _))

end Cx

end TDLean.Constructive
