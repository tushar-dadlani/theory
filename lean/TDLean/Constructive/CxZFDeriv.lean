/-
  TDLean.Constructive.CxZFDeriv -- **W300d: `|Q|` on the contour rectangle, polylog × T**.

  With `G = (s−1)ζ = 1 + (s−1)η` and `Q = −G'/G` (`Cx.rQ`):
  * `Cx.zeta_log_reg`: `|ζ| ≤ zD(a) = O(log T)` on the region where `|t| ≥ 1` (`Cx.zeta_log_bound`);
  * `Cx.GTD_far`: away from the real axis, **`|G'(s)| ≤ 12(m+1)(T+5)·zD(a)`** by Cauchy's estimate
    (`Cx.cauchy_deriv`) on a disk of radius `1/(4m+4)`, `m = Cx.zmT T`, on which `|G| ≤ (T+5) zD(a)`;
  * `Cx.qTot_bd`: **`|Q(s)| ≤ QB(T)`** on the whole contour rectangle (`Cx.QB`), from `|1/G| ≤ 2(K+1)`, with
    the constants `η, η'` of the disk `‖s‖ ≤ 5` near the real axis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFQ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The admissible bit length of the region at height `T+3`. -/
abbrev zaT (T : Nat) : Nat := zA (T + 3)

/-- **`|ζ| ≤ zD(a)` on the region where `|t| ≥ 1`.** -/
theorem zeta_log_reg (T : Nat) {w : Cx} (hw : ZRg (T + 3) w) (ht : R.Le (R.ofQ 1) (R.abs w.im)) :
    R.Le (norm (zetaC 1 (zS (T + 3)) w (zrg_edom (T + 3) hw).1 (zrg_edom (T + 3) hw).2 (apart1 ht)))
      (R.ofQ (mq (zD (zaT T)))) := by
  obtain ⟨hSN, hNK, hXa, hL1⟩ := zA_good (T + 3)
  have hNK2 : (4 * Kb1 (zS (T + 3)) + 1) ^ (1 + 1) ≤ 2 ^ zA (T + 3) - 1 + 1 :=
    Nat.le_trans (Nat.pow_le_pow_left (by
      have := Nat.mul_le_mul_left (4 * Kb1 (zS (T + 3))) (show 1 ≤ zk (zA (T + 3)) + 1 by omega)
      rw [Nat.mul_one] at this; omega) _) hNK
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (zδ (T + 3))) := R.ofQ_le (zδ_nonneg _)
  have hσ : R.Le (R.ofQ 1 + -R.ofQ (zδ (T + 3))) w.re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (zδ (T + 3)))))
      (e2 := .const (1 + -zδ (T + 3))) fun _ => Q.eqv_refl _)) hw.1.1
  have hyL : R.Le (R.ofQ (zδ (T + 3)) * R.lnat (2 ^ zA (T + 3) - 1 + 1)) (R.ofQ 1) := by
    refine R.le_trans (rmul_le2 (R.ofQ_le (zδ_le_h (T + 3))) (lnat_bits_le1 _) (R.ofQ_le (invSucc_nonneg _))
      (R.lnat_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc (4 * zXT (T + 3) + 3))) (.const (mq (zA (T + 3) + 1))))
        (e2 := .const (invSucc (4 * zXT (T + 3) + 3) * mq (zA (T + 3) + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    have hX' : zA (T + 3) + 1 ≤ 4 * zXT (T + 3) + 4 := hXa
    generalize zXT (T + 3) = X at hX' ⊢
    generalize zA (T + 3) = a at hX' ⊢
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (zeta_log_bound (zrg_edom (T + 3) hw).1 (zrg_edom (T + 3) hw).2 hSN hNK2 ht hy0 hσ hyL)
    (logb_le _)

/-! ### Points of the rectangle -/

theorem w_sub1_bd (T : Nat) {w : Cx} (hw : ZRg (T + 3) w) :
    R.Le (norm (w + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 5))) := by
  change R.Le (R.abs (w.re + -R.ofQ 1) + R.abs (w.im + -R.ofQ 0)) _
  have h1 : R.Le (R.abs (w.re + -R.ofQ 1)) (R.ofQ (mq 2)) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hw.1.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 3)) (.neg (.const 1))) (e2 := .const (mq 2)) fun v => by
        show Q.Eqv (mq 3 + -1) (mq 2); decide))) ?_
    refine R.le_trans (R.neg_le_neg (R.add_le_add hw.1.1 (R.le_refl _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.const (1 + -zδ (T + 3))) (.neg (.const 1)))) (e2 := .const (zδ (T + 3))) fun v => by qrzf))
      (R.ofQ_le (Q.le_trans (zδ_le_eighth _) (by unfold Q.Le invSucc mq ofInt; decide))))
  have h2 : R.Le (R.abs (w.im + -R.ofQ 0)) (R.ofQ (mq (T + 3))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qr2))) hw.2
  exact R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq (T + 3))))
    (e2 := .const (mq (T + 5))) fun v => by qrzf))

/-! ### `Q = −G'/G` -/

theorem rQ_bd' (Rg : NReg) (s : Cx) (h : Rg.D s) {B : R}
    (hA : R.Le (norm (rEta Rg s h + (s + -ofR (R.ofQ 1)) * rEtaD Rg s h)) B) :
    R.Le (norm (rQ Rg s h)) (B * R.ofQ (mq (2 * (Rg.K + 1)))) := by
  unfold rQ
  exact R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hA (norm_inv_le _ _) (R.le_trans (norm_nonneg _) hA) (norm_nonneg _)))

/-- **Near the real axis**: `η, η'` of the disk `‖s‖ ≤ 5`. -/
theorem q_near (T j : Nat) {s : Cx} (hs : (zcR T j).In s) (him : R.Le (R.abs s.im) (R.ofQ (mq 2))) :
    R.Le (norm (qTot T s)) (R.ofQ (mq (etaB 1 5 + 3 * etaDB 1 5)) * R.ofQ (mq (2 * (zrK (T + 3) + 1)))) := by
  have hz := zcR_in hs
  have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) (zrg_edom (T + 3) hz).1
  have hre2 : R.Le s.re (R.ofQ (mq 2)) := R.le_trans hs.1.2 (R.ofQ_le (cj_le2 j))
  have hS5 : R.Le (norm s) (R.ofQ (mq 5)) :=
    R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg hre0)) hre2) him)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4))
        fun v => by show Q.Eqv (mq 2 + mq 2) (mq 4); decide)) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
  have hs1 := (zrg_edom (T + 3) hz).1
  have e1 := eta_eqv hs1 (zrg_edom (T + 3) hz).2 hs1 hS5 (eqv_refl s)
  have e2 := etaD_eqv hs1 (zrg_edom (T + 3) hz).2 hs1 hS5 (eqv_refl s)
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
  have hA : R.Le (norm (rEta (zReg (T + 3)) s hz + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hz))
      (R.ofQ (mq (etaB 1 5 + 3 * etaDB 1 5))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_respects e1)
      (eta_norm_le hs1 hS5)) (R.le_trans (norm_mul_le _ _) (rmul_le2 hsub (R.le_of_eqv_of_le (norm_respects e2)
        (etaD_norm_le hs1 hS5)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (mq (etaB 1 5))) (.mul (.const (mq 3)) (.const (mq (etaDB 1 5)))))
      (e2 := .const (mq (etaB 1 5 + 3 * etaDB 1 5))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring
  exact R.le_of_eqv_of_le (norm_respects (qTot_eq hz)) (rQ_bd' (zReg (T + 3)) s hz hA)

/-! ### Away from the real axis: Cauchy's estimate -/

theorem im_lo75 {y : R} (h : ¬ Q.Le (Q.abs (y.seq 9)) ⟨3, 2, by decide⟩) : R.Le (R.ofQ ⟨7, 5, by decide⟩) (R.abs y) := by
  cases (inferInstance : Decidable (Q.Le 0 (y.seq 9))) with
  | isTrue h0 =>
    have h1 : Q.Le ⟨7, 5, by decide⟩ (y.seq 9 + -invSucc 9) := by
      unfold Q.Le Q.abs invSucc at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
    exact R.le_trans (R.ofQ_le h1) (R.le_trans (rloN y 9) (R.le_abs_self' y))
  | isFalse h0 =>
    have h1 : Q.Le ⟨7, 5, by decide⟩ (-(y.seq 9 + invSucc 9)) := by
      unfold Q.Le Q.abs invSucc at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
    refine R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(y.seq 9 + invSucc 9)))
      (e2 := .neg (.const (y.seq 9 + invSucc 9))) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (rhiN y 9)) ?_))
    exact R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))

theorem im_far {s w : Cx} {a b : Q} (hs : R.Le (R.ofQ a) (R.abs s.im)) (hd : R.Le (norm (s + -w)) (R.ofQ b)) :
    R.Le (R.ofQ (a + -b)) (R.abs w.im) := by
  have h1 : R.Le (R.abs s.im) (R.abs w.im + R.ofQ b) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im, w.im] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2)))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (abs_im_le (s + -w)) hd)))
  have h2 := R.add_le_add (R.le_trans hs h1) (R.le_refl (-R.ofQ b))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b)))
    fun _ => Q.eqv_refl _)) (R.le_trans h2 (R.le_of_eqv (RE.eqv [R.abs w.im] (e1 := .add (.add (.var 0) (.const b))
      (.neg (.const b))) (e2 := .var 0) fun v => by qr2)))

theorem zmT_ge (T : Nat) : 10 ≤ zmT T := by
  unfold zmT; have := (zdT T).den_pos; omega

theorem disk_q (m : Nat) (hm : 10 ≤ m) : Q.Le 1 (⟨7, 5, by decide⟩ + -(invSucc (16 * m + 15) + mq 4 * rho m)) := by
  unfold Q.Le rho invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
  have hx : ((10 : Nat) : Int) ≤ (m : Int) := Int.ofNat_le.2 hm
  push_cast at hx
  generalize (m : Int) = x at *
  have h2 : 10 * x ≤ x * x := Int.mul_le_mul_of_nonneg_right hx (show (0 : Int) ≤ x by omega)
  have h3 : 10 * x * x ≤ x * x * x := Int.mul_le_mul_of_nonneg_right h2 (show (0 : Int) ≤ x by omega)
  iring_nf; iring_nf at h2 h3; omega

theorem zD_pos (a : Nat) : 1 ≤ zD a := by unfold zD; omega

/-- `1/((T+5) zD(a))`. -/
def ccq (T : Nat) : Q := ⟨1, (T + 5) * zD (zaT T), Nat.mul_pos (by omega) (zD_pos _)⟩

theorem ccq_le1 (T : Nat) : Q.Le (ccq T) (mq 1) := by
  have hp : 0 < (T + 5) * zD (zaT T) := Nat.mul_pos (by omega) (zD_pos _)
  show (1 : Int) * ((1 : Nat) : Int) ≤ ((1 : Nat) : Int) * (((T + 5) * zD (zaT T) : Nat) : Int)
  have h1 : ((1 : Nat) : Int) ≤ (((T + 5) * zD (zaT T) : Nat) : Int) := Int.ofNat_le.2 hp
  generalize (((T + 5) * zD (zaT T) : Nat) : Int) = P at h1 ⊢
  simp only [Int.natCast_one] at h1 ⊢; omega

theorem ccq_nonneg (T : Nat) : R.Le (R.ofQ 0) (R.ofQ (ccq T)) :=
  R.ofQ_le (by unfold Q.Le ccq; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)

theorem ccq_bd (T : Nat) : R.Le (norm (ofR (R.ofQ (ccq T)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (ccq_nonneg T)))) (R.ofQ_le (ccq_le1 T))

theorem ccq_mul (T : Nat) : Q.Eqv (ccq T * mq ((T + 5) * zD (zaT T))) 1 := by
  unfold Q.Eqv ccq mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem hc1_q (m : Nat) : Q.Le ((1 + 1) * (mq (m + 1) * invSucc (4 * m + 3)) + -1) 0 := by
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem hc2_q (m : Nat) :
    Q.Le ((1 + 1) * mq (m + 1) + (mq (3 * (m + 1)) * (mq (m + 1) * invSucc (4 * m + 3)) + -mq (3 * (m + 1)))) 0 := by
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast
  have hx : (0 : Int) ≤ m := Int.natCast_nonneg m
  generalize (m : Int) = x at *
  have h2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have h3 : 0 ≤ x * x * x := Int.mul_nonneg h2 hx
  iring_nf; iring_nf at h2 h3; omega

theorem hj_q (m : Nat) : Q.Le (invSucc (16 * m + 15) + invSucc (16 * m + 15)) (invSucc (4 * m + 3)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have hx : (0 : Int) ≤ m := Int.natCast_nonneg m
  generalize (m : Int) = x at *
  have h2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  iring_nf at h2 ⊢; omega

/-- The bound on `G'` away from the real axis. -/
abbrev GB (T : Nat) : Nat := (T + 5) * zD (zaT T) * (12 * (zmT T + 1))

theorem sw_alg (s w z0 : Cx) : Eqv (s + -w) ((s + -z0) + -(w + -z0)) :=
  ⟨RE.eqv [s.re, w.re, z0.re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))) fun v => by qr2,
   RE.eqv [s.im, w.im, z0.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))) fun v => by qr2⟩

theorem near_le_db (m : Nat) : Q.Le (invSucc (16 * m + 15)) (mq 4 * rho m) := by
  unfold Q.Le rho invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; omega

/-- **Away from the real axis**: `|Q(s)| ≤ 12(m+1)(T+5) zD(a) · 2(K+1)`. -/
theorem q_far (T j : Nat) {s : Cx} (hs : (zcR T j).In s) (hr : ¬ Q.Le (Q.abs (s.im.seq 9)) ⟨3, 2, by decide⟩) :
    R.Le (norm (qTot T s)) (R.ofQ (mq (GB T)) * R.ofQ (mq (2 * (zrK (T + 3) + 1)))) := by
  obtain ⟨hcov, hnear⟩ := zcover T j hs
  have hz := zcR_in hs
  have hw := w4_nonneg (zmT T)
  have hbox : ∀ z, Box (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31)) (mq 4 * rho (zmT T)) z →
      EDom 1 (zS (T + 3)) z := fun z hb => zrg_edom (T + 3) (hcov z hb)
  have hDB : Q.Le (mq 4 * rho (zmT T)) (mq 4 * rho (zmT T)) := Q.le_refl _
  have hS1 : ∀ z, DB (ctr (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31))) (zmT T) z →
      R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 5))) := fun z hd => w_sub1_bd T (hcov z (DB_box hDB hd))
  have der := GT_der hw hbox hDB hS1
  have hF := cmulD der.2 (ofR (R.ofQ (ccq T))) (ccq_bd T)
  have hF1 : ∀ w, DS (ctr (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31))) (zmT T) w →
      R.Le (norm (ofR (R.ofQ (ccq T)) * GT hw hbox w)) (R.ofQ (mq 1)) := by
    intro w hd
    have hdb := DS_sub _ _ hd
    have hb := DB_box hDB hdb
    have hzw := hcov w hb
    have hsw : R.Le (norm (s + -w)) (R.ofQ (invSucc (16 * zmT T + 15) + mq 4 * rho (zmT T))) :=
      R.le_of_eqv_of_le (norm_respects (sw_alg s w _)) (R.le_trans (norm_add_le _ _) (R.le_trans
        (R.add_le_add hnear (R.le_of_eqv_of_le (norm_neg _) hdb)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc (16 * zmT T + 15))) (.const (mq 4 * rho (zmT T))))
          (e2 := .const (invSucc (16 * zmT T + 15) + mq 4 * rho (zmT T))) fun _ => Q.eqv_refl _))))
    have ht : R.Le (R.ofQ 1) (R.abs w.im) :=
      R.le_trans (R.ofQ_le (disk_q _ (zmT_ge T))) (im_far (im_lo75 hr) hsw)
    have eG : Eqv (GT hw hbox w) ((w + -ofR (R.ofQ 1)) *
        zetaC 1 (zS (T + 3)) w (zrg_edom (T + 3) hzw).1 (zrg_edom (T + 3) hzw).2 (apart1 ht)) :=
      eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eta_eqv _ _ (zrg_edom (T + 3) hzw).1 (zrg_edom (T + 3) hzw).2 (clampSq_eqv hb))))
        (eqv_symm (G_zetaC _ _ _))
    have hG : R.Le (norm (GT hw hbox w)) (R.ofQ (mq (T + 5)) * R.ofQ (mq (zD (zaT T)))) :=
      R.le_of_eqv_of_le (norm_respects eG) (R.le_trans (norm_mul_le _ _) (rmul_le2 (w_sub1_bd T hzw)
        (zeta_log_reg T hzw ht) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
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
    (r := invSucc (4 * zmT T + 3)) (Q.le_refl _) (invSucc_nonneg _) (α := 1) (β := mq (3 * (zmT T + 1)))
    (by decide) (ofInt_nonneg _) (hc1_q _) (hc2_q _) hnear (hj_q _)
  -- `‖G'(s)‖`
  have hGD : R.Le (norm (GTD hw hbox s)) (R.ofQ (mq (GB T))) := by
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
    exact RE.eqv [] (e1 := .mul (.const (mq ((T + 5) * zD (zaT T)))) (.const (mq (2 * (1 * 2)) * mq (3 * (zmT T + 1)))))
      (e2 := .const (mq (GB T))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv GB; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  -- `Q = −G'/G` at `s`
  have hbs : Box (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31)) (mq 4 * rho (zmT T)) s :=
    DB_box hDB (R.le_trans hnear (R.ofQ_le (near_le_db _)))
  have eA : Eqv (GTD hw hbox s) (rEta (zReg (T + 3)) s hz + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hz) :=
    add_respects (eta_eqv _ _ _ _ (clampSq_eqv hbs)) (mul_respects (eqv_refl _) (etaD_eqv _ _ _ _ (clampSq_eqv hbs)))
  exact R.le_of_eqv_of_le (norm_respects (qTot_eq hz)) (rQ_bd' (zReg (T + 3)) s hz
    (R.le_of_eqv_of_le (norm_respects (eqv_symm eA)) hGD))

/-- **The bound of `Q` on the contour rectangle.** -/
abbrev QB (T : Nat) : Nat := (GB T + (etaB 1 5 + 3 * etaDB 1 5)) * (2 * (zrK (T + 3) + 1))

theorem qb_gen (A B K : Nat) (hA : A ≤ B) :
    R.Le (R.ofQ (mq A) * R.ofQ (mq (2 * (K + 1)))) (R.ofQ (mq (B * (2 * (K + 1))))) :=
  R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hA))) (R.ofQ_le (ofInt_nonneg _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq (2 * (K + 1)))))
      (e2 := .const (mq (B * (2 * (K + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring))

/-- **`|Q| ≤ QB(T)` on the whole contour rectangle**, `QB(T) = O(T · polylog T)`. -/
theorem qTot_bd (T j : Nat) {s : Cx} (hs : (zcR T j).In s) : R.Le (norm (qTot T s)) (R.ofQ (mq (QB T))) := by
  cases (inferInstance : Decidable (Q.Le (Q.abs (s.im.seq 9)) ⟨3, 2, by decide⟩)) with
  | isTrue hr => exact R.le_trans (q_near T j hs (im_hi_of_read hr)) (qb_gen _ _ _ (Nat.le_add_left _ _))
  | isFalse hr => exact R.le_trans (q_far T j hs hr) (qb_gen _ _ _ (Nat.le_add_right _ _))

end Cx

end TDLean.Constructive
