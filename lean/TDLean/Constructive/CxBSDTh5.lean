/-
  TDLean.Constructive.CxBSDTh5 -- **BSD-5: the lattice identity behind the theta transformation of
  `y² = x³ − x`** (step 5).

  UNCONDITIONAL. With `q = e^{−πy}`, `y ≥ 1/(L+1)`, the two-sided series over `ℤ`
  * `G = Σ_a q^{(2a+1)²}`, `H = Σ_b (−1)^b (2b+1) q^{(2b+1)²}` (`Cx.latG`, `Cx.latH`),
  * `A = Σ_c (−1)^c q^{8c²}`, `S = Σ_c (−1)^c (2c+1) q^{2(2c+1)²}` (`Cx.latA`, `Cx.latS`),
  satisfy **`Cx.lattice_bi`**: `H·G = A·S + S·A`. Proof: write `H·G = Σ_b Σ_a (−1)^b(2b+1) q^{(2a+1)²+(2b+1)²}`,
  shear `a = b + d` (`Cx.bzs_shift`), swap (`Cx.bzs_fubini`), split `d` by parity (`Cx.bzs_parity`), and
  shear again (`b = c − n`, resp. `b = c − n − 1`): `(2a+1)² + (2b+1)²` becomes `8n² + 2(2c+1)²`, resp.
  `2(2n+1)² + 8c²`, and the cross terms are odd sums, which vanish (`Cx.bzs_odd`, `Cx.bzs_zero`).
  The dominations come from `Cx.shear_le` and the Jacobi series at `y/16`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Product dominations -/

section PD

variable {t : Int → Int → Cx} {A B : Nat}
  (ht : ∀ a b, R.Le (norm (t a b)) ((R.ofQ (mq A) * bRp 0 (zi a)) * (R.ofQ (mq B) * bRp 0 (zi b))))

theorem bRp_le1 (j n : Nat) : R.Le (bRp j n) (R.ofQ 1) := rpow_le_one' (rpowj_nonneg' j) n

theorem pdl_alg (a b r s : R) (hr : R.Le r (R.ofQ 1)) (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b)
    (hs : R.Le (R.ofQ 0) s) : R.Le ((a * r) * (b * s)) ((a * b) * s) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_left' ha hr) (R.le_of_eqv (RE.eqv [a]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))) (R.mul_nonneg hb hs)) (R.le_of_eqv ?_)
  exact RE.eqv [a, b, s] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    fun v => by qring

theorem mqAB (A B : Nat) (x : R) : R.Eqv ((R.ofQ (mq A) * R.ofQ (mq B)) * x) (R.ofQ (mq (A * B)) * x) :=
  RE.eqv [x] (e1 := .mul (.mul (.const (mq A)) (.const (mq B))) (.var 0)) (e2 := .mul (.const (mq (A * B))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include ht in
theorem pd_row (a : Int) : BZD (t a) (A * B) 0 := fun b =>
  R.le_trans (ht a b) (R.le_trans (pdl_alg _ _ _ _ (bRp_le1 0 _) (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (R.le_of_eqv (mqAB A B _)))

include ht in
theorem pd_col (b : Int) : BZD (fun a => t a b) (A * B) 0 := fun a =>
  R.le_trans (ht a b) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (pdl_alg _ _ _ _ (bRp_le1 0 _)
    (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_comm _ _) (R.eqv_refl _)) (mqAB A B _)))))

theorem pd_outer_alg (A B : Nat) (r : R) :
    R.Le (((R.ofQ (mq A) * r) * R.ofQ (mq B) + (R.ofQ (mq A) * r) * R.ofQ (mq B)) * R.ofQ (mq (0 + 2)))
      (R.ofQ (mq (A * B * 4)) * r) :=
  R.le_of_eqv (RE.eqv [r] (e1 := .mul (.add (.mul (.mul (.const (mq A)) (.var 0)) (.const (mq B)))
      (.mul (.mul (.const (mq A)) (.var 0)) (.const (mq B)))) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq (A * B * 4))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring)

include ht in
theorem pd_R : BZD (fun a => bzs (t a) (pd_row ht a)) (A * B * 4) 0 := fun a =>
  R.le_trans (bzs_norm_le (pd_row ht a) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _))) fun b => R.le_trans (ht a b) (R.le_of_eqv
      (RE.eqv [bRp 0 (zi a), bRp 0 (zi b)] (e1 := .mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1)))
        (e2 := .mul (.mul (.mul (.const (mq A)) (.var 0)) (.const (mq B))) (.var 1)) fun v => by qring)))
    (pd_outer_alg A B _)

include ht in
theorem pd_C : BZD (fun b => bzs (fun a => t a b) (pd_col ht b)) (A * B * 4) 0 := fun b =>
  R.le_trans (bzs_norm_le (pd_col ht b) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _))) fun a => R.le_trans (ht a b) (R.le_of_eqv
      (RE.eqv [bRp 0 (zi a), bRp 0 (zi b)] (e1 := .mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1)))
        (e2 := .mul (.mul (.mul (.const (mq B)) (.var 1)) (.const (mq A))) (.var 0)) fun v => by qring)))
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _))) (R.le_trans (pd_outer_alg B A _)
        (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only; push_cast; iring))
          (R.eqv_refl _)))))

end PD

/-! ## The lattice terms -/

/-- `q^{(2a+1)²}`. -/
abbrev latG (y : R) (a : Int) : Cx := gq y ((2 * a + 1) * (2 * a + 1))
/-- `(−1)^b (2b+1) q^{(2b+1)²}`. -/
abbrev latH (y : R) (b : Int) : Cx := ofZ (bsgn b * (2 * b + 1)) * gq y ((2 * b + 1) * (2 * b + 1))
/-- `(−1)^b (2b+1) q^{(2a+1)² + (2b+1)²}`. -/
abbrev latT (y : R) (a b : Int) : Cx :=
  ofZ (bsgn b * (2 * b + 1)) * gq y ((2 * a + 1) * (2 * a + 1) + (2 * b + 1) * (2 * b + 1))
/-- `(−1)^c (2c+1) q^{2(2c+1)²}`. -/
abbrev latS (y : R) (c : Int) : Cx := ofZ (bsgn c * (2 * c + 1)) * gq y (2 * ((2 * c + 1) * (2 * c + 1)))
/-- `(−1)^c q^{2(2c+1)²}`. -/
abbrev latZ (y : R) (c : Int) : Cx := ofZ (bsgn c) * gq y (2 * ((2 * c + 1) * (2 * c + 1)))
/-- `(−1)^c q^{8c²}`. -/
abbrev latA (y : R) (c : Int) : Cx := ofZ (bsgn c) * gq y (8 * (c * c))
/-- `(−1)^c 2c q^{8c²}`. -/
abbrev latW (y : R) (c : Int) : Cx := ofZ (2 * c * bsgn c) * gq y (8 * (c * c))

/-- The Jacobi constants at `y/16`. -/
abbrev latKP (L : Nat) : Nat := gHK (4 * (0 + 1)) 0 (16 * L + 15)
abbrev latKO (L : Nat) : Nat := p1K (16 * L + 15)

section Lat

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

include hy in
theorem lat_y0 : R.Le (R.ofQ 0) y := R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy

include hy in
theorem lat_s : R.Le (R.ofQ (gx 0 (16 * L + 15))) (R.ofQ (invSucc 15) * y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (gx 0 (16 * L + 15)))
    (e2 := .mul (.const (invSucc 15)) (.const (invSucc L))) fun v => by
      simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hy)

include hy in
theorem lat_dP : DBound (pt (R.ofQ (invSucc 15) * y)) (latKP L) 0 := pt_dbound _ (lat_s hy)

include hy in
theorem lat_dO : DBound (pto (R.ofQ (invSucc 15) * y)) (latKO L) 0 := pto_dbound _ (lat_s hy)

theorem zsq16 (n : Int) (E : Int) (hE : 0 ≤ E) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * ((2 * n + 1) * (2 * n + 1) + E) := by
  have := zi_sq_le n; have := bsq_nn (2 * n + 1)
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize (2 * n + 1) * (2 * n + 1) = Y at *; omega

theorem zsq32 (n : Int) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * (2 * ((2 * n + 1) * (2 * n + 1))) := by
  have := zi_sq_le n; have := bsq_nn (2 * n + 1)
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize (2 * n + 1) * (2 * n + 1) = Y at *; omega

theorem zsq8 {n : Int} (hn : n ≠ 0) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * (8 * (n * n)) := by
  have := zi_sq_le4 hn; have := bsq_nn n
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize n * n = Y at *; omega

include hy in
theorem zd_latG : BZD (latG y) (1 * latKP L) 0 := zd_of_pt (lat_dP hy) fun n =>
  R.le_trans (gq_le_pt (lat_y0 hy) (by have := zsq16 n 0 (Int.le_refl 0); omega)) (R.le_of_eqv (RE.eqv [norm (pt _ (zi n))]
    (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qringc))

include hy in
theorem zd_latH : BZD (latH y) (2 * latKO L) 0 := zd_of_pt (lat_dO hy) fun n =>
  cg_le_pto (lat_y0 hy) (bcoef_abs n) (by have := zsq16 n 0 (Int.le_refl 0); omega)

include hy in
theorem zd_latT (b : Int) : BZD (fun a => latT y a b) ((2 * (zi b + 1)) * latKP L) 0 := zd_of_pt (lat_dP hy) fun a =>
  cg_le_pt (lat_y0 hy) (bcoef_abs b) (zsq16 a _ (bsq_nn _))

include hy in
theorem zd_latS : BZD (latS y) (2 * latKO L) 0 := zd_of_pt (lat_dO hy) fun n =>
  cg_le_pto (lat_y0 hy) (bcoef_abs n) (zsq32 n)

include hy in
theorem zd_latZ : BZD (latZ y) (1 * latKP L) 0 := zd_of_pt (lat_dP hy) fun n =>
  cg_le_pt (lat_y0 hy) (by rw [bsg_abs]) (zsq32 n)

theorem gq_le_one {y : R} (hy0 : R.Le (R.ofQ 0) y) {N : Int} (hN : 0 ≤ N) : R.Le (norm (gq y N)) (R.ofQ 1) :=
  R.le_of_eqv_of_le (gq_norm y N) (R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg
    (R.mul_nonneg (R.mul_nonneg bpi_nn (R.ofQ_le (show Q.Le 0 (ofInt N) by
      unfold Q.Le ofInt; change (0 : Int) * 1 ≤ N * 1; omega))) hy0))
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))) R.exp_zero)

theorem pt_K {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (C m : Nat) :
    R.Le (R.ofQ (mq C) * norm (f m)) (R.ofQ (mq (C * K)) * bRp j m) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf m)) (R.le_of_eqv
    (RE.eqv [bRp j m] (e1 := .mul (.const (mq C)) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (C * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))

include hy in
theorem zd_latA : BZD (latA y) (1 * latKP L + 1) 0 := fun n => by
  by_cases hn : n = 0
  · subst hn
    refine R.le_trans (norm_mul_le_of (ofZ_nat_le (M := 1) (by rw [bsg_abs]))) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (gq_le_one (lat_y0 hy) (by decide))) ?_)
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const 1)) (e2 := .const (ofInt 1)) fun v => by qrz)
      (R.le_of_le_of_eqv (R.ofQ_le (show Q.Le (ofInt 1) (mq (1 * latKP L + 1)) from ofInt_le (show (1 : Int) ≤ ((1 * latKP L + 1 : Nat) : Int) from Int.ofNat_le.2 (Nat.le_add_left 1 (1 * latKP L)))))
        (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpow_zero_eqv _)) (RE.eqv [] (e1 := .mul
          (.const (mq (1 * latKP L + 1))) (.const 1)) (e2 := .const (mq (1 * latKP L + 1))) fun v => by qrz))))
  · refine R.le_trans (cg_le_pt (lat_y0 hy) (C := 1) (by rw [bsg_abs]) (zsq8 hn)) (R.le_trans (pt_K (lat_dP hy) 1 _)
      (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (by omega))) (R.rpow_nonneg _ _)))

include hy in
theorem zd_latW : BZD (latW y) (2 * latKO L) 0 := fun n => by
  by_cases hn : n = 0
  · subst hn
    refine R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (eqv_refl _) (eqv_refl _))
      (ofZ_zero_mul _)))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  · exact R.le_trans (cg_le_pto (lat_y0 hy) (bcoef2_abs n) (zsq8 hn)) (pt_K (lat_dO hy) 2 _)

include hy in
/-- The sheared lattice term has a product domination. -/
theorem lat_shear (b d : Int) : R.Le (norm (latT y (d + b) b))
    ((R.ofQ (mq (2 * latKO L)) * bRp 0 (zi b)) * (R.ofQ (mq (latKP L)) * bRp 0 (zi d))) := by
  refine R.le_trans (cg_le_pto2 (lat_y0 hy) (bcoef_abs b) (shear_le b d)) ?_
  have h1 := pt_K (lat_dO hy) 2 (zi b)
  have h2 : R.Le (norm (pt (R.ofQ (invSucc 15) * y) (zi d))) (R.ofQ (mq (latKP L)) * bRp 0 (zi d)) := lat_dP hy _
  exact R.le_trans (R.mul_le_mul_nonneg h1 (norm_nonneg _)) (R.mul_le_mul_left' (R.mul_nonneg
    (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) h2)

end Lat

end Cx

end TDLean.Constructive
