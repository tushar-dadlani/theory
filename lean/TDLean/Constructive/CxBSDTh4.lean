/-
  TDLean.Constructive.CxBSDTh4 -- **BSD-5: domination toolkit for the lattice terms** (theta
  transformation of the CM form of `y² = x³ − x`, step 4).

  UNCONDITIONAL. Linear operations on two-sided dominations (`Cx.zd_add`, `Cx.zd_cmul`, …), a norm bound
  for two-sided sums (`Cx.bzs_norm_le`), and the comparison of a lattice term
  `ofZ z · e^{−πNy}` with the Jacobi terms `e^{−π(m+1)²y/16}` (`Cx.cg_le_pt`, `Cx.cg_le_pto`,
  `Cx.cg_le_pto2`), plus the bilinear rearrangement of such terms (`Cx.bl2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Two-sided dominations -/

theorem zd_add {f g : Int → Cx} {K K' j : Nat} (hf : BZD f K j) (hg : BZD g K' j) :
    BZD (fun n => f n + g n) (K + K') j := fun n =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hf n) (hg n)) (R.le_of_eqv
    (RE.eqv [bRp j (zi n)] (e1 := .add (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K')) (.var 0)))
      (e2 := .mul (.const (mq (K + K'))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring)))

theorem zd_neg {f : Int → Cx} {K j : Nat} (hf : BZD f K j) : BZD (fun n => -f n) K j := fun n =>
  R.le_of_eqv_of_le (norm_neg _) (hf n)

theorem zd_cmul (c : Cx) {f : Int → Cx} {K j : Nat} (hf : BZD f K j) :
    BZD (fun n => c * f n) (cxM c * K) j := fun n =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (hf n)) (R.le_of_eqv
    (RE.eqv [bRp j (zi n)] (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

theorem zd_mulc (c : Cx) {f : Int → Cx} {K j : Nat} (hf : BZD f K j) :
    BZD (fun n => f n * c) (cxM c * K) j :=
  zd_of_eqv (zd_cmul c hf) fun n => mul_comm _ _

theorem bzs_mulc (c : Cx) {f : Int → Cx} {K j K' j' : Nat} (hf : BZD f K j)
    (hfc : BZD (fun n => f n * c) K' j') : Eqv (bzs _ hfc) (bzs f hf * c) :=
  eqv_trans (bzs_congr hfc (zd_cmul c hf) fun n => mul_comm _ _)
    (eqv_trans (bzs_cmul c hf (zd_cmul c hf)) (mul_comm _ _))

/-- Composition with an index map that does not decrease `zi`. -/
theorem zd_comp {f : Int → Cx} {K j : Nat} (hf : BZD f K j) (φ : Int → Int) (hφ : ∀ n, zi n ≤ zi (φ n)) :
    BZD (fun n => f (φ n)) K j := fun n =>
  R.le_trans (hf (φ n)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (bRp_mono j (hφ n)))

theorem zi_two (n : Int) : zi n ≤ zi (2 * n) := by
  have a := zi_spec n; have b := zi_spec (2 * n)
  rcases a with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rcases b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

theorem zi_two1 (n : Int) : zi n ≤ zi (2 * n + 1) := by
  have a := zi_spec n; have b := zi_spec (2 * n + 1)
  rcases a with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rcases b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

/-- `‖Σ_n g(n)‖ ≤ 2c(j+2)` for `‖g n‖ ≤ c (zi n + 1)^{−1−δ}`. -/
theorem bzs_norm_le {g : Int → Cx} {K j : Nat} (h : BZD g K j) {c : R} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ n, R.Le (norm (g n)) (c * bRp j (zi n))) :
    R.Le (norm (bzs g h)) ((c + c) * R.ofQ (mq (j + 2))) :=
  dLim_norm_real (zd_bzt h) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hc hc)) fun m =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hg (m : Int)) (hg (Int.negSucc m)))
      (R.le_of_eqv (RE.eqv [c, bRp j m] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.add (.var 0) (.var 0)) (.var 1)) fun v => by qring)))

theorem dsum_zero' {f : Nat → Cx} (h : ∀ m, Eqv (f m) (ofR (R.ofQ 0))) : ∀ N, Eqv (dsum f N) (ofR (R.ofQ 0))
  | 0 => h 0
  | N + 1 => eqv_trans (add_respects (dsum_zero' h N) (h (N + 1))) (zero_add' _)

/-- A two-sided sum of vanishing pairs vanishes. -/
theorem bzs_zero {g : Int → Cx} {K j : Nat} (h : BZD g K j) (hz : ∀ m, Eqv (bzt g m) (ofR (R.ofQ 0))) :
    Eqv (bzs g h) (ofR (R.ofQ 0)) :=
  dLim_eqv_of' (zd_bzt h) fun k => ⟨dμ (K + K) j k, Nat.le_refl _, R.le_trans (R.le_of_eqv
    (norm_zero_eqv (eqv_trans (add_respects (dsum_zero' hz _) (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)))⟩

/-! ## Lattice terms against Jacobi terms -/

theorem ofZ_nat_le {z : Int} {M : Nat} (h : z.natAbs ≤ M) : R.Le (norm (ofZ z)) (R.ofQ (mq M)) :=
  norm_ofR_le (abs_ofQ_le (by
    unfold Q.Le Q.abs mq ofInt
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.natCast_nonneg _)))

theorem pto_norm (s : R) (m : Nat) : R.Eqv (norm (pto s m)) (R.ofQ (mq (m + 1)) * norm (pt s m)) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

/-- `‖ofZ z e^{−πNy}‖ ≤ C e^{−π(m+1)²y/16}` for `|z| ≤ C`, `(m+1)² ≤ 16N`. -/
theorem cg_le_pt {y : R} (hy : R.Le (R.ofQ 0) y) {z N : Int} {C m : Nat} (hz : z.natAbs ≤ C)
    (hN : ((m : Int) + 1) * ((m : Int) + 1) ≤ 16 * N) :
    R.Le (norm (ofZ z * gq y N)) (R.ofQ (mq C) * norm (pt (R.ofQ (invSucc 15) * y) m)) :=
  R.le_trans (norm_mul_le_of (ofZ_nat_le hz)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (gq_le_pt hy hN))

theorem cg_alg (C m : Nat) (p : R) :
    R.Eqv (R.ofQ (mq (C * (m + 1))) * p) (R.ofQ (mq C) * (R.ofQ (mq (m + 1)) * p)) :=
  RE.eqv [p] (e1 := .mul (.const (mq (C * (m + 1)))) (.var 0))
    (e2 := .mul (.const (mq C)) (.mul (.const (mq (m + 1))) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- `‖ofZ z e^{−πNy}‖ ≤ C (m+1) e^{−π(m+1)²y/16}` for `|z| ≤ C(m+1)`, `(m+1)² ≤ 16N`. -/
theorem cg_le_pto {y : R} (hy : R.Le (R.ofQ 0) y) {z N : Int} {C m : Nat} (hz : z.natAbs ≤ C * (m + 1))
    (hN : ((m : Int) + 1) * ((m : Int) + 1) ≤ 16 * N) :
    R.Le (norm (ofZ z * gq y N)) (R.ofQ (mq C) * norm (pto (R.ofQ (invSucc 15) * y) m)) :=
  R.le_trans (cg_le_pt hy hz hN) (R.le_of_eqv (R.eqv_trans (cg_alg C m _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pto_norm _ m)))))

/-- The product form: `‖ofZ z e^{−πNy}‖ ≤ (C (a+1) e^{−π(a+1)²y/16}) e^{−π(b+1)²y/16}`. -/
theorem cg_le_pto2 {y : R} (hy : R.Le (R.ofQ 0) y) {z N : Int} {C a b : Nat} (hz : z.natAbs ≤ C * (a + 1))
    (hN : ((a : Int) + 1) * ((a : Int) + 1) + ((b : Int) + 1) * ((b : Int) + 1) ≤ 16 * N) :
    R.Le (norm (ofZ z * gq y N))
      ((R.ofQ (mq C) * norm (pto (R.ofQ (invSucc 15) * y) a)) * norm (pt (R.ofQ (invSucc 15) * y) b)) := by
  refine R.le_trans (norm_mul_le_of (ofZ_nat_le hz)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (gq_le_pt2 hy hN)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pto_norm _ a))) (R.eqv_refl _))
  exact RE.eqv [norm (pt (R.ofQ (invSucc 15) * y) a), norm (pt (R.ofQ (invSucc 15) * y) b)]
    (e1 := .mul (.const (mq (C * (a + 1)))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (mq C)) (.mul (.const (mq (a + 1))) (.var 0))) (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- A two-sided domination from a termwise comparison with a one-sided dominated sequence at `zi n`. -/
theorem zd_of_pt {g : Int → Cx} {f : Nat → Cx} {C K j : Nat} (hf : DBound f K j)
    (h : ∀ n, R.Le (norm (g n)) (R.ofQ (mq C) * norm (f (zi n)))) : BZD g (C * K) j := fun n =>
  R.le_trans (h n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf (zi n))) (R.le_of_eqv
    (RE.eqv [bRp j (zi n)] (e1 := .mul (.const (mq C)) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (C * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

/-! ## Bilinear rearrangement -/

theorem bl2_alg (a b c d g h : Cx) :
    Eqv ((a * g) * (b * h) + -((c * g) * (d * h))) ((a * b + -(c * d)) * (g * h)) :=
  CE.eqv [a, b, c, d, g, h]
    (e1 := .add (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
      (.neg (.mul (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 4) (.var 5)))
    (fun v => by cering) (fun v => by cering)

/-- `ofZ z e^{−πNy} = (ofZ z₁ e^{−πN₁y})(ofZ z₂ e^{−πN₂y}) − (ofZ z₃ e^{−πN₁y})(ofZ z₄ e^{−πN₂y})`
when `z = z₁z₂ − z₃z₄` and `N = N₁ + N₂`. -/
theorem bl2 (y : R) {z z1 z2 z3 z4 N N1 N2 : Int} (hz : z = z1 * z2 - z3 * z4) (hN : N = N1 + N2) :
    Eqv (ofZ z * gq y N) ((ofZ z1 * gq y N1) * (ofZ z2 * gq y N2) + -((ofZ z3 * gq y N1) * (ofZ z4 * gq y N2))) := by
  refine eqv_symm (eqv_trans (bl2_alg _ _ _ _ _ _) (mul_respects ?_ (eqv_trans (gq_mul y N1 N2) (gq_congr y hN.symm))))
  refine eqv_trans (add_respects (eqv_symm (ofZ_mul _ _)) (eqv_trans (neg_respects (eqv_symm (ofZ_mul _ _)))
    (eqv_symm (ofZ_negE _)))) (eqv_trans (ofZ_add _ _) ?_)
  rw [hz]; exact eqv_refl _

end Cx

end TDLean.Constructive
