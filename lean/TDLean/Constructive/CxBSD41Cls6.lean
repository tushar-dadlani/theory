/-
  TDLean.Constructive.CxBSD41Cls6 -- **BSD rank 2, `y² = x³ − 1681x`: the theta transformation of the
  residue-class sums** (finite Fourier transform form, Mellin variable).

  UNCONDITIONAL. For a modulus `N = P + 1`, `ℓ = log N`, every class `c < N` and every real `u`:

    **`Cx.Ecl41_transform`**: `Σ_{n ≡ c} e^{−πn²e^{−u}/N} = e^{(u−ℓ)/2} Σ_{l<N} e(lc/N) Σ_{m ≡ l} e^{−πm²e^{u}/N}`,

    **`Cx.Ocl41_transform`**: `Σ_{n ≡ c} n e^{−πn²e^{−u}/N}
                                 = e^{3(u−ℓ)/2} N (−i) Σ_{l<N} e(lc/N) Σ_{m ≡ l} m e^{−πm²e^{u}/N}`

  (`Cx.Ecl41`, `Cx.Ocl41` at `t = −u − ℓ` and `t = u − ℓ`). For `c ≠ 0` these come from twisted (odd) Poisson
  summation at rational points (`Cx.ratE41`, `Cx.ratO41`), the passage to real points (`Cx.realE41`,
  `Cx.realO41`), and the regrouping of the dual series by classes (`Cx.esumE41`, `Cx.esumO41`); the class `c = 0`
  is the Jacobi `θ` transformation (`Cx.theta_u`) after regrouping the multiples of `N`, resp. `0 = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls5
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qt_respects41 {u u' : R} (h : R.Eqv u u') (m : Nat) : Eqv (qt u m) (qt u' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))

/-! ## Classes `c ≠ 0` -/

/-- **The even class transformation, `c = r + 1 ≠ 0`.** -/
theorem Ecl41_transform_pos (P r : Nat) (hr : r < P) (u : R) :
    Eqv (Ecl41 P (r + 1) (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat P))) *
        esum (fun l => eQ P (l * (r + 1)) * Ecl41 P l (u + -R.lnat P)) (P + 1)) := by
  have hA := dbound_wmul41 (ωE41_bd P (r + 1)) (qt_dbound (R.abs_le_bound1 (-u + -R.lnat P)))
  have hB := dbound_wmul41 (ωE'41_bd P (r + 1)) (qt_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  refine eqv_trans (ecl_omega41 P (r + 1) _ hA) (eqv_trans ?_ (mul_respects (eqv_refl _)
    (eqv_symm (esumE41 P (r + 1) _ hB))))
  rw [if_neg (Nat.succ_ne_zero r)]
  refine eqv_trans (zero_add' _) ?_
  generalize hhd : R.ofQ (invSucc 1) * (u + -R.lnat P) = h
  have hu2 : R.Eqv (h + h) (u + -R.lnat P) := by rw [← hhd]; exact half_add _
  have hb' := exp_two_bounds (R.abs_le_bound1 (-h))
  have e1 := ychi_sq P hu2
  have e2 := zchi_sq hu2
  have t1 : ∀ m, Eqv (ωE41 P (r + 1) m * pt (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      (ωE41 P (r + 1) m * qt (-u + -R.lnat P) m) := fun m =>
    mul_respects (eqv_refl _) (eqv_trans (pt_respects e1 m) (eqv_symm (qt_pt _ m)))
  have t2 : ∀ m, Eqv (ωE'41 P (r + 1) m * pt (R.exp h * R.exp h) m) (ωE'41 P (r + 1) m * qt (u + -R.lnat P) m) :=
    fun m => mul_respects (eqv_refl _) (eqv_trans (pt_respects e2 m) (eqv_symm (qt_pt _ m)))
  have h1 : DBound (fun m => ωE41 P (r + 1) m * pt (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      _ _ := fun n => R.le_of_eqv_of_le (norm_respects (t1 n)) (hA n)
  have h2 : DBound (fun m => ωE'41 P (r + 1) m * pt (R.exp h * R.exp h) m) _ _ :=
    fun n => R.le_of_eqv_of_le (norm_respects (t2 n)) (hB n)
  have th := realE41 P _ (ωE41_bd P (r + 1)) (ωE'41_bd P (r + 1)) (ofR (R.ofQ 1))
    (fun S T => ratE41 P r S T hr) (R.exp_mul_exp_neg h) (R.exp_nonneg _) hb'.1 hb'.2 h1 h2
  have c1 := dLim_congr h1 hA t1
  have c2 := dLim_congr h2 hB t2
  exact eqv_trans (eqv_symm (ofR_one_mul _ _ _ (R.exp_mul_exp_neg h))) (mul_respects (eqv_refl _)
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm c1)) (eqv_trans th (add_respects (eqv_refl _) c2))))

theorem norm_kap41 (P : Nat) : R.Le (norm (ofR (R.ofQ (mq (P + 1))) * -I)) (R.ofQ (mq (P + 1))) :=
  R.le_trans (norm_mul_le_of (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg
    (R.ofQ_le (ofInt_nonneg _)))))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_of_eqv_of_le (norm_neg _) norm_I)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (P + 1))) (.const (mq 1))) (e2 := .const (mq (P + 1))) fun v => by qrv)))

/-- **The odd class transformation, `c = r + 1 ≠ 0`.** -/
theorem Ocl41_transform_pos (P r : Nat) (hr : r < P) (u : R) :
    Eqv (Ocl41 P (r + 1) (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) *
        (ofR (R.ofQ (mq (P + 1))) * -(I * esum (fun l => eQ P (l * (r + 1)) * Ocl41 P l (u + -R.lnat P)) (P + 1)))) := by
  have hA := dbound_wmul41 (ωO41_bd P (r + 1)) (qto_dbound (R.abs_le_bound1 (-u + -R.lnat P)))
  have hB := dbound_wmul41 (ωO'41_bd P (r + 1)) (qto_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  refine eqv_trans (ocl_omega41 P (r + 1) _ hA) (eqv_trans ?_ (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm (esumO41 P (r + 1) _ hB)))))))
  generalize hhd : R.ofQ (invSucc 1) * (u + -R.lnat P) = h
  have hu2 : R.Eqv (h + h) (u + -R.lnat P) := by rw [← hhd]; exact half_add _
  have hb' := exp_two_bounds (R.abs_le_bound1 (-h))
  have e1 := ychi_sq P hu2
  have e2 := zchi_sq hu2
  have t1 : ∀ m, Eqv (ωO41 P (r + 1) m * pto (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      (ωO41 P (r + 1) m * qto (-u + -R.lnat P) m) := fun m =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (pt_respects e1 m) (eqv_symm (qt_pt _ m))))
  have t2 : ∀ m, Eqv (ωO'41 P (r + 1) m * pto (R.exp h * R.exp h) m) (ωO'41 P (r + 1) m * qto (u + -R.lnat P) m) :=
    fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (pt_respects e2 m) (eqv_symm (qt_pt _ m))))
  have h1 : DBound (fun m => ωO41 P (r + 1) m * pto (R.exp (-h) * R.exp (-h) * R.ofQ (invSucc P * invSucc P)) m)
      _ _ := fun n => R.le_of_eqv_of_le (norm_respects (t1 n)) (hA n)
  have h2 : DBound (fun m => ωO'41 P (r + 1) m * pto (R.exp h * R.exp h) m) _ _ :=
    fun n => R.le_of_eqv_of_le (norm_respects (t2 n)) (hB n)
  have th := realO41 P _ (ωO41_bd P (r + 1)) (ωO'41_bd P (r + 1)) _ (norm_kap41 P)
    (fun S T => ratO41 P r S T hr) (R.exp_mul_exp_neg h) (R.exp_nonneg _) hb'.1 hb'.2 h1 h2
  have c1 := dLim_congr h1 hA t1
  have c2 := dLim_congr h2 hB t2
  have th' : Eqv (ofR (R.exp (-h) * (R.exp (-h) * R.exp (-h))) * dLim _ hA)
      ((ofR (R.ofQ (mq (P + 1))) * -I) * dLim _ hB) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm c1)) (eqv_trans th (mul_respects (eqv_refl _) c2))
  refine eqv_trans (eqv_symm (ofR_one_mul _ _ _ (cube_one (R.exp_mul_exp_neg h))))
    (mul_respects (ofR_respects' (zcube hu2)) (eqv_trans th' ?_))
  exact CE.eqv [ofR (R.ofQ (mq (P + 1))), I, dLim _ hB] (e1 := .mul (.mul (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .mul (.var 0) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-! ## The class `c = 0` -/

theorem wcl41_shift0 (P m : Nat) : wcl41 P 0 (m + 1) = wcl41 P P m := by
  unfold wcl41
  have hn := Nat.div_add_mod m (P + 1)
  generalize m / (P + 1) = q at hn
  have ha := Nat.mod_lt m (Nat.succ_pos P)
  generalize m % (P + 1) = a at hn ha ⊢
  subst hn
  rw [show (P + 1) * q + a + 1 = (P + 1) * q + (a + 1) by iring, Nat.mul_add_mod]
  rcases Nat.lt_or_ge a P with h | h
  · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_neg (by omega)]
  · have e : a = P := by omega
    subst e; rw [Nat.mod_self, if_pos rfl, if_pos rfl]

/-- `e^{−π(Nk+N)²eᵗ} = e^{−π(k+1)²e^{t+2ℓ}}`. -/
theorem qt_scale41 (t : R) (P k : Nat) :
    Eqv (qt t ((P + 1) * k + P)) (qt (t + R.lnat P + R.lnat P) k) := by
  refine eqv_trans (qt_pt _ _) (eqv_trans ?_ (eqv_symm (qt_pt _ _)))
  have hA : R.Eqv (R.ofQ (mq ((P + 1) * k + P + 1))) (R.ofQ (mq (k + 1)) * R.ofQ (mq (P + 1))) :=
    RE.eqv [] (e1 := .const (mq ((P + 1) * k + P + 1))) (e2 := .mul (.const (mq (k + 1))) (.const (mq (P + 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul,
          Int.natCast_add]; push_cast; iring
  have hE : R.Eqv (R.exp (t + R.lnat P + R.lnat P)) (R.exp t * R.ofQ (mq (P + 1)) * R.ofQ (mq (P + 1))) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
      (R.exp_lnat P))) (R.exp_lnat P))
  refine ofR_respects' (R.exp_respects (R.neg_respects ?_))
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hA hA)) (R.eqv_refl _))
    (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm hE)))
  exact RE.eqv [R.pi, R.ofQ (mq (k + 1)), R.ofQ (mq (P + 1)), R.exp t]
    (e1 := .mul (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2)))) (.var 3))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.mul (.var 3) (.var 2)) (.var 2))) fun v => by qring

/-- `Σ_{m≥1, N | m} e^{−πm²eᵗ} = ψ(e^{t+2ℓ})`. -/
theorem psw0_41 (P : Nat) (t : R) {K j : Nat} (h : DBound (qt (t + R.lnat P + R.lnat P)) K j) :
    Eqv (Psw41 (wcl41 P 0) (wcl41_bd P 0) t) (dLim _ h) := by
  have hb := qt_dbound (R.abs_le_bound1 t)
  have hF := dbound_ofZ_mul (z := wcl41 P P) (wcl41_bd P P) hb
  unfold Psw41
  refine eqv_trans (dLim_congr _ hF fun m => ?_) (eqv_trans (cls_regroup0_41 P P (by omega) hb hF)
    (dLim_congr _ _ fun k => qt_scale41 t P k))
  show Eqv (ofZ (wcl41 P 0 (m + 1)) * _) (ofZ (wcl41 P P m) * _)
  rw [wcl41_shift0]; exact eqv_refl _

theorem psw_cng0_41 (P : Nat) (t : R) :
    Eqv (Psw41 (wcl41 P (cng41 P 0)) (wcl41_bd P _) t) (Psw41 (wcl41 P 0) (wcl41_bd P 0) t) := by
  unfold Psw41
  refine dLim_congr _ _ fun m => ?_
  rw [cng41_zero]; exact eqv_refl _

/-- **The even class transformation, `c = 0`** (the Jacobi `θ` transformation). -/
theorem Ecl41_transform_zero (P : Nat) (u : R) :
    Eqv (Ecl41 P 0 (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat P))) *
        esum (fun l => eQ P (l * 0) * Ecl41 P l (u + -R.lnat P)) (P + 1)) := by
  have hm : R.Eqv (-u + -R.lnat P + R.lnat P + R.lnat P) (-(u + -R.lnat P)) :=
    RE.eqv [u, R.lnat P] (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 1)) (.var 1))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring
  have h2 := qt_dbound (R.abs_le_bound1 (-(u + -R.lnat P)))
  have h1 := qt_dbound (R.abs_le_bound1 (u + -R.lnat P))
  have h2' : DBound (qt (-u + -R.lnat P + R.lnat P + R.lnat P)) _ _ := fun n =>
    R.le_of_eqv_of_le (norm_respects (qt_respects41 hm n)) (h2 n)
  have hL : Eqv (Ecl41 P 0 (-u + -R.lnat P)) (Th (dLim _ h2)) := by
    unfold Ecl41
    rw [if_pos rfl]
    have p0 := eqv_trans (psw0_41 P _ h2') (dLim_congr _ h2 fun n => qt_respects41 hm n)
    exact add_respects (eqv_refl _) (add_respects p0 (eqv_trans (psw_cng0_41 P _) p0))
  have hB := dbound_wmul41 (ωE'41_bd P 0) (qt_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  have hR : Eqv (esum (fun l => eQ P (l * 0) * Ecl41 P l (u + -R.lnat P)) (P + 1)) (Th (dLim _ h1)) := by
    refine eqv_trans (esumE41 P 0 _ hB) (add_respects (eqv_refl _) ?_)
    have hqq := DBound_add h1 h1
    refine eqv_trans (dLim_congr hB hqq fun m => ?_) (dLim_add h1 h1 hqq)
    show Eqv ((eQ P 0 + eQ P 0) * qt (u + -R.lnat P) m) (qt (u + -R.lnat P) m + qt (u + -R.lnat P) m)
    exact eqv_trans (rdist41 _ _ _) (add_respects (eqv_trans (mul_respects (eQ_zero41 P) (eqv_refl _))
      (one_mul_eqv' _)) (eqv_trans (mul_respects (eQ_zero41 P) (eqv_refl _)) (one_mul_eqv' _)))
  exact eqv_trans hL (eqv_trans (eqv_symm (theta_u (R.abs_le_bound1 (u + -R.lnat P)) h1 h2))
    (mul_respects (eqv_refl _) (eqv_symm hR)))

/-- **The odd class transformation, `c = 0`**: both sides vanish. -/
theorem Ocl41_transform_zero (P : Nat) (u : R) :
    Eqv (Ocl41 P 0 (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) *
        (ofR (R.ofQ (mq (P + 1))) * -(I * esum (fun l => eQ P (l * 0) * Ocl41 P l (u + -R.lnat P)) (P + 1)))) := by
  have hL : Eqv (Ocl41 P 0 (-u + -R.lnat P)) (ofR (R.ofQ 0)) := by
    unfold Ocl41
    have e : Eqv (Pso41 (wcl41 P (cng41 P 0)) (wcl41_bd P _) (-u + -R.lnat P))
        (Pso41 (wcl41 P 0) (wcl41_bd P 0) (-u + -R.lnat P)) := by
      unfold Pso41
      refine dLim_congr _ _ fun m => ?_
      rw [cng41_zero]; exact eqv_refl _
    exact eqv_trans (add_respects (eqv_refl _) (neg_respects e)) (sub_self_zero _)
  have hB := dbound_wmul41 (ωO'41_bd P 0) (qto_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  have hb := qto_dbound (R.abs_le_bound1 (u + -R.lnat P))
  have hz := dbound_ofZ_mul (z := fun _ => 0) (fun _ => (⟨by decide, by decide⟩ : (-1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1)) hb
  have hR : Eqv (esum (fun l => eQ P (l * 0) * Ocl41 P l (u + -R.lnat P)) (P + 1)) (ofR (R.ofQ 0)) := by
    refine eqv_trans (esumO41 P 0 _ hB) (eqv_trans (dLim_congr hB hz fun m => ?_)
      (eqv_trans (dLim_cmul (ofZ 0) hb hz) (ofZ_zero_mul _)))
    show Eqv ((eQ P 0 + -eQ P 0) * qto (u + -R.lnat P) m) (ofZ 0 * qto (u + -R.lnat P) m)
    exact mul_respects (eqv_trans (sub_self_zero _) ofZ_zero) (eqv_refl _)
  refine eqv_trans hL (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_refl _) hR)))) ?_))
  exact CE.eqv [ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))), ofR (R.ofQ (mq (P + 1))), I]
    (e1 := .mul (.var 0) (.mul (.var 1) (.neg (.mul (.var 2) (.const 0))))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-! ## The theorems -/

/-- **The theta transformation of the even residue-class sums**:
`Σ_{n≡c} e^{−πn²e^{−u}/N} = e^{(u−ℓ)/2} Σ_{l<N} e(lc/N) Σ_{m≡l} e^{−πm²e^{u}/N}`. -/
theorem Ecl41_transform (P c : Nat) (hc : c < P + 1) (u : R) :
    Eqv (Ecl41 P c (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat P))) *
        esum (fun l => eQ P (l * c) * Ecl41 P l (u + -R.lnat P)) (P + 1)) := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; exact Ecl41_transform_zero P u
  · obtain ⟨r, rfl⟩ : ∃ r, c = r + 1 := ⟨c - 1, by omega⟩
    exact Ecl41_transform_pos P r (by omega) u

/-- **The theta transformation of the odd residue-class sums**:
`Σ_{n≡c} n e^{−πn²e^{−u}/N} = e^{3(u−ℓ)/2} N(−i) Σ_{l<N} e(lc/N) Σ_{m≡l} m e^{−πm²e^{u}/N}`. -/
theorem Ocl41_transform (P c : Nat) (hc : c < P + 1) (u : R) :
    Eqv (Ocl41 P c (-u + -R.lnat P))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) *
        (ofR (R.ofQ (mq (P + 1))) * -(I * esum (fun l => eQ P (l * c) * Ocl41 P l (u + -R.lnat P)) (P + 1)))) := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; exact Ocl41_transform_zero P u
  · obtain ⟨r, rfl⟩ : ∃ r, c = r + 1 := ⟨c - 1, by omega⟩
    exact Ocl41_transform_pos P r (by omega) u

end Cx

end TDLean.Constructive
