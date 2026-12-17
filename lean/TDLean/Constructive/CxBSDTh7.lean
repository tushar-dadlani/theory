/-
  TDLean.Constructive.CxBSDTh7 -- **BSD-5: the one-dimensional theta functions of `y² = x³ − x` in the
  Mellin variable, and the lattice identity for them** (step 7).

  UNCONDITIONAL. In the Mellin variable `x` (argument `e^x`), with the tower's Jacobi terms
  `qt x m = e^{−π(m+1)²e^x}`:
  * `Cx.psiJ x = Σ_{m≥0} e^{−π(m+1)²e^x}` (Jacobi `ψ`, `θ = 1 + 2ψ`);
  * `Cx.oddT x = Σ_{k≥0} e^{−π(2k+1)²e^x}` (so `θ_B(4e^x) = Σ_{n∈ℤ} e^{−π(n+1/2)²4e^x} = 2 oddT x`);
  * `Cx.thAt x = 1 + 2 Σ_{m≥0} (−1)^{m+1} e^{−π(m+1)²e^x} = Σ_{n∈ℤ} (−1)^n e^{−πn²e^x}` (`θ_A(e^x)`);
  * `Cx.psiC4 x = Cx.PsiO 3 chi4v _ x = Σ_{m≥1} χ₄(m) m e^{−πm²e^x}` (`= 4θ_O(16e^x)`);
  * **`Cx.lattice_mellin`**: `oddT t · psiC4 t = thAt (t + log 8) · psiC4 (t + log 2)`, i.e. with `y = e^t`,
    `θ_B(4y)·Ψ₁(y) = 2θ_A(8y)·Ψ₁(2y)` (the classical `θ_B(4y)θ_S(y) = 4F(y)`).
  Obtained from `Cx.lattice_bi` by folding the two-sided sums (`Cx.bzs_even1`, `Cx.bzs_even0`) and
  regrouping the one-sided ones by parity (`Cx.dLim_regroup`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh6
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The one-dimensional series -/

theorem bsgn_bd (n : Int) : -1 ≤ bsgn n ∧ bsgn n ≤ 1 := by
  rcases bsg_cases n with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide

/-- Jacobi `ψ(e^x) = Σ_{m≥0} e^{−π(m+1)²e^x}`. -/
def psiJ (x : R) : Cx := dLim (qt x) (qt_dbound (R.abs_le_bound1 x))

/-- `Σ_{k≥0} e^{−π(2k+1)²e^x}`. -/
def oddT (x : R) : Cx :=
  dLim (fun k => qt x ((1 + 1) * k + 0)) (dbound_res (qt_dbound (R.abs_le_bound1 x)) 1 0)

/-- The terms `(−1)^{m+1} e^{−π(m+1)²e^x}` of `θ_A`. -/
abbrev thAterm (x : R) (m : Nat) : Cx := ofZ (bsgn ((m : Int) + 1)) * qt x m

theorem thAterm_dbound (x : R) : DBound (thAterm x) (gHK (4 * (0 + 1)) 0 (eB (R.bound x + 1))) 0 :=
  dbound_ofZ_mul (z := fun m => bsgn ((m : Int) + 1)) (fun m => bsgn_bd _) (qt_dbound (R.abs_le_bound1 x))

/-- **`θ_A(e^x) = Σ_{n∈ℤ} (−1)^n e^{−πn²e^x} = 1 + 2 Σ_{m≥0} (−1)^{m+1} e^{−π(m+1)²e^x}`**. -/
def thAt (x : R) : Cx := ofR (R.ofQ 1) + ofR (R.ofQ 2) * dLim (thAterm x) (thAterm_dbound x)

/-- **`Ψ₁(e^x) = Σ_{m≥1} χ₄(m) m e^{−πm²e^x}`** (`= 4θ_O(16e^x)`). -/
abbrev psiC4 (x : R) : Cx := PsiO 3 chi4v chi4_bd x

theorem qt_respects {u u' : R} (h : R.Eqv u u') (m : Nat) : Eqv (qt u m) (qt u' m) :=
  eqv_trans (qt_pt u m) (eqv_trans (pt_respects (R.exp_respects h) m) (eqv_symm (qt_pt u' m)))

theorem psiJ_respects {u u' : R} (h : R.Eqv u u') : Eqv (psiJ u) (psiJ u') :=
  dLim_congr _ _ fun m => qt_respects h m

theorem oddT_respects {u u' : R} (h : R.Eqv u u') : Eqv (oddT u) (oddT u') :=
  dLim_congr _ _ fun m => qt_respects h _

theorem thAt_respects {u u' : R} (h : R.Eqv u u') : Eqv (thAt u) (thAt u') :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (dLim_congr _ _ fun m =>
    mul_respects (eqv_refl _) (qt_respects h m)))

theorem psiC4_respects {u u' : R} (h : R.Eqv u u') : Eqv (psiC4 u) (psiC4 u') := PsiO_respects 3 chi4v chi4_bd h

/-! ## Gaussian terms as Jacobi terms -/

theorem gq_pts (y : R) (c k : Nat) {N : Int} (h : N = (c : Int) * (((k : Int) + 1) * ((k : Int) + 1))) :
    Eqv (gq y N) (pt (y * R.ofQ (mq c)) k) := by
  subst h
  exact ofR_respects' (R.exp_respects (R.neg_respects (RE.eqv [R.pi, y]
    (e1 := .mul (.mul (.var 0) (.const (ofInt ((c : Int) * (((k : Int) + 1) * ((k : Int) + 1)))))) (.var 1))
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq (k + 1))) (.const (mq (k + 1))))) (.mul (.var 1) (.const (mq c))))
    fun v => by qrz)))

theorem qt_scale (t : R) (c k : Nat) : Eqv (qt (t + R.lnat c) k) (pt (R.exp t * R.ofQ (mq (c + 1))) k) :=
  eqv_trans (qt_pt _ k) (pt_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat c))) k)

theorem qt_one (t : R) (k : Nat) : Eqv (qt t k) (pt (R.exp t * R.ofQ (mq 1)) k) :=
  eqv_trans (qt_pt _ k) (pt_respects (RE.eqv [R.exp t] (e1 := .var 0) (e2 := .mul (.var 0) (.const (mq 1)))
    fun v => by qringc) k)

theorem dLim_zero' {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (h : ∀ m, Eqv (f m) (ofR (R.ofQ 0))) :
    Eqv (dLim f hf) (ofR (R.ofQ 0)) :=
  dLim_eqv_of' hf fun k => ⟨dμ K j k, Nat.le_refl _, R.le_trans (R.le_of_eqv
    (norm_zero_eqv (eqv_trans (add_respects (dsum_zero' h _) (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)))⟩

theorem esum2 (f : Nat → Cx) : Eqv (esum f (1 + 1)) (f 0 + f 1) := add_respects (zero_add' _) (eqv_refl _)

/-! ## Folding the two-sided sums -/

section Fold

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

include hy in
theorem fold_G : Eqv (bzs (latG y) (zd_latG hy))
    (ofR (R.ofQ 2) * dLim (fun m : Nat => latG y (m : Int)) (fun m => zd_latG hy (m : Int))) :=
  bzs_even1 _ fun m => gq_congr y (by rw [show 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) by omega]; iring)

theorem bsgn_negSucc (m : Nat) : bsgn (Int.negSucc m) = -bsgn (m : Int) := by simp only [bsgn]; omega

include hy in
theorem fold_H : Eqv (bzs (latH y) (zd_latH hy))
    (ofR (R.ofQ 2) * dLim (fun m : Nat => latH y (m : Int)) (fun m => zd_latH hy (m : Int))) :=
  bzs_even1 _ fun m => by
    have e : 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) := by omega
    refine mul_respects ?_ (gq_congr y (by rw [e]; iring))
    rw [bsgn_negSucc, e, show -bsgn (m : Int) * -(2 * (m : Int) + 1) = bsgn (m : Int) * (2 * (m : Int) + 1) by iring]
    exact eqv_refl _

include hy in
theorem fold_S : Eqv (bzs (latS y) (zd_latS hy))
    (ofR (R.ofQ 2) * dLim (fun m : Nat => latS y (m : Int)) (fun m => zd_latS hy (m : Int))) :=
  bzs_even1 _ fun m => by
    have e : 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) := by omega
    refine mul_respects ?_ (gq_congr y (by rw [e]; iring))
    rw [bsgn_negSucc, e, show -bsgn (m : Int) * -(2 * (m : Int) + 1) = bsgn (m : Int) * (2 * (m : Int) + 1) by iring]
    exact eqv_refl _

include hy in
theorem zd_latA1 : DBound (fun m : Nat => latA y ((m + 1 : Nat) : Int)) (1 * latKP L + 1) 0 := fun m =>
  R.le_trans (zd_latA hy ((m + 1 : Nat) : Int)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (bRp_mono 0 (show m ≤ zi ((m + 1 : Nat) : Int) from Nat.le_succ m)))

theorem latA0 (y : R) : Eqv (latA y ((0 : Nat) : Int)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects ofZ_one (eqv_trans (gq_congr y (by decide)) (gq_zero y)))
    (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide) (fun v => by simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide))

include hy in
theorem fold_A : Eqv (bzs (latA y) (zd_latA hy))
    (ofR (R.ofQ 1) + ofR (R.ofQ 2) * dLim _ (zd_latA1 hy)) := by
  refine eqv_trans (bzs_even0 _ (fun m => ?_) (zd_latA1 hy)) (add_respects (latA0 y) (eqv_refl _))
  refine mul_respects ?_ (gq_congr y (by rw [show Int.negSucc m = -(((m + 1 : Nat) : Int)) by omega]; iring))
  rw [show bsgn (Int.negSucc m) = bsgn ((m + 1 : Nat) : Int) by simp only [bsgn]; omega]; exact eqv_refl _

/-- **The lattice identity, one-sided**: `P·O = A'·S'` with `G = 2O`, `H = 2P`, `S = 2S'`, `A = A'`. -/
theorem lat_one_alg (O P A S' : Cx)
    (h : Eqv ((ofR (R.ofQ 2) * P) * (ofR (R.ofQ 2) * O)) (A * (ofR (R.ofQ 2) * S') + (ofR (R.ofQ 2) * S') * A)) :
    Eqv (O * P) (A * S') := by
  refine eqv_trans (CE.eqv [O, P] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.const (invSucc 3)) (.mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 0))))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) ?_)
  exact CE.eqv [A, S'] (e1 := .mul (.const (invSucc 3)) (.add (.mul (.var 0) (.mul (.const 2) (.var 1)))
    (.mul (.mul (.const 2) (.var 1)) (.var 0)))) (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)

include hy in
theorem lattice_one :
    Eqv (dLim (fun m : Nat => latG y (m : Int)) (fun m => zd_latG hy (m : Int)) *
        dLim (fun m : Nat => latH y (m : Int)) (fun m => zd_latH hy (m : Int)))
      ((ofR (R.ofQ 1) + ofR (R.ofQ 2) * dLim _ (zd_latA1 hy)) *
        dLim (fun m : Nat => latS y (m : Int)) (fun m => zd_latS hy (m : Int))) :=
  lat_one_alg _ _ _ _ (eqv_trans (eqv_symm (mul_respects (fold_H hy) (fold_G hy))) (eqv_trans (lattice_bi hy)
    (add_respects (mul_respects (fold_A hy) (fold_S hy)) (mul_respects (fold_S hy) (fold_A hy)))))

end Fold


/-! ## Back to the Mellin variable -/

theorem chi4_odd (k : Nat) : chi4v (((1 + 1) * k + 0 + 1) % (3 + 1)) = bsgn (k : Int) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [show ((1 + 1) * k + 0 + 1) % (3 + 1) = 1 by omega, show bsgn (k : Int) = 1 by simp only [bsgn]; omega]; rfl
  · rw [show ((1 + 1) * k + 0 + 1) % (3 + 1) = 3 by omega, show bsgn (k : Int) = -1 by simp only [bsgn]; omega]; rfl

theorem chi4_even (k : Nat) : chi4v (((1 + 1) * k + 1 + 1) % (3 + 1)) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [show ((1 + 1) * k + 1 + 1) % (3 + 1) = 2 by omega]; rfl
  · rw [show ((1 + 1) * k + 1 + 1) % (3 + 1) = 0 by omega]; rfl

theorem latG_qt (t : R) (m : Nat) : Eqv (latG (R.exp t) (m : Int)) (qt t ((1 + 1) * m + 0)) :=
  eqv_trans (gq_pts _ 1 ((1 + 1) * m + 0) (by push_cast; iring)) (eqv_symm (qt_one t _))

theorem oddT_eq (t : R) {K j : Nat} (h : DBound (fun m : Nat => latG (R.exp t) (m : Int)) K j) :
    Eqv (dLim _ h) (oddT t) := dLim_congr _ _ (latG_qt t)

/-- The odd-indexed terms of `Ψ₁` at `x = t + log(c+1)` are the lattice terms at `y = e^t` with `N` scaled by `c+1`. -/
theorem psi_odd_term (t : R) (c : Nat) (k : Nat) :
    Eqv (ofZ (vN 3 chi4v ((1 + 1) * k + 0 + 1)) * qto (t + R.lnat c) ((1 + 1) * k + 0))
      (ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
        gq (R.exp t) (((c + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)))) := by
  refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ?_ ?_)
  · refine eqv_trans (mul_respects (eqv_refl _) (show Eqv (ofR (R.ofQ (mq ((1 + 1) * k + 0 + 1))))
      (ofZ (((1 + 1) * k + 0 + 1 : Nat) : Int)) from eqv_refl _)) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    show Eqv (ofZ (chi4v (((1 + 1) * k + 0 + 1) % (3 + 1)) * (((1 + 1) * k + 0 + 1 : Nat) : Int))) _
    rw [chi4_odd]; push_cast; rw [show 2 * (k : Int) + 0 + 1 = 2 * (k : Int) + 1 by iring]; exact eqv_refl _
  · exact eqv_trans (qt_scale t c _) (eqv_symm (gq_pts _ (c + 1) _ (by push_cast; iring)))

theorem psi_even_term (x : R) (k : Nat) :
    Eqv (ofZ (vN 3 chi4v ((1 + 1) * k + 1 + 1)) * qto x ((1 + 1) * k + 1)) (ofR (R.ofQ 0)) := by
  show Eqv (ofZ (chi4v (((1 + 1) * k + 1 + 1) % (3 + 1))) * qto x ((1 + 1) * k + 1)) _
  rw [chi4_even]; exact ofZ_zero_mul _

/-- `Ψ₁` at `t + log(c+1)` as the one-sided lattice series. -/
theorem psi_lat (t : R) (c : Nat) {K j : Nat}
    (h : DBound (fun k : Nat => ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
      gq (R.exp t) (((c + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)))) K j) :
    Eqv (psiC4 (t + R.lnat c)) (dLim _ h) := by
  unfold psiC4 PsiO
  refine eqv_trans (dLim_regroup _ 1) (eqv_trans (esum2 _) ?_)
  refine eqv_trans (add_respects (dLim_congr _ h (psi_odd_term t c)) (dLim_zero' _ (psi_even_term _))) ?_
  exact eqv_symm (add_zero' _)

section Mell

variable (t : R)

theorem mel_hy : R.Le (R.ofQ (invSucc (eB (R.bound t + 1)))) (R.exp t) := (exp_two_bounds (R.abs_le_bound1 t)).1

theorem latH_eq (t : R) : Eqv (psiC4 t) (dLim (fun m : Nat => latH (R.exp t) (m : Int)) (fun m => zd_latH (mel_hy t) (m : Int))) :=
  eqv_trans (psiC4_respects (RE.eqv [t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (eqv_trans (eqv_trans (psiC4_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm R.lnat_zero)))
      (psi_lat t 0 (dbound_of_eqv (fun m => zd_latH (mel_hy t) (m : Int)) fun k =>
        mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring)))))
      (dLim_congr _ _ fun k => mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring))))

theorem latS_eq (t : R) : Eqv (psiC4 (t + R.lnat 1))
    (dLim (fun m : Nat => latS (R.exp t) (m : Int)) (fun m => zd_latS (mel_hy t) (m : Int))) :=
  eqv_trans (psi_lat t 1 (dbound_of_eqv (fun m => zd_latS (mel_hy t) (m : Int)) fun k =>
      mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring))))
    (dLim_congr _ _ fun k => mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring)))

theorem latA_eq (t : R) : Eqv (thAt (t + R.lnat 7))
    (ofR (R.ofQ 1) + ofR (R.ofQ 2) * dLim _ (zd_latA1 (mel_hy t))) :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (dLim_congr _ _ fun m =>
    mul_respects (eqv_refl _) (eqv_trans (qt_scale t 7 m) (eqv_symm (gq_pts _ 8 m (by push_cast; iring))))))

/-- **The lattice identity in the Mellin variable**: with `y = e^t`,
`(Σ_k e^{−π(2k+1)²y}) Ψ₁(y) = θ_A(8y) Ψ₁(2y)`. -/
theorem lattice_mellin : Eqv (oddT t * psiC4 t) (thAt (t + R.lnat 7) * psiC4 (t + R.lnat 1)) :=
  eqv_trans (mul_respects (eqv_symm (oddT_eq t (fun m => zd_latG (mel_hy t) (m : Int)))) (latH_eq t))
    (eqv_trans (lattice_one (mel_hy t)) (mul_respects (eqv_symm (latA_eq t)) (eqv_symm (latS_eq t))))

end Mell

end Cx

end TDLean.Constructive
