/-
  TDLean.Constructive.CxThChi2 -- **W1341: the theta transformation for an even character, at rational points**
  (Dirichlet L-function layer, rung L2g).

  UNCONDITIONAL. Data: a Gaussian parameter `x = (p'+1)/(q+1)`, a modulus `N = P + 1` (`P ≥ 1`), and an integer
  table `v` on `[0, N)` — bounded by 1, `v 0 = 0`, mean zero, even (`v(N − r) = v(r)`), with separable Gauss sums
  (`gauss_table`) and `v(−m) = v(m)` in the form `v(Pm mod N) = v(m)`. All are finitely many decidable checks;
  the real even characters mod 5 and mod 8 satisfy them (W1338).
  * `θ_v(x) = Σ_{n≥0} v(n mod N) e^{−πx n²/N²}` (`Cx.thetaC`, written with the Gaussian for `x/N²`, `Cx.qSq`) and
    `θ*_v(x) = Σ_{m≥0} v(m mod N) e^{−πm²/x}` (`Cx.thetaD`);
  * **`Cx.theta_char`**: `θ_v(x) = τ · A(x) · θ*_v(x)`, `τ = Σ_{t<N} v(t) e(t/N)` (`Cx.tauGc`),
    `A(x) = ∫_ℝ e^{−πxu²} du`.
  With `A(x) = x^{−1/2}` and `y = x/N`, this is the classical `θ_χ(y) = τ(χ)(Ny)^{−1/2} θ_χ(1/y)` for an even
  primitive real character. Route: regroup `θ_v` by residues (`dLim_regroup`), apply twisted Poisson (`poissonT`) to
  each residue class `r/N`, fold the left halves onto the right ones by evenness, and collapse the right-hand sides
  with the Gauss sums.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThChi1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem dbound_ofZ_mul {f : Nat → Cx} {K j : Nat} {z : Nat → Int} (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1)
    (hf : DBound f K j) : DBound (fun i => ofZ (z i) * f i) K j := fun i =>
  R.le_trans (norm_mul_le_of (ofZ_le1 (hz i).1 (hz i).2)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (hf i))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) i]
      (e1 := .mul (.const (mq 1)) (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq K)) (.var 0))
      fun v => by qringc)))

theorem gC_dbound (p' q : Nat) : DBound (gC p' q) (gKc p') 0 := fun m =>
  R.le_trans (gC_bd p' q m) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (rmul_le2 (R.le_refl _) (r2_le_one m) (r2_nonneg m) (r2_nonneg _))
      (R.le_of_eqv (RE.eqv [r2 m] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))))

/-- The shift `a_r = (r+1)/N`. -/
abbrev aR (P r : Nat) : Q := mq (r + 1) * invSucc P

theorem aR_pos (P r : Nat) : Q.Lt 0 (aR P r) := by
  unfold aR Q.Lt mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem aR_lt (P r : Nat) (hr : r < P) : Q.Lt (aR P r) 1 := by
  unfold aR Q.Lt mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem ofQ_add_eqv (x y : Q) : R.Eqv (R.ofQ (x + y)) (R.ofQ x + R.ofQ y) :=
  RE.eqv [] (e1 := .const (x + y)) (e2 := .add (.const x) (.const y)) fun v => Q.eqv_refl _

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- `v(n mod N)`. -/
abbrev vN (n : Nat) : Int := v (n % (P + 1))

include hb in
theorem vN_bd (n : Nat) : -1 ≤ vN P v n ∧ vN P v n ≤ 1 := hb _ (Nat.mod_lt _ (by omega))

/-- The Gaussian for `x/N²` at integers. -/
abbrev g2 (n : Nat) : Cx := gG p' (qSq q P) (R.ofQ (mq n))

/-- **`θ_v(x) = Σ_{n≥0} v(n mod N) e^{−πx n²/N²}`.** -/
def thetaC : Cx := dLim (fun n => ofZ (vN P v n) * g2 p' q P n) (dbound_ofZ_mul (vN_bd P v hb) (dbA p' (qSq q P)))

/-- **`θ*_v(x) = Σ_{m≥0} v(m mod N) e^{−πm²/x}`.** -/
def thetaD : Cx := dLim (fun m => ofZ (vN P v m) * gC p' q m) (dbound_ofZ_mul (vN_bd P v hb) (gC_dbound p' q))

/-- The right halves `Σ_k e^{−π(x/N²)(Nk + r + 1)²}`. -/
def GR (r : Nat) : Cx := dLim (fun k => g2 p' q P ((P + 1) * k + (r + 1))) (dbound_res (dbA p' (qSq q P)) P (r + 1))

/-- The left halves `Σ_k e^{−π(x/N²)(Nk + P − r)²}`. -/
def GL (r : Nat) : Cx := dLim (fun k => g2 p' q P ((P + 1) * k + (P - r))) (dbound_res (dbA p' (qSq q P)) P (P - r))

/-! ### (A) regrouping -/

theorem theta_regroup (h0 : v 0 = 0) :
    Eqv (thetaC p' q P v hb) (esum (fun r => ofZ (vN P v (r + 1)) * GR p' q P r) P) := by
  unfold thetaC
  refine eqv_trans (dLim_regroup _ P) (eqv_trans (esum_shift1 _ P) (eqv_trans (add_respects ?_
    (esum_respects' fun r hr => ?_)) (zero_add' _)))
  · refine eqv_trans (dLim_congr _ (dbound_ofZ_mul (z := fun _ => 0) (fun _ => (⟨by decide, by decide⟩ : (-1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1))
      (dbound_res (dbA p' (qSq q P)) P 0)) fun k => by
        change Eqv (ofZ (v (((P + 1) * k + 0) % (P + 1))) * _) (ofZ 0 * _)
        rw [Nat.add_zero, Nat.mul_mod_right, h0]; exact eqv_refl _) ?_
    exact eqv_trans (dLim_cmul (ofZ 0) (dbound_res (dbA p' (qSq q P)) P 0) _) (ofZ_zero_mul _)
  · have hm : ∀ k, ((P + 1) * k + (r + 1)) % (P + 1) = (r + 1) % (P + 1) := fun k => by
      rw [Nat.mul_add_mod]
    refine eqv_trans (dLim_congr _ (dbound_ofZ_mul (z := fun _ => vN P v (r + 1)) (fun _ => vN_bd P v hb _)
      (dbound_res (dbA p' (qSq q P)) P (r + 1))) fun k => by
        change Eqv (ofZ (v (((P + 1) * k + (r + 1)) % (P + 1))) * _) (ofZ (v ((r + 1) % (P + 1))) * _)
        rw [hm k]; exact eqv_refl _) ?_
    exact dLim_cmul _ (dbound_res (dbA p' (qSq q P)) P (r + 1)) _

/-! ### (B) twisted Poisson for each residue class -/

theorem pois_r (r : Nat) (hr : r < P) :
    Eqv (GR p' q P r + GL p' q P r) (gA p' q * twW p' q (R.ofQ (aR P r))) := by
  have hp := poissonT_sum p' q (aR P r) (aR_pos P r) (aR_lt P r hr)
  refine eqv_trans (add_respects (dLim_congr _ _ fun k => ?_) (dLim_congr _ _ fun k => ?_)) hp
  · exact eqv_trans (gG_resR p' q P k (r + 1)) (locuc_respects (gG_locuc p' q) (ofQ_add_eqv _ _))
  · refine eqv_trans (gG_resL p' q P k r (by omega)) (locuc_respects (gG_locuc p' q) ?_)
    exact R.eqv_trans (ofQ_add_eqv _ _) (R.add_respects (RE.eqv [] (e1 := .const (-mq (k + 1)))
      (e2 := .neg (.const (mq (k + 1)))) fun v => Q.eqv_refl _) (R.eqv_refl _))

/-! ### (C) folding the left halves -/

theorem lhs_fold (hev : ∀ r, r < P → v (P - r) = v (r + 1)) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * GL p' q P r) P)
      (esum (fun r => ofZ (vN P v (r + 1)) * GR p' q P r) P) := by
  refine eqv_trans (esum_rev P _) (esum_respects' fun r hr => ?_)
  have e1 : P - 1 - r + 1 = P - r := by omega
  have e2 : P - (P - 1 - r) = r + 1 := by omega
  change Eqv (ofZ (v ((P - 1 - r + 1) % (P + 1))) * GL p' q P (P - 1 - r)) (ofZ (v ((r + 1) % (P + 1))) * _)
  rw [e1, Nat.mod_eq_of_lt (by omega : P - r < P + 1), Nat.mod_eq_of_lt (by omega : r + 1 < P + 1), hev r hr]
  unfold GL GR
  refine mul_respects (eqv_refl _) (dLim_congr _ _ fun k => ?_)
  rw [e2]; exact eqv_refl _

end


/-! ### (D) the right-hand sides collapse to the Gauss sum -/

theorem rhs_alg (c A D : Cx) : Eqv (c * (A * (ofR (R.ofQ 1) + D))) (A * (c + c * D)) :=
  ⟨RE.eqv [c.re, c.im, A.re, A.im, D.re, D.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.add (.const 1) (.var 4))) (.neg (.mul (.var 3)
        (.add (.const 0) (.var 5)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.const 0) (.var 5)))
          (.mul (.var 3) (.add (.const 1) (.var 4)))))))
      (e2 := .add (.mul (.var 2) (.add (.var 0) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
        (.neg (.mul (.var 3) (.add (.var 1) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
      fun v => by qringc,
    RE.eqv [c.re, c.im, A.re, A.im, D.re, D.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.add (.const 0) (.var 5))) (.mul (.var 3)
        (.add (.const 1) (.var 4))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.const 1) (.var 4)))
          (.neg (.mul (.var 3) (.add (.const 0) (.var 5)))))))
      (e2 := .add (.mul (.var 2) (.add (.var 1) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
        (.mul (.var 3) (.add (.var 0) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      fun v => by qringc⟩

theorem cxyg_alg (c x y g : Cx) : Eqv (c * ((x + y) * g)) ((c * x + c * y) * g) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (dist_alg _ _ _) (eqv_refl _))

theorem two_tau_alg (z t g : Cx) : Eqv ((z * t + z * t) * g) ((t + t) * (z * g)) :=
  eqv_trans (mul_respects (eqv_trans (eqv_symm (dist_alg z t t)) (mul_comm _ _)) (eqv_refl _)) (mul_assoc _ _ _)

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- The Gauss sum without its `r = 0` term. -/
theorem gauss_tail (h0 : v 0 = 0) (M : Nat) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * eQ P (M * (r + 1))) P) (gaussG P v M) := by
  unfold gaussG
  refine eqv_symm (eqv_trans (esum_shift1 _ P) (eqv_trans (add_respects (by rw [h0]; exact ofZ_zero_mul _)
    (esum_respects' fun r hr => ?_)) (zero_add' _)))
  change Eqv (ofZ (v (r + 1)) * _) (ofZ (v ((r + 1) % (P + 1))) * _)
  rw [Nat.mod_eq_of_lt (by omega : r + 1 < P + 1)]; exact eqv_refl _

theorem twd_char (h0 : v 0 = 0)
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m) (i : Nat) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * twd p' q (R.ofQ (aR P r)) i) P)
      ((tauGc P v + tauGc P v) * (ofZ (vN P v (i + 1)) * gC p' q (i + 1))) := by
  have pt : ∀ r, Eqv (ofZ (vN P v (r + 1)) * twd p' q (R.ofQ (aR P r)) i)
      ((ofZ (vN P v (r + 1)) * eQ P ((i + 1) * (r + 1)) +
        ofZ (vN P v (r + 1)) * eQ P ((P * (i + 1)) * (r + 1))) * gC p' q (i + 1)) := fun r => by
    unfold twd
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (add_respects (eQ_phase P (i + 1) (r + 1))
      (eqv_trans (ee_respects (R.neg_respects (RE.eqv [] (e1 := .mul (.const (mq (i + 1)))
        (.const (mq (r + 1) * invSucc P))) (e2 := .const (mq ((i + 1) * (r + 1)) * invSucc P)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
          push_cast; iring))) (eQ_neg P _))) (eqv_refl _))) ?_
    rw [Nat.mul_assoc]; exact cxyg_alg _ _ _ _
  refine eqv_trans (esum_respects' fun r _ => pt r) (eqv_trans (esum_mul_right _ _ _) (eqv_trans
    (mul_respects (eqv_trans (esum_add2 _ _ _) (add_respects (gauss_tail P v h0 _) (gauss_tail P v h0 _)))
      (eqv_refl _)) ?_))
  have g1 := gauss_table P v hfib (i + 1)
  have g2 := gauss_table P v hfib (P * (i + 1))
  have hm : v ((P * (i + 1)) % (P + 1)) = vN P v (i + 1) := by
    change v ((P * (i + 1)) % (P + 1)) = v ((i + 1) % (P + 1))
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : P < P + 1)]
    exact hneg _ (Nat.mod_lt _ (by omega))
  rw [hm] at g2
  exact eqv_trans (mul_respects (add_respects g1 g2) (eqv_refl _)) (two_tau_alg _ _ _)

theorem gCs_dbound : DBound (fun i => gC p' q (i + 1)) (gKc p') 0 := fun i =>
  R.le_trans (gC_dbound p' q (i + 1)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (r2_anti (Nat.le_succ i)))

theorem thetaD_succ (h0 : v 0 = 0) :
    Eqv (dLim (fun i => ofZ (vN P v (i + 1)) * gC p' q (i + 1))
      (dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd P v hb _) (gCs_dbound p' q)))
      (thetaD p' q P v hb) := by
  unfold thetaD
  refine eqv_symm (eqv_trans (dLim_succ _ _) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
  change Eqv (ofZ (v (0 % (P + 1))) * _) _
  rw [Nat.zero_mod, h0]; exact ofZ_zero_mul _

theorem twd_sum (h0 : v 0 = 0)
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m) {K : Nat}
    (hS : DBound (fun i => esum (fun r => ofZ (vN P v (r + 1)) * twd p' q (R.ofQ (aR P r)) i) P) K 0) :
    Eqv (dLim _ hS) ((tauGc P v + tauGc P v) * thetaD p' q P v hb) := by
  have hT := dbound_ofZ_mul (z := fun i => vN P v (i + 1)) (fun i => vN_bd P v hb _) (gCs_dbound p' q)
  have hT2 := DBound_cmul (tauGc P v + tauGc P v) hT
  exact eqv_trans (dLim_congr hS hT2 fun i => twd_char p' q P v h0 hfib hneg i) (eqv_trans (dLim_cmul _ hT hT2)
    (mul_respects (eqv_refl _) (thetaD_succ p' q P v hb h0)))

theorem rhs_sum (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m) :
    Eqv (esum (fun r => ofZ (vN P v (r + 1)) * (gA p' q * twW p' q (R.ofQ (aR P r)))) P)
      ((tauGc P v + tauGc P v) * (gA p' q * thetaD p' q P v hb)) := by
  have hf : ∀ r, DBound (fun i => ofZ (vN P v (r + 1)) * twd p' q (R.ofQ (aR P r)) i) (4 * gKc p') 0 :=
    fun r => dbound_ofZ_mul (z := fun _ => vN P v (r + 1)) (fun _ => vN_bd P v hb _) (twd_dbound _ _ _)
  have hD : ∀ r, Eqv (ofZ (vN P v (r + 1)) * twD p' q (R.ofQ (aR P r)))
      (dLim (fun i => ofZ (vN P v (r + 1)) * twd p' q (R.ofQ (aR P r)) i) (hf r)) := fun r =>
    eqv_symm (dLim_cmul _ (twd_dbound _ _ _) (hf r))
  have hS : Eqv (esum (fun r => ofZ (vN P v (r + 1)) * twD p' q (R.ofQ (aR P r))) P)
      ((tauGc P v + tauGc P v) * thetaD p' q P v hb) := by
    refine eqv_trans (esum_respects' fun r _ => hD r) (eqv_trans (esum_dLim hf P) ?_)
    exact twd_sum p' q P v hb h0 hfib hneg _
  have hc : Eqv (esum (fun r => ofZ (vN P v (r + 1))) P) (ofR (R.ofQ 0)) := by
    refine eqv_trans (esum_ofZ (fun r => vN P v (r + 1)) P) ?_
    rw [hz]; exact eqv_symm ofZ_zero
  refine eqv_trans (esum_respects' fun r _ => rhs_alg _ _ _) (eqv_trans (eqv_symm (mul_esum' _ _ _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_add2 _ _ _) (add_respects hc hS))) ?_))
  generalize gA p' q = A; generalize tauGc P v + tauGc P v = T; generalize thetaD p' q P v hb = Th
  exact eqv_trans (mul_respects (eqv_refl _) (zero_add' _)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (mul_comm _ _) (eqv_refl _)) (mul_assoc _ _ _)))

/-- **The theta transformation for an even character, at rational `x`**: `θ_v(x) = τ A(x) θ*_v(x)`. -/
theorem theta_char (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
    (hev : ∀ r, r < P → v (P - r) = v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m) :
    Eqv (thetaC p' q P v hb) (tauGc P v * (gA p' q * thetaD p' q P v hb)) := by
  refine eqv_trans (theta_regroup p' q P v hb h0) (half_eqvC ?_)
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (lhs_fold p' q P v hev))) (eqv_trans
    (eqv_symm (esum_add2 _ _ _)) (eqv_trans (esum_respects' fun r hr => eqv_trans
      (eqv_symm (dist_alg _ _ _)) (mul_respects (eqv_refl _) (pois_r p' q P r hr))) (eqv_trans
        (rhs_sum p' q P v hb h0 hz hfib hneg) (rdist_alg _ _ _))))

end


/-! ## Instances: the Legendre symbol mod 5 and `(2/·)` mod 8 -/

theorem chi5_bd : ∀ r, r < 4 + 1 → -1 ≤ chi5v r ∧ chi5v r ≤ 1 := by decide

/-- **`θ_{χ₅}(x) = τ(χ₅) A(x) θ*_{χ₅}(x)`** for every rational `x > 0` (the Legendre symbol mod 5). -/
theorem theta_chi5 (p' q : Nat) :
    Eqv (thetaC p' q 4 chi5v chi5_bd) (tauGc 4 chi5v * (gA p' q * thetaD p' q 4 chi5v chi5_bd)) :=
  theta_char p' q 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide)

theorem chi8a_bd : ∀ r, r < 7 + 1 → -1 ≤ chi8av r ∧ chi8av r ≤ 1 := by decide

/-- **`θ_{χ₈}(x) = τ(χ₈) A(x) θ*_{χ₈}(x)`** for every rational `x > 0` (`χ₈ = (2/·)`). -/
theorem theta_chi8a (p' q : Nat) :
    Eqv (thetaC p' q 7 chi8av chi8a_bd) (tauGc 7 chi8av * (gA p' q * thetaD p' q 7 chi8av chi8a_bd)) :=
  theta_char p' q 7 chi8av chi8a_bd (by decide) (by decide) (by decide) chi8a_gauss (by decide)

end Cx

end TDLean.Constructive
