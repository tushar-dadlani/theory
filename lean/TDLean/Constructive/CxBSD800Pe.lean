/-
  TDLean.Constructive.CxBSD800Pe -- **BSD-800: the `χ₅`-weighted one-dimensional series in the Mellin variable**
  (theta transformation of `y² = x³ − 25x`, step 3).

  UNCONDITIONAL. With `Ψ_χ(x) = Σ_{m≥1} χ₅(m) e^{−πm²eˣ}` (`Cx.psiX5`) and `Ψ₂₀(x) = Σ_{m≥1} χ₂₀(m) m e^{−πm²eˣ}`
  (`Cx.psiC20`, `χ₂₀ = χ₄χ₅`), at `y = e^t`:
  * `Cx.oxL`: `Σ_{k≥0} χ₅(2k+1) e^{−π(2k+1)²eˣ} = Ψ_χ(x) + Ψ_χ(x + log 4)` (as `χ₅(2) = −1`);
  * `Cx.psi20_lat`: `Ψ₂₀(t + log(c+1))` is the one-sided lattice series `Σ_k χ₅(2k+1)(−1)^k(2k+1) q^{(c+1)(2k+1)²}`;
  * **`Cx.serGc`**, **`Cx.serHc`**, **`Cx.serSc`**, **`Cx.serAc`**: the two-sided `χ₅`-weighted lattice sums are
    `2(Ψ_χ(t) + Ψ_χ(t + log 4))`, `2Ψ₂₀(t)`, `2Ψ₂₀(t + log 2)` and
    `θ^χ_A(8y) = −2(Ψ_χ(t + log 8) + 2Ψ_χ(t + log 32))`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD800Pd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem chi5_dbl : ∀ r, r < 5 → chi5v ((2 * r) % 5) = -chi5v r := by decide

theorem qt_dbl (x : R) (k : Nat) : Eqv (qt x ((1 + 1) * k + 1)) (qt (x + R.lnat 3) k) :=
  eqv_trans (qt_one x _) (eqv_trans (eqv_symm (gq_pts _ 1 _ (Eq.refl _)))
    (eqv_trans (gq_congr _ (by push_cast; iring)) (eqv_trans (gq_pts _ 4 k (Eq.refl _)) (eqv_symm (qt_scale x 3 k)))))

theorem negZ8_alg (c : Int) (X : Cx) : Eqv (ofZ (-c) * X) (-(ofZ c * X)) :=
  eqv_trans (mul_respects (ofZ_negE c) (eqv_refl _)) (CE.eqv [ofZ c, X] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))

theorem pq8_alg (P D Q : Cx) (h : Eqv P (D + -Q)) : Eqv D (P + Q) :=
  eqv_trans (CE.eqv [D, Q] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)) (add_respects (eqv_symm h) (eqv_refl _))

/-- **`Σ_k χ₅(2k+1) e^{−π(2k+1)²eˣ} = Ψ_χ(x) + Ψ_χ(x + log 4)`**. -/
theorem oxL (x : R) {K j : Nat}
    (h : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * qt x ((1 + 1) * k + 0)) K j) :
    Eqv (dLim _ h) (psiX5 x + psiX5 (x + R.lnat 3)) := by
  refine pq8_alg _ _ _ ?_
  unfold psiX5 PsiNc
  refine eqv_trans (dLim_regroup _ 1) (eqv_trans (esum2 _) (add_respects ?_ ?_))
  · refine dLim_congr _ _ fun k => ?_
    show Eqv (ofZ (chi5v (((1 + 1) * k + 0 + 1) % (4 + 1))) * qt x ((1 + 1) * k + 0)) _
    rw [show ((1 + 1) * k + 0 + 1) % (4 + 1) = res5 (2 * (k : Int) + 1) by unfold res5; omega]
    exact eqv_refl _
  · refine eqv_trans (dLim_congr _ (DBound_neg (dbound_ofZ_mul (z := fun i => vN 4 chi5v (i + 1))
      (fun i => vN_bd' 4 chi5v chi5_bd (i + 1)) (qt_dbound (R.abs_le_bound1 (x + R.lnat 3))))) fun k => ?_)
      (dLim_neg _ _)
    show Eqv (ofZ (chi5v (((1 + 1) * k + 1 + 1) % (4 + 1))) * qt x ((1 + 1) * k + 1))
      (-(ofZ (chi5v ((k + 1) % (4 + 1))) * qt (x + R.lnat 3) k))
    rw [show ((1 + 1) * k + 1 + 1) % (4 + 1) = (2 * ((k + 1) % 5)) % 5 by omega,
      chi5_dbl _ (Nat.mod_lt _ (by decide))]
    exact eqv_trans (mul_respects (eqv_refl _) (qt_dbl x k)) (negZ8_alg _ _)

theorem chi20_oddw (k : Nat) :
    chi20v (((1 + 1) * k + 0 + 1) % (19 + 1)) = bsgn (k : Int) * w5c (2 * (k : Int) + 1) := by
  unfold chi20v w5c res5
  rw [show ((1 + 1) * k + 0 + 1) % (19 + 1) % 4 = ((1 + 1) * k + 0 + 1) % (3 + 1) by omega,
    show ((1 + 1) * k + 0 + 1) % (19 + 1) % 5 = ((2 * (k : Int) + 1) % 5).toNat by omega, chi4_odd]

theorem chi20_evenw (k : Nat) : chi20v (((1 + 1) * k + 1 + 1) % (19 + 1)) = 0 := by
  unfold chi20v
  rw [show ((1 + 1) * k + 1 + 1) % (19 + 1) % 4 = ((1 + 1) * k + 1 + 1) % (3 + 1) by omega, chi4_even]
  exact Int.zero_mul _

theorem psi20_odd_term (t : R) (c : Nat) (k : Nat) :
    Eqv (ofZ (vN 19 chi20v ((1 + 1) * k + 0 + 1)) * qto (t + R.lnat c) ((1 + 1) * k + 0))
      (ofZ (w5c (2 * (k : Int) + 1)) * (ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
        gq (R.exp t) (((c + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1))))) := by
  refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects ?_ ?_) (mul_assoc _ _ _))
  · refine eqv_trans (mul_respects (eqv_refl _) (show Eqv (ofR (R.ofQ (mq ((1 + 1) * k + 0 + 1))))
      (ofZ (((1 + 1) * k + 0 + 1 : Nat) : Int)) from eqv_refl _)) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    refine eqv_trans ?_ (ofZ_mul _ _)
    show Eqv (ofZ (chi20v (((1 + 1) * k + 0 + 1) % (19 + 1)) * (((1 + 1) * k + 0 + 1 : Nat) : Int))) _
    rw [chi20_oddw]; push_cast
    rw [show bsgn (k : Int) * w5c (2 * (k : Int) + 1) * (2 * (k : Int) + 0 + 1) =
      w5c (2 * (k : Int) + 1) * (bsgn (k : Int) * (2 * (k : Int) + 1)) by iring]
    exact eqv_refl _
  · exact eqv_trans (qt_scale t c _) (eqv_symm (gq_pts _ (c + 1) _ (by push_cast; iring)))

theorem psi20_even_term (x : R) (k : Nat) :
    Eqv (ofZ (vN 19 chi20v ((1 + 1) * k + 1 + 1)) * qto x ((1 + 1) * k + 1)) (ofR (R.ofQ 0)) := by
  show Eqv (ofZ (chi20v (((1 + 1) * k + 1 + 1) % (19 + 1))) * qto x ((1 + 1) * k + 1)) _
  rw [chi20_evenw]; exact ofZ_zero_mul _

/-- `Ψ₂₀` at `t + log(c+1)` as a one-sided lattice series. -/
theorem psi20_lat (t : R) (c : Nat) {K j : Nat}
    (h : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * (ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
      gq (R.exp t) (((c + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1))))) K j) :
    Eqv (psiC20 (t + R.lnat c)) (dLim _ h) := by
  unfold psiC20 PsiO
  refine eqv_trans (dLim_regroup _ 1) (eqv_trans (esum2 _) ?_)
  refine eqv_trans (add_respects (dLim_congr _ h (psi20_odd_term t c)) (dLim_zero' _ (psi20_even_term _))) ?_
  exact eqv_symm (add_zero' _)

section Ser

variable (t : R)

theorem serGc {K j : Nat} (h : BZD (latGw w5c (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * (psiX5 t + psiX5 (t + R.lnat 3))) := by
  have hD : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * qt t ((1 + 1) * k + 0)) _ _ :=
    dbound_of_eqv (fun m => h (m : Int)) fun m => eqv_symm (mul_respects (eqv_refl _) (latG_qt t m))
  exact eqv_trans (fold_Gw w5c w5c_neg h) (mul_respects (eqv_refl _) (eqv_trans
    (dLim_congr _ hD fun m => mul_respects (eqv_refl _) (latG_qt t m)) (oxL t hD)))

theorem psi20_zero (t : R) : Eqv (psiC20 t) (psiC20 (t + R.lnat 0)) :=
  psiC20_respects (R.eqv_trans (RE.eqv [t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)
    (R.add_respects (R.eqv_refl _) (R.eqv_symm R.lnat_zero)))

theorem serHc {K j : Nat} (h : BZD (latHw w5c (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * psiC20 t) := by
  have hD : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * (ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
      gq (R.exp t) (((0 + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1))))) _ _ :=
    dbound_of_eqv (fun m => h (m : Int)) fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (gq_congr _ (by push_cast; iring)))
  exact eqv_trans (fold_Hw w5c w5c_neg h) (mul_respects (eqv_refl _) (eqv_trans
    (dLim_congr _ hD fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring))))
    (eqv_symm (eqv_trans (psi20_zero t) (psi20_lat t 0 hD)))))

theorem serSc {K j : Nat} (h : BZD (latSw w5c (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * psiC20 (t + R.lnat 1)) := by
  have hD : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * (ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
      gq (R.exp t) (((1 + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1))))) _ _ :=
    dbound_of_eqv (fun m => h (m : Int)) fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (gq_congr _ (by push_cast; iring)))
  exact eqv_trans (fold_Sw w5c w5c_neg h) (mul_respects (eqv_refl _) (eqv_trans
    (dLim_congr _ hD fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_congr _ (by push_cast; iring))))
    (eqv_symm (psi20_lat t 1 hD))))

theorem l7_3 (t : R) : R.Eqv (t + R.lnat 7 + R.lnat 3) (t + R.lnat 31) :=
  R.eqv_trans (RE.eqv [t, R.lnat 7, R.lnat 3] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring) (R.add_respects (R.eqv_refl _) (lnat_add 7 3))

theorem ac8_alg (D O P : Cx) (h : Eqv D (-O + -P)) :
    Eqv (ofZ (w5c ((0 : Nat) : Int)) * latA (R.exp t) ((0 : Nat) : Int) + ofR (R.ofQ 2) * D)
      (ofR (R.ofQ 2) * -(O + P)) := by
  refine eqv_trans (add_respects (ofZ_zero_mul _) (mul_respects (eqv_refl _) h)) ?_
  exact CE.eqv [O, P] (e1 := .add (.const 0) (.mul (.const 2) (.add (.neg (.var 0)) (.neg (.var 1)))))
    (e2 := .mul (.const 2) (.neg (.add (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- **`θ^χ_A(8y) = Σ_n χ₅(n)(−1)^n q^{8n²} = −2(Ψ_χ(8y) + Ψ_χ(32y) + Ψ_χ(32y))`**. -/
theorem serAc {K j : Nat} (h : BZD (latAw w5c (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * -((psiX5 (t + R.lnat 7) + psiX5 (t + R.lnat 31)) + psiX5 (t + R.lnat 31))) := by
  have h1 : DBound (fun m : Nat => latAw w5c (R.exp t) ((m + 1 : Nat) : Int)) _ 0 :=
    dbound_ofZ_mul (z := fun m : Nat => w5c ((m + 1 : Nat) : Int)) (fun m => w5c_bd _) (zd_latA1 (mel_hy t))
  refine eqv_trans (fold_Aw w5c w5c_neg h h1) (ac8_alg t _ _ _ ?_)
  have hD : DBound (fun k : Nat => ofZ (w5c (2 * (k : Int) + 1)) * qt (t + R.lnat 7) ((1 + 1) * k + 0)) _ _ :=
    dbound_ofZ_mul (z := fun k : Nat => w5c (2 * (k : Int) + 1)) (fun m => w5c_bd _)
      (dbound_res (qt_dbound (R.abs_le_bound1 (t + R.lnat 7))) 1 0)
  have hE : DBound (fun k : Nat => ofZ (vN 4 chi5v (k + 1)) * qt (t + R.lnat 31) k) _ _ :=
    dbound_ofZ_mul (z := fun i => vN 4 chi5v (i + 1)) (fun i => vN_bd' 4 chi5v chi5_bd (i + 1))
      (qt_dbound (R.abs_le_bound1 (t + R.lnat 31)))
  refine eqv_trans (dLim_regroup _ 1) (eqv_trans (esum2 _) (add_respects ?_ ?_))
  · refine eqv_trans (dLim_congr _ (DBound_neg hD) fun k => ?_) (eqv_trans (dLim_neg hD _)
      (neg_respects (eqv_trans (oxL _ hD) (add_respects (eqv_refl _) (psiX5_respects (l7_3 t))))))
    show Eqv (ofZ (w5c (((1 + 1) * k + 0 + 1 : Nat) : Int)) * (ofZ (bsgn (((1 + 1) * k + 0 + 1 : Nat) : Int)) *
      gq (R.exp t) (8 * ((((1 + 1) * k + 0 + 1 : Nat) : Int) * (((1 + 1) * k + 0 + 1 : Nat) : Int))))) _
    rw [show (((1 + 1) * k + 0 + 1 : Nat) : Int) = 2 * (k : Int) + 1 by push_cast; iring,
      show bsgn (2 * (k : Int) + 1) = -1 by simp only [bsgn]; omega]
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (negZ8_alg _ _) (neg_respects (oz1 _))))
      (eqv_trans (CE.eqv [ofZ (w5c (2 * (k : Int) + 1)), gq (R.exp t) (8 * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)))]
        (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering)
        (fun v => by cering)) (neg_respects (mul_respects (eqv_refl _) ?_)))
    exact eqv_trans (gq_pts _ 8 ((1 + 1) * k + 0) (by push_cast; iring)) (eqv_symm (qt_scale t 7 _))
  · refine eqv_trans (dLim_congr _ (DBound_neg hE) fun k => ?_) (dLim_neg hE _)
    show Eqv (ofZ (w5c (((1 + 1) * k + 1 + 1 : Nat) : Int)) * (ofZ (bsgn (((1 + 1) * k + 1 + 1 : Nat) : Int)) *
      gq (R.exp t) (8 * ((((1 + 1) * k + 1 + 1 : Nat) : Int) * (((1 + 1) * k + 1 + 1 : Nat) : Int)))))
      (-(ofZ (chi5v ((k + 1) % (4 + 1))) * qt (t + R.lnat 31) k))
    rw [show w5c (((1 + 1) * k + 1 + 1 : Nat) : Int) = -chi5v ((k + 1) % (4 + 1)) by
        unfold w5c res5
        rw [show ((((1 + 1) * k + 1 + 1 : Nat) : Int) % 5).toNat = (2 * ((k + 1) % 5)) % 5 by omega]
        exact chi5_dbl _ (Nat.mod_lt _ (by decide)),
      show bsgn (((1 + 1) * k + 1 + 1 : Nat) : Int) = 1 by simp only [bsgn]; push_cast; omega]
    refine eqv_trans (negZ8_alg _ _) (neg_respects (mul_respects (eqv_refl _) (eqv_trans (oz1 _) ?_)))
    exact eqv_trans (gq_pts _ 32 k (by push_cast; iring)) (eqv_symm (qt_scale t 31 k))

end Ser

end Cx

end TDLean.Constructive
