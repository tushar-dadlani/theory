/-
  TDLean.Millennium.BSDMellinCx1 -- **BSD-3: the Mellin transform of the theta series of `y² = x³ − x`, termwise**
  (choice-free continuation of `L(E, s)`, part 1).

  UNCONDITIONAL, generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd c B`), and then for the
  coefficients `aₙ` of `E = W32: y² = x³ − x` (`aN_W32_bd`: `|aₙ| ≤ 256 n`, from `aN_pow_le`):
  * `lB = log β`, `β = 2π/√32 = π 2^{−3/2}` (`lB = log π − (3/2) log 2`), with `0 ≤ lB` (`lB_nonneg`, from
    `π ≥ 3`, so `π² ≥ 8`) and `8β² = π²` (`expLB_sq`); `L_m = lB + log(m+1)` (`Lb`), `e^{L_m} = β(m+1)`;
  * the terms `thBc c w m u = c(m+1) e^{wu − β(m+1)e^u}` and their product bound on `Re w ≥ 3 + 1/(j+1)`
    (`thBc_tpb`), from `e^{σx − e^x} ≤ k! e^{(σ−k)x}` at `k = 3` (left) and `k = S + 3` (right) — the linear
    coefficient growth is absorbed by `e^{−kL_m} ≤ (m+1)^{−k}`;
  * **`mellinB`**: for `Re w ≥ 3 + 1/(j+1)`,
    `∫_ℝ Σ_{m≥1} c(m) e^{wu − βm e^u} du = β^{−w} Γ(w) Σ_{m≥1} c(m) m^{−w}` (`LB`);
  * `Phi c u = Σ_{m≥1} c(m) e^{−βm e^u}` (`Phi`), defined for every real `u`, and the split
    `Σ_m thBc c w m u = e^{wu} Phi c u` (`tsumF_splitB`);
  * for `E`: **`mellin_W32`**: `∫_ℝ e^{wu} Φ(u) du = (√32/2π)^w Γ(w) L(E, w)` with `L(E, w) = Lsharp W32 0 0`
    the tower's `L`-series (`LB_W32`), on `Re w ≥ 3 + 1/(j+1)`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin7
import TDLean.Constructive.CxOddH
import TDLean.Millennium.BSDSharp
import TDLean.Millennium.BSDGauss

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The constant `β = 2π/√32` -/

/-- `log β = log π − (3/2) log 2`, `β = 2π/√32`. -/
def lB : R := R.lpi + -(R.ofQ (mq 3 * invSucc 1) * R.lnat 1)

theorem exp3l2 : R.Eqv (R.exp (R.ofQ (mq 3) * R.lnat 1)) (R.ofQ (mq 8)) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .mul (.const (mq 3)) (.var 0))
    (e2 := .add (.var 0) (.add (.var 0) (.var 0))) fun v => by qrv)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat 1) (R.eqv_trans
    (R.exp_add _ _) (R.mul_respects (R.exp_lnat 1) (R.exp_lnat 1)))) ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (1 + 1))) (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1)))))
    (e2 := .const (mq 8)) fun v => by qrv

theorem exp2lpi : R.Eqv (R.exp (R.ofQ (mq 2) * R.lpi)) (R.pi * R.pi) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lpi] (e1 := .mul (.const (mq 2)) (.var 0))
    (e2 := .add (.var 0) (.var 0)) fun v => by qrv)) ?_
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects R.exp_lpi R.exp_lpi)

theorem three_l2_le : R.Le (R.ofQ (mq 3) * R.lnat 1) (R.ofQ (mq 2) * R.lpi) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv exp3l2) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm exp2lpi))))
  have h3 := three_le_pi
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 3)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans ?_ (rmul_le2 h3 h3 (R.le_trans h0 h3) h0)
  exact R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq 9)) (e2 := .mul (.const (mq 3)) (.const (mq 3))) fun v => by qrv))

/-- **`β ≥ 1`**, i.e. `log π ≥ (3/2) log 2`. -/
theorem lB_nonneg : R.Le (R.ofQ 0) lB := by
  have h := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.sub_nonneg three_l2_le)
  refine R.le_trans h (R.le_of_eqv ?_)
  unfold lB
  exact RE.eqv [R.lnat 1, R.lpi]
    (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq 2)) (.var 1)) (.neg (.mul (.const (mq 3)) (.var 0)))))
    (e2 := .add (.var 1) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 0)))) fun v => by qrv

/-- **`8β² = π²`**, i.e. `β = 2π/√32`. -/
theorem expLB_sq : R.Eqv (R.ofQ (mq 8) * (R.exp lB * R.exp lB)) (R.pi * R.pi) := by
  have e : R.Eqv (R.ofQ (mq 2) * R.lpi) (R.ofQ (mq 3) * R.lnat 1 + (lB + lB)) := by
    unfold lB
    exact RE.eqv [R.lnat 1, R.lpi] (e1 := .mul (.const (mq 2)) (.var 1))
      (e2 := .add (.mul (.const (mq 3)) (.var 0)) (.add (.add (.var 1) (.neg (.mul (.const (mq 3 * invSucc 1))
        (.var 0)))) (.add (.var 1) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 0)))))) fun v => by qrv
  refine R.eqv_trans ?_ exp2lpi
  refine R.eqv_symm (R.eqv_trans (R.exp_respects e) (R.eqv_trans (R.exp_add _ _) (R.mul_respects exp3l2
    (R.exp_add _ _))))

theorem lB_le : R.Le lB (R.ofQ (mq 4)) := by
  have h1 : R.Le lB R.lpi := by
    unfold lB
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le
      (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 1))) (R.lnat_nonneg 1)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.lpi] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrv
  refine R.le_trans h1 (R.le_trans (R.le_exp_self R.lpi_nonneg) (R.le_trans (R.le_of_eqv R.exp_lpi)
    (R.le_trans R.pi_le_four (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))))

/-- `L_m = log(β(m+1))`. -/
abbrev Lb (m : Nat) : R := lB + R.lnat m

theorem expLb (m : Nat) : R.Eqv (R.exp (Lb m)) (R.exp lB * R.ofQ (mq (m + 1))) :=
  R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat m))

theorem Lb_ge (m : Nat) : R.Le (R.lnat m) (Lb m) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.lnat m] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrv)) (R.add_le_add lB_nonneg (R.le_refl _))

theorem Lb_nonneg (m : Nat) : R.Le (R.ofQ 0) (Lb m) := R.le_trans (R.lnat_nonneg m) (Lb_ge m)

theorem Lb_le_pow (m : Nat) : R.Le (Lb m) (R.ofQ (mq (2 ^ (m + 4)))) := by
  refine R.le_trans (R.add_le_add lB_le (R.lnat_le_nat m)) (R.le_trans (R.le_of_eqv (mq_add 4 m))
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 ?_))))
  have := @Nat.lt_two_pow_self (m + 4)
  omega

theorem Lb_abs (m : Nat) : R.Le (R.abs (Lb m)) (R.ofQ (mq (2 ^ (m + 4)))) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (Lb_nonneg m)) (Lb_le_pow m)

/-! ## The real estimates -/

/-- `e^{σu − e^{L_m}e^u} ≤ k! e^{(σ−k)u − kL_m}`. -/
theorem thB_exp (k : Nat) (σ u : R) (m : Nat) :
    R.Le (R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * u + -(R.ofQ (mq k) * Lb m))) := by
  have hx : R.Eqv (R.exp (Lb m) * R.exp u) (R.exp (u + Lb m)) :=
    R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (R.exp_add _ _))
  have e1 : R.Eqv (R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.exp (σ * (u + Lb m) + -R.exp (u + Lb m)) * R.exp (-(σ * Lb m))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hx)) ?_
    exact RE.eqv [σ, u, Lb m, R.exp (u + Lb m)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 3)))
        (.neg (.mul (.var 0) (.var 2)))) fun v => by qring
  have e2 : R.Eqv ((R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * (u + Lb m))) * R.exp (-(σ * Lb m)))
      (R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * u + -(R.ofQ (mq k) * Lb m))) :=
    R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, u, Lb m]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const (mq k)))) (.add (.var 1) (.var 2)))
          (.neg (.mul (.var 0) (.var 2))))
        (e2 := .add (.mul (.add (.var 0) (.neg (.const (mq k)))) (.var 1)) (.neg (.mul (.const (mq k)) (.var 2))))
        fun v => by qring))))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (gexp_bound σ (u + Lb m) k)
    (R.exp_nonneg _)) (R.le_of_eqv e2))

/-- **The weight is absorbed**: `(m+1) e^{−(k+3)L_m} ≤ (m+1)^{−2}`. -/
theorem coef_abs (k m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m))) (r2 m) := by
  have hL := Lb_ge m
  have hL0 := Lb_nonneg m
  have h1 : R.Le (R.lnat m + -(R.ofQ (mq (k + 3)) * Lb m)) (-(R.ofQ (mq 2) * R.lnat m)) := by
    refine R.le_trans (R.add_le_add hL (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [Lb m]
      (e1 := .add (.var 0) (.neg (.mul (.const (mq (k + 3))) (.var 0))))
      (e2 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.neg (.mul (.const (mq k)) (.var 0))))
      fun v => by qrv)) ?_)
    refine R.le_trans (R.add_le_add (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hL))
      (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hL0))) (R.le_of_eqv ?_)
    exact RE.eqv [R.lnat m] (e1 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.neg (.const 0)))
      (e2 := .neg (.mul (.const (mq 2)) (.var 0))) fun v => by qrv
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat m)) (R.eqv_refl _))
    (R.eqv_symm (R.exp_add _ _)))) (R.le_trans (R.exp_mono h1) (R.le_of_eqv (two_rpow m)))

/-- **The right estimate**: `(m+1) e^{σu − β(m+1)e^u} ≤ (S+3)! (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`, `u ≥ n`. -/
theorem thB_right {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq (fact (S + 3))) * (r2 m * r2 n)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hq : Q.Le (mq S + -mq (S + 3)) (-mq 2) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have hk : R.Le (σ + -R.ofQ (mq (S + 3))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add hσS (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.neg (.const (mq (S + 3))))) (e2 := .const (mq S + -mq (S + 3)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (RE.eqv []
        (e1 := .const (-mq 2)) (e2 := .neg (.const (mq 2))) fun _ => Q.eqv_refl _))))
  have h1 : R.Le ((σ + -R.ofQ (mq (S + 3))) * u) (-(R.ofQ (mq 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg hk hu0) (R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .mul (.neg (.const (mq 2))) (.var 0)) (e2 := .neg (.mul (.const (mq 2)) (.var 0)))
      fun v => by qring)) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.lnat_le_nat n) hu))))
  have hb := thB_exp (S + 3) σ u m
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (S + 3))) *
      R.exp ((σ + -R.ofQ (mq (S + 3))) * u + -(R.ofQ (mq (S + 3)) * Lb m))))
      (R.ofQ (mq (fact (S + 3))) * (R.exp ((σ + -R.ofQ (mq (S + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (S + 3)) * Lb m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (S + 3))), R.exp ((σ + -R.ofQ (mq (S + 3))) * u),
      R.exp (-(R.ofQ (mq (S + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) ?_))
  refine R.le_trans (rmul_le2 (R.le_trans (R.exp_mono h1) (R.le_of_eqv (two_rpow n))) (coef_abs S m)
    (R.rpow_nonneg _ _) (R.mul_nonneg hm0 (R.exp_nonneg _))) (R.le_of_eqv (R.mul_comm _ _))

/-- `Re w ≥ 3 + 1/(j+1)`. -/
abbrev SigB (j : Nat) (w : Cx) : Prop := R.Le (R.ofQ (mq 3 + invSucc j)) w.re

/-- **The left estimate**: `(m+1) e^{σu − β(m+1)e^u} ≤ 36(j+1)² (m+1)^{−2}(n+1)^{−2}` for `σ ≥ 3 + 1/(j+1)`,
  `u ≤ −n`. -/
theorem thB_left {j m n : Nat} {σ u : R} (hσ : R.Le (R.ofQ (mq 3 + invSucc j)) σ)
    (hu : R.Le u (-R.ofQ (mq n))) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq (36 * (j + 1) * (j + 1))) * (r2 m * r2 n)) := by
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv)))
  have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .neg (.const 0)) fun v => by qrv)) (R.neg_le_neg hu0)
  have hd : R.Le (R.ofQ (invSucc j)) (σ + -R.ofQ (mq (0 + 3))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
      (e2 := .add (.const (mq 3 + invSucc j)) (.neg (.const (mq (0 + 3))))) fun v => by qrv))
      (R.add_le_add hσ (R.le_refl _))
  have h3 : R.Le ((σ + -R.ofQ (mq (0 + 3))) * u) (-R.ofQ (invSucc j * mq n)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ + -R.ofQ (mq (0 + 3)), u]
      (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.const (invSucc j)) (.var 1))
        (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j)))) (.neg (.var 1)))))
      fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hu)
      (R.neg_le_neg (R.mul_nonneg (R.sub_nonneg hd) hnu))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n)))) (.neg (.const 0)))
      (e2 := .neg (.const (invSucc j * mq n))) fun v => by qrv
  have hb := thB_exp (0 + 3) σ u m
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (0 + 3))) *
      R.exp ((σ + -R.ofQ (mq (0 + 3))) * u + -(R.ofQ (mq (0 + 3)) * Lb m))))
      (R.ofQ (mq (fact (0 + 3))) * (R.exp ((σ + -R.ofQ (mq (0 + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (0 + 3)) * Lb m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (0 + 3))), R.exp ((σ + -R.ofQ (mq (0 + 3))) * u),
      R.exp (-(R.ofQ (mq (0 + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h3)
    (exp_neg_lin_le j n)) (coef_abs 0 m) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (R.mul_nonneg hm0 (R.exp_nonneg _)))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (fact (0 + 3)))) (.mul (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 1)) (.var 0)))
    (e2 := .mul (.const (mq (36 * (j + 1) * (j + 1)))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, fact]; push_cast; ring

/-- The two-sided estimate on `σ ≥ 3 + 1/(j+1)`, `σ ≤ S`, `|u| ≥ n`. -/
abbrev tbK (j S : Nat) : Nat := 36 * (j + 1) * (j + 1) + fact (S + 3)

theorem thB_real {j S m n : Nat} {σ u : R} (hσ : R.Le (R.ofQ (mq 3 + invSucc j)) σ)
    (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq (tbK j S)) * (r2 m * r2 n)) := by
  have hAB : R.Le (R.ofQ 0) (r2 m * r2 n) := R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · have hun : R.Le u (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hu (R.le_of_eqv (abs_of_nonpos' hneg))))
    exact R.le_trans (thB_left hσ hun) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (Nat.le_add_right _ _)))) hAB)
  · have hun : R.Le (R.ofQ (mq n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg hpos))
    exact R.le_trans (thB_right hσS hun) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (Nat.le_add_left _ _)))) hAB)

/-! ## The terms -/

/-- `e^{wu − β(m+1)e^u}`. -/
abbrev thB (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (Lb m) * R.exp u))

/-- `c(m+1) e^{wu − β(m+1)e^u}`. -/
abbrev thBc (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thB w m u

/-- **The coefficient bound** `|c(m+1)| ≤ B(m+1)`. -/
def CBd (c : Nat → Int) (B : Nat) : Prop := ∀ m : Nat, (c (m + 1)).natAbs ≤ B * (m + 1)

theorem norm_ofZ_le {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) :
    R.Le (norm (ofZ (c (m + 1)))) (R.ofQ (mq B) * R.ofQ (mq (m + 1))) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))) ?_
  refine R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (hc m)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .const (ofInt ((B * (m + 1) : Nat) : Int)))
    (e2 := .mul (.const (mq B)) (.const (mq (m + 1)))) fun v => by qrv

theorem thB_re (w : Cx) (m : Nat) (u : R) :
    R.Eqv (w * ofR u + -ofR (R.exp (Lb m) * R.exp u)).re (w.re * u + -(R.exp (Lb m) * R.exp u)) :=
  RE.eqv [w.re, w.im, u, R.exp (Lb m) * R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc

/-- `‖thBc‖ ≤ 2B (m+1) e^{σu − β(m+1)e^u}`. -/
theorem thBc_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBc c w m u)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (Lb m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thB w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (Lb m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thB_re w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) n2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (Lb m) * R.exp u))]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv

theorem K_alg (K L : Nat) (a b : R) :
    R.Eqv (R.ofQ (mq K) * (R.ofQ (mq L) * (a * b))) ((R.ofQ (mq (K * L)) * a) * b) :=
  RE.eqv [a, b] (e1 := .mul (.const (mq K)) (.mul (.const (mq L)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.const (mq (K * L))) (.var 0)) (.var 1)) fun v => by qrv

/-- **The product bound** on `Re w ≥ 3 + 1/(j+1)`, `‖w‖ ≤ S`. -/
theorem thBc_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) : TPB (thBc c w) (2 * B * tbK j S) 0 := fun m n u hu =>
  R.le_trans (thBc_norm hc w m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB_real hσ (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

/-- The modulus of continuity of `thB`. -/
abbrev thBω (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM w) (A + 2 ^ (m + 4)) * (cxM (exp (-(w * ofR (Lb m)))) * (k + 1) + 1)

theorem thB_eqv (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (-(w * ofR (Lb m))) * gu w (u + Lb m)) (thB w m u) :=
  eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv w (Lb m) u)) (expneg_cancel _ _)

theorem thB_locuc (w : Cx) (m : Nat) : LocUC (thB w m) (thBω w m) := by
  have h := locuc_congr (thB_eqv w m) (locuc_cmul (exp (-(w * ofR (Lb m)))) (gu_locuc w (Lb_abs m)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

abbrev thBcω (c : Nat → Int) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω w m A (cxM (ofZ (c (m + 1))) * (k + 1))

theorem thBc_locuc (c : Nat → Int) (w : Cx) (m : Nat) : LocUC (thBc c w m) (thBcω c w m) :=
  locuc_cmul (g := thB w m) (ω := thBω w m) (ofZ (c (m + 1))) (thB_locuc w m)

/-! ## The terms integrate to `Γ` -/

theorem expLb_alg (w : Cx) (m : Nat) :
    Eqv (-(w * ofR (Lb m))) (-(w * ofR lB) + -(w * ofR (R.lnat m))) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (ofR_add' _ _)))
    (CE.eqv [w, ofR lB, ofR (R.lnat m)] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2))))
      (fun v => by cering) (fun v => by cering))

/-- **The `m`-th term**: `∫_ℝ e^{wu − β(m+1)e^u} du = β^{−w} (m+1)^{−w} Γ(w)`. -/
theorem thB_LInt {S : Nat} {w : Cx} (hw0 : ZStrip 1 w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (m : Nat) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (thB w m) ω) (hD : TDecay (thB w m) K) :
    Eqv (LInt (thB w m) hU hD) ((exp (-(w * ofR lB)) * Gam 1 S w hw0 hS) * npow w m) := by
  have g := Gam_scale (J := m + 4) hw0 hS (Lb_nonneg m) (Lb_le_pow m) hU hD
  have e1 : Eqv (LInt (thB w m) hU hD) (exp (-(w * ofR (Lb m))) * Gam 1 S w hw0 hS) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) g)
  refine eqv_trans e1 (eqv_trans (mul_respects (eqv_trans (exp_respects (expLb_alg w m)) (exp_add _ _))
    (eqv_refl _)) ?_)
  unfold npow
  exact CE.eqv [exp (-(w * ofR lB)), exp (-(w * ofR (R.lnat m))), Gam 1 S w hw0 hS]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
    (fun v => by cering) (fun v => by cering)

/-! ## The Mellin transform -/

theorem zstripB {j : Nat} {w : Cx} (hσ : SigB j w) : ZStrip 1 w := by
  refine R.le_trans (R.ofQ_le ?_) hσ
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den]; push_cast; omega

/-- `(m+1) (m+1)^{−σ} ≤ (m+1)^{−2}` for `σ ≥ 3`. -/
theorem npow_abs {j : Nat} {σ : R} (hσ : R.Le (R.ofQ (mq 3 + invSucc j)) σ) (m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.rpowNeg σ m) (r2 m) := by
  have hd : R.Le (R.ofQ 0) (σ + -R.ofQ (mq 3)) :=
    R.le_trans (R.ofQ_le (invSucc_nonneg j)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
      (e2 := .add (.const (mq 3 + invSucc j)) (.neg (.const (mq 3)))) fun v => by qrv))
      (R.add_le_add hσ (R.le_refl _)))
  have h1 : R.Le (R.lnat m + -(σ * R.lnat m)) (-(R.ofQ (mq 2) * R.lnat m)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ, R.lnat m] (e1 := .add (.var 1) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .add (.neg (.mul (.const (mq 2)) (.var 1))) (.neg (.mul (.add (.var 0) (.neg (.const (mq 3))))
        (.var 1)))) fun v => by qrv)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hd (R.lnat_nonneg m))))
      (R.le_of_eqv ?_)
    exact RE.eqv [R.lnat m] (e1 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.neg (.const 0)))
      (e2 := .neg (.mul (.const (mq 2)) (.var 0))) fun v => by qrv
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat m)) (R.eqv_refl _))
    (R.eqv_symm (R.exp_add _ _)))) (R.le_trans (R.exp_mono h1) (R.le_of_eqv (two_rpow m)))

theorem npowB_dbound {c : Nat → Int} {B : Nat} (hc : CBd c B) {j : Nat} {w : Cx} (hσ : SigB j w) :
    DBound (fun m => ofZ (c (m + 1)) * npow w m) (2 * B) 0 := fun m => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) (norm_npow_le w m)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)), R.rpowNeg w.re m]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (npow_abs hσ m))

/-- **`L_c(w) = Σ_{m≥1} c(m) m^{−w}`** on `Re w ≥ 3 + 1/(j+1)`. -/
def LB (c : Nat → Int) {B : Nat} (hc : CBd c B) {j : Nat} {w : Cx} (hσ : SigB j w) : Cx :=
  dLim (fun m => ofZ (c (m + 1)) * npow w m) (npowB_dbound hc hσ)

/-- **The Mellin transform of the theta series, termwise**: for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ Σ_{m≥1} c(m) e^{wu − βm e^u} du = β^{−w} Γ(w) Σ_{m≥1} c(m) m^{−w}`. -/
theorem mellinB {c : Nat → Int} {B : Nat} (hc : CBd c B) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (tsumF (thBc c w) (thBc_tpb hc hσ hS))
        (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (tdecay_tsum (thBc_tpb hc hσ hS)))
      ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  have hP := thBc_tpb hc hσ hS
  have eT := LInt_tsum (fun m => thBc_locuc c w m) hP
  have hN := npowB_dbound hc hσ
  have term : ∀ m, Eqv (LInt (thBc c w m) (thBc_locuc c w m) (tdecay_m hP m))
      ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * (ofZ (c (m + 1)) * npow w m)) :=
    fun m => by
      have hD0 : TDecay (thB w m) (cxM (exp (-(w * ofR (Lb m)))) * gK 1 S (2 ^ (m + 4))) :=
        decay_congr (thB_eqv w m) (tdecay_cmul _ (gu_tdecay (zstripB hσ) hS (Lb_nonneg m) (Lb_le_pow m)))
      exact eqv_trans (LInt_cmul (ofZ (c (m + 1))) (thB_locuc w m) hD0 (thBc_locuc c w m) (tdecay_m hP m))
        (eqv_trans (mul_respects (eqv_refl _) (thB_LInt (zstripB hσ) hS m _ _)) (lmc_alg _ _ _))
  have hC := dLim_congr (lint_dbound (fun m => thBc_locuc c w m) hP)
    (DBound_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) hN) term
  have hM := dLim_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) hN
    (DBound_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) hN)
  exact eqv_trans eT (eqv_trans hC hM)

end TDLean.Millennium.BSD.MCx
