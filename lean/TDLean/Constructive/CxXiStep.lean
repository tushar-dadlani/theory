/-
  TDLean.Constructive.CxXiStep -- **one step of the non-vanishing chain for `ξ`**: from a point `p`
  within `1/4` of a centre `z₀` with `|ξ(p)| ≥ 1/(K+1)`, and an axis direction `e`, an explicit point
  `z₀ + kη` within `1/8` of `z₀` with `|ξ| ≥ 1/(L+1)`, `L` explicit (`Cx.xi_step`): a large Taylor
  coefficient at `z₀` (`Cx.coef_low`), isolated by an `n`-th finite difference along `e`
  (`Cx.fd_main`), and a point found by search (`Cx.fd_search`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiStepQ

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The constants of one step -/

abbrev sB (T0 : Nat) : Nat := XB (T0 + 4)
abbrev sD (T0 K : Nat) : Nat := 128 * sB T0 * (2 * K + 2)
abbrev sΘ (T0 K : Nat) : Nat := cP K (sD T0 K)
/-- The coefficient index. -/
def sN (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) : Nat := cIdx (xTc T0 z0 h0) K (sD T0 K)
abbrev sHh (T0 K n X : Nat) : Nat := 8 * (4 * sB T0) * 2 ^ n * n ^ (n + 1) * (sΘ T0 K + 1) + 8 * n + 8 + X
abbrev sH (T0 K n c0 X : Nat) : Nat := kprod (sHh T0 K n X) c0
abbrev sE (T0 K n c0 X : Nat) : Nat := 4 * 2 ^ n * (sΘ T0 K + 1) * (sH T0 K n c0 X + 1) ^ n
abbrev sr (T0 K n c0 X : Nat) : Nat := 128 * sB T0 * (sE T0 K n c0 X + 1)
abbrev sΛ (T0 K n c0 X : Nat) : Nat := 2 * 2 ^ n * (sΘ T0 K + 1) * (sH T0 K n c0 X + 1) ^ n
/-- The step `η = e/(Hh+1)`. -/
abbrev sη (T0 K n X : Nat) (e : Cx) : Cx := ofR (R.ofQ (invSucc (sHh T0 K n X))) * e

/-- The multiple `k` found. -/
def sKx (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (e : Cx) (c0 X : Nat) : Nat :=
  fdIdx (fun k => Xi (z0 + kN k * sη T0 K (sN T0 z0 h0 K) X e)) (sN T0 z0 h0 K) (sΛ T0 K (sN T0 z0 h0 K) c0 X)

/-- **The new point.** -/
def sPt (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (e : Cx) (c0 X : Nat) : Cx :=
  z0 + kN (sKx T0 z0 h0 K e c0 X) * sη T0 K (sN T0 z0 h0 K) X e

/-- **Its level.** -/
def sLev (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (c0 X : Nat) : Nat :=
  4 * sΛ T0 K (sN T0 z0 h0 K) c0 X + 3

/-! ## Small facts -/

theorem kprod_ge (a b : Nat) : a ≤ kprod a b := by unfold kprod; omega

theorem sub_kη (z0 x : Cx) : Eqv ((z0 + x) + -z0) x :=
  ⟨RE.eqv [z0.re, x.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring,
   RE.eqv [z0.im, x.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring⟩

theorem norm_kη_le {k : Nat} {η : Cx} {H : Nat} (hη : R.Le (norm η) (R.ofQ (invSucc H))) {c : Nat}
    (hk : k * (c + 1) ≤ H + 1) : R.Le (norm (kN k * η)) (R.ofQ (invSucc c)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_kN_le (Nat.le_refl k)) (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hη) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq k)) (.const (invSucc H))) (e2 := .const (mq k * invSucc H)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (frac_leN hk)))))

/-- `|η| = 1/((Hh+1)(c₀+1))` for `|e| = 1/(c₀+1)`. -/
theorem norm_sη {Hh c0 : Nat} {e : Cx} (he : R.Eqv (norm e) (R.ofQ (invSucc c0))) :
    R.Eqv (norm (ofR (R.ofQ (invSucc Hh)) * e)) (R.ofQ (invSucc (kprod Hh c0))) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) he)
    (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc Hh)) (.const (invSucc c0)))
      (e2 := .const (invSucc Hh * invSucc c0)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (inv_mul_eqv Hh c0))))

theorem sHh_ge_n (T0 K n : Nat) {c0 X : Nat} : 8 * n + 8 ≤ sH T0 K n c0 X := by
  have := kprod_ge (sHh T0 K n X) c0
  have h2 : 8 * n + 8 ≤ sHh T0 K n X :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (8 * n) _) 8) (Nat.le_add_right _ X)
  exact Nat.le_trans h2 this

theorem sHh_ge_T (T0 K n c0 X : Nat) :
    8 * (4 * XB (T0 + 4)) * 2 ^ n * n ^ (n + 1) * (sΘ T0 K + 1) ≤ sH T0 K n c0 X + 1 :=
  Nat.le_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (8 * n)) (Nat.le_add_right _ 8))
    (Nat.le_add_right _ X)) (kprod_ge (sHh T0 K n X) c0))

theorem sHh_ge_X (T0 K n X : Nat) : X ≤ sHh T0 K n X := Nat.le_add_left _ _

theorem k_mul_le {k n H c : Nat} (hk : k ≤ n) (hH : 8 * n + 8 ≤ H) (hc : c + 1 ≤ 8) : k * (c + 1) ≤ H + 1 :=
  Nat.le_trans (Nat.mul_le_mul_left k hc) (by omega)

/-! ## The step -/

/-- **One step**: `|ξ(p)| ≥ 1/(K+1)` at `‖p − z₀‖ ≤ 1/4`, `e` an axis direction with `|e| = 1/(c₀+1)`
⇒ the explicit point `sPt` is within `1/8` of `z₀` and `|ξ(sPt)| ≥ 1/(sLev + 1)`. -/
theorem xi_step (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) {K : Nat} {p : Cx}
    (hp : R.Le (norm (p + -z0)) (R.ofQ (invSucc 3))) (hK : R.Le (R.ofQ (invSucc K)) (norm (Xi p)))
    (e : Cx) (c0 X : Nat) (he : R.Eqv (norm e) (R.ofQ (invSucc c0)))
    (haxis : ∀ (z : Cx) (h : Q) (m : Nat), Q.Le 0 h →
      R.Le (norm z * R.ofQ (qpw (h * invSucc c0) m)) (norm (z * pow (ofR (R.ofQ h) * e) m))) :
    sKx T0 z0 h0 K e c0 X ≤ sD T0 K ∧ R.Le (norm (sPt T0 z0 h0 K e c0 X + -z0)) (R.ofQ (invSucc 7)) ∧
      R.Le (R.ofQ (invSucc (sLev T0 z0 h0 K c0 X))) (norm (Xi (sPt T0 z0 h0 K e c0 X))) := by
  -- the coefficient
  have hu : R.Le (norm (p + -z0)) (R.ofQ 1) := R.le_trans hp (R.ofQ_le (invSucc_le_one _))
  have hrep0 : R.Le (norm (Xi p + -esum (fun n => pow (p + -z0) n * xTc T0 z0 h0 n) (sD T0 K + 1)))
      (R.ofQ (invSucc (2 * K + 1))) :=
    R.le_trans (xi_rep T0 z0 h0 hp (sD T0 K + 1)) (R.ofQ_le (Q.le_trans (cR_le _ _)
      (frac_leN (Nat.le_add_right (sD T0 K) 2))))
  obtain ⟨hn, han⟩ := coef_low hu hK hrep0
  -- name the constants
  have hsN : sN T0 z0 h0 K = cIdx (xTc T0 z0 h0) K (sD T0 K) := rfl
  rw [← hsN] at hn han
  generalize hnn : sN T0 z0 h0 K = n at hn han
  have hHh : sHh T0 K n X ≤ sH T0 K n c0 X := kprod_ge _ _
  have hη : R.Le (norm (sη T0 K n X e)) (R.ofQ (invSucc (sH T0 K n c0 X))) := R.le_of_eqv (norm_sη he)
  have hηlo : R.Le (norm (xTc T0 z0 h0 n) * R.ofQ (qpw (invSucc (sH T0 K n c0 X)) n))
      (norm (xTc T0 z0 h0 n * pow (sη T0 K n X e) n)) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (qpw_respects
      (Q.eqv_symm (inv_mul_eqv (sHh T0 K n X) c0)) n)))) (haxis _ _ n (invSucc_nonneg _))
  -- the representation along the step
  have hrep : ∀ k, k ≤ n → R.Le (norm (Xi (z0 + kN k * sη T0 K n X e) +
      -esum (fun m => pow (kN k * sη T0 K n X e) m * xTc T0 z0 h0 m) (n + 1 + sr T0 K n c0 X)))
      (R.ofQ (invSucc (sE T0 K n c0 X))) := fun k hk => by
    have hz : R.Le (norm ((z0 + kN k * sη T0 K n X e) + -z0)) (R.ofQ (invSucc 3)) :=
      R.le_of_eqv_of_le (norm_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (sHh_ge_n T0 K n) (by decide)))
    have r := xi_rep T0 z0 h0 hz (n + 1 + sr T0 K n c0 X)
    refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects
      (esum_respects' fun m _ => mul_respects (pow_respects (eqv_symm (sub_kη z0 _)) m) (eqv_refl _))))))
      (R.le_trans r (R.ofQ_le (Q.le_trans (cR_le _ _) (frac_leN ?_))))
    show 128 * XB (T0 + 4) * (sE T0 K n c0 X + 1) ≤ n + 1 + sr T0 K n c0 X + 1
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  -- the finite difference
  have hmain := fd_main (G := fun k => Xi (z0 + kN k * sη T0 K n X e)) (a := xTc T0 z0 h0) (η := sη T0 K n X e)
    (n := n) (r := sr T0 K n c0 X) (A := 4 * XB (T0 + 4)) (Θ := sΘ T0 K) (ηn := invSucc (sH T0 K n c0 X))
    (ε := invSucc (sE T0 K n c0 X)) (invSucc_nonneg _) (xTc_bd T0 z0 h0) han hη hηlo hrep
    (frac_leN (k_mul_le (Nat.le_refl n) (sHh_ge_n T0 K n) (by decide)))
    (hT_of (sHh_ge_T T0 K n c0 X))
    (hE_of (Nat.le_succ _))
  have hS : R.Le (R.ofQ (mq (2 ^ n)) * R.ofQ (invSucc (sΛ T0 K n c0 X)))
      (norm (fdn n (fun k => Xi (z0 + kN k * sη T0 K n X e)) 0)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 ^ n))) (.const (invSucc (sΛ T0 K n c0 X))))
      (e2 := .const (mq (2 ^ n) * invSucc (sΛ T0 K n c0 X))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le (hΛ_of (Nat.le_succ _))) hmain)
  obtain ⟨hk, hval⟩ := fd_search hS
  -- the point
  have hkx : sKx T0 z0 h0 K e c0 X = fdIdx (fun k => Xi (z0 + kN k * sη T0 K n X e)) n (sΛ T0 K n c0 X) := by
    unfold sKx; rw [hnn]
  have hpt : sPt T0 z0 h0 K e c0 X = z0 + kN (fdIdx (fun k => Xi (z0 + kN k * sη T0 K n X e)) n (sΛ T0 K n c0 X)) *
      sη T0 K n X e := by unfold sPt sKx; rw [hnn]
  have hlev : sLev T0 z0 h0 K c0 X = 4 * sΛ T0 K n c0 X + 3 := by unfold sLev; rw [hnn]
  rw [hpt, hlev, hkx]
  exact ⟨Nat.le_trans hk hn, R.le_of_eqv_of_le (norm_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (sHh_ge_n T0 K n) (by decide))),
    hval⟩

end Cx

end TDLean.Constructive
