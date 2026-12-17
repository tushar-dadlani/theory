/-
  TDLean.Constructive.CxHardyGrid -- **G7j (Hardy): the grid search**.

  For `f : ℝ → ℝ` with a local modulus around the grid points `gᵢ = lo + i/(w+1)`, a decidable search on rational
  approximations of `f(gᵢ)` returns either a grid point with `f(gᵢ) ≤ 0` or the bound `f ≥ −4/(k+1)` on all of
  `[lo, g_G]` (`Cx.grid_dec`); the covering uses the constructive dichotomy `x ≤ a + 2/(k+1) ∨ a ≤ x` (`R.dichQ`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyCore
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lo_of_abs' {a b : R} {e : Q} (h : R.Le (R.abs (a + -b)) (R.ofQ e)) : R.Le (b + -R.ofQ e) a :=
  R.le_trans (R.add_le_add (R.le_refl b) (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' _)
    (R.le_of_eqv (R.abs_neg_eqv _))) h))) (R.le_of_eqv (RE.eqv [a, b] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
      (e2 := .var 0) fun v => by qring))

/-- **The dichotomy**: `x ≤ a + 2/(k+1)` or `a ≤ x`, decided on `x.seq k`. -/
theorem R.dichQ (x : R) (a : Q) (k : Nat) : R.Le x (R.ofQ (a + invSucc k + invSucc k)) ∨ R.Le (R.ofQ a) x := by
  have A := R.abs_sub_seq x k
  by_cases hq : Q.Le (x.seq k) (a + invSucc k)
  · refine Or.inl (R.le_trans (aux_le (lo_of_abs A)) (R.le_trans (R.add_le_add (R.ofQ_le hq) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (a + invSucc k)) (.const (invSucc k))) (e2 := .const (a + invSucc k + invSucc k))
      fun v => Q.eqv_refl _
  · have hlt : Q.Le (a + invSucc k) (x.seq k) := Q.le_of_lt (Q.lt_of_not_le hq)
    refine Or.inr (R.le_trans ?_ (hi_of_abs A))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.ofQ_le hlt) (R.le_refl (-R.ofQ (invSucc k))))
    exact RE.eqv [] (e1 := .const a) (e2 := .add (.const (a + invSucc k)) (.neg (.const (invSucc k)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- The grid point `lo + i/(w+1)`. -/
abbrev gHp (lo : Q) (w i : Nat) : Q := lo + mq i * invSucc w

theorem gp_succ (lo : Q) (w i : Nat) : Q.Eqv (gHp lo w i + -invSucc w) (gHp lo w (i + 1) + -(invSucc w + invSucc w)) := by
  unfold Q.Eqv gHp mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem gp_back (lo : Q) (w i : Nat) :
    Q.Eqv (gHp lo w i + -invSucc w + invSucc (2 * w + 1) + invSucc (2 * w + 1)) (gHp lo w i) := by
  unfold Q.Eqv gHp mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem gp_zero_eqv (lo : Q) (w : Nat) : Q.Eqv (gHp lo w 0) lo := by
  unfold Q.Eqv gHp mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem q_sub_le {x y : Q} (hy : Q.Le 0 y) : Q.Le (x + -y) x :=
  Q.le_trans (Q.le_add_of_nonneg_right hy) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))

theorem two_inv_nonneg (w : Nat) : Q.Le 0 (invSucc w + invSucc w) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem gp_zero (lo : Q) (w : Nat) : Q.Le (gHp lo w 0 + -(invSucc w + invSucc w)) lo ∧ Q.Le lo (gHp lo w 0) :=
  ⟨Q.le_trans (q_sub_le (two_inv_nonneg w)) (Q.le_of_eqv (gp_zero_eqv lo w)), Q.le_of_eqv (Q.eqv_symm (gp_zero_eqv lo w))⟩

/-- **Covering by the grid**: a lower bound on each cell `[gᵢ − 2/(w+1), gᵢ]` holds on `[lo, g_m]`. -/
theorem grid_cover (f : R → R) {lo : Q} {w Gm : Nat} {B : R}
    (hloc : ∀ i, i ≤ Gm → ∀ τ, R.Le (R.ofQ (gHp lo w i + -(invSucc w + invSucc w))) τ → R.Le τ (R.ofQ (gHp lo w i)) → R.Le B (f τ)) :
    ∀ m, m ≤ Gm → ∀ τ, R.Le (R.ofQ lo) τ → R.Le τ (R.ofQ (gHp lo w m)) → R.Le B (f τ)
  | 0, _, τ, a, b => hloc 0 (Nat.zero_le _) τ (R.le_trans (R.ofQ_le (gp_zero lo w).1) a) b
  | m + 1, hm, τ, a, b => by
    rcases R.dichQ τ (gHp lo w m + -invSucc w) (2 * w + 1) with h | h
    · exact grid_cover f hloc m (by omega) τ a (R.le_trans h (R.ofQ_le (Q.le_of_eqv (gp_back lo w m))))
    · exact hloc (m + 1) hm τ (R.le_trans (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (gp_succ lo w m)))) h) b

/-- Is some `r i`, `i ≤ n`, at most `th`? -/
def anyLE (r : Nat → Q) (th : Q) : Nat → Bool
  | 0 => decide (Q.Le (r 0) th)
  | n + 1 => anyLE r th n || decide (Q.Le (r (n + 1)) th)

theorem anyLE_true (r : Nat → Q) (th : Q) : ∀ n, anyLE r th n = true → ∃ i, i ≤ n ∧ Q.Le (r i) th
  | 0, h => ⟨0, Nat.le_refl _, of_decide_eq_true h⟩
  | n + 1, h => by
    unfold anyLE at h
    cases h1 : anyLE r th n with
    | true => obtain ⟨i, hi, hl⟩ := anyLE_true r th n h1; exact ⟨i, by omega, hl⟩
    | false => rw [h1, Bool.false_or] at h; exact ⟨n + 1, Nat.le_refl _, of_decide_eq_true h⟩

theorem anyLE_false (r : Nat → Q) (th : Q) : ∀ n, anyLE r th n = false → ∀ i, i ≤ n → ¬ Q.Le (r i) th
  | 0, h, i, hi => by
    have : i = 0 := by omega
    subst this; exact of_decide_eq_false h
  | n + 1, h, i, hi => by
    unfold anyLE at h
    rw [Bool.or_eq_false_iff] at h
    by_cases e : i = n + 1
    · subst e; exact of_decide_eq_false h.2
    · exact anyLE_false r th n h.1 i (by omega)

/-- **The grid search**: either `f(gᵢ) ≤ 0` at a grid point, or `f ≥ −4/(k+1)` on `[lo, g_G]`. -/
theorem grid_dec (f : R → R) {lo : Q} {w Gm k : Nat}
    (hloc : ∀ i, i ≤ Gm → ∀ τ, R.Le (R.ofQ (gHp lo w i + -(invSucc w + invSucc w))) τ → R.Le τ (R.ofQ (gHp lo w i)) →
      R.Le (R.abs (f τ + -f (R.ofQ (gHp lo w i)))) (R.ofQ (invSucc k))) :
    (∃ i, i ≤ Gm ∧ R.Le (f (R.ofQ (gHp lo w i))) (R.ofQ 0)) ∨
      (∀ τ, R.Le (R.ofQ lo) τ → R.Le τ (R.ofQ (gHp lo w Gm)) → R.Le (-R.ofQ (mq 4 * invSucc k)) (f τ)) := by
  let r : Nat → Q := fun i => (f (R.ofQ (gHp lo w i))).seq k
  let th : Q := -(invSucc k + invSucc k)
  cases h : anyLE r th Gm with
  | true =>
    obtain ⟨i, hi, hl⟩ := anyLE_true r th Gm h
    refine Or.inl ⟨i, hi, R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq (f (R.ofQ (gHp lo w i))) k)))
      (R.le_trans (R.add_le_add (R.ofQ_le hl) (R.le_refl _)) (R.le_of_eqv_of_le ?_ (R.ofQ_le (show Q.Le (-invSucc k) 0 by
        unfold Q.Le invSucc; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl];
        push_cast; omega))))⟩
    exact RE.eqv [] (e1 := .add (.const (-(invSucc k + invSucc k))) (.const (invSucc k))) (e2 := .const (-invSucc k))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  | false =>
    refine Or.inr (fun τ a b => grid_cover f (B := -R.ofQ (mq 4 * invSucc k)) (fun i hi τ' a' b' => ?_) Gm (Nat.le_refl _) τ a b)
    have nl := anyLE_false r th Gm h i hi
    have hlt : Q.Le th (r i) := Q.le_of_lt (Q.lt_of_not_le nl)
    have g1 := hi_of_abs (R.abs_sub_seq (f (R.ofQ (gHp lo w i))) k)
    have g2 := lo_of_abs' (hloc i hi τ' a' b')
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.le_trans (R.add_le_add (R.ofQ_le hlt) (R.le_refl _)) g1) (R.le_refl _)) g2)
    exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 4 * invSucc k)))
      (e2 := .add (.add (.const (-(invSucc k + invSucc k))) (.neg (.const (invSucc k)))) (.neg (.const (invSucc k))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
                  push_cast; iring)

theorem gp_mono (lo : Q) (w : Nat) {i j : Nat} (h : i ≤ j) : Q.Le (gHp lo w i) (gHp lo w j) := by
  have e : ∀ m : Nat, Q.Eqv (gHp lo w m) (lo + mq m * invSucc w) := fun m => Q.eqv_refl _
  have mij : Q.Le (mq i) (mq j) := by
    unfold Q.Le mq ofInt; simp only []; have := Int.ofNat_le.mpr h; push_cast at this ⊢; omega
  have d : Q.Le (mq i * invSucc w) (mq j * invSucc w) :=
    R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le mij)
      (R.ofQ_le (invSucc_nonneg w))) (R.le_of_eqv (ofQ_mulE _ _))))
  exact R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_add _ _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le d))
    (R.le_of_eqv (R.eqv_symm (qofQ_add _ _)))))

theorem two_inv_half (X : Nat) : Q.Eqv (invSucc (2 * X + 1) + invSucc (2 * X + 1)) (invSucc X) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- **The grid search for `σΞ`** on `[lo, g_G] ⊆ [−T_b, T_b]`, mesh from the modulus of `Ξ`. -/
theorem grid_xi {σ : Q} (hσ : Q.Le (Q.abs σ) 1) {lo : Q} {Gm k Tb : Nat}
    (hlo : Q.Le (-(mq Tb)) (lo + -(invSucc (2 * xiω Tb k + 1) + invSucc (2 * xiω Tb k + 1))))
    (hhi : Q.Le (gHp lo (2 * xiω Tb k + 1) Gm) (mq Tb)) :
    (∃ i, i ≤ Gm ∧ R.Le (R.ofQ σ * RXi (R.ofQ (gHp lo (2 * xiω Tb k + 1) i))) (R.ofQ 0)) ∨
      (∀ τ, R.Le (R.ofQ lo) τ → R.Le τ (R.ofQ (gHp lo (2 * xiω Tb k + 1) Gm)) →
        R.Le (-R.ofQ (mq 4 * invSucc k)) (R.ofQ σ * RXi τ)) := by
  refine grid_dec (fun τ => R.ofQ σ * RXi τ) fun i hi τ a b => ?_
  have s2 := two_inv_half (xiω Tb k)
  have g0 : Q.Le lo (gHp lo (2 * xiω Tb k + 1) i) := Q.le_trans (gp_zero lo _).2 (gp_mono lo _ (Nat.zero_le i))
  have gG : Q.Le (gHp lo (2 * xiω Tb k + 1) i) (mq Tb) := Q.le_trans (gp_mono lo _ hi) hhi
  have lo2 : Q.Le (-(mq Tb)) (gHp lo (2 * xiω Tb k + 1) i + -(invSucc (2 * xiω Tb k + 1) + invSucc (2 * xiω Tb k + 1))) :=
    Q.le_trans hlo (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_add _ _)) (R.le_trans (R.add_le_add (R.ofQ_le g0) (R.le_refl _))
      (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))))))
  have hτ : R.Le (R.abs τ) (R.ofQ (mq Tb)) := R.abs_le_of_both (R.le_trans b (R.ofQ_le gG))
    (neg_ofQ_le (R.le_trans (R.ofQ_le lo2) a))
  have hg : R.Le (R.abs (R.ofQ (gHp lo (2 * xiω Tb k + 1) i))) (R.ofQ (mq Tb)) := R.abs_le_of_both (R.ofQ_le gG)
    (neg_ofQ_le (R.ofQ_le (Q.le_trans lo2 (q_sub_le (two_inv_nonneg _)))))
  have hd : R.Le (R.abs (τ + -R.ofQ (gHp lo (2 * xiω Tb k + 1) i))) (R.ofQ (invSucc (xiω Tb k))) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add b (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (gHp lo (2 * xiω Tb k + 1) i)) (.neg (.const (gHp lo (2 * xiω Tb k + 1) i)))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; exact Q.add_neg_self _)) (R.ofQ_le (invSucc_nonneg _)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [τ] (e1 := .neg (.add (.var 0) (.neg (.const (gHp lo (2 * xiω Tb k + 1) i)))))
      (e2 := .add (.const (gHp lo (2 * xiω Tb k + 1) i)) (.neg (.var 0))) fun v => by qring)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg a)) (R.le_of_eqv ?_))
    exact R.eqv_trans (RE.eqv [] (e1 := .add (.const (gHp lo (2 * xiω Tb k + 1) i))
      (.neg (.const (gHp lo (2 * xiω Tb k + 1) i + -(invSucc (2 * xiω Tb k + 1) + invSucc (2 * xiω Tb k + 1))))))
      (e2 := .const (invSucc (2 * xiω Tb k + 1) + invSucc (2 * xiω Tb k + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (R.ofQ_eqv s2)
  have u := RXi_uc k hτ hg hd
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ σ, RXi τ, RXi (R.ofQ (gHp lo (2 * xiω Tb k + 1) i))]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    fun v => by qring))) (abs_sig_le hσ u)

end Cx

end TDLean.Constructive
