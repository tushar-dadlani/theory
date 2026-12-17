/-
  TDLean.Constructive.CxTruncBound -- **the truncated integral left of `Re s = 1`**.

  With `y = 1 − Re s ≥ 0` and `N = n + 3`:
  **`y ‖tsum s n‖ ‖N^{s−1}‖ ≤ 80 e (e + 1)`** for `y ≤ N` (`Cx.tsum_left`), from the pointwise
  bound `‖(θ(n) − u) u^{−s−1}‖ ≤ 10 u^{y−1}` and `y (j+1)^{y−1} ≤ 2((j+2)^y − (j+1)^y)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanIdent
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real powers `(j+1)^y` -/

/-- `(j+1)^y`. -/
abbrev rpw (y : R) (j : Nat) : R := R.exp (y * R.lnat j)

theorem rpw_nonneg (y : R) (j : Nat) : R.Le (R.ofQ 0) (rpw y j) := R.exp_nonneg _

/-- **`y (j+1)^{y−1} ≤ 2 ((j+2)^y − (j+1)^y)`** for `y ≥ 0`. -/
theorem rpw_gap {y : R} (hy : R.Le (R.ofQ 0) y) (j : Nat) :
    R.Le (y * R.exp ((y + -R.ofQ 1) * R.lnat j))
      (R.ofQ (mq 2) * (rpw y (j + 1) + -rpw y j)) := by
  have hg := R.lnat_gap j
  have hg0 : R.Le (R.ofQ 0) (R.lnat (j + 1) + -R.lnat j) :=
    R.le_trans (R.ofQ_le (invSucc_nonneg _)) hg
  have hyg : R.Le (R.ofQ 0) (y * (R.lnat (j + 1) + -R.lnat j)) := R.mul_nonneg hy hg0
  have hA := R.one_add_le_exp hyg
  have hP := rpw_nonneg y j
  have hyP : R.Le (R.ofQ 0) (y * rpw y j) := R.mul_nonneg hy hP
  have E1 : R.Eqv (R.exp ((y + -R.ofQ 1) * R.lnat j)) (rpw y j * R.ofQ (invSucc j)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y, R.lnat j]
      (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qringc))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat j)))
  have E2 : R.Eqv (rpw y (j + 1)) (rpw y j * R.exp (y * (R.lnat (j + 1) + -R.lnat j))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y, R.lnat j, R.lnat (j + 1)]
      (e1 := .mul (.var 0) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      fun v => by qring)) (R.exp_add _ _)
  have q2 : Q.Le (invSucc j) (mq 2 * invSucc (j + 1)) := by
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; omega
  -- `y (j+1)^y/(j+1) ≤ 2 y (j+1)^y/(j+2) ≤ 2 (j+1)^y (e^{y g} − 1)`
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl y) E1) (RE.eqv
    [y, rpw y j] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc j))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (invSucc j))) fun v => by qring)))
    (R.le_trans (R.mul_le_mul_left' hyP (R.ofQ_le q2)) ?_)
  have hm : R.Le (y * R.ofQ (invSucc (j + 1))) (y * (R.lnat (j + 1) + -R.lnat j)) :=
    R.mul_le_mul_left' hy hg
  have hx : R.Le (y * (R.lnat (j + 1) + -R.lnat j))
      (R.exp (y * (R.lnat (j + 1) + -R.lnat j)) + -R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [y * (R.lnat (j + 1) + -R.lnat j)] (e1 := .var 0)
      (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by qringc))
      (R.add_le_add hA (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [y, rpw y j]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.const (mq 2 * invSucc (j + 1))))
    (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.mul (.var 0) (.const (invSucc (j + 1))))))
    fun v => by qring)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.mul_le_mul_left' hP (R.le_trans hm hx)) (R.le_of_eqv ?_)))
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm E2) (R.eqv_refl _))
  exact RE.eqv [rpw y j, R.exp (y * (R.lnat (j + 1) + -R.lnat j))]
    (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const 1))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qringc

/-! ## Between the endpoints -/

def R.m1lt1 : R.Lt (R.ofQ (-1)) (R.ofQ 1) := ⟨1, by unfold Q.Lt; decide⟩

/-- **`e^{cℓ} ≤ e (e^{ca} + e^{cb})`** for `a ≤ ℓ ≤ b ≤ a + 1`. -/
theorem exp_between {c a b l : R} (ha : R.Le a l) (hb : R.Le l b)
    (hab : R.Le (b + -a) (R.ofQ 1)) :
    R.Le (R.exp (c * l)) (R.exp (R.ofQ 1) * (R.exp (c * a) + R.exp (c * b))) := by
  have hEa := R.exp_nonneg (c * a)
  have hEb := R.exp_nonneg (c * b)
  have he := R.exp_nonneg (R.ofQ 1)
  have key : ∀ {w : R}, R.Le (c * l) (w + R.ofQ 1) →
      R.Le (R.exp (c * l)) (R.exp (R.ofQ 1) * R.exp w) := fun {w} h =>
    R.le_trans (R.exp_mono h) (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_comm _ _)))
  have hbl : R.Le (R.ofQ 0) (b + -l) := R.sub_nonneg hb
  have hla : R.Le (R.ofQ 0) (l + -a) := R.sub_nonneg ha
  have hbl1 : R.Le (b + -l) (R.ofQ 1) := R.le_trans (R.add_le_add (R.le_refl _)
    (R.neg_le_neg ha)) hab
  have hla1 : R.Le (l + -a) (R.ofQ 1) := R.le_trans (R.add_le_add hb (R.le_refl _)) hab
  rcases R.Lt.cotrans R.m1lt1 c with h | h
  · -- `c > −1`: `cℓ = cb − c(b − ℓ) ≤ cb + 1`
    have hc : R.Le (-c) (R.ofQ 1) := R.le_trans (R.neg_le_neg (R.le_of_lt h))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-1))) (e2 := .const 1) fun v => by qr2))
    have h1 : R.Le (c * l) (c * b + R.ofQ 1) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [c, l, b] (e1 := .mul (.var 0) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 0)) (.add (.var 2) (.neg (.var 1)))))
        fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_nonneg hc hbl)
          (R.le_trans (R.le_of_eqv (RE.eqv [b + -l] (e1 := .mul (.const 1) (.var 0))
            (e2 := .var 0) fun v => by qringc)) hbl1)))
    refine R.le_trans (key h1) (R.mul_le_mul_left' he ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.exp (c * b)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qringc)) (R.add_le_add hEa (R.le_refl _))
  · -- `c < 1`: `cℓ = ca + c(ℓ − a) ≤ ca + 1`
    have h1 : R.Le (c * l) (c * a + R.ofQ 1) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [c, l, a] (e1 := .mul (.var 0) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
        fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_nonneg
          (R.le_of_lt h) hla) (R.le_trans (R.le_of_eqv (RE.eqv [l + -a]
            (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) hla1)))
    refine R.le_trans (key h1) (R.mul_le_mul_left' he ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.exp (c * a)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) hEb)

/-! ## The step integrand left of `Re s = 1` -/

/-- `y = 1 − Re s`. -/
abbrev yL (s : Cx) : R := R.ofQ 1 + -s.re

theorem uarg_lo {m : Nat} {τ : R} (h0 : R.Le (R.ofQ 0) τ) (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) :
    R.Le (R.ofQ (mq (m + 1))) (uarg m τ) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1)))
    (e2 := .add (.const (mq (m + 1))) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.le_trans h0 (R.le_of_eqv (R.eqv_symm (clamp2_eqv h2)))))

theorem uarg_hi {m : Nat} {τ : R} (h1 : R.Le τ (R.ofQ 1)) (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) :
    R.Le (uarg m τ) (R.ofQ (mq (m + 1 + 1))) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (clamp2_eqv h2)) h1))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (m + 1))) (.const 1))
      (e2 := .const (mq (m + 1 + 1))) fun v => by qr2))

theorem exp_lg {m : Nat} (hm : 2 ≤ m) (τ : R) : R.Eqv (R.exp (lg m τ)) (uarg m τ) :=
  R.eqv_trans (R.exp_log _ _) (R.clamp_eqv (uarg_ge hm τ))

/-- **`‖(θ(n) − u) u^{−s−1}‖ ≤ 10 u^{y−1}`** for `0 ≤ τ ≤ 1`. -/
theorem tint_left (s : Cx) {m : Nat} (hm : 2 ≤ m) {τ : R} (h0 : R.Le (R.ofQ 0) τ)
    (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) :
    R.Le (norm (tint s m τ)) (R.ofQ (mq 10) * R.exp ((yL s + -R.ofQ 1) * lg m τ)) := by
  have hu := uarg_lo (m := m) h0 h2
  have hu0 : R.Le (R.ofQ 0) (uarg m τ) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hc : R.Le (norm (thn m + -ofR (uarg m τ))) (R.ofQ (mq 5) * uarg m τ) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (thn_bd m)
      (R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hu0)))))
      ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (4 * (m + 1)))) (e2 := .mul (.const (mq 4)) (.const (mq (m + 1))))
      fun v => by qr2)) (R.le_refl _)) (R.le_trans (R.add_le_add (R.mul_le_mul_left'
        (R.ofQ_le (ofInt_nonneg _)) hu) (R.le_refl _)) (R.le_of_eqv (RE.eqv [uarg m τ]
          (e1 := .add (.mul (.const (mq 4)) (.var 0)) (.var 0))
          (e2 := .mul (.const (mq 5)) (.var 0)) fun v => by qr2)))
  have hp : R.Le (norm (upow (s + ofR (R.ofQ 1)) m τ))
      (R.ofQ (mq 2) * R.exp (gam (s + ofR (R.ofQ 1)) m τ).re) := norm_exp_le2 _
  have hE0 := R.exp_nonneg (gam (s + ofR (R.ofQ 1)) m τ).re
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hc hp
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hu0) (norm_nonneg _)) ?_)
  refine R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (exp_lg hm τ))) (R.eqv_refl _)) ?_)
  have ea : R.Eqv (R.exp (lg m τ) * R.exp (gam (s + ofR (R.ofQ 1)) m τ).re)
      (R.exp ((yL s + -R.ofQ 1) * lg m τ)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [s.re, s.im, lg m τ]
      (e1 := .add (.var 2) (.neg (.add (.mul (.add (.var 0) (.const 1)) (.var 2))
        (.neg (.mul (.add (.var 1) (.const 0)) (.const 0))))))
      (e2 := .mul (.add (.add (.const 1) (.neg (.var 0))) (.neg (.const 1))) (.var 2))
      fun v => by qringc))
  refine R.eqv_trans (RE.eqv [R.exp (lg m τ), R.exp (gam (s + ofR (R.ofQ 1)) m τ).re]
    (e1 := .mul (.mul (.const (mq 5)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq 10)) (.mul (.var 0) (.var 1))) fun v => by qr2)
    (R.mul_respects (R.eqv_refl _) ea)

theorem lg_le {m : Nat} (hm : 2 ≤ m) {τ : R} (h1 : R.Le τ (R.ofQ 1))
    (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) : R.Le (lg m τ) (R.lnat (m + 1)) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (exp_lg hm τ)) (R.le_trans (uarg_hi h1 h2)
    (R.le_of_eqv (R.eqv_symm (R.exp_lnat (m + 1))))))

/-- The step bound `20 e ((n+1)^{y−1} + (n+2)^{y−1})`. -/
abbrev stepB (y : R) (m : Nat) : R :=
  R.ofQ (mq 20) * (R.exp (R.ofQ 1) * (R.exp ((y + -R.ofQ 1) * R.lnat m) +
    R.exp ((y + -R.ofQ 1) * R.lnat (m + 1))))

/-- **One step left of `Re s = 1`.** -/
theorem tI_left (s : Cx) (n : Nat) : R.Le (norm (tI s n)) (stepB (yL s) (n + 2)) := by
  have hm : 2 ≤ n + 2 := by omega
  have hu := tint_ucω s hm
  have hu01 : UCI (tint01 s (n + 2)) 1 (tω s (n + 2)) := fun k x y _ _ h =>
    hu k _ _ (clamp01_abs x) (clamp01_abs y) (R.le_trans (R.abs_clampQ_sub _ _ x y) h)
  have e2 := intI_congr_on hu hu01 q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide)
    fun q h0 h1 => tint_respects s (n + 2) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1)))
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq 10) * (R.exp (R.ofQ 1) *
      (R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2)) +
        R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2 + 1))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.exp_nonneg _)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (R.exp_nonneg _) (R.exp_nonneg _))))
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) →
      R.Le (norm (tint01 s (n + 2) y)) (R.ofQ (mq 10) * (R.exp (R.ofQ 1) *
        (R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2)) +
          R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2 + 1))))) := fun y _ => by
    have c0 := R.clampQ_lo 0 1 y
    have c1 := R.clampQ_hi (show Q.Le 0 1 by unfold Q.Le; decide) y
    have c2 : R.Le (R.abs (R.clampQ 0 1 y)) (R.ofQ (mq 2)) :=
      R.le_trans (clamp01_abs y) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
    have hl := lg_ge hm c0 c2
    have hh := lg_le hm c1 c2
    have hab : R.Le (R.lnat (n + 2 + 1) + -R.lnat (n + 2)) (R.ofQ 1) :=
      R.le_trans (R.lnat_gap_up _) (R.ofQ_le (invSucc_le_one _))
    exact R.le_trans (tint_left s hm c0 c2) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (exp_between hl hh hab))
  have b2 := intI_bound_R hu01 q_abs0 q_abs1 hC0 hB
  have e3 : R.Eqv (norm (intI (tint s (n + 2)) hu q_abs0 q_abs1))
      (norm (intI (tint01 s (n + 2)) hu01 q_abs0 q_abs1)) := norm_respects e2
  unfold tI
  refine R.le_of_eqv_of_le e3 (R.le_trans b2 (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.ofQ 1) * (R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2)) +
      R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2 + 1)))]
    (e1 := .add (.mul (.mul (.const (mq 10)) (.var 0)) (.const (Q.abs (1 - 0))))
      (.mul (.mul (.const (mq 10)) (.var 0)) (.const (Q.abs (1 - 0)))))
    (e2 := .mul (.const (mq 20)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, mq, ofInt, Int.natCast_mul, show (Q.abs (1 - 0)).num = 1 from rfl,
        show (Q.abs (1 - 0)).den = 1 from rfl]; first | iring | (push_cast; iring)

/-! ## The sum -/

/-- **`y ‖tsum s n‖ ≤ 40 e ((n+4)^y + (n+3)^y)`** for `y = 1 − Re s ≥ 0`. -/
theorem tsum_yb (s : Cx) (hy : R.Le (R.ofQ 0) (yL s)) : ∀ n,
    R.Le (yL s * norm (tsum s n))
      (R.ofQ (mq 40) * (R.exp (R.ofQ 1) * (rpw (yL s) (n + 3) + rpw (yL s) (n + 2))))
  | 0 => by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (norm_zero_eqv (eqv_refl _))) (RE.eqv [yL s] (e1 := .mul (.var 0) (.const 0))
        (e2 := .const 0) fun v => by qringc))) ?_
    exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.exp_nonneg _)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (rpw_nonneg _ _) (rpw_nonneg _ _))))
  | n + 1 => by
    have ih := tsum_yb s hy n
    have hI := tI_left s n
    have g1 := rpw_gap hy (n + 2)
    have g2 := rpw_gap hy (n + 2 + 1)
    have he := R.exp_nonneg (R.ofQ 1)
    have hyI : R.Le (yL s * norm (tI s n)) (yL s * stepB (yL s) (n + 2)) :=
      R.mul_le_mul_left' hy hI
    have hS : R.Le (yL s * stepB (yL s) (n + 2)) (R.ofQ (mq 20) * (R.exp (R.ofQ 1) *
        (R.ofQ (mq 2) * (rpw (yL s) (n + 2 + 1) + -rpw (yL s) (n + 2)) +
          R.ofQ (mq 2) * (rpw (yL s) (n + 2 + 1 + 1) + -rpw (yL s) (n + 2 + 1))))) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [yL s, R.exp (R.ofQ 1),
        R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2)),
        R.exp ((yL s + -R.ofQ 1) * R.lnat (n + 2 + 1))]
        (e1 := .mul (.var 0) (.mul (.const (mq 20)) (.mul (.var 1) (.add (.var 2) (.var 3)))))
        (e2 := .mul (.const (mq 20)) (.mul (.var 1) (.add (.mul (.var 0) (.var 2))
          (.mul (.var 0) (.var 3))))) fun v => by qring)) ?_
      exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' he
        (R.add_le_add g1 g2))
    refine R.le_trans (R.mul_le_mul_left' hy (norm_add_le _ _)) (R.le_trans (R.le_of_eqv
      (RE.eqv [yL s, norm (tsum s n), norm (tI s n)] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring))
      (R.le_trans (R.add_le_add ih (R.le_trans hyI hS)) (R.le_of_eqv ?_)))
    exact RE.eqv [R.exp (R.ofQ 1), rpw (yL s) (n + 2), rpw (yL s) (n + 2 + 1),
      rpw (yL s) (n + 2 + 1 + 1)]
      (e1 := .add (.mul (.const (mq 40)) (.mul (.var 0) (.add (.var 2) (.var 1))))
        (.mul (.const (mq 20)) (.mul (.var 0) (.add (.mul (.const (mq 2)) (.add (.var 2)
          (.neg (.var 1)))) (.mul (.const (mq 2)) (.add (.var 3) (.neg (.var 2))))))))
      (e2 := .mul (.const (mq 40)) (.mul (.var 0) (.add (.var 3) (.var 2)))) fun v => by qr2

/-- **The truncated integral left of `Re s = 1`**: `y ‖tsum s n‖ ‖N^{s−1}‖ ≤ 80 e (e + 1)`
  for `0 ≤ y = 1 − Re s ≤ N = n + 3`. -/
theorem tsum_left (s : Cx) (n : Nat) (hy : R.Le (R.ofQ 0) (yL s))
    (hyN : R.Le (yL s) (R.ofQ (mq (n + 3)))) :
    R.Le (yL s * (norm (tsum s n) * norm (eN n s)))
      (R.ofQ (mq 80) * (R.exp (R.ofQ 1) * (R.exp (R.ofQ 1) + R.ofQ 1))) := by
  have hb := tsum_yb s hy n
  have he := R.exp_nonneg (R.ofQ 1)
  have hE : R.Le (norm (eN n s)) (R.ofQ (mq 2) * R.exp (-(yL s * R.lnat (n + 2)))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
      (R.exp_respects (RE.eqv [s.re, s.im, R.lnat (n + 2)]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.const 0))))
        (e2 := .neg (.mul (.add (.const 1) (.neg (.var 0))) (.var 2))) fun v => by qringc))))
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 40) * (R.exp (R.ofQ 1) *
      (rpw (yL s) (n + 3) + rpw (yL s) (n + 2)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg he (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (rpw_nonneg _ _) (rpw_nonneg _ _))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [yL s, norm (tsum s n), norm (eN n s)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    fun v => by qring)) (R.le_trans (rmul_le2 hb hE h0 (norm_nonneg _)) ?_)
  -- `(n+4)^y (n+3)^{−y} ≤ e` and `(n+3)^y (n+3)^{−y} = 1`
  have hgap := R.lnat_gap_up (n + 2)
  have hy1 : R.Le (yL s * (R.lnat (n + 2 + 1) + -R.lnat (n + 2))) (R.ofQ 1) :=
    R.le_trans (rmul_le2 hyN hgap (R.ofQ_le (ofInt_nonneg _)) (R.sub_nonneg (R.lnat_le
      (Nat.le_succ _)))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (n + 3)))
        (.const (invSucc (n + 2)))) (e2 := .const 1) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
          first | iring | (push_cast; iring)))
  have p3 : R.Le (rpw (yL s) (n + 3) * R.exp (-(yL s * R.lnat (n + 2)))) (R.exp (R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv
      [yL s, R.lnat (n + 2), R.lnat (n + 2 + 1)]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1)))) fun v => by qring))))
      (R.exp_mono hy1)
  have p2 : R.Eqv (rpw (yL s) (n + 2) * R.exp (-(yL s * R.lnat (n + 2)))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv
      [yL s * R.lnat (n + 2)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      fun v => by qringc)) R.exp_zero)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1), rpw (yL s) (n + 3),
      rpw (yL s) (n + 2), R.exp (-(yL s * R.lnat (n + 2)))]
    (e1 := .mul (.mul (.const (mq 40)) (.mul (.var 0) (.add (.var 1) (.var 2))))
      (.mul (.const (mq 2)) (.var 3)))
    (e2 := .mul (.const (mq 80)) (.mul (.var 0) (.add (.mul (.var 1) (.var 3))
      (.mul (.var 2) (.var 3))))) fun v => by qr2)) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' he
    (R.add_le_add p3 (R.le_of_eqv p2)))

end Cx

end TDLean.Constructive
