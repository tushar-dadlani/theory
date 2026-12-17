/-
  TDLean.Constructive.CxIntegral -- integrals of complex-valued functions over `[0, 1]`.

  * Integrals are linear (`R.IsIntegralOn_add`, `_neg`, `_smul`, `_congr`), at the level of
    `R.IsIntegralOn` (Riemann sums with a modulus), so values are compared by uniqueness.
  * **`Cx.int01 g = ∫₀¹ g`** for `g : R → Cx` uniformly continuous on `[−1, 1]` with its modulus
    as data (`Cx.UC01`): the real and imaginary parts are `R.integral`s.
  * `Cx.int01_congr`, `Cx.int01_add`, `Cx.int01_neg`, **`Cx.int01_cmul`** (complex constants),
    **`Cx.int01_bound`** (`‖∫ g‖ ≤ 2B` for `‖g‖ ≤ B`), and **the fundamental theorem of calculus**
    `∫₀¹ G' = G(1) − G(0)` (`Cx.int01_ftc`) for a derivative along the reals (`Cx.HasDerivR`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiPole
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Linearity of integrals -/

theorem R.sumR_add (g g' : Nat → R) : ∀ n,
    R.Eqv (R.sumR (fun i => g i + g' i) n) (R.sumR g n + R.sumR g' n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_add g g' n) (R.eqv_refl _)) (R.r4 _ _ _ _)

theorem R.sumR_neg (g : Nat → R) : ∀ n, R.Eqv (R.sumR (fun i => -g i) n) (-R.sumR g n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_neg g n) (R.eqv_refl _))
      (RE.eqv [R.sumR g n, g (n + 1)] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qring)

theorem R.sumR_smul (c : R) (g : Nat → R) : ∀ n,
    R.Eqv (R.sumR (fun i => c * g i) n) (c * R.sumR g n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_smul c g n) (R.eqv_refl _))
      (RE.eqv [c, R.sumR g n, g (n + 1)]
        (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qring)

theorem R.r4' (A B C D : R) : R.Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  RE.eqv [A, B, C, D] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring

theorem R.IsIntegralOn_congr {f g : R → R} {a b : Q} {I : R} {δ : Nat → Nat}
    (h : ∀ x, R.Eqv (f x) (g x)) (hI : R.IsIntegralOn f a b I δ) : R.IsIntegralOn g a b I δ :=
  fun k N hm => by
    have hRS : R.Eqv (R.RS f a b N) (R.RS g a b N) :=
      R.sumR_congr (g := fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
        (g' := fun i => g (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
        fun i _ => R.mul_respects (h _) (R.eqv_refl _)
    have e := hI k N hm
    generalize R.RS f a b N = A at hRS e
    generalize R.RS g a b N = B at hRS ⊢
    exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.eqv_symm hRS)))) e

theorem R.IsIntegralOn_add {f g : R → R} {a b : Q} {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn f a b I δ1) (h2 : R.IsIntegralOn g a b J δ2) :
    R.IsIntegralOn (fun x => f x + g x) a b (I + J)
      (fun k => δ1 (2 * k + 1) + δ2 (2 * k + 1)) := by
  intro k N hm
  have e1 := h1 (2 * k + 1) N (Q.le_trans hm (invSucc_anti (Nat.le_add_right _ _)))
  have e2 := h2 (2 * k + 1) N (Q.le_trans hm (invSucc_anti (Nat.le_add_left _ _)))
  have hRS : R.Eqv (R.RS (fun x => f x + g x) a b N) (R.RS f a b N + R.RS g a b N) :=
    R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [f (R.ofQ (R.pt a b N i)), g (R.ofQ (R.pt a b N i)),
      R.ofQ (R.step a b N)] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by qring)
      (R.sumR_add _ _ N)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects hRS)) (R.r4' _ _ _ _))) (R.le_trans (R.abs_add_le _ _) (R.le_trans
      (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv (half_err k _))))))

theorem R.IsIntegralOn_neg {f : R → R} {a b : Q} {I : R} {δ : Nat → Nat}
    (h : R.IsIntegralOn f a b I δ) : R.IsIntegralOn (fun x => -f x) a b (-I) δ := by
  intro k N hm
  have hRS : R.Eqv (R.RS (fun x => -f x) a b N) (-R.RS f a b N) :=
    R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [f (R.ofQ (R.pt a b N i)), R.ofQ (R.step a b N)]
      (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        qring) (R.sumR_neg _ N)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hRS)))
    (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [I, R.RS f a b N]
      (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _))
      (h k N hm))

theorem R.IsIntegralOn_smul {f : R → R} {a b : Q} {I : R} {δ : Nat → Nat} (c : R) {C : Nat}
    (hc : R.Le (R.abs c) (R.ofQ (mq C))) (h : R.IsIntegralOn f a b I δ) :
    R.IsIntegralOn (fun x => c * f x) a b (c * I) (fun k => δ (C * (k + 1))) := by
  intro k N hm
  have e := h (C * (k + 1)) N hm
  have hRS : R.Eqv (R.RS (fun x => c * f x) a b N) (c * R.RS f a b N) :=
    R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [c, f (R.ofQ (R.pt a b N i)), R.ofQ (R.step a b N)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      fun v => by qring) (R.sumR_smul _ _ N)
  have hA := Q.abs_nonneg (b - a)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects hRS)) (RE.eqv [c, I, R.RS f a b N]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qring)))
    (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg hc (R.abs_nonneg _))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) e) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .mul (.const (mq C)) (.const (invSucc (C * (k + 1)) * Q.abs (b - a))))
        (e2 := .const (mq C * (invSucc (C * (k + 1)) * Q.abs (b - a)))) fun _ => Q.eqv_refl _)
        (R.ofQ_le ?_)))))
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.mul_assoc _ _ _))) (Q.mul_le_mul (Q.mul_nonneg
    (ofInt_nonneg _) (invSucc_nonneg _)) (ofInt_mul_invSucc_le (Nat.le_succ _)) hA (Q.le_refl _))

namespace Cx

/-! ## Complex integrals over `[0, 1]` -/

/-- **`g` is uniformly continuous on `[−1, 1]`**, with the modulus as data. -/
def UC01 (g : R → Cx) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (mq 1)) → R.Le (R.abs y) (R.ofQ (mq 1)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (norm (g x + -g y)) (R.ofQ (invSucc k))

theorem reUC {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) : R.UCOn (fun x => (g x).re) 1 ω :=
  fun k x y hx hy hxy => R.le_trans (abs_re_le (g x + -g y)) (hg k x y hx hy hxy)

theorem imUC {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) : R.UCOn (fun x => (g x).im) 1 ω :=
  fun k x y hx hy hxy => R.le_trans (abs_im_le (g x + -g y)) (hg k x y hx hy hxy)

theorem q_abs0 : Q.Le (Q.abs 0) (mq 1) := by unfold Q.Le; decide
theorem q_abs1 : Q.Le (Q.abs 1) (mq 1) := by unfold Q.Le; decide

/-- **`∫₀¹ g`.** -/
def int01 (g : R → Cx) {ω : Nat → Nat} (hg : UC01 g ω) : Cx :=
  ⟨R.integral (reUC hg) q_abs0 q_abs1, R.integral (imUC hg) q_abs0 q_abs1⟩

theorem int01_of_spec {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn (fun x => (g x).re) 0 1 I δ1)
    (h2 : R.IsIntegralOn (fun x => (g x).im) 0 1 J δ2) : Eqv (int01 g hg) ⟨I, J⟩ :=
  ⟨R.integral_unique (R.integral_spec (reUC hg) q_abs0 q_abs1) h1,
    R.integral_unique (R.integral_spec (imUC hg) q_abs0 q_abs1) h2⟩

theorem int01_congr {g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2)
    (h : ∀ x, Eqv (g1 x) (g2 x)) : Eqv (int01 g1 h1) (int01 g2 h2) :=
  eqv_symm (int01_of_spec h2 (R.IsIntegralOn_congr (fun x => (h x).1)
    (R.integral_spec (reUC h1) q_abs0 q_abs1)) (R.IsIntegralOn_congr (fun x => (h x).2)
      (R.integral_spec (imUC h1) q_abs0 q_abs1)))

theorem int01_add {g1 g2 : R → Cx} {ω1 ω2 ω : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2)
    (h : UC01 (fun x => g1 x + g2 x) ω) :
    Eqv (int01 (fun x => g1 x + g2 x) h) (int01 g1 h1 + int01 g2 h2) :=
  int01_of_spec h (R.IsIntegralOn_add (R.integral_spec (reUC h1) q_abs0 q_abs1)
    (R.integral_spec (reUC h2) q_abs0 q_abs1)) (R.IsIntegralOn_add
      (R.integral_spec (imUC h1) q_abs0 q_abs1) (R.integral_spec (imUC h2) q_abs0 q_abs1))

theorem int01_neg {g : R → Cx} {ω ω' : Nat → Nat} (hg : UC01 g ω) (h : UC01 (fun x => -g x) ω') :
    Eqv (int01 (fun x => -g x) h) (-int01 g hg) :=
  int01_of_spec h (R.IsIntegralOn_neg (R.integral_spec (reUC hg) q_abs0 q_abs1))
    (R.IsIntegralOn_neg (R.integral_spec (imUC hg) q_abs0 q_abs1))

/-- **`∫ c g = c ∫ g`** for a complex constant `c`. -/
theorem int01_cmul (c : Cx) {g : R → Cx} {ω ω' : Nat → Nat} (hg : UC01 g ω)
    (h : UC01 (fun x => c * g x) ω') : Eqv (int01 (fun x => c * g x) h) (c * int01 g hg) := by
  have hr := R.le_trans (abs_re_le c) (norm_le_cxM c)
  have hi := R.le_trans (abs_im_le c) (norm_le_cxM c)
  have sr := R.integral_spec (reUC hg) q_abs0 q_abs1
  have si := R.integral_spec (imUC hg) q_abs0 q_abs1
  exact int01_of_spec h (R.IsIntegralOn_add (R.IsIntegralOn_smul _ hr sr)
    (R.IsIntegralOn_neg (R.IsIntegralOn_smul _ hi si))) (R.IsIntegralOn_add
      (R.IsIntegralOn_smul _ hr si) (R.IsIntegralOn_smul _ hi sr))

/-- **`‖∫₀¹ g‖ ≤ 2B`** for `‖g‖ ≤ B` on `[−1, 1]`. -/
theorem int01_bound {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) {B : Nat}
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) → R.Le (norm (g y)) (R.ofQ (mq B))) :
    R.Le (norm (int01 g hg)) (R.ofQ (mq (2 * B))) := by
  have e1 := R.integral_abs_le (reUC hg) (fun y hy => R.le_trans (abs_re_le _) (hB y hy))
    q_abs0 q_abs1
  have e2 := R.integral_abs_le (imUC hg) (fun y hy => R.le_trans (abs_im_le _) (hB y hy))
    q_abs0 q_abs1
  have ha : Q.Eqv (Q.abs (1 - 0)) 1 := by unfold Q.Eqv; decide
  have hq : Q.Eqv (mq B * 1 + mq B * 1) (mq (2 * B)) := by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  exact R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
    (Q.eqv_trans (Q.add_respects (Q.mul_respects (Q.eqv_refl _) ha) (Q.mul_respects (Q.eqv_refl _)
      ha)) hq))))

/-- **A derivative along the reals** on `[−1, 1]`: `‖G(x+h) − G x − g x · h‖ ≤ |h|/(k+1)`. -/
def HasDerivR (G g : R → Cx) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (mq 1)) → R.Le (R.abs h) (R.ofQ (mq 1)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (invSucc k) * R.abs h)

/-- **The fundamental theorem of calculus**: `∫₀¹ G' = G(1) − G(0)`. -/
theorem int01_ftc {G g : R → Cx} {ω ωG : Nat → Nat} (hg : UC01 g ω) (hG : HasDerivR G g ωG)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) :
    Eqv (int01 g hg) (G (R.ofQ 1) + -G (R.ofQ 0)) := by
  have hre : R.HasDerivOnR (fun x => (G x).re) (fun x => (g x).re) 1 ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_re_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).re, (G x).re, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 4))
        (.neg (.mul (.var 3) (.const 0)))))) fun v => by qringc
  have him : R.HasDerivOnR (fun x => (G x).im) (fun x => (g x).im) 1 ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_im_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).im, (G x).im, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.const 0))
        (.mul (.var 3) (.var 4))))) fun v => by qringc
  exact ⟨R.integral_eq_of_deriv (reUC hg) hre (fun x y h => (hGe x y h).1) (Nat.le_refl _)
      q_abs0 q_abs1,
    R.integral_eq_of_deriv (imUC hg) him (fun x y h => (hGe x y h).2) (Nat.le_refl _)
      q_abs0 q_abs1⟩

end Cx

end TDLean.Constructive
