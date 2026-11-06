/-
  TDLean.PureReal.CIntegral -- **H4: integrals of complex-valued functions over `[0, 1]`, with no axioms at all**
  (the port of `TDLean.Constructive.CxIntegral`).

  * Integrals are linear (`R.IsIntegralOn_add`, `_neg`, `_smul`, `_congr`), at the level of `R.IsIntegralOn`
    (Riemann sums with a modulus), so values are compared by uniqueness.
  * **`C.int01 g = ∫₀¹ g`** for `g : R → C` uniformly continuous on `[−1, 1]` with its modulus as data (`C.UC01`,
    in the norm `n1 = |re| + |im|`): the real and imaginary parts are `R.integral`s.
  * `C.int01_congr`, `C.int01_add`, `C.int01_neg`, **`C.int01_cmul`** (complex constants), **`C.int01_bound`**
    (`n1 (∫ g) ≤ 2B` for `n1 g ≤ B`), and **the fundamental theorem of calculus** `∫₀¹ G' = G(1) − G(0)`
    (`C.int01_ftc`) for a derivative along the reals (`C.HasDerivR`).
  * The same over `[a, b] ⊂ [−M, M]` (port of `TDLean.Constructive.CxIntervalInt`): `C.UCI g M ω`,
    `C.intI g hg ha hb = ∫ₐᵇ g` with independence of the data (`C.intI_congr`), linearity, the bound
    `n1 (∫ₐᵇ g) ≤ 2c|b − a|` (`C.intI_bound`), **additivity** (`C.intI_split`) and **FTC** (`C.intI_ftc`).

  Guards: `TDLean/Audit/PureRealWave42.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.IntegralAdd
import TDLean.PureReal.CDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Linearity of integrals -/

theorem R.sumR_add (g g' : Nat → R) : ∀ n, R.Eqv (R.sumR (fun i => g i + g' i) n) (R.sumR g n + R.sumR g' n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_add g g' n) (R.eqv_refl _))
      (RE.eqv [R.sumR g n, R.sumR g' n, g (n + 1), g' (n + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by
        show Q.Eqv (v 0 + v 1 + (v 2 + v 3)) (v 0 + v 2 + (v 1 + v 3))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring)

theorem R.sumR_neg (g : Nat → R) : ∀ n, R.Eqv (R.sumR (fun i => -g i) n) (-R.sumR g n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_neg g n) (R.eqv_refl _))
      (RE.eqv [R.sumR g n, g (n + 1)] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .neg (.add (.var 0) (.var 1))) fun v => by
        show Q.Eqv (-v 0 + -v 1) (-(v 0 + v 1))
        generalize v 0 = x0; generalize v 1 = x1; pring)

theorem R.sumR_smul (c : R) (g : Nat → R) : ∀ n, R.Eqv (R.sumR (fun i => c * g i) n) (c * R.sumR g n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_smul c g n) (R.eqv_refl _))
      (RE.eqv [c, R.sumR g n, g (n + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 + v 0 * v 2) (v 0 * (v 1 + v 2))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)

theorem R.r4' (A B C D : R) : R.Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  RE.eqv [A, B, C, D] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by
    show Q.Eqv (v 0 + v 1 + -(v 2 + v 3)) (v 0 + -v 2 + (v 1 + -v 3))
    generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring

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
    exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hRS)))) e

theorem R.IsIntegralOn_add {f g : R → R} {a b : Q} {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn f a b I δ1) (h2 : R.IsIntegralOn g a b J δ2) :
    R.IsIntegralOn (fun x => f x + g x) a b (I + J) (fun k => δ1 (2 * k + 1) + δ2 (2 * k + 1)) := by
  intro k N hm
  have e1 := h1 (2 * k + 1) N (Q.le_trans hm (Q.invSucc_anti (Nat.le_add_right _ _)))
  have e2 := h2 (2 * k + 1) N (Q.le_trans hm (Q.invSucc_anti (Nat.le_add_left _ _)))
  have hRS : R.Eqv (R.RS (fun x => f x + g x) a b N) (R.RS f a b N + R.RS g a b N) :=
    R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [f (R.ofQ (R.pt a b N i)), g (R.ofQ (R.pt a b N i)),
      R.ofQ (R.step a b N)] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv ((v 0 + v 1) * v 2) (v 0 * v 2 + v 1 * v 2)
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)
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
        show Q.Eqv (-v 0 * v 1) (-(v 0 * v 1))
        generalize v 0 = x0; generalize v 1 = x1; pring) (R.sumR_neg _ N)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hRS)))
    (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [I, R.RS f a b N]
      (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (-v 0 + -(-v 1)) (-(v 0 + -v 1))
        generalize v 0 = x0; generalize v 1 = x1; pring)) (R.abs_neg_eqv _))
      (h k N hm))

theorem R.IsIntegralOn_smul {f : R → R} {a b : Q} {I : R} {δ : Nat → Nat} (c : R) {K : Nat}
    (hc : R.Le (R.abs c) (R.ofQ (qn K))) (h : R.IsIntegralOn f a b I δ) :
    R.IsIntegralOn (fun x => c * f x) a b (c * I) (fun k => δ (K * (k + 1))) := by
  intro k N hm
  have e := h (K * (k + 1)) N hm
  have hRS : R.Eqv (R.RS (fun x => c * f x) a b N) (c * R.RS f a b N) :=
    R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [c, f (R.ofQ (R.pt a b N i)), R.ofQ (R.step a b N)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2) (v 0 * (v 1 * v 2))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring) (R.sumR_smul _ _ N)
  have hA := Q.abs_nonneg (b - a)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects hRS)) (RE.eqv [c, I, R.RS f a b N]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by
        show Q.Eqv (v 0 * v 1 + -(v 0 * v 2)) (v 0 * (v 1 + -v 2))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)))
    (R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg K) hc) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg K) e)
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE (qn K) _)) (R.ofQ_le ?_))))
  generalize Q.abs (b - a) = A at hA ⊢
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn K * (invSucc (K * (k + 1)) * A)) ((qn K * invSucc (K * (k + 1))) * A) by
    generalize qn K = u; generalize invSucc (K * (k + 1)) = w; pring))
    (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg K) (Q.invSucc_nonneg _)) (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) hA (Q.le_refl _)) (Q.le_of_eqv ?_))
  generalize invSucc k = u; pring

namespace C

/-! ### Complex integrals over `[0, 1]` -/

theorem abs_re_le (z : C) : R.Le (R.abs z.re) (n1 z) :=
  R.le_of_eqv_of_le (RE.eqv [R.abs z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    show Q.Eqv (v 0) (v 0 + 0)
    generalize v 0 = x0; pring) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem abs_im_le (z : C) : R.Le (R.abs z.im) (n1 z) :=
  R.le_of_eqv_of_le (RE.eqv [R.abs z.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by
    show Q.Eqv (v 0) (0 + v 0)
    generalize v 0 = x0; pring) (R.add_le_add (R.abs_nonneg _) (R.le_refl _))

/-- **`g` is uniformly continuous on `[−1, 1]`**, with the modulus as data. -/
def UC01 (g : R → C) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (qn 1)) → R.Le (R.abs y) (R.ofQ (qn 1)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (n1 (g x + -g y)) (R.ofQ (invSucc k))

theorem reUC {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) : R.UCOn (fun x => (g x).re) 1 ω :=
  fun k x y hx hy hxy => R.le_trans (abs_re_le (g x + -g y)) (hg k x y hx hy hxy)

theorem imUC {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) : R.UCOn (fun x => (g x).im) 1 ω :=
  fun k x y hx hy hxy => R.le_trans (abs_im_le (g x + -g y)) (hg k x y hx hy hxy)

theorem q_abs0 : Q.Le (Q.abs 0) (qn 1) := by decide
theorem q_abs1 : Q.Le (Q.abs 1) (qn 1) := by decide

/-- **`∫₀¹ g`.** -/
def int01 (g : R → C) {ω : Nat → Nat} (hg : UC01 g ω) : C :=
  ⟨R.integral (reUC hg) q_abs0 q_abs1, R.integral (imUC hg) q_abs0 q_abs1⟩

theorem int01_of_spec {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn (fun x => (g x).re) 0 1 I δ1)
    (h2 : R.IsIntegralOn (fun x => (g x).im) 0 1 J δ2) : Eqv (int01 g hg) ⟨I, J⟩ :=
  ⟨R.integral_unique (R.integral_spec (reUC hg) q_abs0 q_abs1) h1,
    R.integral_unique (R.integral_spec (imUC hg) q_abs0 q_abs1) h2⟩

theorem int01_congr {g1 g2 : R → C} {ω1 ω2 : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2)
    (h : ∀ x, Eqv (g1 x) (g2 x)) : Eqv (int01 g1 h1) (int01 g2 h2) :=
  eqv_symm (int01_of_spec h2 (R.IsIntegralOn_congr (fun x => (h x).1)
    (R.integral_spec (reUC h1) q_abs0 q_abs1)) (R.IsIntegralOn_congr (fun x => (h x).2)
      (R.integral_spec (imUC h1) q_abs0 q_abs1)))

theorem int01_add {g1 g2 : R → C} {ω1 ω2 ω : Nat → Nat} (h1 : UC01 g1 ω1) (h2 : UC01 g2 ω2)
    (h : UC01 (fun x => g1 x + g2 x) ω) : Eqv (int01 (fun x => g1 x + g2 x) h) (int01 g1 h1 + int01 g2 h2) :=
  int01_of_spec h (R.IsIntegralOn_add (R.integral_spec (reUC h1) q_abs0 q_abs1)
    (R.integral_spec (reUC h2) q_abs0 q_abs1)) (R.IsIntegralOn_add
      (R.integral_spec (imUC h1) q_abs0 q_abs1) (R.integral_spec (imUC h2) q_abs0 q_abs1))

theorem int01_neg {g : R → C} {ω ω' : Nat → Nat} (hg : UC01 g ω) (h : UC01 (fun x => -g x) ω') :
    Eqv (int01 (fun x => -g x) h) (-int01 g hg) :=
  int01_of_spec h (R.IsIntegralOn_neg (R.integral_spec (reUC hg) q_abs0 q_abs1))
    (R.IsIntegralOn_neg (R.integral_spec (imUC hg) q_abs0 q_abs1))

/-- **`∫ c g = c ∫ g`** for a complex constant `c`. -/
theorem int01_cmul (c : C) {g : R → C} {ω ω' : Nat → Nat} (hg : UC01 g ω)
    (h : UC01 (fun x => c * g x) ω') : Eqv (int01 (fun x => c * g x) h) (c * int01 g hg) := by
  have hr := R.abs_le_bound c.re
  have hi := R.abs_le_bound c.im
  have sr := R.integral_spec (reUC hg) q_abs0 q_abs1
  have si := R.integral_spec (imUC hg) q_abs0 q_abs1
  exact int01_of_spec h (R.IsIntegralOn_add (R.IsIntegralOn_smul _ hr sr)
    (R.IsIntegralOn_neg (R.IsIntegralOn_smul _ hi si))) (R.IsIntegralOn_add
      (R.IsIntegralOn_smul _ hr si) (R.IsIntegralOn_smul _ hi sr))

/-- **`n1 (∫₀¹ g) ≤ 2B`** for `n1 g ≤ B` on `[−1, 1]`. -/
theorem int01_bound {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) {B : Nat}
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn 1)) → R.Le (n1 (g y)) (R.ofQ (qn B))) :
    R.Le (n1 (int01 g hg)) (R.ofQ (qn (2 * B))) := by
  have e1 := R.integral_abs_le_q (Q.ofNat_nonneg B) (reUC hg) (fun y hy => R.le_trans (abs_re_le _) (hB y hy))
    q_abs0 q_abs1
  have e2 := R.integral_abs_le_q (Q.ofNat_nonneg B) (imUC hg) (fun y hy => R.le_trans (abs_im_le _) (hB y hy))
    q_abs0 q_abs1
  exact R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv (by
    have ha : Q.Eqv (Q.abs (1 - 0)) 1 := by decide
    exact Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) ha) (Q.mul_respects (Q.eqv_refl' _) ha))
      (by pring)))))

/-- **A derivative along the reals** on `[−1, 1]`: `n1 (G(x+h) − G x − g x · h) ≤ |h|/(k+1)`. -/
def HasDerivR (G g : R → C) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (qn 1)) → R.Le (R.abs h) (R.ofQ (qn 1)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (n1 (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (invSucc k) * R.abs h)

/-- **The fundamental theorem of calculus**: `∫₀¹ G' = G(1) − G(0)`. -/
theorem int01_ftc {G g : R → C} {ω ωG : Nat → Nat} (hg : UC01 g ω) (hG : HasDerivR G g ωG)
    (hGe : ∀ {x y : R}, R.Eqv x y → Eqv (G x) (G y)) :
    Eqv (int01 g hg) (G (R.ofQ 1) + -G (R.ofQ 0)) := by
  have hre : R.HasDerivOnR (fun x => (G x).re) (fun x => (g x).re) 1 ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_re_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).re, (G x).re, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 4))
        (.neg (.mul (.var 3) (.const 0)))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 2 * v 4)) (v 0 + -v 1 + -(v 2 * v 4 + -(v 3 * 0)))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4
        pring
  have him : R.HasDerivOnR (fun x => (G x).im) (fun x => (g x).im) 1 ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_im_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).im, (G x).im, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.const 0))
        (.mul (.var 3) (.var 4))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 3 * v 4)) (v 0 + -v 1 + -(v 2 * 0 + v 3 * v 4))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4
        pring
  exact ⟨R.integral_eq_of_deriv (reUC hg) hre (fun h => (hGe h).1) (Nat.le_refl _) q_abs0 q_abs1,
    R.integral_eq_of_deriv (imUC hg) him (fun h => (hGe h).2) (Nat.le_refl _) q_abs0 q_abs1⟩

/-! ### Complex integrals over `[a, b] ⊂ [−M, M]` -/

/-- **`g` is uniformly continuous on `[−M, M]`**, with the modulus as data. -/
def UCI (g : R → C) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs y) (R.ofQ (qn M)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (n1 (g x + -g y)) (R.ofQ (invSucc k))

theorem reUCI {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : R.UCOn (fun x => (g x).re) M ω :=
  fun k x y hx hy hxy => R.le_trans (abs_re_le (g x + -g y)) (hg k x y hx hy hxy)

theorem imUCI {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : R.UCOn (fun x => (g x).im) M ω :=
  fun k x y hx hy hxy => R.le_trans (abs_im_le (g x + -g y)) (hg k x y hx hy hxy)

/-- **`∫ₐᵇ g`** for rationals `a, b ∈ [−M, M]`. -/
def intI (g : R → C) {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) : C :=
  ⟨R.integral (reUCI hg) ha hb, R.integral (imUCI hg) ha hb⟩

theorem intI_of_spec {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn (fun x => (g x).re) a b I δ1)
    (h2 : R.IsIntegralOn (fun x => (g x).im) a b J δ2) : Eqv (intI g hg ha hb) ⟨I, J⟩ :=
  ⟨R.integral_unique (R.integral_spec (reUCI hg) ha hb) h1, R.integral_unique (R.integral_spec (imUCI hg) ha hb) h2⟩

/-- The integral does not depend on the data (`M`, modulus) and respects pointwise equality. -/
theorem intI_congr {g1 g2 : R → C} {M1 M2 : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M1 ω1)
    (h2 : UCI g2 M2 ω2) {a b : Q} (ha1 : Q.Le (Q.abs a) (qn M1)) (hb1 : Q.Le (Q.abs b) (qn M1))
    (ha2 : Q.Le (Q.abs a) (qn M2)) (hb2 : Q.Le (Q.abs b) (qn M2))
    (h : ∀ x, Eqv (g1 x) (g2 x)) : Eqv (intI g1 h1 ha1 hb1) (intI g2 h2 ha2 hb2) :=
  eqv_symm (intI_of_spec h2 ha2 hb2 (R.IsIntegralOn_congr (fun x => (h x).1)
    (R.integral_spec (reUCI h1) ha1 hb1)) (R.IsIntegralOn_congr (fun x => (h x).2)
      (R.integral_spec (imUCI h1) ha1 hb1)))

theorem intI_add {g1 g2 : R → C} {M : Nat} {ω1 ω2 ω : Nat → Nat} (h1 : UCI g1 M ω1)
    (h2 : UCI g2 M ω2) (h : UCI (fun x => g1 x + g2 x) M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun x => g1 x + g2 x) h ha hb) (intI g1 h1 ha hb + intI g2 h2 ha hb) :=
  intI_of_spec h ha hb (R.IsIntegralOn_add (R.integral_spec (reUCI h1) ha hb)
    (R.integral_spec (reUCI h2) ha hb)) (R.IsIntegralOn_add
      (R.integral_spec (imUCI h1) ha hb) (R.integral_spec (imUCI h2) ha hb))

theorem intI_neg {g : R → C} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω)
    (h : UCI (fun x => -g x) M ω') {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun x => -g x) h ha hb) (-intI g hg ha hb) :=
  intI_of_spec h ha hb (R.IsIntegralOn_neg (R.integral_spec (reUCI hg) ha hb))
    (R.IsIntegralOn_neg (R.integral_spec (imUCI hg) ha hb))

/-- **`∫ c g = c ∫ g`** for a complex constant `c`. -/
theorem intI_cmul (c : C) {g : R → C} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω)
    (h : UCI (fun x => c * g x) M ω') {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun x => c * g x) h ha hb) (c * intI g hg ha hb) := by
  have hr := R.abs_le_bound c.re
  have hi := R.abs_le_bound c.im
  have sr := R.integral_spec (reUCI hg) ha hb
  have si := R.integral_spec (imUCI hg) ha hb
  exact intI_of_spec h ha hb (R.IsIntegralOn_add (R.IsIntegralOn_smul _ hr sr)
    (R.IsIntegralOn_neg (R.IsIntegralOn_smul _ hi si))) (R.IsIntegralOn_add
      (R.IsIntegralOn_smul _ hr si) (R.IsIntegralOn_smul _ hi sr))

/-- **`n1 (∫ₐᵇ g) ≤ 2c|b − a|`** for `n1 g ≤ c` on `[−M, M]`. -/
theorem intI_bound {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {c : Q} (hc : Q.Le 0 c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (n1 (g y)) (R.ofQ c)) :
    R.Le (n1 (intI g hg ha hb)) (R.ofQ (c * Q.abs (b - a) + c * Q.abs (b - a))) :=
  R.le_trans (R.add_le_add (R.integral_abs_le_q hc (reUCI hg)
    (fun y hy => R.le_trans (abs_re_le _) (hB y hy)) ha hb) (R.integral_abs_le_q hc (imUCI hg)
      (fun y hy => R.le_trans (abs_im_le _) (hB y hy)) ha hb)) (R.le_of_eqv R.ofQ_add)

/-- **Additivity**: `∫ₐᵇ g = ∫ₐᶜ g + ∫ᶜᵇ g` for `a < c < b`. -/
theorem intI_split {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ {x y : R}, R.Eqv x y → Eqv (g x) (g y)) {a b c : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hc : Q.Le (Q.abs c) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hac : Q.Lt a c) (hcb : Q.Lt c b) :
    Eqv (intI g hg ha hb) (intI g hg ha hc + intI g hg hc hb) :=
  ⟨R.integral_add (reUCI hg) (fun h => (hge h).1) ha hc hb hac hcb,
    R.integral_add (imUCI hg) (fun h => (hge h).2) ha hc hb hac hcb⟩

/-- **A derivative along `[−M, M]`**: `n1 (G(x+h) − G x − g x · h) ≤ |h|/(k+1)`. -/
def HasDerivRM (G g : R → C) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (n1 (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (invSucc k) * R.abs h)

/-- **The fundamental theorem of calculus**: `∫ₐᵇ G' = G(b) − G(a)`. -/
theorem intI_ftc {G g : R → C} {M : Nat} {ω ωG : Nat → Nat} (hg : UCI g M ω)
    (hG : HasDerivRM G g M ωG) (hGe : ∀ {x y : R}, R.Eqv x y → Eqv (G x) (G y)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI g hg ha hb) (G (R.ofQ b) + -G (R.ofQ a)) := by
  have hre : R.HasDerivOnR (fun x => (G x).re) (fun x => (g x).re) M ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_re_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).re, (G x).re, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 4))
        (.neg (.mul (.var 3) (.const 0)))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 2 * v 4)) (v 0 + -v 1 + -(v 2 * v 4 + -(v 3 * 0)))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4
        pring
  have him : R.HasDerivOnR (fun x => (G x).im) (fun x => (g x).im) M ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_im_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).im, (G x).im, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.const 0))
        (.mul (.var 3) (.var 4))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 3 * v 4)) (v 0 + -v 1 + -(v 2 * 0 + v 3 * v 4))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4
        pring
  exact ⟨R.integral_eq_of_deriv (reUCI hg) hre (fun h => (hGe h).1) hM ha hb,
    R.integral_eq_of_deriv (imUCI hg) him (fun h => (hGe h).2) hM ha hb⟩

end C

end TDLean.PureReal
