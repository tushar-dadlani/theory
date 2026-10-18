/-
  TDLean.Constructive.CxIntervalInt -- **complex integrals over `[a, b] ⊂ [−M, M]`**.

  `Cx.UCI g M ω` (uniform continuity on `[−M, M]`) and `Cx.intI g hg ha hb = ∫ₐᵇ g` for rational
  `a, b`, with: independence of the data (`Cx.intI_congr`), linearity (`Cx.intI_add`,
  `Cx.intI_neg`, `Cx.intI_cmul`), the bound `‖∫ₐᵇ g‖ ≤ 2c|b − a|` (`Cx.intI_bound`),
  additivity `∫ₐᵇ = ∫ₐᶜ + ∫ᶜᵇ` (`Cx.intI_split`) and the fundamental theorem of calculus
  (`Cx.intI_ftc`, for `Cx.HasDerivRM`, a derivative along `[−M, M]`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`g` is uniformly continuous on `[−M, M]`**, with the modulus as data. -/
def UCI (g : R → Cx) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs y) (R.ofQ (mq M)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (norm (g x + -g y)) (R.ofQ (invSucc k))

theorem reUCI {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) :
    R.UCOn (fun x => (g x).re) M ω :=
  fun k x y hx hy hxy => R.le_trans (abs_re_le (g x + -g y)) (hg k x y hx hy hxy)

theorem imUCI {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) :
    R.UCOn (fun x => (g x).im) M ω :=
  fun k x y hx hy hxy => R.le_trans (abs_im_le (g x + -g y)) (hg k x y hx hy hxy)

/-- **`∫ₐᵇ g`** for rationals `a, b ∈ [−M, M]`. -/
def intI (g : R → Cx) {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : Cx :=
  ⟨R.integral (reUCI hg) ha hb, R.integral (imUCI hg) ha hb⟩

section
variable {a b : Q}

theorem intI_of_spec {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {I J : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn (fun x => (g x).re) a b I δ1)
    (h2 : R.IsIntegralOn (fun x => (g x).im) a b J δ2) : Eqv (intI g hg ha hb) ⟨I, J⟩ :=
  ⟨R.integral_unique (R.integral_spec (reUCI hg) ha hb) h1,
    R.integral_unique (R.integral_spec (imUCI hg) ha hb) h2⟩

/-- The integral does not depend on the data (`M`, modulus) and respects pointwise equality. -/
theorem intI_congr {g1 g2 : R → Cx} {M1 M2 : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M1 ω1)
    (h2 : UCI g2 M2 ω2) (ha1 : Q.Le (Q.abs a) (mq M1)) (hb1 : Q.Le (Q.abs b) (mq M1))
    (ha2 : Q.Le (Q.abs a) (mq M2)) (hb2 : Q.Le (Q.abs b) (mq M2))
    (h : ∀ x, Eqv (g1 x) (g2 x)) : Eqv (intI g1 h1 ha1 hb1) (intI g2 h2 ha2 hb2) :=
  eqv_symm (intI_of_spec h2 ha2 hb2 (R.IsIntegralOn_congr (fun x => (h x).1)
    (R.integral_spec (reUCI h1) ha1 hb1)) (R.IsIntegralOn_congr (fun x => (h x).2)
      (R.integral_spec (imUCI h1) ha1 hb1)))

theorem intI_add {g1 g2 : R → Cx} {M : Nat} {ω1 ω2 ω : Nat → Nat} (h1 : UCI g1 M ω1)
    (h2 : UCI g2 M ω2) (h : UCI (fun x => g1 x + g2 x) M ω)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun x => g1 x + g2 x) h ha hb) (intI g1 h1 ha hb + intI g2 h2 ha hb) :=
  intI_of_spec h ha hb (R.IsIntegralOn_add (R.integral_spec (reUCI h1) ha hb)
    (R.integral_spec (reUCI h2) ha hb)) (R.IsIntegralOn_add
      (R.integral_spec (imUCI h1) ha hb) (R.integral_spec (imUCI h2) ha hb))

theorem intI_neg {g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω)
    (h : UCI (fun x => -g x) M ω') (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun x => -g x) h ha hb) (-intI g hg ha hb) :=
  intI_of_spec h ha hb (R.IsIntegralOn_neg (R.integral_spec (reUCI hg) ha hb))
    (R.IsIntegralOn_neg (R.integral_spec (imUCI hg) ha hb))

/-- **`∫ c g = c ∫ g`** for a complex constant `c`. -/
theorem intI_cmul (c : Cx) {g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω)
    (h : UCI (fun x => c * g x) M ω') (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun x => c * g x) h ha hb) (c * intI g hg ha hb) := by
  have hr := R.le_trans (abs_re_le c) (norm_le_cxM c)
  have hi := R.le_trans (abs_im_le c) (norm_le_cxM c)
  have sr := R.integral_spec (reUCI hg) ha hb
  have si := R.integral_spec (imUCI hg) ha hb
  exact intI_of_spec h ha hb (R.IsIntegralOn_add (R.IsIntegralOn_smul _ hr sr)
    (R.IsIntegralOn_neg (R.IsIntegralOn_smul _ hi si))) (R.IsIntegralOn_add
      (R.IsIntegralOn_smul _ hr si) (R.IsIntegralOn_smul _ hi sr))

/-- **`‖∫ₐᵇ g‖ ≤ 2c|b − a|`** for `‖g‖ ≤ c` on `[−M, M]`. -/
theorem intI_bound {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {c : Q} (hc : Q.Le 0 c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g y)) (R.ofQ c)) :
    R.Le (norm (intI g hg ha hb)) (R.ofQ (c * Q.abs (b - a) + c * Q.abs (b - a))) :=
  R.le_trans (R.add_le_add (R.integral_abs_le_q hc (reUCI hg)
    (fun y hy => R.le_trans (abs_re_le _) (hB y hy)) ha hb) (R.integral_abs_le_q hc (imUCI hg)
      (fun y hy => R.le_trans (abs_im_le _) (hB y hy)) ha hb)) (R.le_of_eqv R.ofQ_add)

/-- **Additivity**: `∫ₐᵇ g = ∫ₐᶜ g + ∫ᶜᵇ g` for `a < c < b`. -/
theorem intI_split {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {c : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hc : Q.Le (Q.abs c) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hac : Q.Lt a c) (hcb : Q.Lt c b) :
    Eqv (intI g hg ha hb) (intI g hg ha hc + intI g hg hc hb) :=
  ⟨R.integral_add (reUCI hg) (fun x y h => (hge x y h).1) ha hc hb hac hcb,
    R.integral_add (imUCI hg) (fun x y h => (hge x y h).2) ha hc hb hac hcb⟩

end

/-- **A derivative along `[−M, M]`**: `‖G(x+h) − G x − g x · h‖ ≤ |h|/(k+1)`. -/
def HasDerivRM (G g : R → Cx) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (invSucc k) * R.abs h)

/-- **The fundamental theorem of calculus**: `∫ₐᵇ G' = G(b) − G(a)`. -/
theorem intI_ftc {G g : R → Cx} {M : Nat} {ω ωG : Nat → Nat} (hg : UCI g M ω)
    (hG : HasDerivRM G g M ωG) (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI g hg ha hb) (G (R.ofQ b) + -G (R.ofQ a)) := by
  have hre : R.HasDerivOnR (fun x => (G x).re) (fun x => (g x).re) M ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_re_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).re, (G x).re, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.var 4))
        (.neg (.mul (.var 3) (.const 0)))))) fun v => by qringc
  have him : R.HasDerivOnR (fun x => (G x).im) (fun x => (g x).im) M ωG := by
    intro k x h hx hh hs
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects ?_) (abs_im_le _)) (hG k x h hx hh hs)
    exact RE.eqv [(G (x + h)).im, (G x).im, (g x).re, (g x).im, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 4))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.const 0))
        (.mul (.var 3) (.var 4))))) fun v => by qringc
  exact ⟨R.integral_eq_of_deriv (reUCI hg) hre (fun x y h => (hGe x y h).1) hM ha hb,
    R.integral_eq_of_deriv (imUCI hg) him (fun x y h => (hGe x y h).2) hM ha hb⟩

end Cx

end TDLean.Constructive
