/-
  TDLean.Constructive.CxWeilGram2 -- **W921: Weil's form is positive definite on `span{hat, hat(x − 1)}`, arithmetic
  side** (move 10, family certificates).

  The Gram matrix of the arithmetic side of the explicit formula on the family `f₀ = hat`, `f₁ = hat(x − 1)`:
  `W = [[W₀, W₁], [W₁, W₀]]` with `W₀ = Re WArith` (the hat weight `h = |f̂|²`, W907) and `W₁ = Re gWArith S1.adm`
  (the symmetrised cross weight `cos(z)·h(z)`, W920); both real.
  * `Cx.g2_box`: `W` lies in the certificate's box (`Cx.WArith_in`, `Cx.WFam1_in`);
  * `Cx.g2_cert`: the Gram certificate (`PureReal.Ram.gramCert`, `D = 10¹²`, `K = [[1061508666, −250297647], …]`,
    Gershgorin radius `d = 14`) passes, by one kernel decision;
  * **`Cx.weil_gram2`**: `0 ≤ Σᵢⱼ cᵢcⱼ W_ij` for all constructive reals `c₀, c₁` (`Cx.gram_psd_cx`, W880), and
    **`Cx.weil_gram2'`**: `0 ≤ c₀²W₀ + 2c₀c₁W₁ + c₁²W₀`; **`Cx.weil_gram2_pd`**: the eigenvalues `W₀ ± W₁` are
    `≥ 8.1·10⁻⁴ > 0`.

  This is a statement about the arithmetic side (the named terms pole + log π + digamma − 2·primes of each weight).
  That it equals Weil's functional `W(F ∗ F̃)` for `F = c₀·hat + c₁·hat(· − 1)` (π·Σ over the zeros) is the
  explicit formula for the class weights, waves W922+. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFam1
import TDLean.Constructive.CxGramCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open PureBridge

def g2Lo : List (List PureReal.Q) := [[(PureReal.Q.frac (530754331379) 499999999999999), (PureReal.Q.frac (-25029765603) 99999999999999)], [(PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (530754331379) 499999999999999)]]
def g2Hi : List (List PureReal.Q) := [[(PureReal.Q.frac (1061508668759) 999999999999999), (PureReal.Q.frac (-50059527477) 199999999999999)], [(PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (1061508668759) 999999999999999)]]
def g2K : List (List PureReal.Z) := [[⟨1061508666,0⟩, ⟨0,250297647⟩], [⟨0,250297647⟩, ⟨1061508666,0⟩]]
def g2Rho : List (List PureReal.Z) := [[⟨4,0⟩, ⟨10,0⟩], [⟨10,0⟩, ⟨4,0⟩]]
-- D = 1000000000000, d = 14

/-- `W₀ = Re WArith` (hat). -/
abbrev gW0 : R := WArith.re
/-- `W₁ = Re gWArith S1.adm` (the cross weight `cos(z)·h(z)`). -/
abbrev gW1 : R := (gWArith S1.adm).re

/-- **The Gram matrix** of the arithmetic side on `{hat, hat(x − 1)}`. -/
def gram2 : List (List R) := [[gW0, gW1], [gW1, gW0]]

theorem g2_l0 : Q.Le (toQ (PureReal.Q.frac (530754331379) 499999999999999)) wWL := by decide +kernel
theorem g2_h0 : Q.Le wWU (toQ (PureReal.Q.frac (1061508668759) 999999999999999)) := by decide +kernel
theorem g2_l1 : Q.Le (toQ (PureReal.Q.frac (-25029765603) 99999999999999)) wFL := by decide +kernel
theorem g2_h1 : Q.Le wFU (toQ (PureReal.Q.frac (-50059527477) 199999999999999)) := by decide +kernel

theorem g2_b0l : R.Le (R.ofQ (toQ (PureReal.Q.frac (530754331379) 499999999999999))) gW0 :=
  R.le_trans (R.ofQ_le g2_l0) WArith_in.1.1
theorem g2_b0h : R.Le gW0 (R.ofQ (toQ (PureReal.Q.frac (1061508668759) 999999999999999))) :=
  R.le_trans WArith_in.1.2 (R.ofQ_le g2_h0)
theorem g2_b1l : R.Le (R.ofQ (toQ (PureReal.Q.frac (-25029765603) 99999999999999))) gW1 :=
  R.le_trans (R.ofQ_le g2_l1) WFam1_in.1.1
theorem g2_b1h : R.Le gW1 (R.ofQ (toQ (PureReal.Q.frac (-50059527477) 199999999999999))) :=
  R.le_trans WFam1_in.1.2 (R.ofQ_le g2_h1)

theorem g2_box : InBoxC g2Lo g2Hi gram2 :=
  ⟨⟨g2_b0l, g2_b0h, g2_b1l, g2_b1h, trivial⟩, ⟨g2_b1l, g2_b1h, g2_b0l, g2_b0h, trivial⟩, trivial⟩

theorem g2_cert : PureReal.Ram.gramCert 2 1000000000000 14 1 g2K g2Rho g2Lo g2Hi = true := by decide +kernel

/-- **Weil positivity on `span{hat, hat(x − 1)}`, arithmetic side**: `0 ≤ Σᵢⱼ cᵢcⱼ W_ij`. -/
theorem weil_gram2 (c0 c1 : R) : R.Le (R.ofQ 0) (qfC gram2 [c0, c1] [c0, c1]) :=
  gram_psd_cx g2_cert gram2 g2_box [c0, c1] rfl

theorem g2_qf (c0 c1 : R) : R.Eqv (qfC gram2 [c0, c1] [c0, c1]) (c0 * c0 * gW0 + R.ofQ 2 * (c0 * c1) * gW1 + c1 * c1 * gW0) :=
  RE.eqv [c0, c1, gW0, gW1]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 0) (.var 2)) (.add (.mul (.var 1) (.var 3)) (.const 0))))
      (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 2)) (.const 0)))) (.const 0)))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 3)))
      (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring

/-- **`0 ≤ c₀²W₀ + 2c₀c₁W₁ + c₁²W₀`** for all constructive reals `c₀, c₁`. -/
theorem weil_gram2' (c0 c1 : R) : R.Le (R.ofQ 0) (c0 * c0 * gW0 + R.ofQ 2 * (c0 * c1) * gW1 + c1 * c1 * gW0) :=
  R.le_trans (weil_gram2 c0 c1) (R.le_of_eqv (g2_qf c0 c1))

/-- `W₀ − |W₁|`, the smallest eigenvalue, is at least `8.1·10⁻⁴`. -/
abbrev g2Min : Q := ⟨81, 100000, by decide⟩

theorem g2_eig_chk : Q.Le g2Min (wWL + wFL) ∧ Q.Le g2Min (wWL + -wFU) := ⟨by decide +kernel, by decide +kernel⟩

/-- **Positive definiteness**: `W₀ + W₁ ≥ 8.1·10⁻⁴` and `W₀ − W₁ ≥ 8.1·10⁻⁴`. -/
theorem weil_gram2_pd : R.Le (R.ofQ g2Min) (gW0 + gW1) ∧ R.Le (R.ofQ g2Min) (gW0 + -gW1) :=
  ⟨R.le_trans (R.ofQ_le g2_eig_chk.1) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add WArith_in.1.1 WFam1_in.1.1)),
   R.le_trans (R.ofQ_le g2_eig_chk.2) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
     (R.add_le_add WArith_in.1.1 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-wFU)) (e2 := .neg (.const wFU))
       fun v => Q.eqv_refl _)) (R.neg_le_neg WFam1_in.1.2))))⟩

end Cx

end TDLean.Constructive
