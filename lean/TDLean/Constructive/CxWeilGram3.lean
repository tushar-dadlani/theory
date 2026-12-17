/-
  TDLean.Constructive.CxWeilGram3 -- **W930: Weil's form is positive definite on `span{hat, hat(x − ½), hat(x − 1)}`**
  (move 10, family certificates; the `k = 3` rung, through the explicit formula).

  The Gram matrix of the arithmetic side on `f₀ = hat`, `f₁ = hat(x − ½)`, `f₂ = hat(x − 1)` (symmetrised entries
  `W(cos(D z)·h)`, `D = tᵢ − tⱼ`): `W = [[W₀, W_H, W₁], [W_H, W₀, W_H], [W₁, W_H, W₀]]` with `W₀ = Re gWArith S0.adm`
  (W925), `W_H = Re gWArith SH.adm` (W929), `W₁ = Re gWArith S1.adm` (W920); all three real.
  * `Cx.g3_box`, `Cx.g3_cert`: the shifted matrix `W − m·I`, `m = 5·10⁻⁴`, lies in the certificate's box and the Gram
    certificate (`D = 10¹²`, Gershgorin radius `d = 20035`) passes by one kernel decision (`λ_min(W) ≈ 5.16·10⁻⁴`);
  * **`Cx.weil_gram3_strict`**: `Q₃(c) = Σᵢⱼ cᵢcⱼW_ij ≥ 5·10⁻⁴·(c₀² + c₁² + c₂²)` for all real `c`;
  * **`Cx.admF3 c`** `= (c₀² + c₁² + c₂²)·H₀ + 2(c₀c₁ + c₁c₂)·H_H + 2c₀c₂·H₁` (the symmetrised weight of `F ∗ F̃`,
    `F = Σ cᵢfᵢ`), **`Cx.gWArith_F3`**: `gWArith (admF3 c) ≈ Q₃(c)`, and **`Cx.weil_gram3_meaning`**: the explicit
    formula for `admF3 c` (`Cx.gweil_explicit`) with limit `Q₃(c)`, and `Q₃(c) ≥ 5·10⁻⁴·|c|²`.

  A finite-dimensional positivity statement, unconditional; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFamH
import TDLean.Constructive.CxGWLin
import TDLean.Constructive.CxWeilGram2M
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open PureBridge

def g3Lo : List (List PureReal.Q) := [[(PureReal.Q.frac (56150863) 99999999999), (PureReal.Q.frac (283719) 999999999), (PureReal.Q.frac (-25029765603) 99999999999999)], [(PureReal.Q.frac (283719) 999999999), (PureReal.Q.frac (56150863) 99999999999), (PureReal.Q.frac (283719) 999999999)], [(PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (283719) 999999999), (PureReal.Q.frac (56150863) 99999999999)]]
def g3Hi : List (List PureReal.Q) := [[(PureReal.Q.frac (5615087) 9999999999), (PureReal.Q.frac (283739) 999999999), (PureReal.Q.frac (-50059527477) 199999999999999)], [(PureReal.Q.frac (283739) 999999999), (PureReal.Q.frac (5615087) 9999999999), (PureReal.Q.frac (283739) 999999999)], [(PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (283739) 999999999), (PureReal.Q.frac (5615087) 9999999999)]]
def g3K : List (List PureReal.Z) := [[⟨561508665,0⟩, ⟨283729000,0⟩, ⟨0,250297647⟩], [⟨283729000,0⟩, ⟨561508665,0⟩, ⟨283729000,0⟩], [⟨0,250297647⟩, ⟨283729000,0⟩, ⟨561508665,0⟩]]
def g3Rho : List (List PureReal.Z) := [[⟨35,0⟩, ⟨10000,0⟩, ⟨10,0⟩], [⟨10000,0⟩, ⟨35,0⟩, ⟨10000,0⟩], [⟨10,0⟩, ⟨10000,0⟩, ⟨35,0⟩]]
-- D = 1000000000000, d = 20035

/-- The shift `m = 5·10⁻⁴`. -/
abbrev g3m : Q := ⟨5, 10000, by decide⟩

/-- `W_H = Re gWArith SH.adm` (the half-translate weight `cos(z/2)·h(z)`). -/
abbrev gWh : R := (gWArith SH.adm).re
/-- `W₀ − m`. -/
abbrev gZ0m : R := gZ0 + -R.ofQ g3m

/-- **The shifted Gram matrix** `W − m·I` on `{hat, hat(x − ½), hat(x − 1)}`. -/
def gram3 : List (List R) := [[gZ0m, gWh, gW1], [gWh, gZ0m, gWh], [gW1, gWh, gZ0m]]

theorem g3shift_lo {x : R} {a l : Q} (h1 : Q.Le l (a + -g3m)) (h : R.Le (R.ofQ a) x) : R.Le (R.ofQ l) (x + -R.ofQ g3m) :=
  R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -g3m)) (e2 := .add (.const a) (.neg (.const g3m)))
    fun v => Q.eqv_refl _)) (R.add_le_add h (R.le_refl _)))

theorem g3shift_hi {x : R} {b u : Q} (h1 : Q.Le (b + -g3m) u) (h : R.Le x (R.ofQ b)) : R.Le (x + -R.ofQ g3m) (R.ofQ u) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.neg (.const g3m)))
    (e2 := .const (b + -g3m)) fun v => Q.eqv_refl _)) (R.ofQ_le h1))

theorem g3_l0 : Q.Le (toQ (PureReal.Q.frac (56150863) 99999999999)) (wZL + -g3m) := by decide +kernel
theorem g3_h0 : Q.Le (wZU + -g3m) (toQ (PureReal.Q.frac (5615087) 9999999999)) := by decide +kernel
theorem g3_lh : Q.Le (toQ (PureReal.Q.frac (283719) 999999999)) wHL := by decide +kernel
theorem g3_hh : Q.Le wHU (toQ (PureReal.Q.frac (283739) 999999999)) := by decide +kernel

theorem g3_b0l : R.Le (R.ofQ (toQ (PureReal.Q.frac (56150863) 99999999999))) gZ0m := g3shift_lo g3_l0 WFam0_in.1.1
theorem g3_b0h : R.Le gZ0m (R.ofQ (toQ (PureReal.Q.frac (5615087) 9999999999))) := g3shift_hi g3_h0 WFam0_in.1.2
theorem g3_bhl : R.Le (R.ofQ (toQ (PureReal.Q.frac (283719) 999999999))) gWh := R.le_trans (R.ofQ_le g3_lh) WFamH_in.1.1
theorem g3_bhh : R.Le gWh (R.ofQ (toQ (PureReal.Q.frac (283739) 999999999))) := R.le_trans WFamH_in.1.2 (R.ofQ_le g3_hh)

theorem g3_box : InBoxC g3Lo g3Hi gram3 :=
  ⟨⟨g3_b0l, g3_b0h, g3_bhl, g3_bhh, g2_b1l, g2_b1h, trivial⟩, ⟨g3_bhl, g3_bhh, g3_b0l, g3_b0h, g3_bhl, g3_bhh, trivial⟩,
    ⟨g2_b1l, g2_b1h, g3_bhl, g3_bhh, g3_b0l, g3_b0h, trivial⟩, trivial⟩

theorem g3_cert : PureReal.Ram.gramCert 3 1000000000000 20035 1 g3K g3Rho g3Lo g3Hi = true := by decide +kernel

/-- `0 ≤ Σᵢⱼ cᵢcⱼ (W − m I)_ij`. -/
theorem weil_gram3_shift (c0 c1 c2 : R) : R.Le (R.ofQ 0) (qfC gram3 [c0, c1, c2] [c0, c1, c2]) :=
  gram_psd_cx g3_cert gram3 g3_box [c0, c1, c2] rfl

/-- **The Gram form** `Q₃(c) = (c₀² + c₁² + c₂²)W₀ + 2(c₀c₁ + c₁c₂)W_H + 2c₀c₂W₁`. -/
abbrev qG3 (c0 c1 c2 : R) : R :=
  (c0 * c0 + c1 * c1 + c2 * c2) * gZ0 + R.ofQ 2 * (c0 * c1 + c1 * c2) * gWh + R.ofQ 2 * (c0 * c2) * gW1

theorem g3_qf (c0 c1 c2 : R) : R.Eqv (qfC gram3 [c0, c1, c2] [c0, c1, c2])
    (qG3 c0 c1 c2 + -(R.ofQ g3m * (c0 * c0 + c1 * c1 + c2 * c2))) :=
  RE.eqv [c0, c1, c2, gZ0, gWh, gW1]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 0) (.add (.var 3) (.neg (.const g3m)))) (.add (.mul (.var 1) (.var 4))
        (.add (.mul (.var 2) (.var 5)) (.const 0)))))
      (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 4)) (.add (.mul (.var 1) (.add (.var 3) (.neg (.const g3m))))
        (.add (.mul (.var 2) (.var 4)) (.const 0)))))
      (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4))
        (.add (.mul (.var 2) (.add (.var 3) (.neg (.const g3m)))) (.const 0))))) (.const 0))))
    (e2 := .add (.add (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 3))
        (.mul (.mul (.const 2) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))) (.var 4)))
        (.mul (.mul (.const 2) (.mul (.var 0) (.var 2))) (.var 5)))
      (.neg (.mul (.const g3m) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring

/-- **Strict positivity on `span{hat, hat(x − ½), hat(x − 1)}`**: `Q₃(c) ≥ 5·10⁻⁴·(c₀² + c₁² + c₂²)`. -/
theorem weil_gram3_strict (c0 c1 c2 : R) : R.Le (R.ofQ g3m * (c0 * c0 + c1 * c1 + c2 * c2)) (qG3 c0 c1 c2) := by
  have h := R.le_trans (weil_gram3_shift c0 c1 c2) (R.le_of_eqv (g3_qf c0 c1 c2))
  generalize qG3 c0 c1 c2 = X at h
  generalize R.ofQ g3m * (c0 * c0 + c1 * c1 + c2 * c2) = Y at h
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [X, Y] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      (e2 := .var 0) fun v => by qrc)))

/-! ## The meaning -/

/-- **The symmetrised weight of `F ∗ F̃`**, `F = c₀·hat + c₁·hat(· − ½) + c₂·hat(· − 1)`. -/
def admF3 (c0 c1 c2 : R) : AdmW :=
  AdmW.lin2 (ofR (R.ofQ 1)) (ofR (R.ofQ 2 * (c0 * c2)))
    (AdmW.lin2 (ofR (c0 * c0 + c1 * c1 + c2 * c2)) (ofR (R.ofQ 2 * (c0 * c1 + c1 * c2))) S0.adm SH.adm) S1.adm

theorem gWArith_SH' : Eqv (gWArith SH.adm) (ofR gWh) := ⟨R.eqv_refl _, WFamH_in.2⟩

theorem qG3_alg (a b c W0 Wh W1 : R) : R.Eqv (R.ofQ 1 * (a * W0 + b * Wh) + c * W1) (a * W0 + b * Wh + c * W1) :=
  RE.eqv [a, b, c, W0, Wh, W1] (e1 := .add (.mul (.const 1) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))))
      (.mul (.var 2) (.var 5)))
    (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) fun v => by qrc

/-- **The arithmetic side of `F ∗ F̃` is the Gram form**: `gWArith (admF3 c) ≈ Q₃(c)`. -/
theorem gWArith_F3 (c0 c1 c2 : R) : Eqv (gWArith (admF3 c0 c1 c2)) (ofR (qG3 c0 c1 c2)) :=
  eqv_trans (gWArith_lin_re _ _ _ _ _ S1.adm (gWArith_lin_re _ _ _ _ S0.adm SH.adm gWArith_S0' gWArith_SH') gWArith_S1')
    (ofR_respR (qG3_alg _ _ _ _ _ _))

/-- **Weil's functional on `span{hat, hat(x − ½), hat(x − 1)}`, through the explicit formula** (unconditional). -/
theorem weil_gram3_meaning (c0 c1 c2 : R) :
    (∃ K : Nat, ∀ n k, gkW (admF3 c0 c1 c2) n ≤ k → ∃ G : WSide k (KZw K),
      R.Le (norm (gwindW (admF3 c0 c1 c2) G + -(cI * ofR (qG3 c0 c1 c2) + cI * ofR (qG3 c0 c1 c2))))
        (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF3 c0 c1 c2)).1 + 4 * ((admF3 c0 c1 c2).CH * KZw K)) * invSucc n))) ∧
    R.Le (R.ofQ g3m * (c0 * c0 + c1 * c1 + c2 * c2)) (qG3 c0 c1 c2) :=
  ⟨match gweil_explicit (admF3 c0 c1 c2) with
    | ⟨K, hK⟩ => ⟨K, fun n k hk => match hK n k hk with
      | ⟨G, hG⟩ => ⟨G, lim_resp (gWArith_F3 c0 c1 c2) hG⟩⟩,
   weil_gram3_strict c0 c1 c2⟩

end Cx

end TDLean.Constructive
