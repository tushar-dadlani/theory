/-
  TDLean.Constructive.CxPsiIn -- **W905: a certified rational interval for the digamma term `wPsi`** (Move 10,
  digamma identity, stage D, part 5).

  * `Cx.wG_in`: `G ∈ [GL, GU]` from twelve terms (`pnLo`/`pnHi` enclosures of `e^{−(2k+½)}`, `e^{−(4k+1)}`, checked by
    `Cx.gchk11`) and the tail `Cx.wG_near 11` (`≤ 1.9·10⁻¹⁴`);
  * `wPsiR = −π·Z` with `Z` a nonnegative combination of `−S`, `γ`, `ζ(4,¼)`, `−ζ(3,¼)`, `−G` (`Cx.wZ`, `Cx.wZ_in`);
  * **`Cx.wPsiR_in`**: `wPsiR ∈ [−2.449750581138950, −2.449750581138549]` (width `4·10⁻¹³`), and
    **`Cx.wPsi_in`**: the same for `Re wPsi`, with `Im wPsi ≈ 0` (`Cx.wPsi_val`).
  Inputs: `digS_in`, `hurQ1_in`, `hurQ2_in` (CxQuarterConst), `pi_ge_cert2`, `pi_le_cert2` (CxPiCert), and the
  enclosure of `γ` as the hypothesis `Cx.GamIn` (= the statement of `Cx.eulerGamma_in`, CxEulerVal, which cannot be
  imported next to CxPsiLink because both chains define `Cx.wQ`; `wPsi_in eulerGamma_in` closes it once that clash
  is renamed).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiVal
import TDLean.Constructive.CxPsiGTail
import TDLean.Constructive.CxPiCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Linear enclosures -/

theorem lin5_lo {c1 c2 c3 c4 c5 l1 l2 l3 l4 l5 : Q} {u1 u2 u3 u4 u5 : R} (p1 : Q.Le 0 c1) (p2 : Q.Le 0 c2)
    (p3 : Q.Le 0 c3) (p4 : Q.Le 0 c4) (p5 : Q.Le 0 c5) (h1 : R.Le (R.ofQ l1) u1) (h2 : R.Le (R.ofQ l2) u2)
    (h3 : R.Le (R.ofQ l3) u3) (h4 : R.Le (R.ofQ l4) u4) (h5 : R.Le (R.ofQ l5) u5) :
    R.Le (R.ofQ (c1 * l1 + c2 * l2 + c3 * l3 + c4 * l4 + c5 * l5))
      (R.ofQ c1 * u1 + R.ofQ c2 * u2 + R.ofQ c3 * u3 + R.ofQ c4 * u4 + R.ofQ c5 * u5) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c1 * l1 + c2 * l2 + c3 * l3 + c4 * l4 + c5 * l5))
      (e2 := .add (.add (.add (.add (.mul (.const c1) (.const l1)) (.mul (.const c2) (.const l2)))
        (.mul (.const c3) (.const l3))) (.mul (.const c4) (.const l4))) (.mul (.const c5) (.const l5)))
      fun v => Q.eqv_refl _))
    (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le p1) h1)
      (R.mul_le_mul_left' (R.ofQ_le p2) h2)) (R.mul_le_mul_left' (R.ofQ_le p3) h3))
      (R.mul_le_mul_left' (R.ofQ_le p4) h4)) (R.mul_le_mul_left' (R.ofQ_le p5) h5))

theorem lin5_up {c1 c2 c3 c4 c5 l1 l2 l3 l4 l5 : Q} {u1 u2 u3 u4 u5 : R} (p1 : Q.Le 0 c1) (p2 : Q.Le 0 c2)
    (p3 : Q.Le 0 c3) (p4 : Q.Le 0 c4) (p5 : Q.Le 0 c5) (h1 : R.Le u1 (R.ofQ l1)) (h2 : R.Le u2 (R.ofQ l2))
    (h3 : R.Le u3 (R.ofQ l3)) (h4 : R.Le u4 (R.ofQ l4)) (h5 : R.Le u5 (R.ofQ l5)) :
    R.Le (R.ofQ c1 * u1 + R.ofQ c2 * u2 + R.ofQ c3 * u3 + R.ofQ c4 * u4 + R.ofQ c5 * u5)
      (R.ofQ (c1 * l1 + c2 * l2 + c3 * l3 + c4 * l4 + c5 * l5)) :=
  R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le p1) h1)
      (R.mul_le_mul_left' (R.ofQ_le p2) h2)) (R.mul_le_mul_left' (R.ofQ_le p3) h3))
      (R.mul_le_mul_left' (R.ofQ_le p4) h4)) (R.mul_le_mul_left' (R.ofQ_le p5) h5))
    (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.add (.add (.mul (.const c1) (.const l1)) (.mul (.const c2) (.const l2)))
        (.mul (.const c3) (.const l3))) (.mul (.const c4) (.const l4))) (.mul (.const c5) (.const l5)))
      (e2 := .const (c1 * l1 + c2 * l2 + c3 * l3 + c4 * l4 + c5 * l5)) fun v => Q.eqv_refl _))

theorem pnlo {x : R} {b : Q} (h : R.Le x (R.ofQ b)) : R.Le (R.ofQ (-b)) (-x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-b)) (e2 := .neg (.const b)) fun v => Q.eqv_refl _)) (R.neg_le_neg h)

theorem pnup {x : R} {a : Q} (h : R.Le (R.ofQ a) x) : R.Le (-x) (R.ofQ (-a)) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun v => Q.eqv_refl _))

theorem abs_enc {x y : R} {a b T : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ T)) (hl : R.Le (R.ofQ a) y)
    (hu : R.Le y (R.ofQ b)) : R.Le (R.ofQ (a + -T)) x ∧ R.Le x (R.ofQ (b + T)) := by
  have n1 : R.Le (-(x + -y)) (R.ofQ T) := R.le_trans (R.neg_le_abs (x + -y)) h
  have p1 : R.Le (x + -y) (R.ofQ T) := R.le_trans (R.le_abs_self' (x + -y)) h
  have n2 : R.Le (-R.ofQ T) (-(-(x + -y))) := R.neg_le_neg n1
  have e1 : R.Eqv (R.ofQ (a + -T)) (R.ofQ a + -R.ofQ T) :=
    RE.eqv [] (e1 := .const (a + -T)) (e2 := .add (.const a) (.neg (.const T))) fun v => Q.eqv_refl _
  have e2 : R.Eqv (y + -(-(x + -y))) x :=
    RE.eqv [x, y] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; glq
  have e3 : R.Eqv x ((x + -y) + y) :=
    RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; glq
  have e4 : R.Eqv (R.ofQ T + R.ofQ b) (R.ofQ (b + T)) :=
    RE.eqv [] (e1 := .add (.const T) (.const b)) (e2 := .const (b + T)) fun v => by
      simp only [RE.ev]; generalize b = p; generalize T = q; glq
  exact ⟨R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add hl n2) (R.le_of_eqv e2)),
    R.le_trans (R.le_of_eqv e3) (R.le_trans (R.add_le_add p1 hu) (R.le_of_eqv e4))⟩

/-! ## `G` -/

def GLq : Q := tqsum glo 11 + -(gcT 11 * (qp7 11 * invSucc 5))
def GUq : Q := tqsum ghi 11 + gcT 11 * (qp7 11 * invSucc 5)

theorem gchk11 : gchkA 11 = true := by decide +kernel

/-- **`G ∈ [GL, GU]`.** -/
theorem wG_in : R.Le (R.ofQ GLq) wG ∧ R.Le wG (R.ofQ GUq) :=
  abs_enc (wG_near 11) (gR_in 11 gchk11).1 (gR_in 11 gchk11).2

/-- **The enclosure of Euler's constant** proved as `Cx.eulerGamma_in` (CxEulerVal). CxEulerVal cannot be imported
  here (its `Cx.wQ` clashes with CxThetaSum's, which enters through CxPsiLink), so it is a hypothesis. -/
abbrev GamIn : Prop := R.Le (R.ofQ ⟨57721566490153259, 100000000000000000, by decide⟩) eulerGamma.re ∧
    R.Le eulerGamma.re (R.ofQ ⟨57721566490153291, 100000000000000000, by decide⟩)

/-! ## `Z` -/

/-- `Z = (2/3)(−S) + (2/3)γ + (3/8)ζ(4,¼) + (1/2)(−ζ(3,¼)) + (1/8)(−G)`, so that `wPsiR = −π Z`. -/
abbrev wZ : R :=
  R.ofQ (mq 2 * invSucc 2) * -digS + R.ofQ (mq 2 * invSucc 2) * eulerGamma.re + R.ofQ (mq 3 * invSucc 7) * hurQ 2 +
    R.ofQ (invSucc 1) * -hurQ 1 + R.ofQ (invSucc 7) * -wG

theorem wPsiR_Z : R.Eqv wPsiR (-(R.pi * wZ)) :=
  RE.eqv [R.pi, digS, eulerGamma.re, hurQ 2, hurQ 1, wG]
    (e1 := .add (.add (.add (.mul (.mul (.const (mq 2 * invSucc 2)) (.var 0)) (.add (.var 1) (.neg (.var 2))))
      (.neg (.mul (.mul (.const (mq 3 * invSucc 7)) (.var 0)) (.var 3)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 4)))
      (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 5)))
    (e2 := .neg (.mul (.var 0) (.add (.add (.add (.add (.mul (.const (mq 2 * invSucc 2)) (.neg (.var 1)))
      (.mul (.const (mq 2 * invSucc 2)) (.var 2))) (.mul (.const (mq 3 * invSucc 7)) (.var 3)))
      (.mul (.const (invSucc 1)) (.neg (.var 4)))) (.mul (.const (invSucc 7)) (.neg (.var 5))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      push_cast; iring

def ZLq : Q := mq 2 * invSucc 2 * (-⟨-365023786847473254, 100000000000000000, by decide⟩) +
  mq 2 * invSucc 2 * ⟨57721566490153259, 100000000000000000, by decide⟩ +
  mq 3 * invSucc 7 * ⟨25646369066819806599, 100000000000000000, by decide⟩ +
  invSucc 1 * (-⟨6466386996876846020, 100000000000000000, by decide⟩) + invSucc 7 * (-GUq)

def ZUq : Q := mq 2 * invSucc 2 * (-⟨-365023786847473262, 100000000000000000, by decide⟩) +
  mq 2 * invSucc 2 * ⟨57721566490153291, 100000000000000000, by decide⟩ +
  mq 3 * invSucc 7 * ⟨25646369066819806851, 100000000000000000, by decide⟩ +
  invSucc 1 * (-⟨6466386996876846003, 100000000000000000, by decide⟩) + invSucc 7 * (-GLq)

theorem pz1 : Q.Le 0 (mq 2 * invSucc 2) := by unfold Q.Le; decide
theorem pz3 : Q.Le 0 (mq 3 * invSucc 7) := by unfold Q.Le; decide
theorem pz4 : Q.Le 0 (invSucc 1) := invSucc_nonneg 1
theorem pz5 : Q.Le 0 (invSucc 7) := invSucc_nonneg 7

/-- **`Z ∈ [ZL, ZU]`.** -/
theorem wZ_in (hγ : GamIn) : R.Le (R.ofQ ZLq) wZ ∧ R.Le wZ (R.ofQ ZUq) :=
  ⟨lin5_lo pz1 pz1 pz3 pz4 pz5 (pnlo digS_in.2) hγ.1 hurQ2_in.1 (pnlo hurQ1_in.2) (pnlo wG_in.2),
   lin5_up pz1 pz1 pz3 pz4 pz5 (pnup digS_in.1) hγ.2 hurQ2_in.2 (pnup hurQ1_in.1) (pnup wG_in.1)⟩

theorem zl_nn : Q.Le 0 ZLq := by decide +kernel

/-! ## The interval -/

abbrev wPL : Q := ⟨-2449750581138950, 1000000000000000, by decide⟩
abbrev wPU : Q := ⟨-2449750581138549, 1000000000000000, by decide⟩

theorem wP_lo_q : Q.Le wPL (-((qpiU2 + qpiU2) * ZUq)) := by decide +kernel
theorem wP_hi_q : Q.Le (-((qpiL2 + qpiL2) * ZLq)) wPU := by decide +kernel

theorem piL_nn : Q.Le 0 (qpiL2 + qpiL2) := by decide
theorem piU_nn : Q.Le 0 (qpiU2 + qpiU2) := by decide

/-- **`wPsiR ∈ [−2.449750581138950, −2.449750581138549]`.** -/
theorem wPsiR_in (hγ : GamIn) : R.Le (R.ofQ wPL) wPsiR ∧ R.Le wPsiR (R.ofQ wPU) := by
  have zl := (wZ_in hγ).1
  have zu := (wZ_in hγ).2
  have z0 : R.Le (R.ofQ 0) wZ := R.le_trans (R.ofQ_le zl_nn) zl
  have up : R.Le (R.pi * wZ) (R.ofQ (qpiU2 + qpiU2) * R.ofQ ZUq) :=
    rmul_le2 pi_le_cert2 zu (R.ofQ_le piU_nn) z0
  have lo : R.Le (R.ofQ (qpiL2 + qpiL2) * R.ofQ ZLq) (R.pi * wZ) :=
    rmul_le2 pi_ge_cert2 zl (R.le_trans (R.ofQ_le piL_nn) pi_ge_cert2) (R.ofQ_le zl_nn)
  refine ⟨R.le_trans (R.ofQ_le wP_lo_q) (R.le_trans (pnlo (R.le_trans up (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
    (R.le_of_eqv (R.eqv_symm wPsiR_Z))), R.le_trans (R.le_of_eqv wPsiR_Z) (R.le_trans
      (pnup (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) lo)) (R.ofQ_le wP_hi_q))⟩

/-- **The digamma term**: `Re wPsi ∈ [−2.449750581138950, −2.449750581138549]` and `Im wPsi ≈ 0`. -/
theorem wPsi_in (hγ : GamIn) : (R.Le (R.ofQ wPL) wPsi.re ∧ R.Le wPsi.re (R.ofQ wPU)) ∧ R.Eqv wPsi.im (R.ofQ 0) :=
  ⟨⟨R.le_trans (wPsiR_in hγ).1 (R.le_of_eqv (R.eqv_symm wPsi_val.1)), R.le_trans (R.le_of_eqv wPsi_val.1) (wPsiR_in hγ).2⟩,
   wPsi_val.2⟩

end Cx

end TDLean.Constructive
