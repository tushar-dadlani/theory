import TDLean.Millennium.BSDRVZI2

/-!
# Route T, M1 (piece J4), part 3: the rows of `jV` at the lattice points, real parts, and block sums, choice-free

* **`ie_pt`**: `e(A + Bω) = e^{2πi(A − B/2 − T) − 2π B Im ω}` (`T ∈ ℤ`), the bridge between the points
  `z + nω` of the Hecke sum and the row factors `ieU`, `ieU'` of `BSDRVZI2`.
* **`ρY Y = −i (Y − Ȳ)`** (`= 2 Im Y`); **`ie_rowU`**/**`ie_rowV`**: a row of `jV` whose factor `u` (resp. `u'`) is a
  point `U` of the Hecke sum has value `ρY(U Σ Uⁿ)` (resp. `−ρY(U Σ Uⁿ)`).
* **`ie_re_row`**, **`ie_re_cotU`**, **`ie_re_cotL`**: `Re(−2πi (Y_U − Y_V)) = π (ρY Y_U − ρY Y_V)`,
  `Re(−iπ(1 + 2Y)) = π ρY Y`, `Re(iπ(1 + 2Y)) = −π ρY Y`.
* **`ie_strip`**: every `z_{ab}` lies in the strip `|Im z| ≤ Im ω / 2`.
* **`ie_blocks`**, **`ie_blocks'`**: block sums of a sequence living on one residue class mod `Q`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Points -/

/-- `Re ω = −½`. -/
theorem ie_Wc_re : R.Eqv Wc.re (R.ofQ qmhalf) := by
  have h := Zc.2
  have e1 : R.Eqv Wc.re (R.ofQ (invSucc 1) * ((I * (ofR (R.ofQ 1) + ofZ 2 * Wc)).im + -R.ofQ 1)) :=
    RE.eqv [Wc.re, Wc.im] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 1)) (.add (.add (.mul (.const 0) (.add (.const 0) (.add (.mul (.const (ofInt 2)) (.var 1))
        (.mul (.const 0) (.var 0))))) (.mul (.const 1) (.add (.const 1) (.add (.mul (.const (ofInt 2)) (.var 0))
          (.neg (.mul (.const 0) (.var 1))))))) (.neg (.const 1)))) fun _ => by hkq
  refine R.eqv_trans e1 (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects h (R.eqv_refl _))) ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.neg (.const 0)) (.neg (.const 1)))) (e2 := .const qmhalf)
    fun _ => by unfold qmhalf; hkq

theorem ie_Wc : Eqv Wc (ofR (R.ofQ qmhalf) + I * ofR Wc.im) :=
  ⟨R.eqv_trans ie_Wc_re (RE.eqv [Wc.im] (e1 := .const qmhalf)
      (e2 := .add (.const qmhalf) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) fun _ => by hkq),
    RE.eqv [Wc.im] (e1 := .var 0) (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
      fun _ => by hkq⟩

/-- **`e(A + Bω) = e^{2πi(A − B/2 − T) − 2π B Im ω}`.** -/
theorem ie_pt (A B : Q) (T : Int) :
    Eqv (exp (c2pi * (ofR (R.ofQ A) + ofR (R.ofQ B) * Wc)))
      (exp (c2pi * ofR (R.ofQ (A + B * qmhalf + -ofInt T)) + ofR (-(R.ofQ 2 * R.pi * (R.ofQ B * Wc.im))))) := by
  have hT := ee_int T
  refine eqv_trans (exp_respects ?_) (eqv_trans (exp_add _ _) (eqv_trans (mul_respects (eqv_refl _) hT) (mul_one_eqv' _)))
  · have e1 : Eqv (ofR (-(R.ofQ 2 * R.pi * (R.ofQ B * Wc.im)))) (-(ofR (R.ofQ 2) * piC * (ofR (R.ofQ B) * ofR Wc.im))) :=
      eqv_trans (ofR_negA _) (neg_respects (eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _) (ofR_mul' _ _))))
    refine eqv_trans (mul_respects hk_c2pi (add_respects (eqv_refl _) (mul_respects (eqv_refl _) ie_Wc))) ?_
    refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (mul_respects hk_c2pi (eqv_refl _)) e1)
      (mul_respects hk_c2pi (eqv_refl _))))
    exact CE.eqv [piC, ofR Wc.im]
      (e1 := .mul (.mul (.const 2) (.mul .ci (.var 0))) (.add (.const A) (.mul (.const B) (.add (.const qmhalf) (.mul .ci (.var 1))))))
      (e2 := .add (.add (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.const (A + B * qmhalf + -ofInt T)))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.mul (.const B) (.var 1)))))
        (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.const (ofInt T))))
      (fun _ => by unfold qmhalf; hkce) (fun _ => by unfold qmhalf; hkce)

/-- **A point as a row factor**: `e(w) = e^{2πi X − h}` for `w = A + Bω`, `A − B/2 − T = X`, `2π B Im ω = h`. -/
theorem ie_pt' {w : Cx} {A B X : Q} (T : Int) {h : R} (hw : Eqv w (ofR (R.ofQ A) + ofR (R.ofQ B) * Wc))
    (hX : Q.Eqv (A + B * qmhalf + -ofInt T) X) (hh : R.Eqv (R.ofQ 2 * R.pi * (R.ofQ B * Wc.im)) h) :
    Eqv (exp (c2pi * w)) (exp (c2pi * ofR (R.ofQ X) + ofR (-h))) := by
  have e1 : Eqv (exp (c2pi * w)) (exp (c2pi * (ofR (R.ofQ A) + ofR (R.ofQ B) * Wc))) :=
    exp_respects (mul_respects (eqv_refl _) hw)
  have e2 := ie_pt A B T
  have e3 : Eqv (ofR (R.ofQ (A + B * qmhalf + -ofInt T))) (ofR (R.ofQ X)) := ofR_respects' (R.ofQ_eqv hX)
  have e4 : Eqv (ofR (-(R.ofQ 2 * R.pi * (R.ofQ B * Wc.im)))) (ofR (-h)) := ofR_respects' (R.neg_respects hh)
  have e5 : Eqv (exp (c2pi * ofR (R.ofQ (A + B * qmhalf + -ofInt T)) + ofR (-(R.ofQ 2 * R.pi * (R.ofQ B * Wc.im)))))
      (exp (c2pi * ofR (R.ofQ X) + ofR (-h))) := exp_respects (add_respects (mul_respects (eqv_refl _) e3) e4)
  exact eqv_trans e1 (eqv_trans e2 e5)

/-- The height: `2π B Im ω = rkc(α_j, β_0)` for `B = 2(j+1)/N`. -/
theorem ie_him (j P : Nat) {B : Q} (hB : Q.Eqv B (mq 2 * (mq (j + 1) * invSucc P))) :
    R.Eqv (R.ofQ 2 * R.pi * (R.ofQ B * Wc.im)) (rkc (jα j) (rpB P 0)) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.ofQ_eqv hB) (R.eqv_refl _))) ?_
  unfold rkc rpB
  exact RE.eqv [R.pi, Wc.im] (e1 := .mul (.mul (.const 2) (.var 0)) (.mul (.const (mq 2 * (mq (j + 1) * invSucc P))) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.mul (.mul (.const (mq 2)) (.var 1)) (.const (mq (j + 1))))
      (.const (mq (0 + 1) * invSucc P))))) fun _ => by hkq

/-! ## 2. Conjugate factors and the row values `ρY` -/

theorem ie_conj_respects {z w : Cx} (h : Eqv z w) : Eqv (conj z) (conj w) := ⟨h.1, R.neg_respects h.2⟩

theorem ie_conjU (P c : Nat) (α : R) : Eqv (conj (ieU P c α)) (ieU' P c α) := by
  refine eqv_trans (conj_exp _) (exp_respects ?_)
  exact ⟨RE.eqv [R.pi, rkc α (rpB P 0)] (e1 := .add (.add (.mul (.const 0) (.const (mq c * invSucc P))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))) (.neg (.var 1)))
      (e2 := .add (.add (.mul (.const 0) (.const (-(mq c * invSucc P)))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))) (.neg (.var 1)))
      fun _ => by hkq,
    RE.eqv [R.pi] (e1 := .neg (.add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (mq c * invSucc P)))) (.const 0)))
      (e2 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (-(mq c * invSucc P))))) (.const 0))
      fun _ => by hkq⟩

/-- **`ρY Y = −i (Y − Ȳ)`** (`= 2 Im Y`). -/
abbrev ρY (Y : Cx) : Cx := -I * (Y + -conj Y)

/-- `conj (u Σ uⁿ) = ū Σ ūⁿ`. -/
theorem ie_conjY {u : Cx} {B m B' m' : Nat} (h : hkGeoH u B m) (h' : hkGeoH (conj u) B' m') :
    Eqv (conj (u * hkS u h)) (conj u * hkS (conj u) h') :=
  eqv_trans (conj_mul' _ _) (mul_respects (eqv_refl _) (hkS_conj h h'))

/-- **A row whose factor `u` is a Hecke point `U`** has value `ρY(U Σ Uⁿ)`. -/
theorem ie_rowU (Q a b : Nat) (sg : Bool) (j : Nat) (h1 : jInd Q b (jS Q sg (j + 1)) = 1) {U : Cx} {B m : Nat}
    (hU : hkGeoH U B m) (hp : Eqv (ieU (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) U) :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a b sg) j) (ρY (U * hkS U hU)) := by
  have hc : Eqv (ieU' (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) (conj U) :=
    eqv_trans (eqv_symm (ie_conjU _ _ _)) (ie_conj_respects hp)
  have hu := hkGeoH_congr hU (eqv_symm hp)
  have hu' := hkGeoH_congr (hkGeoH_conj hU) (eqv_symm hc)
  refine eqv_trans (ie_row Q a b sg j h1 hu hu') (mul_respects (eqv_refl _) (add_respects
    (mul_respects hp (hkS_congr _ hU hp)) (neg_respects (eqv_trans (mul_respects hc (hkS_congr _ (hkGeoH_conj hU) hc))
      (eqv_symm (ie_conjY hU (hkGeoH_conj hU)))))))

/-- **A row whose factor `u'` is a Hecke point `V`** has value `−ρY(V Σ Vⁿ)`. -/
theorem ie_rowV (Q a b : Nat) (sg : Bool) (j : Nat) (h1 : jInd Q b (jS Q sg (j + 1)) = 1) {V : Cx} {B m : Nat}
    (hV : hkGeoH V B m) (hp : Eqv (ieU' (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) V) :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a b sg) j) (-ρY (V * hkS V hV)) := by
  have hc : Eqv (ieU (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) (conj V) := by
    have e := ie_conj_respects (ie_conjU (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j))
    exact eqv_trans (eqv_symm (conj_conj' _)) (eqv_trans e (ie_conj_respects hp))
  have hu := hkGeoH_congr (hkGeoH_conj hV) (eqv_symm hc)
  have hu' := hkGeoH_congr hV (eqv_symm hp)
  refine eqv_trans (ie_row Q a b sg j h1 hu hu') ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects
    (eqv_trans (mul_respects hc (hkS_congr _ (hkGeoH_conj hV) hc)) (eqv_symm (ie_conjY hV (hkGeoH_conj hV))))
    (neg_respects (mul_respects hp (hkS_congr _ hV hp))))) ?_
  exact CE.eqv [V * hkS V hV] (e1 := .mul (.neg .ci) (.add (.conj (.var 0)) (.neg (.var 0))))
    (e2 := .neg (.mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0)))))) (fun _ => by hkce) (fun _ => by hkce)

/-! ## 3. Real parts -/

theorem ie_re_half (Z : Cx) : Eqv (ofR Z.re) (ofR (R.ofQ qhalf) * (Z + conj Z)) :=
  ⟨RE.eqv [Z.re, Z.im] (e1 := .var 0) (e2 := .add (.mul (.const qhalf) (.add (.var 0) (.var 0)))
      (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 1)))))) fun _ => by hkq,
    RE.eqv [Z.re, Z.im] (e1 := .const 0) (e2 := .add (.mul (.const qhalf) (.add (.var 1) (.neg (.var 1))))
      (.mul (.const 0) (.add (.var 0) (.var 0)))) fun _ => by hkq⟩

theorem ie_re_pi (W : Cx) : Eqv (ofR (piC * W).re) (piC * ofR W.re) :=
  ⟨RE.eqv [R.pi, W.re, W.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) fun _ => by hkq,
    RE.eqv [R.pi, W.re] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun _ => by hkq⟩

/-- **A pair of Hecke rows**: `Re(−2πi (Y_U − Y_V)) = π (ρY Y_U − ρY Y_V)`. -/
theorem ie_re_row (YU YV : Cx) : Eqv (ofR (-c2pi * (YU + -YV)).re) (piC * (ρY YU + -ρY YV)) := by
  have e : Eqv (-c2pi * (YU + -YV)) (piC * (-(ofR (R.ofQ 2) * I) * (YU + -YV))) :=
    eqv_trans (mul_respects (neg_respects hk_c2pi) (eqv_refl _)) (CE.eqv [piC, YU, YV]
      (e1 := .mul (.neg (.mul (.const 2) (.mul .ci (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      (e2 := .mul (.var 0) (.mul (.neg (.mul (.const 2) .ci)) (.add (.var 1) (.neg (.var 2))))) (fun _ => by hkce) (fun _ => by hkce))
  refine eqv_trans (ofR_respects' e.1) ?_
  refine eqv_trans (ie_re_pi _) (mul_respects (eqv_refl _) (eqv_trans (ie_re_half _) ?_))
  exact CE.eqv [YU, YV] (e1 := .mul (.const qhalf) (.add (.mul (.neg (.mul (.const 2) .ci)) (.add (.var 0) (.neg (.var 1))))
      (.conj (.mul (.neg (.mul (.const 2) .ci)) (.add (.var 0) (.neg (.var 1)))))))
    (e2 := .add (.mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0))))) (.neg (.mul (.neg .ci) (.add (.var 1) (.neg (.conj (.var 1)))))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **The upper cotangent**: `Re(−iπ(1 + 2Y)) = π ρY Y`. -/
theorem ie_re_cotU (Y : Cx) : Eqv (ofR (-(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y)).re) (piC * ρY Y) := by
  have e : Eqv (-(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y)) (piC * (-I * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y))) :=
    CE.eqv [piC, Y] (e1 := .mul (.neg (.mul .ci (.var 0))) (.add (.const 1) (.mul (.const 2) (.var 1))))
      (e2 := .mul (.var 0) (.mul (.neg .ci) (.add (.const 1) (.mul (.const 2) (.var 1))))) (fun _ => by hkce) (fun _ => by hkce)
  refine eqv_trans (ofR_respects' e.1) (eqv_trans (ie_re_pi _) (mul_respects (eqv_refl _) (eqv_trans (ie_re_half _) ?_)))
  exact CE.eqv [Y] (e1 := .mul (.const qhalf) (.add (.mul (.neg .ci) (.add (.const 1) (.mul (.const 2) (.var 0))))
      (.conj (.mul (.neg .ci) (.add (.const 1) (.mul (.const 2) (.var 0)))))))
    (e2 := .mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0))))) (fun _ => by hkce) (fun _ => by hkce)

/-- **The lower cotangent**: `Re(iπ(1 + 2Y)) = −π ρY Y`. -/
theorem ie_re_cotL (Y : Cx) : Eqv (ofR ((I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y)).re) (piC * -ρY Y) := by
  have e : Eqv ((I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y)) (piC * (I * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * Y))) :=
    CE.eqv [piC, Y] (e1 := .mul (.mul .ci (.var 0)) (.add (.const 1) (.mul (.const 2) (.var 1))))
      (e2 := .mul (.var 0) (.mul .ci (.add (.const 1) (.mul (.const 2) (.var 1))))) (fun _ => by hkce) (fun _ => by hkce)
  refine eqv_trans (ofR_respects' e.1) (eqv_trans (ie_re_pi _) (mul_respects (eqv_refl _) (eqv_trans (ie_re_half _) ?_)))
  exact CE.eqv [Y] (e1 := .mul (.const qhalf) (.add (.mul .ci (.add (.const 1) (.mul (.const 2) (.var 0))))
      (.conj (.mul .ci (.add (.const 1) (.mul (.const 2) (.var 0)))))))
    (e2 := .neg (.mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0)))))) (fun _ => by hkce) (fun _ => by hkce)

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_Wc_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_Wc_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_Wc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_Wc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_pt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_pt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_pt'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_him' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_him

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_conj_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_conj_respects

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_conjU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_conjU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_conjY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_conjY

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rowU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rowU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rowV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rowV

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_half

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_row

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_cotU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_cotU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_cotL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_cotL
