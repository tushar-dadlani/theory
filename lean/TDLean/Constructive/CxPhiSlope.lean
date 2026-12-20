/-
  TDLean.Constructive.CxPhiSlope -- **W965: a second-order (slope) interval checker for the weight of generation 3**
  (move 11).

  The first-order checkers (W940, W952, W964) enclose every piece of `Φ = R₀ + A·cos θ + B·u sin θ` on an interval of
  width `h` separately and lose `Σ |piece′|·h`; the certificate makes `Φ` almost flat (`|Φ′| ≲ 10⁻⁴` on `[0, 10]` at
  `a = 3/10`) while the pieces vary with slopes of order `10`. Here every piece `X` is carried in **slope form**
  (`Cx.PsAE`): a rational enclosure of its value `X(x₀)` at the left end and rational bounds `t·s_L ≤ X(u) − X(x₀) ≤
  t·s_H`, `t = u − x₀ ∈ [0, h]`. Products use `XY − X₀Y₀ = Y(X − X₀) + X₀(Y − Y₀)` with `t`-scaled interval products
  (`Cx.ps_mulT`), so only the slope of `Φ` itself is lost at first order and the rest is `O(h²)`:
  * `w = 1/((u − p)² + py²)`: `w − w₀ = t·(−w₀w(u + x₀ − 2p))` (**`Cx.ps_w`**);
  * `cos θ`, `sin θ` (`θ = 2au`): Taylor of order one with remainder `r²/2` (`R.taylor`, `B = 1`): **`Cx.ps_trig`**;
  * the far Weierstrass terms of a block `[x_b, x_e]`: `F(u) ≥ F_b + (u² − x_b²)·m` (each term increasing, its slope
    bounded below by `(4k+1)·w(x_e)w(x_b)`): **`Cx.ps_far`**;
  * **`Cx.ps_comb`**: the assembly `Φ(u) ≥ Φ₀,L + min(0, h·slope_L)`.
  **`Cx.ps_int`**, **`Cx.ps_covB`**, **`Cx.ps_all`** (near zero and the tail as in W964); certificates `Cx.PsCert`,
  checker **`Cx.psCertChk`**, soundness **`Cx.ps_cert_sound`** (`ε·∫|f̂|² ≤ 2 Re gWArith`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiG3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `t`-scaled interval products -/

theorem ps_lin_t {c lo hi : Q} {t Y : R} (ht : R.Le (R.ofQ 0) t) (h1 : R.Le (t * R.ofQ lo) Y) (h2 : R.Le Y (t * R.ofQ hi)) :
    R.Le (t * R.ofQ (pyLin c lo hi)) (R.ofQ c * Y) := by
  unfold pyLin
  by_cases hc : Q.Le 0 c
  · rw [if_pos hc]
    refine R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .mul (.var 0) (.const (c * lo))) (e2 := .mul (.const c) (.mul (.var 0) (.const lo)))
      fun v => by qrc)) (R.mul_le_mul_left' (R.ofQ_le hc) h1)
  · rw [if_neg hc]
    have hc' : Q.Le c 0 := Q.le_of_lt (Q.lt_of_not_le hc)
    have hn : R.Le (R.ofQ 0) (R.ofQ (-c)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (-0) by decide)) (Q.neg_le_neg' hc'))
    have m := R.mul_le_mul_left' hn h2
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg m) (R.le_of_eqv ?_))
    · exact RE.eqv [t] (e1 := .mul (.var 0) (.const (c * hi))) (e2 := .neg (.mul (.const (-c)) (.mul (.var 0) (.const hi)))) fun v => by qrc
    · exact RE.eqv [Y] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.const c) (.var 0)) fun v => by qrc

theorem ps_linU_t {c lo hi : Q} {t Y : R} (ht : R.Le (R.ofQ 0) t) (h1 : R.Le (t * R.ofQ lo) Y) (h2 : R.Le Y (t * R.ofQ hi)) :
    R.Le (R.ofQ c * Y) (t * R.ofQ (pyLinU c lo hi)) := by
  have l := ps_lin_t (c := -c) ht h1 h2
  refine R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .mul (.const c) (.var 0)) (e2 := .neg (.mul (.const (-c)) (.var 0))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg l) (R.le_of_eqv ?_))
  exact RE.eqv [t] (e1 := .neg (.mul (.var 0) (.const (pyLin (-c) lo hi)))) (e2 := .mul (.var 0) (.const (-pyLin (-c) lo hi)))
    fun v => by qrc

/-- **`t`-scaled product**: `X ∈ [a_L, a_H]`, `t·b_L ≤ Y ≤ t·b_H` ⇒ `X·Y ≥ t·qmulLo(a, b)`. -/
theorem ps_mulT {X Y t : R} {aL aH bL bH : Q} (ht : R.Le (R.ofQ 0) t) (ha1 : R.Le (R.ofQ aL) X) (ha2 : R.Le X (R.ofQ aH))
    (hb1 : R.Le (t * R.ofQ bL) Y) (hb2 : R.Le Y (t * R.ofQ bH)) : R.Le (t * R.ofQ (qmulLo aL aH bL bH)) (X * Y) := by
  have hy : R.Le (R.ofQ 0) (Y + -(t * R.ofQ bL)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const bL)) (.neg (.mul (.var 0) (.const bL))))
      fun v => by qrc)) (R.add_le_add hb1 (R.le_refl _))
  have p := R.mul_nonneg (py_dnn ha1) hy
  have l1 := ps_lin_t (c := aL) ht hb1 hb2
  have l2 := R.mul_le_mul_left' ht (py_lin (c := bL) ha1 ha2)
  have key : R.Le (t * R.ofQ (pyLin aL bL bH) + t * R.ofQ (pyLin bL aL aH) + -(t * R.ofQ (aL * bL)) + R.ofQ 0)
      (R.ofQ aL * Y + t * (R.ofQ bL * X) + -(t * R.ofQ (aL * bL)) + (X + -R.ofQ aL) * (Y + -(t * R.ofQ bL))) :=
    R.add_le_add (R.add_le_add (R.add_le_add l1 l2) (R.le_refl _)) p
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans key (R.le_of_eqv ?_))
  · exact RE.eqv [t] (e1 := .mul (.var 0) (.const (qmulLo aL aH bL bH)))
      (e2 := .add (.add (.add (.mul (.var 0) (.const (pyLin aL bL bH))) (.mul (.var 0) (.const (pyLin bL aL aH))))
        (.neg (.mul (.var 0) (.const (aL * bL))))) (.const 0)) fun v => by unfold qmulLo; qrc
  · exact RE.eqv [X, Y, t] (e1 := .add (.add (.add (.mul (.const aL) (.var 1)) (.mul (.var 2) (.mul (.const bL) (.var 0))))
        (.neg (.mul (.var 2) (.const (aL * bL))))) (.mul (.add (.var 0) (.neg (.const aL))) (.add (.var 1) (.neg (.mul (.var 2) (.const bL))))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem ps_mulTH {X Y t : R} {aL aH bL bH : Q} (ht : R.Le (R.ofQ 0) t) (ha1 : R.Le (R.ofQ aL) X) (ha2 : R.Le X (R.ofQ aH))
    (hb1 : R.Le (t * R.ofQ bL) Y) (hb2 : R.Le Y (t * R.ofQ bH)) : R.Le (X * Y) (t * R.ofQ (qmulHi aL aH bL bH)) := by
  have n1 : R.Le (t * R.ofQ (-bH)) (-Y) := R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .mul (.var 0) (.const (-bH)))
    (e2 := .neg (.mul (.var 0) (.const bH))) fun v => by qrc)) (R.neg_le_neg hb2)
  have n2 : R.Le (-Y) (t * R.ofQ (-bL)) := R.le_trans (R.neg_le_neg hb1) (R.le_of_eqv (RE.eqv [t] (e1 := .neg (.mul (.var 0) (.const bL)))
    (e2 := .mul (.var 0) (.const (-bL))) fun v => by qrc))
  have l := ps_mulT ht ha1 ha2 n1 n2
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, Y] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg l) (R.le_of_eqv ?_))
  exact RE.eqv [t] (e1 := .neg (.mul (.var 0) (.const (qmulLo aL aH (-bH) (-bL))))) (e2 := .mul (.var 0) (.const (qmulHi aL aH bL bH)))
    fun v => by unfold qmulHi; qrc

/-! ## Slope forms -/

/-- Rational data of a slope form: value enclosure at `x₀`, slope bounds. -/
structure PsQ where
  vL : Q
  vH : Q
  sL : Q
  sH : Q

/-- **Slope form**: `X₀ ∈ [v_L, v_H]`, `t·s_L ≤ X_u − X₀ ≤ t·s_H`. -/
structure PsAE (t X0 Xu : R) (x : PsQ) : Prop where
  v1 : R.Le (R.ofQ x.vL) X0
  v2 : R.Le X0 (R.ofQ x.vH)
  s1 : R.Le (t * R.ofQ x.sL) (Xu + -X0)
  s2 : R.Le (Xu + -X0) (t * R.ofQ x.sH)

def psZ : PsQ := ⟨0, 0, 0, 0⟩

theorem ps_zero (t : R) : PsAE t (R.ofQ 0) (R.ofQ 0) psZ :=
  ⟨R.le_refl _, R.le_refl _, R.le_of_eqv (RE.eqv [t] (e1 := .mul (.var 0) (.const 0)) (e2 := .add (.const 0) (.neg (.const 0)))
    fun v => by qrc), R.le_of_eqv (RE.eqv [t] (e2 := .mul (.var 0) (.const 0)) (e1 := .add (.const 0) (.neg (.const 0))) fun v => by qrc)⟩


theorem ps_tmul (t : R) (a b : Q) : R.Eqv (t * R.ofQ a + t * R.ofQ b) (t * R.ofQ (a + b)) :=
  RE.eqv [t] (e1 := .add (.mul (.var 0) (.const a)) (.mul (.var 0) (.const b))) (e2 := .mul (.var 0) (.const (a + b))) fun v => by qrc

theorem ps_tdn {t : R} (ht : R.Le (R.ofQ 0) t) (P : Nat) (q : Q) : R.Le (t * R.ofQ (rdn P q)) (t * R.ofQ q) :=
  R.mul_le_mul_left' ht (R.ofQ_le (rdn_le P q))

theorem ps_tup {t : R} (ht : R.Le (R.ofQ 0) t) (P : Nat) (q : Q) : R.Le (t * R.ofQ q) (t * R.ofQ (rup P q)) :=
  R.mul_le_mul_left' ht (R.ofQ_le (rup_ge P q))

def psAdd (P : Nat) (x y : PsQ) : PsQ := ⟨rdn P (x.vL + y.vL), rup P (x.vH + y.vH), rdn P (x.sL + y.sL), rup P (x.sH + y.sH)⟩

theorem ps_add (P : Nat) {t X0 Xu Y0 Yu : R} (ht : R.Le (R.ofQ 0) t) {x y : PsQ} (hx : PsAE t X0 Xu x) (hy : PsAE t Y0 Yu y) :
    PsAE t (X0 + Y0) (Xu + Yu) (psAdd P x y) := by
  have e : R.Eqv ((Xu + -X0) + (Yu + -Y0)) (Xu + Yu + -(X0 + Y0)) :=
    RE.eqv [X0, Xu, Y0, Yu] (e2 := .add (.add (.var 1) (.var 3)) (.neg (.add (.var 0) (.var 2))))
      (e1 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 3) (.neg (.var 2)))) fun v => by qrc
  refine ⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR hx.v1 hy.v1), R.le_trans (py_addR' hx.v2 hy.v2) (R.ofQ_le (rup_ge P _)), ?_, ?_⟩
  · exact R.le_trans (ps_tdn ht P _) (R.le_trans (R.le_of_eqv (R.eqv_symm (ps_tmul t _ _)))
      (R.le_trans (R.add_le_add hx.s1 hy.s1) (R.le_of_eqv e)))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add hx.s2 hy.s2)
      (R.le_trans (R.le_of_eqv (ps_tmul t _ _)) (ps_tup ht P _)))

/-- `c·X` for a rational `c`. -/
def psCmul (c : Q) (x : PsQ) : PsQ := ⟨pyLin c x.vL x.vH, pyLinU c x.vL x.vH, pyLin c x.sL x.sH, pyLinU c x.sL x.sH⟩

theorem ps_cmul (c : Q) {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x : PsQ} (hx : PsAE t X0 Xu x) :
    PsAE t (R.ofQ c * X0) (R.ofQ c * Xu) (psCmul c x) := by
  have e : R.Eqv (R.ofQ c * (Xu + -X0)) (R.ofQ c * Xu + -(R.ofQ c * X0)) :=
    RE.eqv [X0, Xu] (e1 := .mul (.const c) (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.mul (.const c) (.var 1)) (.neg (.mul (.const c) (.var 0)))) fun v => by qrc
  exact ⟨py_lin hx.v1 hx.v2, py_linU hx.v1 hx.v2, R.le_trans (ps_lin_t ht hx.s1 hx.s2) (R.le_of_eqv e),
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) (ps_linU_t ht hx.s1 hx.s2)⟩

/-- `E·X` for a real constant `E ∈ [e_L, e_H]`. -/
def psCmulI (P : Nat) (eL eH : Q) (x : PsQ) : PsQ :=
  ⟨rdn P (qmulLo eL eH x.vL x.vH), rup P (qmulHi eL eH x.vL x.vH), rdn P (qmulLo eL eH x.sL x.sH), rup P (qmulHi eL eH x.sL x.sH)⟩

theorem ps_cmulI (P : Nat) {E : R} {eL eH : Q} (he1 : R.Le (R.ofQ eL) E) (he2 : R.Le E (R.ofQ eH)) {t X0 Xu : R}
    (ht : R.Le (R.ofQ 0) t) {x : PsQ} (hx : PsAE t X0 Xu x) : PsAE t (E * X0) (E * Xu) (psCmulI P eL eH x) := by
  have e : R.Eqv (E * (Xu + -X0)) (E * Xu + -(E * X0)) :=
    RE.eqv [X0, Xu, E] (e1 := .mul (.var 2) (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 2) (.var 0)))) fun v => by qrc
  exact ⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_mulLo he1 he2 hx.v1 hx.v2), R.le_trans (py_mulHi he1 he2 hx.v1 hx.v2) (R.ofQ_le (rup_ge P _)),
    R.le_trans (ps_tdn ht P _) (R.le_trans (ps_mulT ht he1 he2 hx.s1 hx.s2) (R.le_of_eqv e)),
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (ps_mulTH ht he1 he2 hx.s1 hx.s2) (ps_tup ht P _))⟩

def psNeg (x : PsQ) : PsQ := ⟨-x.vH, -x.vL, -x.sH, -x.sL⟩

theorem ps_neg {t X0 Xu : R} {x : PsQ} (hx : PsAE t X0 Xu x) : PsAE t (-X0) (-Xu) (psNeg x) := by
  have e : R.Eqv (-(Xu + -X0)) (-Xu + -(-X0)) :=
    RE.eqv [X0, Xu] (e1 := .neg (.add (.var 1) (.neg (.var 0)))) (e2 := .add (.neg (.var 1)) (.neg (.neg (.var 0)))) fun v => by qrc
  have tn : ∀ q : Q, R.Eqv (t * R.ofQ (-q)) (-(t * R.ofQ q)) := fun q =>
    RE.eqv [t] (e1 := .mul (.var 0) (.const (-q))) (e2 := .neg (.mul (.var 0) (.const q))) fun v => by qrc
  exact ⟨py_negb hx.v2, py_negb' hx.v1, R.le_trans (R.le_of_eqv (tn _)) (R.le_trans (R.neg_le_neg hx.s2) (R.le_of_eqv e)),
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.neg_le_neg hx.s1) (R.le_of_eqv (R.eqv_symm (tn _))))⟩

def psConst (c : Q) (x : PsQ) : PsQ := ⟨c + x.vL, c + x.vH, x.sL, x.sH⟩

theorem ps_const (c : Q) {t X0 Xu : R} {x : PsQ} (hx : PsAE t X0 Xu x) : PsAE t (R.ofQ c + X0) (R.ofQ c + Xu) (psConst c x) := by
  have e : R.Eqv (Xu + -X0) (R.ofQ c + Xu + -(R.ofQ c + X0)) :=
    RE.eqv [X0, Xu] (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .add (.add (.const c) (.var 1)) (.neg (.add (.const c) (.var 0))))
      fun v => by qrc
  exact ⟨py_addR (R.le_refl _) hx.v1, py_addR' (R.le_refl _) hx.v2, R.le_trans hx.s1 (R.le_of_eqv e),
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) hx.s2⟩

/-- The whole-interval enclosure of `X_u` for `t ∈ [0, h]`. -/
def psWh (x : PsQ) (h : Q) : Q × Q := (x.vL + pyLin x.sL 0 h, x.vH + pyLinU x.sH 0 h)

theorem ps_wh {t X0 Xu : R} {x : PsQ} (hx : PsAE t X0 Xu x) {h : Q} (ht : R.Le (R.ofQ 0) t) (hth : R.Le t (R.ofQ h)) :
    R.Le (R.ofQ (psWh x h).1) Xu ∧ R.Le Xu (R.ofQ (psWh x h).2) := by
  have e : R.Eqv (X0 + (Xu + -X0)) Xu := RE.eqv [X0, Xu] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
    fun v => by qrc
  have c : ∀ q : Q, R.Eqv (t * R.ofQ q) (R.ofQ q * t) := fun q =>
    RE.eqv [t] (e1 := .mul (.var 0) (.const q)) (e2 := .mul (.const q) (.var 0)) fun v => by qrc
  constructor
  · exact R.le_trans (py_addR hx.v1 (R.le_trans (py_lin ht hth) (R.le_trans (R.le_of_eqv (R.eqv_symm (c _))) hx.s1))) (R.le_of_eqv e)
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (py_addR' hx.v2 (R.le_trans hx.s2 (R.le_trans (R.le_of_eqv (c _)) (py_linU ht hth))))

/-- `X·Y` with a whole-interval enclosure `yw` of `Y_u`. -/
def psMul (P : Nat) (x y : PsQ) (yw : Q × Q) : PsQ :=
  ⟨rdn P (qmulLo x.vL x.vH y.vL y.vH), rup P (qmulHi x.vL x.vH y.vL y.vH),
   rdn P (qmulLo yw.1 yw.2 x.sL x.sH + qmulLo x.vL x.vH y.sL y.sH), rup P (qmulHi yw.1 yw.2 x.sL x.sH + qmulHi x.vL x.vH y.sL y.sH)⟩

theorem ps_mul (P : Nat) {t X0 Xu Y0 Yu : R} (ht : R.Le (R.ofQ 0) t) {x y : PsQ} {yw : Q × Q} (hx : PsAE t X0 Xu x)
    (hy : PsAE t Y0 Yu y) (hw1 : R.Le (R.ofQ yw.1) Yu) (hw2 : R.Le Yu (R.ofQ yw.2)) :
    PsAE t (X0 * Y0) (Xu * Yu) (psMul P x y yw) := by
  have e : R.Eqv (Yu * (Xu + -X0) + X0 * (Yu + -Y0)) (Xu * Yu + -(X0 * Y0)) :=
    RE.eqv [X0, Xu, Y0, Yu] (e1 := .add (.mul (.var 3) (.add (.var 1) (.neg (.var 0)))) (.mul (.var 0) (.add (.var 3) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrc
  refine ⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_mulLo hx.v1 hx.v2 hy.v1 hy.v2), R.le_trans (py_mulHi hx.v1 hx.v2 hy.v1 hy.v2)
    (R.ofQ_le (rup_ge P _)), ?_, ?_⟩
  · exact R.le_trans (ps_tdn ht P _) (R.le_trans (R.le_of_eqv (R.eqv_symm (ps_tmul t _ _))) (R.le_trans (R.add_le_add
      (ps_mulT ht hw1 hw2 hx.s1 hx.s2) (ps_mulT ht hx.v1 hx.v2 hy.s1 hy.s2)) (R.le_of_eqv e)))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add (ps_mulTH ht hw1 hw2 hx.s1 hx.s2)
      (ps_mulTH ht hx.v1 hx.v2 hy.s1 hy.s2)) (R.le_trans (R.le_of_eqv (ps_tmul t _ _)) (ps_tup ht P _)))

/-! ## The kernel factor `w = 1/((u − p)² + py²)` in slope form -/

theorem ps_wone {px py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (u : R) :
    R.Eqv (pzw px py m u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ (py * py))) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (ofQ_mul2 _ _))) (pzw_dsq (pzw_hyp hm u))

theorem ps_wenc {px py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (P : Nat) {sL sH : Q} {u : R}
    (h1 : R.Le (R.ofQ sL) ((u + -R.ofQ px) * (u + -R.ofQ px))) (h2 : R.Le ((u + -R.ofQ px) * (u + -R.ofQ px)) (R.ofQ sH))
    (hok : pzWOK P sL sH py = true) :
    (R.Le (R.ofQ (pxWL P sH py)) (pzw px py m u) ∧ R.Le (pzw px py m u) (R.ofQ (pxWH P sL py))) ∧ Q.Le 0 (pxWL P sH py) := by
  simp only [pzWOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cH, cL, hwL, hwH⟩ := hok
  exact ⟨px_wb (ps_wone hm u) (pzw_nn _ _ _ u) h1 h2 cH cL hwL hwH, hwL⟩

/-- The identity `w(u) − w(x₀) = (u − x₀)·(−w(x₀)w(u)(u + x₀ − 2p))`. -/
theorem ps_wid (px py : Q) (x0 : Q) (u w0 wu : R)
    (h0 : R.Eqv (w0 * ((R.ofQ x0 + -R.ofQ px) * (R.ofQ x0 + -R.ofQ px) + R.ofQ (py * py))) (R.ofQ 1))
    (hu : R.Eqv (wu * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ (py * py))) (R.ofQ 1)) :
    R.Eqv (wu + -w0) ((u + -R.ofQ x0) * (-((w0 * wu) * (u + R.ofQ (x0 + -(px + px)))))) := by
  generalize hd0 : (R.ofQ x0 + -R.ofQ px) * (R.ofQ x0 + -R.ofQ px) + R.ofQ (py * py) = d0 at h0
  generalize hdu : (u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ (py * py) = du at hu
  have z0 : R.Eqv (w0 * d0 + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects h0 (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have zu : R.Eqv (wu * du + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects hu (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have ex : R.Eqv (w0 * (wu * du + -R.ofQ 1) + -(wu * (w0 * d0 + -R.ofQ 1))) (R.ofQ 0) := by
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) zu) (R.neg_respects (R.mul_respects (R.eqv_refl _) z0))) ?_
    exact RE.eqv [w0, wu] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (e2 := .const 0) fun v => by qrc
  subst hd0 hdu
  refine R.eqv_trans ?_ (R.eqv_trans (R.add_respects (R.eqv_refl ((u + -R.ofQ x0) * (-((w0 * wu) * (u + R.ofQ (x0 + -(px + px)))))))
    ex) ?_)
  · exact RE.eqv [u, w0, wu]
      (e1 := .add (.var 2) (.neg (.var 1)))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const x0))) (.neg (.mul (.mul (.var 1) (.var 2)) (.add (.var 0) (.const (x0 + -(px + px)))))))
        (.add (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.add (.var 0) (.neg (.const px))) (.add (.var 0) (.neg (.const px))))
            (.const (py * py)))) (.neg (.const 1))))
          (.neg (.mul (.var 2) (.add (.mul (.var 1) (.add (.mul (.add (.const x0) (.neg (.const px))) (.add (.const x0) (.neg (.const px))))
            (.const (py * py)))) (.neg (.const 1))))))) fun v => by qrc
  · exact RE.eqv [(u + -R.ofQ x0) * (-((w0 * wu) * (u + R.ofQ (x0 + -(px + px)))))] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      fun v => by qrc

abbrev psWqL (P : Nat) (x0 x1 p py : Q) : Q := rdn P (pxWL P (pzSqH x0 x0 p) py * pxWL P (pzSqH x0 x1 p) py)
abbrev psWqH (P : Nat) (x0 x1 p py : Q) : Q := rup P (pxWH P (pzSqL x0 x0 p) py * pxWH P (pzSqL x0 x1 p) py)

/-- The slope form of `w_{p,py}` on `[x₀, x₁]`: value at `x₀`, slope `−w₀w(u + x₀ − 2p)`. -/
def psWq (P : Nat) (x0 x1 p py : Q) : PsQ :=
  ⟨pxWL P (pzSqH x0 x0 p) py, pxWH P (pzSqL x0 x0 p) py,
   rdn P (-(qmulHi (psWqL P x0 x1 p py) (psWqH P x0 x1 p py) (x0 + (x0 + -(p + p))) (x1 + (x0 + -(p + p))))),
   rup P (-(qmulLo (psWqL P x0 x1 p py) (psWqH P x0 x1 p py) (x0 + (x0 + -(p + p))) (x1 + (x0 + -(p + p)))))⟩

def psWok (P : Nat) (x0 x1 p py : Q) : Bool :=
  pzWOK P (pzSqL x0 x0 p) (pzSqH x0 x0 p) py && pzWOK P (pzSqL x0 x1 p) (pzSqH x0 x1 p) py

theorem ps_w {px py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (P : Nat) {x0 x1 : Q} {u : R}
    (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) (hok : psWok P x0 x1 px py = true) :
    PsAE (u + -R.ofQ x0) (pzw px py m (R.ofQ x0)) (pzw px py m u) (psWq P x0 x1 px py) := by
  simp only [psWok, Bool.and_eq_true] at hok
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
  have W0 := ps_wenc (m := m) hm P (u := R.ofQ x0) (pz_sqL (R.le_refl (R.ofQ x0)) (R.le_refl _)) (pz_sqH (R.le_refl (R.ofQ x0)) (R.le_refl _)) hok.1
  have Wu := ps_wenc (m := m) hm P (pz_sqL hu0 hu1) (pz_sqH hu0 hu1) hok.2
  have w00 : R.Le (R.ofQ 0) (pzw px py m (R.ofQ x0)) := pzw_nn _ _ _ _
  have wu0 : R.Le (R.ofQ 0) (pzw px py m u) := pzw_nn _ _ _ _
  have qL : R.Le (R.ofQ (psWqL P x0 x1 px py)) (pzw px py m (R.ofQ x0) * pzw px py m u) :=
    R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 W0.1.1 Wu.1.1 w00 (R.ofQ_le Wu.2)))
  have qH : R.Le (pzw px py m (R.ofQ x0) * pzw px py m u) (R.ofQ (psWqH P x0 x1 px py)) :=
    R.le_trans (rmul_le2 W0.1.2 Wu.1.2 (R.le_trans w00 W0.1.2) wu0) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
      (R.ofQ_le (rup_ge P _)))
  have gL : R.Le (R.ofQ (x0 + (x0 + -(px + px)))) (u + R.ofQ (x0 + -(px + px))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hu0 (R.le_refl _))
  have gH : R.Le (u + R.ofQ (x0 + -(px + px))) (R.ofQ (x1 + (x0 + -(px + px)))) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv R.ofQ_add)
  have nL := R.le_trans (R.ofQ_le (rdn_le P _)) (py_negb (py_mulHi qL qH gL gH))
  have nH := R.le_trans (py_negb' (py_mulLo qL qH gL gH)) (R.ofQ_le (rup_ge P _))
  have id := ps_wid px py x0 u _ _ (ps_wone hm (R.ofQ x0)) (ps_wone hm u)
  exact ⟨W0.1.1, W0.1.2, R.le_trans (R.mul_le_mul_left' ht nL) (R.le_of_eqv (R.eqv_symm id)),
    R.le_trans (R.le_of_eqv id) (R.mul_le_mul_left' ht nH)⟩

/-! ## The reciprocal conditions hold automatically -/

theorem pz_sqL_nn (x0 x1 p : Q) : Q.Le 0 (pzSqL x0 x1 p) := by
  unfold pzSqL
  split
  · exact pz_sq0 _
  · split
    · exact pz_sq0 _
    · exact Q.le_refl _

theorem pz_sqH_nn (x0 x1 p : Q) : Q.Le 0 (pzSqH x0 x1 p) := pz_sq0 _

theorem ps_py2 {py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) : Q.Lt 0 (py * py) := by
  have hz : py.num ≠ 0 := by
    intro h0
    have e : Q.Eqv (mq (m * m) * (py * py)) 0 := by
      unfold Q.Eqv; simp only [mul_num, h0, Int.mul_zero, Int.zero_mul, show (0 : Q).num = 0 from rfl]
    exact absurd (Q.le_trans hm (Q.le_of_eqv e)) (by decide)
  unfold Q.Lt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_one,
    Int.zero_mul, Int.mul_one]
  rcases Int.lt_or_gt_of_ne hz with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

theorem ps_pos {s q : Q} (hs : Q.Le 0 s) (hq : Q.Lt 0 q) : Q.Lt 0 (s + q) :=
  Q.lt_of_lt_of_le hq (Q.le_add_of_nonneg_left hs)

theorem ps_qinv {h : Q} (hp : Q.Lt 0 h) : Q.Eqv (qinvS h * h) 1 ∧ Q.Le 0 (qinvS h) := by
  have hn : 0 < h.num := by
    unfold Q.Lt at hp; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_one, Int.zero_mul,
      Int.mul_one] at hp; exact hp
  unfold qinvS; rw [dif_pos hn]
  refine ⟨?_, ?_⟩
  · unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    rw [Int.toNat_of_nonneg (Int.le_of_lt hn)]; simp only [Int.natCast_one, Int.mul_one, Int.one_mul]; exact Int.mul_comm _ _
  · unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg _

/-- **Rounded reciprocals**: `rup(1/h)·h ≥ 1`, `rdn(1/h)·h ≤ 1`, both `≥ 0`, for `h > 0`. -/
theorem ps_recip (P : Nat) {h : Q} (hp : Q.Lt 0 h) :
    Q.Le 1 (rup P (qinvS h) * h) ∧ Q.Le (rdn P (qinvS h) * h) 1 ∧ Q.Le 0 (rdn P (qinvS h)) ∧ Q.Le 0 (rup P (qinvS h)) := by
  obtain ⟨e, q0⟩ := ps_qinv hp
  have h0 : Q.Le 0 h := Q.le_of_lt hp
  refine ⟨Q.le_of_eqv_of_le e (Q.mul_le_mul q0 (rup_ge P _) h0 (Q.le_refl h)),
    Q.le_trans (Q.mul_le_mul (rdn_nonneg P q0) (rdn_le P _) h0 (Q.le_refl h)) (Q.le_of_eqv e), rdn_nonneg P q0,
    Q.le_trans q0 (rup_ge P _)⟩

theorem pz_wok_of (P : Nat) {sL sH py : Q} (hL : Q.Lt 0 (sL + py * py)) (hH : Q.Lt 0 (sH + py * py)) :
    pzWOK P sL sH py = true := by
  have a := ps_recip P hL
  have b := ps_recip P hH
  simp only [pzWOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a.1, b.2.1, b.2.2.1, a.2.2.2⟩

theorem ps_wok {py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (P : Nat) (x0 x1 p : Q) :
    psWok P x0 x1 p py = true := by
  have q := ps_py2 hm
  simp only [psWok, Bool.and_eq_true]
  exact ⟨pz_wok_of P (ps_pos (pz_sqL_nn _ _ _) q) (ps_pos (pz_sqH_nn _ _ _) q),
    pz_wok_of P (ps_pos (pz_sqL_nn _ _ _) q) (ps_pos (pz_sqH_nn _ _ _) q)⟩

/-! ## The coefficient sums in slope form -/

/-- Exponential atoms: slope forms of `pyXA L` (coefficient of `cos θ`) and `pyXB L` (of `u sin θ`). -/
def psXs (P : Nat) (x0 x1 : Q) : List WbX → PsQ × PsQ
  | [] => (psZ, psZ)
  | e :: L => (fun w r => (psAdd P (psCmul (e.c * -e.py) w) r.1, psAdd P (psCmul (-e.c) w) r.2)) (psWq P x0 x1 0 e.py) (psXs P x0 x1 L)

def psXsOK (P : Nat) (x0 x1 : Q) : List WbX → Bool
  | [] => true
  | e :: L => decide (Q.Le (invSucc 0) (mq ((e.E + 1) * (e.E + 1)) * (e.py * e.py))) && psXsOK P x0 x1 L

theorem ps_xs (P : Nat) {x0 x1 : Q} {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    ∀ L : List WbX, psXsOK P x0 x1 L = true →
    PsAE (u + -R.ofQ x0) (pyXA L (R.ofQ x0)) (pyXA L u) (psXs P x0 x1 L).1 ∧
    PsAE (u + -R.ofQ x0) (pyXB L (R.ofQ x0)) (pyXB L u) (psXs P x0 x1 L).2
  | [], _ => ⟨ps_zero _, ps_zero _⟩
  | e :: L, h => by
    simp only [psXsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
    have w := ps_w (m := e.E + 1) h.1 P hu0 hu1 (ps_wok h.1 P x0 x1 0)
    have r := ps_xs P hu0 hu1 L h.2
    exact ⟨ps_add P ht (ps_cmul (e.c * -e.py) ht w) r.1, ps_add P ht (ps_cmul (-e.c) ht w) r.2⟩

/-- Oscillatory pairs: slope forms of `pzYA Y` and `pzYB Y`. -/
def psYs (P : Nat) (x0 x1 : Q) : List WbY → PsQ × PsQ
  | [] => (psZ, psZ)
  | e :: Y => (fun w1 w2 r => (fun S Pm => (psAdd P (psCmul (e.c * -e.py) S) r.1,
        psAdd P (psCmul e.c (psAdd P (psCmul (mq 4 * (e.om * e.om)) Pm) (psNeg S))) r.2))
      (psAdd P w1 w2) (psMul P w1 w2 (psWh w2 (x1 + -x0))))
    (psWq P x0 x1 e.om e.py) (psWq P x0 x1 (-e.om) e.py) (psYs P x0 x1 Y)

theorem ps_ys (P : Nat) {x0 x1 : Q} {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    ∀ Y : List WbY,
    PsAE (u + -R.ofQ x0) (pzYA Y (R.ofQ x0)) (pzYA Y u) (psYs P x0 x1 Y).1 ∧
    PsAE (u + -R.ofQ x0) (pzYB Y (R.ofQ x0)) (pzYB Y u) (psYs P x0 x1 Y).2
  | [] => ⟨ps_zero _, ps_zero _⟩
  | e :: Y => by
    have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
    have hth : R.Le (u + -R.ofQ x0) (R.ofQ (x1 + -x0)) :=
      R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (pz_ofQsub x1 x0)))
    have w1 := ps_w e.hm P hu0 hu1 (ps_wok e.hm P x0 x1 e.om)
    have w2 := ps_w e.hm P hu0 hu1 (ps_wok e.hm P x0 x1 (-e.om))
    have r := ps_ys P hu0 hu1 Y
    have S := ps_add P ht w1 w2
    have Pm := ps_mul P ht w1 w2 (ps_wh w2 ht hth).1 (ps_wh w2 ht hth).2
    exact ⟨ps_add P ht (ps_cmul (e.c * -e.py) ht S) r.1,
      ps_add P ht (ps_cmul e.c ht (ps_add P ht (ps_cmul (mq 4 * (e.om * e.om)) ht Pm) (ps_neg S))) r.2⟩

/-- The near Weierstrass terms `k ≤ K₀`: slope form of `pxWs K₀`. -/
def psWs (P : Nat) (x0 x1 : Q) : Nat → PsQ
  | 0 => psConst (invSucc 0) (psCmul (-(mq (4 * 0) + 1)) (psWq P x0 x1 0 (psy 0)))
  | K + 1 => psAdd P (psWs P x0 x1 K) (psConst (invSucc (K + 1)) (psCmul (-(mq (4 * (K + 1)) + 1)) (psWq P x0 x1 0 (psy (K + 1)))))

theorem ps_wsn (P : Nat) {x0 x1 : Q} {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    ∀ K, PsAE (u + -R.ofQ x0) (pxWs K (R.ofQ x0)) (pxWs K u) (psWs P x0 x1 K)
  | 0 => ps_const _ (ps_cmul _ (py_dnn hu0) (ps_w (m := 1 + 1) (wf_q4 0) P hu0 hu1 (ps_wok (wf_q4 0) P x0 x1 0)))
  | K + 1 => ps_add P (py_dnn hu0) (ps_wsn P hu0 hu1 K) (ps_const _ (ps_cmul _ (py_dnn hu0)
      (ps_w (m := 1 + 1) (wf_q4 (K + 1)) P hu0 hu1 (ps_wok (wf_q4 (K + 1)) P x0 x1 0))))

/-! ## `cos θ`, `sin θ` and `u sin θ` in slope form -/

/-- **Taylor of order one for `cos` with remainder `r²/2`.** -/
theorem ps_cos_tay {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (hxy : R.Le x y) :
    R.Le (R.abs (R.cos y + -(R.cos x + -R.sin x * (y + -x)))) (R.ofQ (invSucc 1) * ((y + -x) * (y + -x))) := by
  have T := R.taylor hM hx 1 (fun k => R.sinD (k + 1)) (fun _ => trigω M) (B := 1) (by decide)
    (fun k => R.sinD_hasDeriv M (k + 1)) (fun k _ _ h => R.sinD_respects (k + 1) h)
    (fun t _ _ => by show R.Le (R.abs (-R.cos t)) (R.ofQ 1); exact R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_cos_le_one t))
    y hy hxy
  refine R.le_trans (R.le_of_eqv (R.abs_respects ?_)) (R.le_trans T (R.le_of_eqv ?_))
  · show R.Eqv (R.cos y + -(R.cos x + -R.sin x * (y + -x)))
      (R.cos y + -(R.cos x * R.ofQ 1 + -R.sin x * (R.ofQ 1 * ((y + -x) * R.ofQ (invSucc 0)))))
    exact RE.eqv [R.cos y, R.cos x, R.sin x, y, x]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.mul (.neg (.var 2)) (.add (.var 3) (.neg (.var 4)))))))
      (e2 := .add (.var 0) (.neg (.add (.mul (.var 1) (.const 1)) (.mul (.neg (.var 2))
        (.mul (.const 1) (.mul (.add (.var 3) (.neg (.var 4))) (.const (invSucc 0)))))))) fun v => by qrc
  · show R.Eqv (R.ofQ 1 * (R.ofQ 1 * ((y + -x) * R.ofQ (invSucc 0)) * ((y + -x) * R.ofQ (invSucc 1))))
      (R.ofQ (invSucc 1) * ((y + -x) * (y + -x)))
    exact RE.eqv [y, x] (e1 := .mul (.const 1) (.mul (.mul (.const 1) (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc 0))))
        (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc 1)))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc

/-- **Taylor of order one for `sin` with remainder `r²/2`.** -/
theorem ps_sin_tay {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (hxy : R.Le x y) :
    R.Le (R.abs (R.sin y + -(R.sin x + R.cos x * (y + -x)))) (R.ofQ (invSucc 1) * ((y + -x) * (y + -x))) := by
  have T := R.taylor hM hx 1 R.sinD (fun _ => trigω M) (B := 1) (by decide)
    (R.sinD_hasDeriv M) (fun k _ _ h => R.sinD_respects k h)
    (fun t _ _ => by show R.Le (R.abs (-R.sin t)) (R.ofQ 1); exact R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_sin_le_one t))
    y hy hxy
  refine R.le_trans (R.le_of_eqv (R.abs_respects ?_)) (R.le_trans T (R.le_of_eqv ?_))
  · show R.Eqv (R.sin y + -(R.sin x + R.cos x * (y + -x)))
      (R.sin y + -(R.sin x * R.ofQ 1 + R.cos x * (R.ofQ 1 * ((y + -x) * R.ofQ (invSucc 0)))))
    exact RE.eqv [R.sin y, R.sin x, R.cos x, y, x]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.mul (.var 2) (.add (.var 3) (.neg (.var 4)))))))
      (e2 := .add (.var 0) (.neg (.add (.mul (.var 1) (.const 1)) (.mul (.var 2)
        (.mul (.const 1) (.mul (.add (.var 3) (.neg (.var 4))) (.const (invSucc 0)))))))) fun v => by qrc
  · show R.Eqv (R.ofQ 1 * (R.ofQ 1 * ((y + -x) * R.ofQ (invSucc 0)) * ((y + -x) * R.ofQ (invSucc 1))))
      (R.ofQ (invSucc 1) * ((y + -x) * (y + -x)))
    exact RE.eqv [y, x] (e1 := .mul (.const 1) (.mul (.mul (.const 1) (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc 0))))
        (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc 1)))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc

/-- From a first-order Taylor bound to slope bounds: `F_u − F₀ = D₀ r + E`, `|E| ≤ r²/2`, `0 ≤ r = k t ≤ ρ`. -/
theorem ps_tay_slope {F0 Fu D0 r t : R} {k ρ dL dH : Q} (ht : R.Le (R.ofQ 0) t) (hk : Q.Le 0 k) (hr : R.Eqv r (R.ofQ k * t))
    (hrρ : R.Le r (R.ofQ ρ)) (hT : R.Le (R.abs (Fu + -(F0 + D0 * r))) (R.ofQ (invSucc 1) * (r * r)))
    (hd1 : R.Le (R.ofQ dL) D0) (hd2 : R.Le D0 (R.ofQ dH)) :
    R.Le (t * R.ofQ (k * (dL + -(ρ * invSucc 1)))) (Fu + -F0) ∧ R.Le (Fu + -F0) (t * R.ofQ (k * (dH + ρ * invSucc 1))) := by
  have hr0 : R.Le (R.ofQ 0) r := R.le_trans (R.mul_nonneg (R.ofQ_le hk) ht) (R.le_of_eqv (R.eqv_symm hr))
  have rr : R.Le (R.ofQ (invSucc 1) * (r * r)) (R.ofQ (invSucc 1) * (r * R.ofQ ρ)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_left' hr0 hrρ)
  have hE := R.le_trans hT rr
  have e : R.Eqv (Fu + -F0) (D0 * r + (Fu + -(F0 + D0 * r))) :=
    RE.eqv [Fu, F0, D0, r] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.mul (.var 2) (.var 3)) (.add (.var 0) (.neg (.add (.var 1) (.mul (.var 2) (.var 3)))))) fun v => by qrc
  have ek : ∀ d : Q, R.Eqv (R.ofQ d * r + R.ofQ (invSucc 1) * (r * R.ofQ ρ) * R.ofQ (-1)) (t * R.ofQ (k * (d + -(ρ * invSucc 1)))) :=
    fun d => by
      refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hr) (R.mul_respects (R.mul_respects (R.eqv_refl _)
        (R.mul_respects hr (R.eqv_refl _))) (R.eqv_refl _))) ?_
      exact RE.eqv [t] (e1 := .add (.mul (.const d) (.mul (.const k) (.var 0)))
          (.mul (.mul (.const (invSucc 1)) (.mul (.mul (.const k) (.var 0)) (.const ρ))) (.const (-1))))
        (e2 := .mul (.var 0) (.const (k * (d + -(ρ * invSucc 1))))) fun v => by qrc
  have ek' : ∀ d : Q, R.Eqv (R.ofQ d * r + R.ofQ (invSucc 1) * (r * R.ofQ ρ)) (t * R.ofQ (k * (d + ρ * invSucc 1))) :=
    fun d => by
      refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hr) (R.mul_respects (R.eqv_refl _)
        (R.mul_respects hr (R.eqv_refl _)))) ?_
      exact RE.eqv [t] (e1 := .add (.mul (.const d) (.mul (.const k) (.var 0)))
          (.mul (.const (invSucc 1)) (.mul (.mul (.const k) (.var 0)) (.const ρ))))
        (e2 := .mul (.var 0) (.const (k * (d + ρ * invSucc 1)))) fun v => by qrc
  constructor
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm (ek dL))) (R.le_trans (R.add_le_add (R.mul_le_mul_nonneg hd1 hr0) ?_)
      (R.le_of_eqv (R.eqv_symm e)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * (r * R.ofQ ρ)] (e1 := .mul (.var 0) (.const (-1)))
      (e2 := .neg (.var 0)) fun v => by qrc)) (R.le_trans (R.neg_le_neg hE) (R.neg_abs_le_self' _))
  · exact R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add (R.mul_le_mul_nonneg hd2 hr0) (R.le_trans (R.le_abs_self' _) hE))
      (R.le_of_eqv (ek' dH)))

abbrev psRho (a x0 x1 : Q) : Q := (a + a) * (x1 + -x0)

/-- Slope form of `cos θ` from `cos θ₀ ∈ [C_L, C_H]`, `sin θ₀ ∈ [S_L, S_H]`. -/
def psCq (a x0 x1 CL CH SL SH : Q) : PsQ :=
  ⟨CL, CH, (a + a) * (-SH + -(psRho a x0 x1 * invSucc 1)), (a + a) * (-SL + psRho a x0 x1 * invSucc 1)⟩
/-- Slope form of `sin θ`. -/
def psSq (a x0 x1 CL CH SL SH : Q) : PsQ :=
  ⟨SL, SH, (a + a) * (CL + -(psRho a x0 x1 * invSucc 1)), (a + a) * (CH + psRho a x0 x1 * invSucc 1)⟩

theorem ps_trig {D : PxPar} (hG : PxGood D) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (h01 : Q.Le x0 x1) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) {CL CH SL SH : Q}
    (hc1 : R.Le (R.ofQ CL) (pxc D.a (R.ofQ x0))) (hc2 : R.Le (pxc D.a (R.ofQ x0)) (R.ofQ CH))
    (hs1 : R.Le (R.ofQ SL) (pxs D.a (R.ofQ x0))) (hs2 : R.Le (pxs D.a (R.ofQ x0)) (R.ofQ SH)) :
    PsAE (u + -R.ofQ x0) (pxc D.a (R.ofQ x0)) (pxc D.a u) (psCq D.a x0 x1 CL CH SL SH) ∧
    PsAE (u + -R.ofQ x0) (pxs D.a (R.ofQ x0)) (pxs D.a u) (psSq D.a x0 x1 CL CH SL SH) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
  have hk : Q.Le 0 (D.a + D.a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha)
  have ax := px_absarg hG h0 hu0 hu1 hM
  have ax0 := px_absarg hG h0 (R.le_refl (R.ofQ x0)) (R.ofQ_le h01) hM
  have hxy : R.Le (R.ofQ (D.a + D.a) * R.ofQ x0) (R.ofQ (D.a + D.a) * u) := R.mul_le_mul_left' (R.ofQ_le hk) hu0
  have hr : R.Eqv (R.ofQ (D.a + D.a) * u + -(R.ofQ (D.a + D.a) * R.ofQ x0)) (R.ofQ (D.a + D.a) * (u + -R.ofQ x0)) :=
    RE.eqv [u] (e1 := .add (.mul (.const (D.a + D.a)) (.var 0)) (.neg (.mul (.const (D.a + D.a)) (.const x0))))
      (e2 := .mul (.const (D.a + D.a)) (.add (.var 0) (.neg (.const x0)))) fun v => by qrc
  have hρ : R.Le (R.ofQ (D.a + D.a) * u + -(R.ofQ (D.a + D.a) * R.ofQ x0)) (R.ofQ (psRho D.a x0 x1)) := by
    refine R.le_trans (R.le_of_eqv hr) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hk) (R.add_le_add hu1 (R.le_refl _))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (D.a + D.a)) (.add (.const x1) (.neg (.const x0)))) (e2 := .const (psRho D.a x0 x1)) fun v => by qrc
  have Tc := ps_cos_tay hG.hM' ax0 ax hxy
  have Ts := ps_sin_tay hG.hM' ax0 ax hxy
  have sc := ps_tay_slope ht hk hr hρ Tc (py_negb hs2) (py_negb' hs1)
  have ss := ps_tay_slope ht hk hr hρ Ts hc1 hc2
  exact ⟨⟨hc1, hc2, sc.1, sc.2⟩, ⟨hs1, hs2, ss.1, ss.2⟩⟩

/-- Slope form of `u sin θ` from that of `sin θ` and a whole-interval enclosure `sw` of `sin θ`. -/
def psVq (x0 : Q) (s : PsQ) (sw : Q × Q) : PsQ := ⟨x0 * s.vL, x0 * s.vH, sw.1 + x0 * s.sL, sw.2 + x0 * s.sH⟩

theorem ps_V {x0 : Q} (h0 : Q.Le 0 x0) {u S0 Su : R} {s : PsQ} {sw : Q × Q} (hs : PsAE (u + -R.ofQ x0) S0 Su s)
    (hw1 : R.Le (R.ofQ sw.1) Su) (hw2 : R.Le Su (R.ofQ sw.2)) (ht : R.Le (R.ofQ 0) (u + -R.ofQ x0)) :
    PsAE (u + -R.ofQ x0) (R.ofQ x0 * S0) (u * Su) (psVq x0 s sw) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ x0) := R.ofQ_le h0
  have e : R.Eqv ((u + -R.ofQ x0) * Su + R.ofQ x0 * (Su + -S0)) (u * Su + -(R.ofQ x0 * S0)) :=
    RE.eqv [u, S0, Su] (e1 := .add (.mul (.add (.var 0) (.neg (.const x0))) (.var 2)) (.mul (.const x0) (.add (.var 2) (.neg (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.const x0) (.var 1)))) fun v => by qrc
  have ex : ∀ q : Q, R.Eqv (R.ofQ x0 * ((u + -R.ofQ x0) * R.ofQ q)) ((u + -R.ofQ x0) * R.ofQ (x0 * q)) := fun q =>
    RE.eqv [u] (e1 := .mul (.const x0) (.mul (.add (.var 0) (.neg (.const x0))) (.const q)))
      (e2 := .mul (.add (.var 0) (.neg (.const x0))) (.const (x0 * q))) fun v => by qrc
  refine ⟨R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' hx hs.v1), R.le_trans (R.mul_le_mul_left' hx hs.v2)
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))), ?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm (ps_tmul _ _ _))) (R.le_trans (R.add_le_add (R.mul_le_mul_left' ht hw1)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ex _))) (R.mul_le_mul_left' hx hs.s1))) (R.le_of_eqv e))
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' ht hw2)
      (R.le_trans (R.mul_le_mul_left' hx hs.s2) (R.le_of_eqv (ex _)))) (R.le_of_eqv (ps_tmul _ _ _)))

/-! ## The far Weierstrass terms of a block -/

/-- The lower half of `Cx.px_wb`. -/
theorem ps_wbL {w s2 : R} {p2 sH wL : Q} (hw : R.Eqv (w * (s2 + R.ofQ p2)) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w)
    (h2 : R.Le s2 (R.ofQ sH)) (cL : Q.Le (wL * (sH + p2)) 1) (hwL : Q.Le 0 wL) : R.Le (R.ofQ wL) w := by
  have dH : R.Le (s2 + R.ofQ p2) (R.ofQ (sH + p2)) := R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv R.ofQ_add)
  have a1 : R.Le (R.ofQ wL * (w * (s2 + R.ofQ p2))) (w * (R.ofQ wL * R.ofQ (sH + p2))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ wL, w, s2 + R.ofQ p2] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hw0 (R.ofQ_le hwL)) dH) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ wL, w, R.ofQ (sH + p2)] (e1 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc
  have a2 : R.Le (w * (R.ofQ wL * R.ofQ (sH + p2))) (w * R.ofQ 1) :=
    R.mul_le_mul_left' hw0 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le cL))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hw)))
    (R.le_trans a1 a2)) (R.le_of_eqv ?_))
  · exact RE.eqv [R.ofQ wL] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc
  · exact RE.eqv [w] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc

/-- One far term: `term_k(u) ≥ term_k(x_b) + (u² − x_b²)·(4k+1)w_k(x_b)w_k(x_e)` for `x_b ≤ u ≤ x_e`. -/
theorem ps_far_term (P : Nat) (k : Nat) {xb xe : Q} (hxb : Q.Le 0 xb) {u : R} (hb : R.Le (R.ofQ xb) u) (he : R.Le u (R.ofQ xe))
    (cH : Q.Le 1 (pxWH P (xb * xb) (psy k) * (xb * xb + psy k * psy k))) (hwH : Q.Le 0 (pxWH P (xb * xb) (psy k)))
    (cLb : Q.Le (pxWL P (xb * xb) (psy k) * (xb * xb + psy k * psy k)) 1) (hLb : Q.Le 0 (pxWL P (xb * xb) (psy k)))
    (cLe : Q.Le (pxWL P (xe * xe) (psy k) * (xe * xe + psy k * psy k)) 1) (hLe : Q.Le 0 (pxWL P (xe * xe) (psy k))) :
    R.Le (R.ofQ (rdn P (invSucc k + -((mq (4 * k) + 1) * pxWH P (xb * xb) (psy k)))) +
        (u * u + -R.ofQ (xb * xb)) * R.ofQ (rdn P ((mq (4 * k) + 1) * (pxWL P (xb * xb) (psy k) * pxWL P (xe * xe) (psy k)))))
      (R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * pxw (psy k) (1 + 1) u) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hxb) hb
  have sb : R.Le (R.ofQ (xb * xb)) (R.ofQ xb * R.ofQ xb) := R.le_of_eqv (ofQ_mul2 _ _)
  have sb' : R.Le (R.ofQ xb * R.ofQ xb) (R.ofQ (xb * xb)) := R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))
  have su : R.Le (R.ofQ (xb * xb)) (u * u) := R.le_trans sb (rmul_le2 hb hb hu0 (R.ofQ_le hxb))
  have se : R.Le (u * u) (R.ofQ (xe * xe)) :=
    R.le_trans (rmul_le2 he he (R.le_trans hu0 he) hu0) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have A := px_ws_term P (xb * xb) k (u := R.ofQ xb) sb cH hwH
  have hwu := px_wdsq (m := 1 + 1) (wf_q4 k) u
  have hwb := px_wdsq (m := 1 + 1) (wf_q4 k) (R.ofQ xb)
  have Lu := ps_wbL hwu (pxw_nn _ _ u) se cLe hLe
  have Lb := ps_wbL hwb (pxw_nn _ _ (R.ofQ xb)) sb' cLb hLb
  have pr : R.Le (R.ofQ (rdn P ((mq (4 * k) + 1) * (pxWL P (xb * xb) (psy k) * pxWL P (xe * xe) (psy k)))))
      (R.ofQ (mq (4 * k) + 1) * (pxw (psy k) (1 + 1) (R.ofQ xb) * pxw (psy k) (1 + 1) u)) :=
    R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left'
      (R.ofQ_le (Q.le_trans (ofInt_nonneg _) (Q.le_add_of_nonneg_right (by decide))))
      (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 Lb Lu (pxw_nn _ _ _) (R.ofQ_le hLe)))))
  have d0 : R.Le (R.ofQ 0) (u * u + -R.ofQ (xb * xb)) := py_dnn su
  have B := R.mul_le_mul_left' d0 pr
  -- the identity
  generalize pxw (psy k) (1 + 1) u = w at hwu Lu pr B ⊢
  generalize pxw (psy k) (1 + 1) (R.ofQ xb) = wb at hwb Lb pr B A ⊢
  have z1 : R.Eqv (w * (u * u + R.ofQ (psy k * psy k)) + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects hwu (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have z2 : R.Eqv (wb * (R.ofQ xb * R.ofQ xb + R.ofQ (psy k * psy k)) + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects hwb (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have ex : R.Eqv (R.ofQ (mq (4 * k) + 1) * (w * (wb * (R.ofQ xb * R.ofQ xb + R.ofQ (psy k * psy k)) + -R.ofQ 1) +
      -(wb * (w * (u * u + R.ofQ (psy k * psy k)) + -R.ofQ 1)))) (R.ofQ 0) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) z2)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) z1)))) ?_
    exact RE.eqv [w, wb] (e1 := .mul (.const (mq (4 * k) + 1)) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .const 0) fun v => by qrc
  have main : R.Eqv ((R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * wb) +
      (u * u + -R.ofQ (xb * xb)) * (R.ofQ (mq (4 * k) + 1) * (wb * w)) +
      R.ofQ (mq (4 * k) + 1) * (w * (wb * (R.ofQ xb * R.ofQ xb + R.ofQ (psy k * psy k)) + -R.ofQ 1) +
        -(wb * (w * (u * u + R.ofQ (psy k * psy k)) + -R.ofQ 1))))
      (R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * w) :=
    RE.eqv [u, w, wb]
      (e1 := .add (.add (.add (.const (invSucc k)) (.mul (.const (-(mq (4 * k) + 1))) (.var 2)))
          (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.const (xb * xb)))) (.mul (.const (mq (4 * k) + 1)) (.mul (.var 2) (.var 1)))))
        (.mul (.const (mq (4 * k) + 1)) (.add (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.const xb) (.const xb))
            (.const (psy k * psy k)))) (.neg (.const 1))))
          (.neg (.mul (.var 2) (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 0)) (.const (psy k * psy k)))) (.neg (.const 1))))))))
      (e2 := .add (.const (invSucc k)) (.mul (.const (-(mq (4 * k) + 1))) (.var 1))) fun v => by qrc
  refine R.le_trans (R.add_le_add A B) (R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv main))
  refine R.eqv_trans (R.eqv_symm (RE.eqv [R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * wb +
      (u * u + -R.ofQ (xb * xb)) * (R.ofQ (mq (4 * k) + 1) * (wb * w))] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      fun v => by qrc)) (R.add_respects (R.eqv_refl _) (R.eqv_symm ex))

/-- The slope lower bound `m` of the far terms of a block `[x_b, x_e]`. -/
def psFm (P : Nat) (xb xe : Q) (K0 : Nat) : Nat → Q
  | 0 => 0
  | n + 1 => rdn P (psFm P xb xe K0 n +
      rdn P ((mq (4 * (K0 + n + 1)) + 1) * (pxWL P (xb * xb) (psy (K0 + n + 1)) * pxWL P (xe * xe) (psy (K0 + n + 1)))))

def psFmOK (P : Nat) (xb xe : Q) (K0 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => psFmOK P xb xe K0 n &&
      (decide (Q.Le (pxWL P (xb * xb) (psy (K0 + n + 1)) * (xb * xb + psy (K0 + n + 1) * psy (K0 + n + 1))) 1) &&
      (decide (Q.Le 0 (pxWL P (xb * xb) (psy (K0 + n + 1)))) &&
      (decide (Q.Le (pxWL P (xe * xe) (psy (K0 + n + 1)) * (xe * xe + psy (K0 + n + 1) * psy (K0 + n + 1))) 1) &&
      decide (Q.Le 0 (pxWL P (xe * xe) (psy (K0 + n + 1)))))))

theorem ps_far_alg (A B C D : Q) (d : R) :
    R.Eqv (R.ofQ (A + B) + d * R.ofQ (C + D)) ((R.ofQ A + d * R.ofQ C) + (R.ofQ B + d * R.ofQ D)) :=
  RE.eqv [d] (e1 := .add (.const (A + B)) (.mul (.var 0) (.const (C + D))))
    (e2 := .add (.add (.const A) (.mul (.var 0) (.const C))) (.add (.const B) (.mul (.var 0) (.const D)))) fun v => by qrc

theorem ps_fmok (P : Nat) {xb xe : Q} (K0 : Nat) : ∀ n, psFmOK P xb xe K0 n = true
  | 0 => rfl
  | n + 1 => by
    have q := ps_py2 (wf_q4 (K0 + n + 1))
    have a := ps_recip P (ps_pos (pz_sq0 xb) q)
    have b := ps_recip P (ps_pos (pz_sq0 xe) q)
    simp only [psFmOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ps_fmok P K0 n, a.2.1, a.2.2.1, b.2.1, b.2.2.1⟩

theorem ps_wtok (P : Nat) {s : Q} (hs : Q.Le 0 s) (K0 : Nat) : ∀ n, pyWtOK P s K0 n = true
  | 0 => rfl
  | n + 1 => by
    have a := ps_recip P (ps_pos hs (ps_py2 (wf_q4 (K0 + n + 1))))
    simp only [pyWtOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ps_wtok P hs K0 n, a.1, a.2.2.2⟩

/-- **The far terms of a block**: `F(u) ≥ F_b + (u² − x_b²)·m` for `x_b ≤ u ≤ x_e`. -/
theorem ps_far (P : Nat) {xb xe : Q} (hxb : Q.Le 0 xb) (K0 : Nat) {u : R} (hb : R.Le (R.ofQ xb) u) (he : R.Le u (R.ofQ xe)) :
    ∀ n, pyWtOK P (xb * xb) K0 n = true → psFmOK P xb xe K0 n = true →
    R.Le (R.ofQ (pyWtLB P (xb * xb) K0 n) + (u * u + -R.ofQ (xb * xb)) * R.ofQ (psFm P xb xe K0 n)) (pyWt K0 n u)
  | 0, _, _ => R.le_of_eqv (RE.eqv [u] (e1 := .add (.const 0) (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.const (xb * xb)))) (.const 0)))
      (e2 := .const 0) fun v => by qrc)
  | n + 1, h1, h2 => by
    simp only [pyWtOK, psFmOK, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have ih := ps_far P hxb K0 hb he n h1.1 h2.1
    have t := ps_far_term P (K0 + n + 1) hxb hb he h1.2.1 h1.2.2 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
    have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hxb) hb
    have d0 : R.Le (R.ofQ 0) (u * u + -R.ofQ (xb * xb)) :=
      py_dnn (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hb hb hu0 (R.ofQ_le hxb)))
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' d0 (R.ofQ_le (rdn_le P _))))
      (R.le_trans (R.le_of_eqv (ps_far_alg _ _ _ _ _)) (R.add_le_add ih t))

/-! ## The assembly -/

/-- The slope lower bound of `Φ` on the interval. -/
def psSlope (sF : Q) (w a c b v : PsQ) (cw vw : Q × Q) : Q :=
  sF + w.sL + qmulLo cw.1 cw.2 a.sL a.sH + qmulLo a.vL a.vH c.sL c.sH + qmulLo vw.1 vw.2 b.sL b.sH + qmulLo b.vL b.vH v.sL v.sH

/-- **The lower bound of generation 3, second order**: value at `x₀` plus `min(0, h·slope)`. -/
def psLBc (h c0L fL sF : Q) (w a c b v : PsQ) (cw vw : Q × Q) : Q :=
  c0L + fL + w.vL + qmulLo a.vL a.vH c.vL c.vH + qmulLo b.vL b.vH v.vL v.vH + pyLin (psSlope sF w a c b v cw vw) 0 h

/-- **The assembly**: `Φ = c₀ + (W + F) + (A·C + B·V)` from slope forms of all pieces. -/
theorem ps_comb {t c0 W0 Wu Fu A0 Au C0 Cu B0 Bu V0 Vu : R} {h c0L fL sF : Q} {w a c b v : PsQ} {cw vw : Q × Q}
    (ht : R.Le (R.ofQ 0) t) (hth : R.Le t (R.ofQ h)) (hc0 : R.Le (R.ofQ c0L) c0) (hF : R.Le (R.ofQ fL + t * R.ofQ sF) Fu)
    (hW : PsAE t W0 Wu w) (hA : PsAE t A0 Au a) (hC : PsAE t C0 Cu c) (hcw1 : R.Le (R.ofQ cw.1) Cu) (hcw2 : R.Le Cu (R.ofQ cw.2))
    (hB : PsAE t B0 Bu b) (hV : PsAE t V0 Vu v) (hvw1 : R.Le (R.ofQ vw.1) Vu) (hvw2 : R.Le Vu (R.ofQ vw.2)) :
    R.Le (R.ofQ (psLBc h c0L fL sF w a c b v cw vw)) (c0 + (Wu + Fu) + (Au * Cu + Bu * Vu)) := by
  have p1 := py_mulLo hA.v1 hA.v2 hC.v1 hC.v2
  have p2 := ps_mulT ht hcw1 hcw2 hA.s1 hA.s2
  have p3 := ps_mulT ht hA.v1 hA.v2 hC.s1 hC.s2
  have p4 := py_mulLo hB.v1 hB.v2 hV.v1 hV.v2
  have p5 := ps_mulT ht hvw1 hvw2 hB.s1 hB.s2
  have p6 := ps_mulT ht hB.v1 hB.v2 hV.s1 hV.s2
  have L := R.add_le_add (R.add_le_add hc0 (R.add_le_add (R.add_le_add hW.v1 hW.s1) hF))
    (R.add_le_add (R.add_le_add (R.add_le_add p1 p2) p3) (R.add_le_add (R.add_le_add p4 p5) p6))
  have hs := py_lin (c := psSlope sF w a c b v cw vw) ht hth
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (c0L + fL + w.vL + qmulLo a.vL a.vH c.vL c.vH +
    qmulLo b.vL b.vH v.vL v.vH))) hs) (R.le_trans (R.le_of_eqv ?_) (R.le_trans L (R.le_of_eqv ?_))))
  · exact RE.eqv [] (e1 := .const (psLBc h c0L fL sF w a c b v cw vw))
      (e2 := .add (.const (c0L + fL + w.vL + qmulLo a.vL a.vH c.vL c.vH + qmulLo b.vL b.vH v.vL v.vH))
        (.const (pyLin (psSlope sF w a c b v cw vw) 0 h))) fun v => by unfold psLBc; qrc
  · exact RE.eqv [t] (e1 := .add (.const (c0L + fL + w.vL + qmulLo a.vL a.vH c.vL c.vH + qmulLo b.vL b.vH v.vL v.vH))
        (.mul (.const (psSlope sF w a c b v cw vw)) (.var 0)))
      (e2 := .add (.add (.const c0L) (.add (.add (.const w.vL) (.mul (.var 0) (.const w.sL))) (.add (.const fL) (.mul (.var 0) (.const sF)))))
        (.add (.add (.add (.const (qmulLo a.vL a.vH c.vL c.vH)) (.mul (.var 0) (.const (qmulLo cw.1 cw.2 a.sL a.sH))))
            (.mul (.var 0) (.const (qmulLo a.vL a.vH c.sL c.sH))))
          (.add (.add (.const (qmulLo b.vL b.vH v.vL v.vH)) (.mul (.var 0) (.const (qmulLo vw.1 vw.2 b.sL b.sH))))
            (.mul (.var 0) (.const (qmulLo b.vL b.vH v.sL v.sH)))))) fun v => by unfold psSlope; qrc
  · exact RE.eqv [c0, W0, Wu, Fu, A0, Au, C0, Cu, B0, Bu, V0, Vu]
      (e1 := .add (.add (.var 0) (.add (.add (.var 1) (.add (.var 2) (.neg (.var 1)))) (.var 3)))
        (.add (.add (.add (.mul (.var 4) (.var 6)) (.mul (.var 7) (.add (.var 5) (.neg (.var 4))))) (.mul (.var 4) (.add (.var 7) (.neg (.var 6)))))
          (.add (.add (.mul (.var 8) (.var 10)) (.mul (.var 11) (.add (.var 9) (.neg (.var 8))))) (.mul (.var 8) (.add (.var 11) (.neg (.var 10)))))))
      (e2 := .add (.add (.var 0) (.add (.var 2) (.var 3))) (.add (.mul (.var 5) (.var 7)) (.mul (.var 9) (.var 11)))) fun v => by qrc

/-! ## The interval check -/

/-- The grouped form of the weight (as in `Cx.pz_core`). -/
theorem ps_grp (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) {K0 : Nat} (hK0 : K0 ≤ K) (u : R) :
    R.Eqv (pzR a K L Y u) (wbc0 K + (pxWs K0 u + pyWt K0 (K - K0) u) +
      ((R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u + pyXA L u + pzYA Y u) * pxc a u +
       (R.ofQ (mq 2) * (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u) + pyXB L u + pzYB Y u) * (u * pxs a u))) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.add_respects (py_ws_eq hK0 u) (py_xs_grp a u L)))) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp (R.ofQ a), pxw (invSucc 1) (3 + 1) u, pxc a u, u * pxs a u, wbc0 K, pxWs K0 u,
      pyWt K0 (K - K0) u, pyXA L u, pyXB L u, pzYA Y u, pzYB Y u]
    (e2 := .add (.add (.var 4) (.add (.var 5) (.var 6))) (.add (.mul (.add (.add (.mul (.var 0) (.var 1)) (.var 7)) (.var 9)) (.var 2))
      (.mul (.add (.add (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 8)) (.var 10)) (.var 3))))
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.const (mq 2)) (.var 3)))))
      (.add (.var 4) (.add (.add (.var 5) (.var 6)) (.add (.mul (.var 7) (.var 2)) (.mul (.var 8) (.var 3))))))
      (.add (.mul (.var 9) (.var 2)) (.mul (.var 10) (.var 3)))) fun v => by qrc

/-- **The lower bound on `[x₀, x₁]`** in a block `[x_b, x_e]` with block enclosures `B`, far bound `tb`, far slope `m`. -/
def psLBI (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb tb m x0 x1 : Q) : Q :=
  (fun (c s : PsQ) => (fun (sw : Q × Q) (E : PsQ) (X Ys : PsQ × PsQ) =>
      (fun (v : PsQ) => psLBc (x1 + -x0) D.c0L (tb + (x0 * x0 + -(xb * xb)) * m) ((x0 + x0) * m) (psWs D.P x0 x1 G.K0)
        (psAdd D.P (psAdd D.P E X.1) Ys.1) c (psAdd D.P (psAdd D.P (psCmul (mq 2) E) X.2) Ys.2) v (psWh c (x1 + -x0))
        (psWh v (x1 + -x0)))
      (psVq x0 s sw))
    (psWh s (x1 + -x0)) (psCmulI D.P D.eL D.eH (psWq D.P x0 x1 0 (invSucc 1))) (psXs D.P x0 x1 D.L) (psYs D.P x0 x1 Y))
  (psCq D.a x0 x1 (rdn D.P (pzC0L D G B xb x0)) (rup D.P (pzC0H D G B xb x0)) (rdn D.P (pzS0L D G B xb x0)) (rup D.P (pzS0H D G B xb x0)))
  (psSq D.a x0 x1 (rdn D.P (pzC0L D G B xb x0)) (rup D.P (pzC0H D G B xb x0)) (rdn D.P (pzS0L D G B xb x0)) (rup D.P (pzS0H D G B xb x0)))

/-- **The interval check of the slope checker.** -/
def psChkI (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb xe tb m x0 x1 : Q) : Bool :=
  decide (Q.Le 0 xb) && (decide (Q.Le xb x0) && (decide (Q.Le x0 x1) && (decide (Q.Le x1 xe) && (decide (Q.Le 0 (pyR D xb x0)) &&
  (decide (Q.Le (Q.abs (pyR D xb x0)) (mq G.MR)) && (decide (Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) &&
  (decide (Q.Le (Q.abs (pxTh D x0)) (mq D.M')) && (psXsOK D.P x0 x1 D.L && decide (Q.Le D.ε (psLBI D G Y B xb tb m x0 x1))))))))))

theorem ps_fslope {u : R} {x0 xb tb m : Q} (hm : Q.Le 0 m) (hu0 : R.Le (R.ofQ x0) u) :
    R.Le (R.ofQ (tb + (x0 * x0 + -(xb * xb)) * m) + (u + -R.ofQ x0) * R.ofQ ((x0 + x0) * m))
      (R.ofQ tb + (u * u + -R.ofQ (xb * xb)) * R.ofQ m) := by
  have ht := py_dnn hu0
  have p : R.Le (R.ofQ 0) ((u + -R.ofQ x0) * (u + -R.ofQ x0) * R.ofQ m) := R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le hm)
  refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .add (.const (tb + (x0 * x0 + -(xb * xb)) * m))
      (.mul (.add (.var 0) (.neg (.const x0))) (.const ((x0 + x0) * m))))
    (e2 := .add (.add (.const (tb + (x0 * x0 + -(xb * xb)) * m)) (.mul (.add (.var 0) (.neg (.const x0))) (.const ((x0 + x0) * m))))
      (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) p) (R.le_of_eqv ?_))
  exact RE.eqv [u] (e1 := .add (.add (.const (tb + (x0 * x0 + -(xb * xb)) * m)) (.mul (.add (.var 0) (.neg (.const x0))) (.const ((x0 + x0) * m))))
      (.mul (.mul (.add (.var 0) (.neg (.const x0))) (.add (.var 0) (.neg (.const x0)))) (.const m)))
    (e2 := .add (.const tb) (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.const (xb * xb)))) (.const m))) fun v => by qrc

/-- **The interval lemma of the slope checker.** -/
theorem ps_int {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {B : PzB} {xb xe tb m x0 x1 : Q}
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (hm : Q.Le 0 m)
    (hF : ∀ u : R, R.Le (R.ofQ xb) u → R.Le u (R.ofQ xe) → R.Le (R.ofQ tb + (u * u + -R.ofQ (xb * xb)) * R.ofQ m) (pyWt G.K0 (D.K - G.K0) u))
    (hchk : psChkI D G Y B xb xe tb m x0 x1 = true) {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hK0, hNR, heR⟩ := hP
  simp only [psChkI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hb0, hb1, h01, h1e, hr0, hrM, hM, hth', hxs, hε⟩ := hchk
  have h0 : Q.Le 0 x0 := Q.le_trans hb0 hb1
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
  have hth : R.Le (u + -R.ofQ x0) (R.ofQ (x1 + -x0)) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (pz_ofQsub x1 x0)))
  -- trig at `x₀`
  have rc1 := py_eTadj heR (cos_lo_step hr0 hrM D.P hNR)
  have rc2 := py_eTadj' heR (cos_hi_step hr0 hrM D.P hNR)
  have rs1 := py_eTadj heR (sin_lo_step hr0 hrM D.P hNR)
  have rs2 := py_eTadj' heR (sin_hi_step hr0 hrM D.P hNR)
  have A := py_addtrig hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 rc1 rc2 rs1 rs2
  have eθ : R.Eqv (R.ofQ (pxTh D xb) + R.ofQ (pyR D xb x0)) (R.ofQ (D.a + D.a) * R.ofQ x0) :=
    RE.eqv [] (e1 := .add (.const (pxTh D xb)) (.const (pxTh D x0 + -pxTh D xb))) (e2 := .mul (.const (D.a + D.a)) (.const x0))
      fun v => by qrc
  have ec := R.cos_respects eθ
  have es := R.sin_respects eθ
  have T := ps_trig hG h0 h01 hu0 hu1 hM (R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans A.1 (R.le_of_eqv ec)))
    (R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm ec)) A.2.1) (R.ofQ_le (rup_ge D.P _)))
    (R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans A.2.2.1 (R.le_of_eqv es)))
    (R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm es)) A.2.2.2) (R.ofQ_le (rup_ge D.P _)))
  have Sw := ps_wh T.2 ht hth
  have V := ps_V h0 T.2 Sw.1 Sw.2 ht
  have Cw := ps_wh T.1 ht hth
  have Vw := ps_wh V ht hth
  -- coefficients
  have hmh : Q.Le (invSucc 0) (mq ((3 + 1) * (3 + 1)) * (invSucc 1 * invSucc 1)) := by decide
  have Wh := ps_w (m := 3 + 1) hmh D.P hu0 hu1 (ps_wok hmh D.P x0 x1 0)
  have E := ps_cmulI D.P hG.hE1 hG.hE2 ht Wh
  have X := ps_xs D.P hu0 hu1 D.L hxs
  have Ys := ps_ys D.P hu0 hu1 Y
  have AA := ps_add D.P ht (ps_add D.P ht E X.1) Ys.1
  have BB := ps_add D.P ht (ps_add D.P ht (ps_cmul (mq 2) ht E) X.2) Ys.2
  have W := ps_wsn D.P hu0 hu1 G.K0
  have hxb : R.Le (R.ofQ xb) u := R.le_trans (R.ofQ_le hb1) hu0
  have hxe : R.Le u (R.ofQ xe) := R.le_trans hu1 (R.ofQ_le h1e)
  have F := R.le_trans (ps_fslope (tb := tb) (xb := xb) hm hu0) (hF u hxb hxe)
  have cmb := ps_comb ht hth hG.hc0 F W AA T.1 Cw.1 Cw.2 BB V Vw.1 Vw.2
  exact R.le_trans (R.ofQ_le hε) (R.le_trans cmb (R.le_of_eqv (R.eqv_symm (ps_grp D.a D.K D.L Y hK0 u))))

/-! ## Blocks of chunks -/

def psChkL (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb xe tb m : Q) (k : Nat) : List Q → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => psChkI D G Y B xb xe tb m x (y + invSucc k + invSucc k) && psChkL D G Y B xb xe tb m k (y :: r)

theorem ps_chkL {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {B : PzB} {xb xe tb m : Q} (k : Nat)
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (hm : Q.Le 0 m)
    (hF : ∀ u : R, R.Le (R.ofQ xb) u → R.Le u (R.ofQ xe) → R.Le (R.ofQ tb + (u * u + -R.ofQ (xb * xb)) * R.ofQ m) (pyWt G.K0 (D.K - G.K0) u)) :
    ∀ (xs : List Q) (x : Q), psChkL D G Y B xb xe tb m k (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) →
      R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [psChkL, Bool.and_eq_true] at h
    rcases shDich u y k with h1 | h1
    · exact ps_int hG hP Y hB hm hF h.1 hx h1
    · exact ps_chkL hG hP Y k hB hm hF r y h.2 u h1 ht

/-- **A block of the slope checker**: end `x_e`, start enclosures `B`, far bound `tb`, far slope `m` (rational data, checked
  once per block by `Cx.psBlkOK`) and the breakpoints in chunks (each chunk one kernel evaluation). -/
structure PsBlk where
  xe : Q
  B : PzB
  tb : Q
  m : Q
  cs : List (List Q)

/-- The block data are valid for a block starting at `x`. -/
def psBlkOK (D : PxPar) (G : PyPar) (x : Q) (b : PsBlk) : Bool :=
  decide (Q.Le 0 x) && (pzBOK D x && (decide (Q.Le b.B.cL (pzBlk D x).cL) && (decide (Q.Le (pzBlk D x).cH b.B.cH) &&
  (decide (Q.Le b.B.sL (pzBlk D x).sL) && (decide (Q.Le (pzBlk D x).sH b.B.sH) && (decide (Q.Le b.tb (pyTB D G x)) &&
  (decide (Q.Le b.m (psFm D.P x b.xe G.K0 (D.K - G.K0))) && decide (Q.Le 0 b.m))))))))

/-- The chunks of a block: chunk `c` starts at the end of the previous one. -/
def psChunks (D : PxPar) (G : PyPar) (Y : List WbY) (b : PsBlk) (xb : Q) (k : Nat) : Q → List (List Q) → Bool
  | _, [] => true
  | x, c :: cs => psChkL D G Y b.B xb b.xe b.tb b.m k (x :: c) && psChunks D G Y b xb k (pxLast x c) cs

/-- **The block check**: valid block data and all chunks. -/
def psChkB (D : PxPar) (G : PyPar) (Y : List WbY) (k : Nat) (x : Q) (b : PsBlk) : Bool :=
  psBlkOK D G x b && psChunks D G Y b x k x b.cs

theorem ps_blkOK {D : PxPar} {G : PyPar} {x : Q} {b : PsBlk} (h : psBlkOK D G x b = true) :
    (R.Le (R.ofQ b.B.cL) (R.cos (R.ofQ (pxTh D x))) ∧ R.Le (R.cos (R.ofQ (pxTh D x))) (R.ofQ b.B.cH) ∧
      R.Le (R.ofQ b.B.sL) (R.sin (R.ofQ (pxTh D x))) ∧ R.Le (R.sin (R.ofQ (pxTh D x))) (R.ofQ b.B.sH)) ∧ Q.Le 0 b.m ∧
    ∀ u : R, R.Le (R.ofQ x) u → R.Le u (R.ofQ b.xe) →
      R.Le (R.ofQ b.tb + (u * u + -R.ofQ (x * x)) * R.ofQ b.m) (pyWt G.K0 (D.K - G.K0) u) := by
  simp only [psBlkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, hB, c1, c2, s1, s2, htb, hm1, hm0⟩ := h
  have Bk := pz_blk D hB
  refine ⟨⟨R.le_trans (R.ofQ_le c1) Bk.1, R.le_trans Bk.2.1 (R.ofQ_le c2), R.le_trans (R.ofQ_le s1) Bk.2.2.1,
    R.le_trans Bk.2.2.2 (R.ofQ_le s2)⟩, hm0, fun u hb he => ?_⟩
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hb
  have d0 : R.Le (R.ofQ 0) (u * u + -R.ofQ (x * x)) :=
    py_dnn (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hb hb hu0 (R.ofQ_le h0)))
  refine R.le_trans (R.add_le_add (R.ofQ_le htb) (R.mul_le_mul_left' d0 (R.ofQ_le hm1)))
    (ps_far D.P h0 G.K0 hb he (D.K - G.K0) (ps_wtok D.P (pz_sq0 x) G.K0 _) (ps_fmok D.P G.K0 _))

theorem ps_chunks {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) (k : Nat) {xb : Q}
    {b : PsBlk} (hb : psBlkOK D G xb b = true) :
    ∀ (cs : List (List Q)) (x : Q), psChunks D G Y b xb k x cs = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pyEnd x cs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) →
      R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)
  | [], x, _, u, hx, ht => ht hx
  | c :: cs, x, h, u, hx, ht => by
    simp only [psChunks, Bool.and_eq_true] at h
    have V := ps_blkOK hb
    exact ps_chkL hG hP Y k V.1 V.2.1 V.2.2 c x h.1 u hx (fun h2 => ps_chunks hG hP Y k hb cs (pxLast x c) h.2 u h2 ht)

theorem ps_block {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) (k : Nat) {x : Q}
    {b : PsBlk} (h : psChkB D G Y k x b = true) (u : R) (hx : R.Le (R.ofQ x) u)
    (ht : R.Le (R.ofQ (pyEnd x b.cs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) : R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [psChkB, Bool.and_eq_true] at h
  exact ps_chunks hG hP Y k h.1 b.cs x h.2 u hx ht

/-- Chains of blocks: block `b` starts at the end of the previous one. -/
def psChkC (D : PxPar) (G : PyPar) (Y : List WbY) (k : Nat) : Q → List PsBlk → Bool
  | _, [] => true
  | x, b :: bs => psChkB D G Y k x b && psChkC D G Y k (pyEnd x b.cs) bs

def psEnd : Q → List PsBlk → Q
  | x, [] => x
  | x, b :: bs => psEnd (pyEnd x b.cs) bs

theorem ps_covB {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) (k : Nat) :
    ∀ (bs : List PsBlk) (x : Q), psChkC D G Y k x bs = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (psEnd x bs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) →
      R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)
  | [], x, _, u, hx, ht => ht hx
  | b :: bs, x, h, u, hx, ht => by
    simp only [psChkC, Bool.and_eq_true] at h
    exact ps_block hG hP Y k h.1 u hx (fun h2 => ps_covB hG hP Y k bs (pyEnd x b.cs) h.2 u h2 ht)

theorem ps_chunks_cons {D : PxPar} {G : PyPar} {Y : List WbY} {b : PsBlk} {xb : Q} {k : Nat} {x : Q} {c : List Q}
    {cs : List (List Q)} (h1 : psChkL D G Y b.B xb b.xe b.tb b.m k (x :: c) = true)
    (h2 : psChunks D G Y b xb k (pxLast x c) cs = true) : psChunks D G Y b xb k x (c :: cs) = true := by
  simp only [psChunks, h1, h2, Bool.and_self]

theorem ps_chkB_mk {D : PxPar} {G : PyPar} {Y : List WbY} {k : Nat} {x : Q} {b : PsBlk} (h1 : psBlkOK D G x b = true)
    (h2 : psChunks D G Y b x k x b.cs = true) : psChkB D G Y k x b = true := by
  simp only [psChkB, h1, h2, Bool.and_self]

theorem ps_chkC_cons {D : PxPar} {G : PyPar} {Y : List WbY} {k : Nat} {x : Q} {b : PsBlk} {bs : List PsBlk}
    (h1 : psChkB D G Y k x b = true) (h2 : psChkC D G Y k (pyEnd x b.cs) bs = true) : psChkC D G Y k x (b :: bs) = true := by
  simp only [psChkC, h1, h2, Bool.and_self]

/-- **The certificate inequality on `ℝ`** (slope checker on `[0, T]`, near zero and tail as in W964). -/
theorem ps_all {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {k : Nat} (bs : List PsBlk)
    (h0 : pzChk0 D Y k = true) (hL : psChkC D G Y k 0 bs = true) (hT : pzTailOK D Y (psEnd 0 bs) = true) (u : R) :
    R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  have main : ∀ v : R, R.Le (R.ofQ 0) v → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y v) := fun v hv =>
    ps_covB hG hP Y k bs 0 hL v hv (fun h => pz_tail hG Y hT h)
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · refine pz_zero hG Y h0 (R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))) (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc)))
    · exact R.le_trans (main (-u) h2) (R.le_of_eqv (pz_even D.a D.K D.L Y u))
  · exact main u h1

/-! ## Certificates (generation 3, slope checker) -/

/-- **A dual certificate of the third generation with the slope checker**: the data of `Cx.PzCert`, the blocks checked by
  `Cx.psChkB`. -/
structure PsCert where
  D : PxPar
  Y : List WbY
  G : PyPar
  KE : Nat
  lpiU : Q
  k : Nat
  bs : List PsBlk

def psCertChk (q : Q) (C : PsCert) : Bool :=
  decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
  (pyGoodB C.D C.G && (pxHbB C.D.a C.KE && (pzChk0 C.D C.Y C.k && (psChkC C.D C.G C.Y C.k 0 C.bs &&
  pzTailOK C.D C.Y (psEnd 0 C.bs))))))))

/-- **Soundness of a slope-checked certificate.** -/
theorem ps_cert_sound {q : Q} {C : PsCert} (h : psCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [psCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hP, hb, h0, hL, hT⟩ := h
  have G := px_goodB hG
  exact wb_pos3 (f.liftW hq1) G.ha hpos (px_hbB hb) C.D.K C.D.L C.Y C.D.ε
    (fun u => R.le_trans (ps_all G hP C.Y C.bs h0 hL hT u) (R.le_of_eqv (R.eqv_symm (pz_expl C.D.a C.D.K C.D.L C.Y u))))

theorem ps_cert_eps {q : Q} {C : PsCert} (h : psCertChk q C = true) : Q.Lt 0 C.D.ε := by
  simp only [psCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- Assembling `psCertChk` from its parts (for rung modules). -/
theorem ps_certChk_mk {q : Q} {C : PsCert}
    (hs : (decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
      (pyGoodB C.D C.G && pxHbB C.D.a C.KE))))) = true)
    (h0 : pzChk0 C.D C.Y C.k = true) (hL : psChkC C.D C.G C.Y C.k 0 C.bs = true) (hT : pzTailOK C.D C.Y (psEnd 0 C.bs) = true) :
    psCertChk q C = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
  simp only [psCertChk, a1, a2, a3, a4, a5, a6, h0, hL, hT, Bool.and_self]

end Cx

end TDLean.Constructive
