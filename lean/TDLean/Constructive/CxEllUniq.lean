/-
  TDLean.Constructive.CxEllUniq -- **theta uniqueness (weight 1)**: an entire function with the
  quasi-periodicity of `θ₃(πz)` and vanishing constant Fourier coefficient is zero
  (route C, C3-5 input for CM), choice-free.

  Let `G` be entire (`Cx.Ent G G'`) with `G(z + 1) = G(z)` and `G(z + i) = w·e^{−2πiz}·G(z)`, where
  `w` has an inverse `w'`, and `c₀ = ∫₀¹ G(u) du = 0`.
  * For `k ∈ ℤ` put `H_k(z) = G(z)e^{2πikz}` (entire, `1`-periodic) and `C_k = ∫₀¹ H_k` (constant along
    horizontal lines, `Cx.el_coef_rel`). The `i`-shift gives `H_k(z + i) = w e^{−2πk}·H_{k−1}(z)`, hence
    **`C_k = w e^{2πik·i} C_{k−1}`** (`Cx.euC_rec`); with `C_0 = c₀ = 0` and the inverse of the factor,
    **all `C_k = 0`** (`Cx.euC_all`).
  * So every Fourier coefficient of `u ↦ G(u + iy)` vanishes and Fejér uniqueness gives
    **`G(iy) = 0`** for rational `y` (`Cx.eu_axis`).
  * Translates `z ↦ G(z + a)` (`a` rational) are in the same class with `w e^{−2πia}`, and their constant
    coefficient is still `0` (shift invariance of the period integral, `Cx.per_shift`), so
    `G(a + ib) = 0` for `0 < a < 1` (`Cx.eu_rat01`), for every rational `a` by `1`-periodicity
    (`Cx.eu_rat`), and **`G ≡ 0`** by continuity (`Cx.eu_zero`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllCoef
import TDLean.Constructive.CxEllPer
import TDLean.Constructive.CxWindInt
import TDLean.Constructive.CxEllTheta

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Helpers (independent of `CxEllCore`, whose `elK` clashed with `CxEllX` (since renamed `elKc`)) -/

theorem eu_expadd (c a b : Cx) : Eqv (exp (c * (a + b))) (exp (c * a) * exp (c * b)) :=
  eqv_trans (exp_respects (CE.eqv [c, a, b] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering)
    (fun v => by cering))) (exp_add _ _)

theorem eu_norm_one : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le q_abs1)

/-- The point `iy`. -/
abbrev euP (y : Q) : Cx := ⟨R.ofQ 0, R.ofQ y⟩

theorem eu_hpq {y q : Q} (h0 : Q.Le 0 q) (h1' : Q.Le q 1) :
    Eqv (hp y 0 1 (R.ofQ q)) (ofR (R.ofQ q) + euP y) :=
  ⟨R.eqv_trans (clamp_self h0 h1') (RE.eqv [] (e1 := .const q) (e2 := .add (.const q) (.const 0))
    fun v => by qr2),
   RE.eqv [] (e1 := .const y) (e2 := .add (.const 0) (.const y)) fun v => by qr2⟩

/-- `2πik`. -/
abbrev euK (k : Int) : Cx := c2pi * ofZ k

theorem eu_expK (k : Int) : Eqv (exp (euK k)) (ofR (R.ofQ 1)) := ee_int k

theorem eu_exp1 (k : Int) (z : Cx) : Eqv (exp (euK k * (z + ofR (R.ofQ 1)))) (exp (euK k * z)) :=
  eqv_trans (eu_expadd _ _ _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (exp_respects (mul_one_eqv _)) (eu_expK k))) (mul_one_eqv _))

theorem eu_Kadd (a b : Int) (z : Cx) : Eqv (euK a * z + euK b * z) (euK (a + b) * z) :=
  eqv_trans (CE.eqv [c2pi, ofZ a, ofZ b, z]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering))
    (mul_respects (mul_respects (eqv_refl _) (ofZ_add a b)) (eqv_refl _))

theorem eu_ofZ0 : Eqv (ofZ 0) (ofR (R.ofQ 0)) :=
  ofR_respects (R.ofQ_eqv (show Q.Eqv (ofInt 0) 0 by unfold Q.Eqv ofInt; decide))

theorem eu_K0 (z : Cx) : Eqv (euK 0 * z) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (mul_respects (eqv_refl _) eu_ofZ0) (eqv_refl _))
    (CE.eqv [c2pi, z] (e1 := .mul (.mul (.var 0) (.const 0)) (.var 1)) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering))

/-- `e^{2πikt} = e(jt)e(−lt)` when `k = j − l`. -/
theorem eu_phi {k : Int} {j l : Nat} (hk : R.Eqv (R.ofQ (ofInt k)) (R.ofQ (mq j) + -R.ofQ (mq l))) (t : R) :
    Eqv (exp (euK k * ofR t)) (phiJL j l t) := by
  refine eqv_trans (exp_respects ?_) (eqv_symm (fefc j l t))
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (ofR_respects hk)) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [c2pi, ofR (R.ofQ (mq j) + -R.ofQ (mq l)), ofR t]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _))

/-- **The `i`-shift of a coefficient for two functions**: `F(z + i) = c·K(z)` gives `c_F(1) = c·c_K(0)`. -/
theorem eu_vper {F F' K K' : Cx → Cx} (EF : Ent F F') (EK : Ent K K') {c : Cx}
    (hw : ∀ z, Eqv (F (z + cI)) (c * K z)) : Eqv (elCoef EF 1) (c * elCoef EK 0) :=
  eqv_trans (int01_congr (el_hpU EF 1) (uci_cmul c (el_hpU EK 0)) fun u =>
    eqv_trans (EF.eF (el_hshift u)) (hw _)) (int01_cmul c (el_hpU EK 0) _)

/-- Cancelling an invertible factor `c·e^a`. -/
theorem eu_cancel {c c' a X Y : Cx} (hc : Eqv (c * c') (ofR (R.ofQ 1)))
    (h : Eqv X ((c * exp a) * Y)) (hX : Eqv X (ofR (R.ofQ 0))) : Eqv Y (ofR (R.ofQ 0)) := by
  have e : Eqv ((c' * exp (-a)) * (c * exp a)) (ofR (R.ofQ 1)) := by
    refine eqv_trans (CE.eqv [c, c', exp a, exp (-a)]
      (e1 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (mul_respects hc (exp_mul_exp_neg' a)) (one_mul_eqv _)
  have a1 : Eqv Y (((c' * exp (-a)) * (c * exp a)) * Y) :=
    eqv_symm (eqv_trans (mul_respects e (eqv_refl _)) (one_mul_eqv _))
  refine eqv_trans a1 (eqv_trans (CE.eqv [c' * exp (-a), c * exp a, Y]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eqv_symm h) hX)) (mul_zero_eqv _)

section
variable {G G' : Cx → Cx} (E : Ent G G')

/-- `H_k(z) = G(z) e^{2πikz}`, entire. -/
def euH (k : Int) := E.mul (elExpEnt (euK k) (norm_le_cxM _))

/-- `C_k = ∫₀¹ H_k`. -/
def euC (k : Int) : Cx := elCoef (euH E k) 0

theorem euC_idx {a b : Int} (h : a = b) : Eqv (euC E a) (euC E b) := by rw [h]; exact eqv_refl _

variable {w w' : Cx} (hww : Eqv (w * w') (ofR (R.ofQ 1)))
  (h1 : ∀ z, Eqv (G (z + ofR (R.ofQ 1))) (G z))
  (hi : ∀ z, Eqv (G (z + cI)) (w * (exp (euK (-1) * z) * G z)))
  (h0 : Eqv (elCoef E 0) (ofR (R.ofQ 0)))

include h1 in
theorem euH_1 (k : Int) (z : Cx) :
    Eqv (G (z + ofR (R.ofQ 1)) * exp (euK k * (z + ofR (R.ofQ 1)))) (G z * exp (euK k * z)) :=
  mul_respects (h1 z) (eu_exp1 k z)

include hi in
theorem euH_i (k : Int) (z : Cx) :
    Eqv (G (z + cI) * exp (euK k * (z + cI)))
      ((w * exp (euK k * cI)) * (G z * exp (euK (-1 + k) * z))) := by
  have e1 : Eqv (exp (euK (-1) * z) * exp (euK k * z)) (exp (euK (-1 + k) * z)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eu_Kadd _ _ z))
  refine eqv_trans (mul_respects (hi z) (eu_expadd _ _ _)) ?_
  refine eqv_trans (CE.eqv [w, exp (euK (-1) * z), G z, exp (euK k * z), exp (euK k * cI)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.mul (.var 0) (.var 4)) (.mul (.var 2) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)

include h1 hi in
/-- **The coefficient recursion** `C_k = w e^{2πik·i} C_{k−1}`. -/
theorem euC_rec (k : Int) : Eqv (euC E k) ((w * exp (euK k * cI)) * euC E (-1 + k)) :=
  eqv_trans (eqv_symm (el_coef_rel (euH E k) (euH_1 h1 k) 1))
    (eu_vper (euH E k) (euH E (-1 + k)) (fun z => euH_i hi k z))

include h0 in
theorem euC_zero : Eqv (euC E 0) (ofR (R.ofQ 0)) := by
  refine eqv_trans (int01_congr (el_hpU (euH E 0) 0) (el_hpU E 0) fun u => ?_) h0
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (eu_K0 _)) exp_zero)) (mul_one_eqv _)

/-- Integer induction up and down from `0` (Mathlib's `Int.induction_on`). -/
private theorem int_induction_on {p : Int → Prop} (i : Int) (zero : p 0)
    (succ : ∀ i : Nat, p i → p (i + 1)) (pred : ∀ i : Nat, p (-i) → p (-i - 1)) : p i := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih => exact succ n ih
  | negSucc n =>
    induction n with
    | zero => exact pred 0 zero
    | succ n ih => exact pred (n + 1) ih

include hww h1 hi h0 in
/-- **All coefficients vanish.** -/
theorem euC_all (k : Int) : Eqv (euC E k) (ofR (R.ofQ 0)) := by
  induction k using int_induction_on with
  | zero => exact euC_zero E h0
  | succ i ih =>
    refine eqv_trans (euC_rec E h1 hi _) ?_
    exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (euC_idx E (show -1 + ((i : Int) + 1) = i by omega)) ih))
      (mul_zero_eqv _)
  | pred i ih =>
    have r := euC_rec E h1 hi (-(i : Int))
    exact eu_cancel hww (eqv_trans r (mul_respects (eqv_refl _) (euC_idx E (show -1 + -(i : Int) = -(i : Int) - 1 by omega)))) ih

include hww h1 hi h0 in
/-- **The Fourier coefficients of `G(· + iy)` vanish.** -/
theorem eu_four_zero (j l : Nat) (y : Q) {ω : Nat → Nat}
    (hA : UC01 (fun u => G (hp y 0 1 u) * phiJL j l u) ω) :
    Eqv (int01 _ hA) (ofR (R.ofQ 0)) := by
  have hk : R.Eqv (R.ofQ (ofInt ((j : Int) - l))) (R.ofQ (mq j) + -R.ofQ (mq l)) :=
    RE.eqv [] (e1 := .const (ofInt ((j : Int) - l))) (e2 := .add (.const (mq j)) (.neg (.const (mq l))))
      fun v => by qrell
  have hU := el_hpU (euH E ((j : Int) - l)) y
  have hP := uci_cmul (exp (-(euK ((j : Int) - l) * euP y))) hU
  have e0 : Eqv (exp (-(euK ((j : Int) - l) * euP y)) * exp (euK ((j : Int) - l) * euP y)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (CE.eqv [euK ((j : Int) - l) * euP y]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) (fun v => by cering)
      (fun v => by cering))) exp_zero)
  have pt : ∀ q, Q.Le 0 q → Q.Le q 1 →
      Eqv (G (hp y 0 1 (R.ofQ q)) * phiJL j l (R.ofQ q))
        (exp (-(euK ((j : Int) - l) * euP y)) * (G (hp y 0 1 (R.ofQ q)) *
          exp (euK ((j : Int) - l) * hp y 0 1 (R.ofQ q)))) := by
    intro q hq0 hq1
    have ex : Eqv (exp (euK ((j : Int) - l) * hp y 0 1 (R.ofQ q)))
        (phiJL j l (R.ofQ q) * exp (euK ((j : Int) - l) * euP y)) :=
      eqv_trans (exp_respects (mul_respects (eqv_refl _) (eu_hpq hq0 hq1)))
        (eqv_trans (eu_expadd _ _ _) (mul_respects (eu_phi hk _) (eqv_refl _)))
    refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ex)) ?_)
    refine eqv_trans (CE.eqv [exp (-(euK ((j : Int) - l) * euP y)), G (hp y 0 1 (R.ofQ q)),
      phiJL j l (R.ofQ q), exp (euK ((j : Int) - l) * euP y)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (mul_respects (eqv_refl _) e0) (mul_one_eqv _)
  have c1 : Eqv (int01 _ hA) (int01 _ hP) :=
    intI_congr_on hA hP q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide) pt
  refine eqv_trans c1 (eqv_trans (int01_cmul _ hU hP) ?_)
  have hz : Eqv (elCoef (euH E ((j : Int) - l)) y) (ofR (R.ofQ 0)) :=
    eqv_trans (el_coef_rel (euH E _) (euH_1 h1 _) y) (euC_all E hww h1 hi h0 _)
  exact eqv_trans (mul_respects (eqv_refl _) hz) (mul_zero_eqv _)

include hww h1 hi h0 in
/-- **`G(iy) = 0`** for every rational `y`. -/
theorem eu_axis (y : Q) : Eqv (G (euP y)) (ofR (R.ofQ 0)) := by
  have hU := el_hpU E y
  have hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (G (hp y 0 1 t))) (R.ofQ (mq (E.B (elS y)))) :=
    fun t _ => E.bF _ _ (el_hp_ball y t)
  have q00 : Q.Le (0 : Q) 0 := Q.le_refl _
  have q01 : Q.Le (0 : Q) 1 := by unfold Q.Le; decide
  have q11 : Q.Le (1 : Q) 1 := Q.le_refl _
  have hper : Eqv (G (hp y 0 1 (R.ofQ 1))) (G (hp y 0 1 (R.ofQ 0))) := by
    refine eqv_trans (E.eF ?_) (h1 _)
    exact ⟨R.eqv_trans (clamp_self q01 q11) (R.eqv_symm (R.eqv_trans (R.add_respects
      (clamp_self q00 q01) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1))
        (e2 := .const 1) fun v => by qr2))),
      RE.eqv [] (e1 := .const y) (e2 := .add (.const y) (.const 0)) fun v => by qr2⟩
  have u := fejer_unique hU hB (fun j l _ h => eu_four_zero E hww h1 hi h0 j l y h) hper
  have hpt : Eqv (G (euP y)) (G (hp y 0 1 (R.ofQ 0))) := E.eF ⟨R.eqv_symm (clamp_self q00 q01), R.eqv_refl _⟩
  exact eqv_trans hpt u

/-! ## Translates -/

/-- The translate `z ↦ G(z + a)`. -/
def euG1 (a : Q) := E.affine (ofR (R.ofQ 1)) (ofR (R.ofQ a)) eu_norm_one (norm_le_cxM _)

include E h1 in
theorem eu_g1_1 (a : Q) (z : Cx) :
    Eqv (G (ofR (R.ofQ 1) * (z + ofR (R.ofQ 1)) + ofR (R.ofQ a)))
      (G (ofR (R.ofQ 1) * z + ofR (R.ofQ a))) :=
  eqv_trans (E.eF (CE.eqv [z, ofR (R.ofQ a)]
    (e1 := .add (.mul (.const 1) (.add (.var 0) (.const 1))) (.var 1))
    (e2 := .add (.add (.mul (.const 1) (.var 0)) (.var 1)) (.const 1))
    (fun v => by cering) (fun v => by cering))) (h1 _)


include E hi in
theorem eu_g1_i (a : Q) (z : Cx) :
    Eqv (G (ofR (R.ofQ 1) * (z + cI) + ofR (R.ofQ a)))
      ((w * exp (euK (-1) * ofR (R.ofQ a))) * (exp (euK (-1) * z) * G (ofR (R.ofQ 1) * z + ofR (R.ofQ a)))) := by
  have e1 : Eqv (ofR (R.ofQ 1) * (z + cI) + ofR (R.ofQ a)) ((ofR (R.ofQ 1) * z + ofR (R.ofQ a)) + cI) :=
    CE.eqv [z, ofR (R.ofQ a)] (e1 := .add (.mul (.const 1) (.add (.var 0) .ci)) (.var 1))
      (e2 := .add (.add (.mul (.const 1) (.var 0)) (.var 1)) .ci) (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (exp (euK (-1) * (ofR (R.ofQ 1) * z + ofR (R.ofQ a))))
      (exp (euK (-1) * ofR (R.ofQ a)) * exp (euK (-1) * z)) :=
    eqv_trans (exp_respects (CE.eqv [euK (-1), z, ofR (R.ofQ a)]
      (e1 := .mul (.var 0) (.add (.mul (.const 1) (.var 1)) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)))
      (exp_add _ _)
  refine eqv_trans (E.eF e1) (eqv_trans (hi _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects e2 (eqv_refl _))) ?_
  exact CE.eqv [w, exp (euK (-1) * ofR (R.ofQ a)), exp (euK (-1) * z), G (ofR (R.ofQ 1) * z + ofR (R.ofQ a))]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

include hww in
theorem eu_ww_a (A : Cx) : Eqv ((w * exp A) * (w' * exp (-A))) (ofR (R.ofQ 1)) :=
  eqv_trans (CE.eqv [w, w', exp A, exp (-A)] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects hww (exp_mul_exp_neg' A)) (one_mul_eqv _))

theorem eu_ofR_sub (x y : R) : Eqv (ofR x + -ofR y) (ofR (x + -y)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

theorem eu_abs_le3 {x : R} {a : Q} (hx : R.Le (R.abs x) (R.ofQ (mq 2))) (ha : Q.Le (Q.abs a) 1) :
    R.Le (R.abs (x + R.ofQ a)) (R.ofQ (mq 3)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_ofQ_eqv a) (R.ofQ_le ha)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const 1)) (e2 := .const (mq 3)) fun v => by qrell)))

include h1 in
/-- **The constant coefficient of a translate**: `∫₀¹ G(u + a) du = ∫₀¹ G` for `0 < a < 1`. -/
theorem eu_c0_shift {a : Q} (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1) :
    Eqv (elCoef (euG1 E a) 0) (elCoef E 0) := by
  have hab : Q.Le (Q.abs a) 1 := by
    unfold Q.Lt at ha0 ha1; unfold Q.Le Q.abs
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl] at ha0 ha1 ⊢
    have : 0 ≤ a.num := by omega
    simp only [Int.natAbs_of_nonneg this]
    omega
  have hg : UCI (fun x => G (ofR x)) 2 (E.ωu 2) := fun k x y hx hy hxy =>
    E.uc 2 k (ofR x) (ofR y) (R.le_of_eqv_of_le (norm_ofR x) hx) (R.le_of_eqv_of_le (norm_ofR y) hy)
      (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eu_ofR_sub x y)) (norm_ofR _)) hxy)
  have hg' : UCI (fun x => G (ofR (x + R.ofQ a))) 2 (E.ωu 3) := fun k x y hx hy hxy =>
    E.uc 3 k (ofR (x + R.ofQ a)) (ofR (y + R.ofQ a)) (R.le_of_eqv_of_le (norm_ofR _) (eu_abs_le3 hx hab))
      (R.le_of_eqv_of_le (norm_ofR _) (eu_abs_le3 hy hab))
      (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eu_ofR_sub _ _)) (R.eqv_trans (norm_ofR _)
        (R.abs_respects (RE.eqv [x, y, R.ofQ a] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring)))) hxy)
  have hge : ∀ x y, R.Eqv x y → Eqv (G (ofR x)) (G (ofR y)) := fun x y h => E.eF (ofR_respects h)
  have hper : ∀ x, Eqv (G (ofR (x + R.ofQ 1))) (G (ofR x)) := fun x => eqv_trans (E.eF (ofR_add _ _)) (h1 _)
  have ps := per_shift hg hge hper ha0 ha1 hg'
  have q01 : Q.Le (0 : Q) 1 := by unfold Q.Le; decide
  have e1 : Eqv (elCoef (euG1 E a) 0) (intI (fun x => G (ofR (x + R.ofQ a))) hg' per_qa0 per_qa1) :=
    intI_congr_on (el_hpU (euG1 E a) 0) hg' q_abs0 q_abs1 per_qa0 per_qa1 q01 fun q hq0 hq1 =>
      E.eF (eqv_trans (add_respects (mul_respects (eqv_refl _) (eu_hpq hq0 hq1)) (eqv_refl _))
        (eqv_trans (CE.eqv [ofR (R.ofQ q), ofR (R.ofQ a)]
          (e1 := .add (.mul (.const 1) (.add (.var 0) (.const 0))) (.var 1)) (e2 := .add (.var 0) (.var 1))
          (fun v => by cering) (fun v => by cering)) (eqv_symm (ofR_add _ _))))
  have e2 : Eqv (intI (fun x => G (ofR x)) hg per_qa0 per_qa1) (elCoef E 0) :=
    intI_congr_on hg (el_hpU E 0) per_qa0 per_qa1 q_abs0 q_abs1 q01 fun q hq0 hq1 =>
      E.eF (eqv_symm (eqv_trans (eu_hpq hq0 hq1) (CE.eqv [ofR (R.ofQ q)]
        (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))))
  exact eqv_trans e1 (eqv_trans ps e2)

include hww h1 hi h0 in
/-- **`G(a + ib) = 0`** for rational `0 < a < 1` and rational `b`. -/
theorem eu_rat01 {a : Q} (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1) (b : Q) :
    Eqv (G ⟨R.ofQ a, R.ofQ b⟩) (ofR (R.ofQ 0)) := by
  have c := eu_axis (euG1 E a) (eu_ww_a hww (euK (-1) * ofR (R.ofQ a))) (eu_g1_1 E h1 a) (eu_g1_i E hi a)
    (eqv_trans (eu_c0_shift E h1 ha0 ha1) h0) b
  have p1 : Eqv (⟨R.ofQ a, R.ofQ b⟩ : Cx) (ofR (R.ofQ 1) * euP b + ofR (R.ofQ a)) :=
    ⟨RE.eqv [] (e1 := .const a) (e2 := .add (.add (.mul (.const 1) (.const 0))
      (.neg (.mul (.const 0) (.const b)))) (.const a)) fun v => by qr2,
     RE.eqv [] (e1 := .const b) (e2 := .add (.add (.mul (.const 1) (.const b))
      (.mul (.const 0) (.const 0))) (.const 0)) fun v => by qr2⟩
  exact eqv_trans (E.eF p1) c

include E h1 in
theorem eu_shiftN (z : Cx) : ∀ n : Nat, Eqv (G (z + ofR (R.ofQ (mq n)))) (G z)
  | 0 => E.eF ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.const (mq 0))) (e2 := .var 0) fun v => by qrell,
      RE.eqv [z.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrell⟩
  | n + 1 => by
    have e : Eqv (z + ofR (R.ofQ (mq (n + 1)))) ((z + ofR (R.ofQ (mq n))) + ofR (R.ofQ 1)) :=
      ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.const (mq (n + 1))))
        (e2 := .add (.add (.var 0) (.const (mq n))) (.const 1)) fun v => by qrell,
       RE.eqv [z.im] (e1 := .add (.var 0) (.const 0))
        (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by qrell⟩
    exact eqv_trans (E.eF e) (eqv_trans (h1 _) (eu_shiftN z n))

/-- Integer part of a rational: `a = r + n` with `0 ≤ r < 1`. -/
theorem eu_floor (a : Q) : ∃ r : Q, Q.Le 0 r ∧ Q.Lt r 1 ∧ Q.Eqv a (r + ofInt (a.num / (a.den : Int))) := by
  have hd : (0 : Int) < (a.den : Int) := Int.ofNat_lt.2 a.den_pos
  refine ⟨⟨a.num % (a.den : Int), a.den, a.den_pos⟩, ?_, ?_, ?_⟩
  · unfold Q.Le
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact Int.emod_nonneg _ (Int.ne_of_gt hd)
  · unfold Q.Lt
    simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_one, Int.mul_one, Int.one_mul]
    exact Int.emod_lt_of_pos _ hd
  · unfold Q.Eqv ofInt
    simp only [add_num, add_den, Int.natCast_mul, Int.natCast_one, Int.mul_one]
    have h := Int.mul_ediv_add_emod a.num (a.den : Int)
    generalize a.num / (a.den : Int) = n at h ⊢
    generalize a.num % (a.den : Int) = m at h ⊢
    rw [← h]; iring

include hww h1 hi h0 in
/-- **`G(a + ib) = 0`** for all rationals `a, b`. -/
theorem eu_rat (a b : Q) : Eqv (G ⟨R.ofQ a, R.ofQ b⟩) (ofR (R.ofQ 0)) := by
  obtain ⟨r, hr0, hr1, ha⟩ := eu_floor a
  have hrz : Eqv (G ⟨R.ofQ r, R.ofQ b⟩) (ofR (R.ofQ 0)) := by
    rcases Int.lt_or_le 0 r.num with h | h
    · refine eu_rat01 E hww h1 hi h0 ?_ hr1 b
      unfold Q.Lt
      simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.natCast_one, Int.mul_one]
      exact h
    · have h0' : r.num = 0 := by
        unfold Q.Le at hr0
        simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.natCast_one,
          Int.mul_one] at hr0
        omega
      have hq : Q.Eqv r 0 := by unfold Q.Eqv; simp only [h0', show (0 : Q).num = 0 from rfl, Int.zero_mul]
      have hpt : Eqv (G ⟨R.ofQ r, R.ofQ b⟩) (G (euP b)) := E.eF ⟨R.ofQ_eqv hq, R.eqv_refl _⟩
      exact eqv_trans hpt (eu_axis E hww h1 hi h0 b)
  generalize a.num / (a.den : Int) = n at ha
  cases n with
  | ofNat m =>
    have e : Eqv (⟨R.ofQ a, R.ofQ b⟩ : Cx) (⟨R.ofQ r, R.ofQ b⟩ + ofR (R.ofQ (mq m))) :=
      ⟨R.eqv_trans (R.ofQ_eqv ha) (R.eqv_symm R.ofQ_add),
       RE.eqv [] (e1 := .const b) (e2 := .add (.const b) (.const 0)) fun v => by qr2⟩
    exact eqv_trans (E.eF e) (eqv_trans (eu_shiftN E h1 _ m) hrz)
  | negSucc m =>
    have e : Eqv (⟨R.ofQ a, R.ofQ b⟩ + ofR (R.ofQ (mq (m + 1))) : Cx) (⟨R.ofQ r, R.ofQ b⟩ : Cx) := by
      refine ⟨R.eqv_trans (R.add_respects (R.ofQ_eqv ha) (R.eqv_refl _)) ?_,
        RE.eqv [] (e1 := .add (.const b) (.const 0)) (e2 := .const b) fun v => by qr2⟩
      refine RE.eqv [] (e1 := .add (.const (r + ofInt (Int.negSucc m))) (.const (mq (m + 1)))) (e2 := .const r)
        fun v => ?_
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, Int.negSucc_eq]; push_cast; iring
    exact eqv_trans (eqv_symm (eu_shiftN E h1 _ (m + 1))) (eqv_trans (E.eF e) hrz)

include hww h1 hi h0 in
/-- **Theta uniqueness**: `G(z) = 0` for every `z`. -/
theorem eu_zero (z : Cx) : Eqv (G z) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  generalize hS : cxM z + 1 = S
  generalize hn : E.ωu S k = n
  have hzp : R.Le (norm (z + -(⟨R.ofQ (z.re.seq (2 * n + 1)), R.ofQ (z.im.seq (2 * n + 1))⟩ : Cx)))
      (R.ofQ (invSucc n)) :=
    R.le_trans (R.add_le_add (R.abs_sub_reading _ _) (R.abs_sub_reading _ _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double n))))
  generalize z.re.seq (2 * n + 1) = qa at hzp
  generalize z.im.seq (2 * n + 1) = qb at hzp
  have r := eu_rat E hww h1 hi h0 qa qb
  generalize (⟨R.ofQ qa, R.ofQ qb⟩ : Cx) = p at hzp r
  have hz : Ball S z := R.le_trans (norm_le_cxM z) (R.ofQ_le (mqw_mono (by omega)))
  have hp : Ball S p := by
    have e : Eqv p (z + -(z + -p)) :=
      CE.eqv [z, p] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (norm_le_cxM z) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans hzp
        (R.ofQ_le (Q.le_trans (invSucc_le_one n) (show Q.Le 1 (mq 1) by unfold Q.Le mq ofInt; decide))))))
      (R.le_of_eqv (R.eqv_trans (mq_add _ _) (R.ofQ_eqv ?_)))))
    rw [← hS]; exact Q.eqv_refl _
  have u := E.uc S k z p hz hp (by rw [hn]; exact hzp)
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (eqv_symm r)))) u) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring)

end

end Cx

end TDLean.Constructive
