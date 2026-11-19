/-
  TDLean.Constructive.CxWeilPlace -- **W1010: the archimedean place alone is not positive; the primes are needed**
  (move 13, semi-local Weil forms).

  Weil's arithmetic side splits by places: `gWArith A = gwInf A − 2·gwLam A` with the archimedean part
  `gwInf A = gwPole A + gwLogPi A + gwPsi A` (pole, `log π` and digamma terms) and the prime part `gwLam A`
  (all prime powers). Here:
  * **`Cx.gwInf`**, `Cx.gWArith_inf` (the split, definitional), `Cx.gwInf_lin`, `Cx.gwInf_lin_re` (linear in the weight);
  * the archimedean part of the three family weights in closed form and enclosed: **`Cx.gwInf_S0`** (hat),
    **`Cx.gwInf_SH`** (`cos(z/2)·h`), **`Cx.gwInf_S1`** (`cos z·h`), from the W924–W929 values with the prime sums
    removed; mpmath (Lean units): `π·0.5419804`, `π·0.8136447`, `π·1.4341333`;
  * **`Cx.gwInf_F3`**: for `F = c₀·hat + c₁·hat(· − ½) + c₂·hat(· − 1)` (weight `admF3 c`, W930) the archimedean part
    is the Gram form of the archimedean entries;
  * **`Cx.arch_neg3`**: for `F = hat − hat(· − 1)` (support of length 3, i.e. `PWL(3/2)` after centring)
    `Re gwInf(admF3 1 0 (−1)) ≤ −5` (value `−5.6056`; `‖F‖² = 1`), while the full arithmetic side is
    `≥ 1/1000` (W930); so the prime part `−2·Re gwLam ≥ 5`: **`Cx.primes_needed3`**;
  * **`Cx.arch_neg3H`**, **`Cx.primes_needed3H`**: the same for `F = hat − hat(· − ½)` (support of length 5/2):
    `Re gwInf ≤ −3/2` (value `−1.7069`), full side `≥ 1/1000`.

  So the archimedean part of Weil's form, by itself, is not positive on these test functions, and positivity of the
  whole form (proved on `span{hat, hat(· − ½), hat(· − 1)}`, W930) needs the prime terms. Numerically (move-13
  plan) the archimedean form fails from support `a ≈ 0.3738` on, in the odd sector. This is a statement about the
  explicit-formula terms, not progress on RH; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilGram3Z

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## The archimedean part -/

/-- **The archimedean part** of the arithmetic side: pole + `log π` + digamma. -/
def gwInf (A : AdmW) : Cx := gwPole A + gwLogPi A + gwPsi A

/-- **The split by places**: `gWArith A = gwInf A − 2·gwLam A`. -/
theorem gWArith_inf (A : AdmW) : Eqv (gWArith A) (gwInf A + -(ofR (R.ofQ 2) * gwLam A)) := eqv_refl _

theorem gwInf_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwInf (AdmW.lin2 a b A B)) (a * gwInf A + b * gwInf B) :=
  eqv_trans (add_respects (eqv_trans (add_respects (gwPole_lin a b A B) (gwLogPi_lin a b A B))
    (lin_add_alg _ _ _ _ _ _)) (gwPsi_lin a b A B)) (lin_add_alg _ _ _ _ _ _)

theorem gwInf_lin_re (a b x y : R) (A B : AdmW) (hA : Eqv (gwInf A) (ofR x)) (hB : Eqv (gwInf B) (ofR y)) :
    Eqv (gwInf (AdmW.lin2 (ofR a) (ofR b) A B)) (ofR (a * x + b * y)) :=
  eqv_trans (gwInf_lin _ _ A B) (eqv_trans (add_respects (mul_respects (eqv_refl _) hA) (mul_respects (eqv_refl _) hB))
    (lin_re_alg a b x y))

/-! ## The three family weights -/

abbrev iZ0 : R := polR0 + logR0 + wPsiR0
abbrev iZH : R := polRH + logRH + wPsiRH
abbrev iZ1 : R := polR1 + logR1 + wPsiR1

theorem gwInf_S0 : Eqv (gwInf S0.adm) (ofR iZ0) := rq_add (rq_add (spPole S0) gwLogPi_S0) gwPsi_S0
theorem gwInf_SH : Eqv (gwInf SH.adm) (ofR iZH) := rq_add (rq_add (spPole SH) gwLogPi_SH) gwPsi_SH
theorem gwInf_S1 : Eqv (gwInf S1.adm) (ofR iZ1) := rq_add (rq_add (spPole S1) gwLogPi_S1) gwPsi_S1

abbrev iZ0I : Q × Q := iva (iva polI0 logI0) psiI0
abbrev iZHI : Q × Q := iva (iva polIH logIH) psiIH
abbrev iZ1I : Q × Q := iva (iva polI1 logI1) psiI1

theorem iZ0_in : InIv iZ0 iZ0I := iva_spec (iva_spec pole0_in log0_in) psi0_in
theorem iZH_in : InIv iZH iZHI := iva_spec (iva_spec poleH_in logH_in) psiH_in
theorem iZ1_in : InIv iZ1 iZ1I := iva_spec (iva_spec pole1_in log1_in) psi1_in

/-! ## The span of three hats -/

/-- The archimedean Gram form `(c₀² + c₁² + c₂²)I₀ + 2(c₀c₁ + c₁c₂)I_H + 2c₀c₂I₁`. -/
abbrev qI3 (c0 c1 c2 : R) : R :=
  (c0 * c0 + c1 * c1 + c2 * c2) * iZ0 + R.ofQ 2 * (c0 * c1 + c1 * c2) * iZH + R.ofQ 2 * (c0 * c2) * iZ1

/-- **The archimedean part of `F ∗ F̃`**, `F = c₀·hat + c₁·hat(· − ½) + c₂·hat(· − 1)`. -/
theorem gwInf_F3 (c0 c1 c2 : R) : Eqv (gwInf (admF3 c0 c1 c2)) (ofR (qI3 c0 c1 c2)) :=
  eqv_trans (gwInf_lin_re _ _ _ _ _ S1.adm (gwInf_lin_re _ _ _ _ S0.adm SH.adm gwInf_S0 gwInf_SH) gwInf_S1)
    (ofR_respR (qG3_alg _ _ _ _ _ _))

/-- Interval of `qI3` at rational coefficients. -/
abbrev qI3I (c0 c1 c2 : Q) : Q × Q :=
  iva (iva (ivMulR (iva (iva (ivMulR (c0, c0) (c0, c0)) (ivMulR (c1, c1) (c1, c1))) (ivMulR (c2, c2) (c2, c2))) iZ0I)
    (ivMulR (ivMulR (2, 2) (iva (ivMulR (c0, c0) (c1, c1)) (ivMulR (c1, c1) (c2, c2)))) iZHI))
    (ivMulR (ivMulR (2, 2) (ivMulR (c0, c0) (c2, c2))) iZ1I)

theorem qI3_in (c0 c1 c2 : Q) : InIv (qI3 (R.ofQ c0) (R.ofQ c1) (R.ofQ c2)) (qI3I c0 c1 c2) :=
  iva_spec (iva_spec (ivMulR_spec (iva_spec (iva_spec (ivMulR_spec (const_in _) (const_in _))
    (ivMulR_spec (const_in _) (const_in _))) (ivMulR_spec (const_in _) (const_in _))) iZ0_in)
    (ivMulR_spec (ivMulR_spec (const_in _) (iva_spec (ivMulR_spec (const_in _) (const_in _))
      (ivMulR_spec (const_in _) (const_in _)))) iZH_in))
    (ivMulR_spec (ivMulR_spec (const_in _) (ivMulR_spec (const_in _) (const_in _))) iZ1_in)

theorem inf3_re_le (c0 c1 c2 b : Q) (h : Q.Le (qI3I c0 c1 c2).2 b) :
    R.Le (gwInf (admF3 (R.ofQ c0) (R.ofQ c1) (R.ofQ c2))).re (R.ofQ b) :=
  R.le_trans (R.le_of_eqv (gwInf_F3 _ _ _).1) (R.le_trans (qI3_in c0 c1 c2).2 (R.ofQ_le h))

/-- The full side at rational coefficients: `Re gWArith (admF3 c) ≥ 5·10⁻⁴·|c|²` (W930) as a rational bound. -/
theorem full3_re_ge (c0 c1 c2 b : Q) (h : Q.Le b (g3m * (c0 * c0 + c1 * c1 + c2 * c2))) :
    R.Le (R.ofQ b) (gWArith (admF3 (R.ofQ c0) (R.ofQ c1) (R.ofQ c2))).re := by
  have e : R.Eqv (R.ofQ (g3m * (c0 * c0 + c1 * c1 + c2 * c2)))
      (R.ofQ g3m * (R.ofQ c0 * R.ofQ c0 + R.ofQ c1 * R.ofQ c1 + R.ofQ c2 * R.ofQ c2)) :=
    RE.eqv [] (e1 := .const (g3m * (c0 * c0 + c1 * c1 + c2 * c2)))
      (e2 := .mul (.const g3m) (.add (.add (.mul (.const c0) (.const c0)) (.mul (.const c1) (.const c1)))
        (.mul (.const c2) (.const c2)))) fun v => Q.eqv_refl _
  exact R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv e) (R.le_trans (weil_gram3_strict _ _ _)
    (R.le_of_eqv (R.eqv_symm (gWArith_F3 _ _ _).1))))

/-- From the split: `−2·Re gwLam = Re gWArith − Re gwInf`. -/
theorem prime_part_ge (A : AdmW) {lo hi : Q} (h1 : R.Le (R.ofQ lo) (gWArith A).re) (h2 : R.Le (gwInf A).re (R.ofQ hi)) :
    R.Le (R.ofQ (lo + -hi)) (-(ofR (R.ofQ 2) * gwLam A)).re := by
  have e : R.Eqv (gWArith A).re ((gwInf A).re + (-(ofR (R.ofQ 2) * gwLam A)).re) := R.eqv_refl _
  have h3 := R.le_trans h1 (R.le_of_eqv e)
  generalize (gwInf A).re = X at h2 h3
  generalize (-(ofR (R.ofQ 2) * gwLam A)).re = Y at h3 ⊢
  have s := R.add_le_add h3 (R.neg_le_neg h2)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans s (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (lo + -hi)) (e2 := .add (.const lo) (.neg (.const hi))) fun v => Q.eqv_refl _
  · exact RE.eqv [X, Y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qrc

/-! ## The certified negative vectors -/

theorem arch3_hi : Q.Le (qI3I 1 0 (-1)).2 (-5) := by decide +kernel

/-- **The archimedean part is negative at `F = hat − hat(· − 1)`**: `Re gwInf(F ∗ F̃) ≤ −5` (`‖F‖² = 1`). -/
theorem arch_neg3 : R.Le (gwInf (admF3 (R.ofQ 1) (R.ofQ 0) (R.ofQ (-1)))).re (R.ofQ (-5)) :=
  inf3_re_le 1 0 (-1) (-5) arch3_hi

theorem full3_lo : Q.Le ⟨1, 1000, by decide⟩ (g3m * (1 * 1 + 0 * 0 + (-1) * (-1))) := by decide +kernel

/-- **The primes are needed at `F = hat − hat(· − 1)`**: the archimedean part is `≤ −5`, the whole arithmetic side
    is `≥ 1/1000`, so the prime part `−2·Re gwLam` is `≥ 5 + 1/1000`. -/
theorem primes_needed3 :
    R.Le (gwInf (admF3 (R.ofQ 1) (R.ofQ 0) (R.ofQ (-1)))).re (R.ofQ (-5)) ∧
    R.Le (R.ofQ ⟨1, 1000, by decide⟩) (gWArith (admF3 (R.ofQ 1) (R.ofQ 0) (R.ofQ (-1)))).re ∧
    R.Le (R.ofQ (⟨1, 1000, by decide⟩ + -(-5))) (-(ofR (R.ofQ 2) * gwLam (admF3 (R.ofQ 1) (R.ofQ 0) (R.ofQ (-1))))).re :=
  have h1 := full3_re_ge 1 0 (-1) _ full3_lo
  ⟨arch_neg3, h1, prime_part_ge _ h1 arch_neg3⟩

theorem arch3H_hi : Q.Le (qI3I 1 (-1) 0).2 ⟨-3, 2, by decide⟩ := by decide +kernel

/-- **The archimedean part is negative at `F = hat − hat(· − ½)`**: `Re gwInf(F ∗ F̃) ≤ −3/2` (`‖F‖² = 3/8`). -/
theorem arch_neg3H : R.Le (gwInf (admF3 (R.ofQ 1) (R.ofQ (-1)) (R.ofQ 0))).re (R.ofQ ⟨-3, 2, by decide⟩) :=
  inf3_re_le 1 (-1) 0 _ arch3H_hi

theorem full3H_lo : Q.Le ⟨1, 1000, by decide⟩ (g3m * (1 * 1 + (-1) * (-1) + 0 * 0)) := by decide +kernel

/-- **The primes are needed at `F = hat − hat(· − ½)`** (support of length 5/2). -/
theorem primes_needed3H :
    R.Le (gwInf (admF3 (R.ofQ 1) (R.ofQ (-1)) (R.ofQ 0))).re (R.ofQ ⟨-3, 2, by decide⟩) ∧
    R.Le (R.ofQ ⟨1, 1000, by decide⟩) (gWArith (admF3 (R.ofQ 1) (R.ofQ (-1)) (R.ofQ 0))).re ∧
    R.Le (R.ofQ (⟨1, 1000, by decide⟩ + -⟨-3, 2, by decide⟩))
      (-(ofR (R.ofQ 2) * gwLam (admF3 (R.ofQ 1) (R.ofQ (-1)) (R.ofQ 0)))).re :=
  have h1 := full3_re_ge 1 (-1) 0 _ full3H_lo
  ⟨arch_neg3H, h1, prime_part_ge _ h1 arch_neg3H⟩

end Cx

end TDLean.Constructive
