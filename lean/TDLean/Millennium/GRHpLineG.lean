/-
  TDLean.Millennium.GRHpLineG -- **GRH for `E_p : y² = x³ − p²x`, step 1: `Λ_p` on the line `Re w = 1`**
  (choice-free).

  For the completed `L`-function `Λ_p(w) = I(w) + ε I(2 − w)` of `BSDpMellin3`/`BSDpCx` (coordinate `w = s`,
  centre of the functional equation `w = 1`), generic in the integer table `c` and the integer `ε`:
  * conjugation passes through the theta integral (`cj_thBPG`, `cj_HvPG`, **`cj_IvCPG`**: `conj I(v) = I(v̄)`), so
    **`cj_LamPG`**: `Λ(w̄) = conj Λ(w)` (the coefficients are integers);
  * with `Λ(2 − w) = ε Λ(w)` and `w̄ = 2 − w` on the line `w = 1 + it`: **`LamP_line_imG`**: `Λ(1 + it)` is real
    when `ε = 1`, and **`LamP_line_reG`**: purely imaginary when `ε = −1`;
  * `Λ_p` as entire data (`lamEntPG`, the fold of `ivEntPG`), and `G(z) = Λ_p(1/2 + 2z)` (`lamGEntG`, `Ent.aff`),
    which puts the line `Re w = 1` on the line `Re z = 1/4` of the generic machinery (`wLine t = 1/4 + it/2` goes to
    `1 + it`, the height is kept) and turns `w ↦ 2 − w` into `z ↦ 1/2 − z`;
  * **`lamLinePG`**: for `ε = 1` the line function `t ↦ Λ_p(1 + it)` (`RLamPG`), and **`lamP_sgn_zeroG`**: a sign
    change of `t ↦ Λ_p(1 + it)` on `[a, b]` is an exact zero `Λ_p(1 + iγ) = 0` with `a ≤ γ ≤ b`;
  * for `E_p` itself (`cP p`, `rootNP p`): **`LamWp_line_imG`** (`p ≡ 1, 3 mod 8`) and **`LamWp_line_reG`**
    (`p ≡ 5, 7 mod 8`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpCx
import TDLean.Millennium.BSDpMod8
import TDLean.Constructive.CxLamLine
import TDLean.Constructive.CxGoodLine4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## Conjugation through the theta integral -/

section Conj

variable (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem cj_thBPG (v : Cx) (m : Nat) (u : R) : Eqv (conj (thBP p v m u)) (thBP p (conj v) m u) :=
  eqv_trans (eqv_symm (exp_conj _)) (exp_respects (eqv_trans (cj_add _ _)
    (add_respects (cj_mulR _ _) (eqv_trans (cj_neg _) (neg_respects (cj_ofR _))))))

theorem cj_hBPG (v : Cx) (m : Nat) (u : R) : Eqv (conj (hBP p c v m u)) (hBP p c (conj v) m u) :=
  eqv_trans (cj_ofZ _ _) (mul_respects (eqv_refl _) (cj_thBPG p v m _))

theorem cj_HvPG (v : Cx) {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (conj v)) (R.ofQ (mq S'))) (u : R) :
    Eqv (conj (HvP p c hc v hS u)) (HvP p c hc (conj v) hS' u) :=
  cj_dLim (fun m => cj_hBPG p c v m u) _ _

/-- **`conj I(v) = I(v̄)`.** -/
theorem cj_IvCPG (v : Cx) : Eqv (conj (IvCP p c hc v)) (IvCP p c hc (conj v)) :=
  cj_HInt _ (HvP_rdecay p c hc v (norm_le_cxM v)) _ (HvP_rdecay p c hc (conj v) (norm_le_cxM (conj v)))
    fun u => cj_HvPG p c hc v _ _ u

theorem cj_twoG (w : Cx) : Eqv (conj (two + -w)) (two + -conj w) :=
  eqv_trans (cj_sub _ _) (add_respects (cj_ofR _) (eqv_refl _))

variable (ε : Int)

/-- **`Λ(w̄) = conj Λ(w)`.** -/
theorem cj_LamPG (w : Cx) : Eqv (conj (LamP p ε c hc w)) (LamP p ε c hc (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (cj_IvCPG p c hc w) (eqv_trans (cj_ofZ _ _) (mul_respects (eqv_refl _)
    (eqv_trans (cj_IvCPG p c hc _) (IvCP_respects p c hc (cj_twoG w))))))

/-- The point `1 + it` of the line. -/
abbrev wPG (t : R) : Cx := ⟨R.ofQ 1, t⟩

theorem wPG_conj (t : R) : Eqv (conj (wPG t)) (two + -wPG t) :=
  ⟨RE.eqv [] (e1 := .const 1) (e2 := .add (.const (mq 2)) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide,
   RE.eqv [t] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qrc⟩

theorem LamP_respectsG {a b : Cx} (e : Eqv a b) : Eqv (LamP p ε c hc a) (LamP p ε c hc b) :=
  add_respects (IvCP_respects p c hc e) (mul_respects (eqv_refl _)
    (IvCP_respects p c hc (add_respects (eqv_refl _) (neg_respects e))))

/-- `conj Λ(1 + it) = ε Λ(1 + it)`. -/
theorem LamP_line_cjG (hε : ε * ε = 1) (t : R) :
    Eqv (conj (LamP p ε c hc (wPG t))) (ofZ ε * LamP p ε c hc (wPG t)) :=
  eqv_trans (cj_LamPG p c hc ε _) (eqv_trans (LamP_respectsG p c hc ε (wPG_conj t)) (LamP_symm p ε c hc hε _))

theorem one_mul_ofZG : Eqv (ofZ 1) (ofR (R.ofQ 1)) := ⟨R.eqv_refl _, R.eqv_refl _⟩

/-- **`Λ(1 + it)` is real when `ε = 1`.** -/
theorem LamP_line_imG (t : R) : R.Eqv (LamP p 1 c hc (wPG t)).im (R.ofQ 0) := by
  have h := LamP_line_cjG p c hc 1 (by decide) t
  generalize LamP p 1 c hc (wPG t) = X at h
  have h2 := h.2
  -- `−Im X = Im X`
  have e : R.Eqv (-X.im) X.im := R.eqv_trans h2 (RE.eqv [X.re, X.im]
    (e1 := .add (.mul (.const (ofInt 1)) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1) fun v => by qrc)
  exact TDLean.Constructive.Cx.eqv_zero_of_neg (R.eqv_symm e)

/-- **`Λ(1 + it)` is purely imaginary when `ε = −1`.** -/
theorem LamP_line_reG (t : R) : R.Eqv (LamP p (-1) c hc (wPG t)).re (R.ofQ 0) := by
  have h := LamP_line_cjG p c hc (-1) (by decide) t
  generalize LamP p (-1) c hc (wPG t) = X at h
  have h1 := h.1
  have e : R.Eqv X.re (-X.re) := R.eqv_trans h1 (RE.eqv [X.re, X.im]
    (e1 := .add (.mul (.const (ofInt (-1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .neg (.var 0))
    fun v => by qrc)
  exact TDLean.Constructive.Cx.eqv_zero_of_neg e

end Conj

/-! ## `Λ_p` as entire data -/

section EntP

variable (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem IvCP'_respectsG {a b : Cx} (e : Eqv a b) : Eqv (IvCP' p c hc a) (IvCP' p c hc b) :=
  der_resp_ball (IvCP_hasDeriv p c hc) (fun e => IvCP_respects p c hc e) e

/-- **`I` with its derivative, as an entire function.** -/
def ivEntPG : Ent (IvCP p c hc) (IvCP' p c hc) where
  ω := IvPω p B
  B := IvBP p B
  B' := IvBP' p B
  der := IvCP_hasDeriv p c hc
  bF := fun _ _ hw => IvCP_bd p c hc hw
  bF' := fun _ _ hw => IvCP'_bd p c hc hw
  eF := fun e => IvCP_respects p c hc e
  eF' := fun e => IvCP'_respectsG p c hc e

variable (ε : Int)

/-- `Λ'(w) = I'(w) − ε I'(2 − w)`. -/
abbrev LamP' (w : Cx) : Cx :=
  IvCP' p c hc w + ofZ ε * (IvCP' p c hc (two + -w) * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))

/-- **`Λ_p` with its derivative, as an entire function.** -/
def lamEntPG : Ent (LamP p ε c hc) (LamP' p c hc ε) := (ivEntPG p c hc).fold two (ofZ ε)

/-- The centre `1/2` of the affine change. -/
abbrev zHG : Cx := ofR (R.ofQ (invSucc 1))

theorem zHG_norm : R.Le (norm zHG) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))))
    (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))

/-- `G(z) = Λ_p(1/2 + 2z)`. -/
abbrev LamGG (z : Cx) : Cx := LamP p ε c hc (zHG + ofR (R.ofQ (mq 2)) * z)
abbrev LamGG' (z : Cx) : Cx := ofR (R.ofQ (mq 2)) * LamP' p c hc ε (zHG + ofR (R.ofQ (mq 2)) * z)

/-- **`G(z) = Λ_p(1/2 + 2z)` as an entire function.** -/
def lamGEntG : Ent (LamGG p c hc ε) (LamGG' p c hc ε) := (lamEntPG p c hc ε).aff zHG zHG_norm 2

/-- `1/2 + 2(1/4 + it/2) = 1 + it`. -/
theorem wLine_wPG (t : R) : Eqv (zHG + ofR (R.ofQ (mq 2)) * wLine t) (wPG t) :=
  ⟨RE.eqv [t] (e1 := .add (.const (invSucc 1)) (.add (.mul (.const (mq 2)) (.const (invSucc 3)))
      (.neg (.mul (.const 0) (.mul (.const (invSucc 1)) (.var 0)))))) (e2 := .const 1) fun v => by qrc,
   RE.eqv [t] (e1 := .add (.const 0) (.add (.mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0)))
      (.mul (.const 0) (.const (invSucc 3))))) (e2 := .var 0) fun v => by qrc⟩

theorem LamGG_line (t : R) : Eqv (LamGG p c hc ε (wLine t)) (LamP p ε c hc (wPG t)) :=
  (lamEntPG p c hc ε).eF (wLine_wPG t)

/-- `Λ_p(1 + it)`, real for `ε = 1`. -/
abbrev RLamPG (t : R) : R := (LamGG p c hc 1 (wLine t)).re

theorem RLamPG_eq (t : R) : R.Eqv (RLamPG p c hc t) (LamP p 1 c hc (wPG t)).re := (LamGG_line p c hc 1 t).1

/-- **The line function of `Λ_p`** for `ε = 1`: the input of the sign-change and count machinery. -/
def lamLinePG : LineFn (LamGG p c hc 1) (LamGG' p c hc 1) (RLamPG p c hc) :=
  LineFn.ofReal (lamGEntG p c hc 1) fun t => R.eqv_trans (LamGG_line p c hc 1 t).2 (LamP_line_imG p c hc t)

/-- **A sign change of `t ↦ Λ_p(1 + it)` on `[a, b]` is a zero `Λ_p(1 + iγ) = 0`, `a ≤ γ ≤ b`** (`ε = 1`), given one
  point where `Λ_p(1 + it) ≠ 0`. -/
theorem lamP_sgn_zeroG (st : LStart (RLamPG p c hc)) (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a))
    (h : FChg (RLamPG p c hc) dn a b) :
    Eqv (LamP p 1 c hc (wPG ((lamLinePG p c hc).sgnZero st dn a b hab h))) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) ((lamLinePG p c hc).sgnZero st dn a b hab h) ∧
      R.Le ((lamLinePG p c hc).sgnZero st dn a b hab h) (R.ofQ b) :=
  ⟨eqv_trans (eqv_symm (LamGG_line p c hc 1 _)) ((lamLinePG p c hc).sgnZero_F st dn a b hab h),
    ((lamLinePG p c hc).sgnZero_spec st dn a b hab h).2⟩

end EntP

/-! ## For `E_p` -/

/-- **`Λ(E_p, 1 + it)` is real** when the root number is `+1` (`p ≡ 1, 3 mod 8`). -/
theorem LamWp_line_imG {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h1 : rootNP p = 1) (t : R) :
    R.Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) (wPG t)).im (R.ofQ 0) := by
  have _ := hp
  rw [h1]; exact LamP_line_imG p (cP p) (cP_bd (by omega)) t

/-- **`Λ(E_p, 1 + it)` is purely imaginary** when the root number is `−1` (`p ≡ 5, 7 mod 8`). -/
theorem LamWp_line_reG {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h1 : rootNP p = -1) (t : R) :
    R.Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) (wPG t)).re (R.ofQ 0) := by
  have _ := hp
  rw [h1]; exact LamP_line_reG p (cP p) (cP_bd (by omega)) t

end TDLean.Millennium.BSD.MCx
