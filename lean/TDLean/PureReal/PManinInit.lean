/-
  TDLean.PureReal.PManinInit -- **H495: the points of `F_p` sorted by the value of `f = x³ + Ax + B` (zero, nonzero
  square, non-square), the affine point count in terms of these classes, and the factorisations
  `f = Z·f₂`, `f^{(p−1)/2} + 1 = Q·Y₃`, `t^p − t = Z·Q·R` in `F_p[t]`, with no axioms at all** (move 12).

  `p = j + 2 = 2k + 3` prime, `w(c) = c³ + Ac + B`. `Init.cls c` is `0` if `w(c) ≡ 0`, `1` if `w(c)^{k+1} ≡ 1`
  (a nonzero square, by Euler), `2` otherwise (then `w(c)^{k+1} ≡ −1`). `Init.sel i m` lists the `c < m` of class `i`
  (decreasing). With `Z, R, Q` the products of `t − c` over the classes `0, 1, 2`:
  * **`Init.count`**: `#{(x, y) ∈ F_p² : y² = w(x)}` (`Hasse.countXY`, literal) `= |Z| + 2|R|`; `Init.len_sum`;
  * `Init.part`: `Π_{c<m} (t − c) = Z·Q·R`; `Init.dist_sel` (distinct points);
  * **`Init.f_fac`** (`f = Z·f₂`), **`Init.y_fac`** (`Y + 1 = Q·Y₃`, `Y = f^{k+1}`), **`Init.T_fac`** (`T − t = Z·Q·R`).

  Guards: `TDLean/Audit/PureRealWave595.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PEuler
import TDLean.PureReal.PFrobPoly

set_option autoImplicit false

namespace TDLean.PureReal

namespace Init

open Fp

variable (j k A B : Nat)

/-- `w(c) = c³ + Ac + B`. -/
def w (c : Nat) : Nat := c * c * c + A * c + B

/-- The class of `c`: `0` (`w ≡ 0`), `1` (`w^{k+1} ≡ 1`), `2`. -/
def cls (c : Nat) : Nat :=
  cond (isZ (j + 1) (w A B c)) 0 (cond (isZ (j + 1) ((fpCR (j + 1)).sub ((fpCR (j + 1)).pw (w A B c) (k + 1)) 1)) 1 2)

/-- The `c < m` of class `i`, decreasing. -/
def sel (i : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => cond (Nat.beq (cls j k A B m) i) (m :: sel i m) (sel i m)

theorem cls_cases (c : Nat) :
    (cls j k A B c = 0 ∧ FE (j + 1) (w A B c) 0) ∨
    (cls j k A B c = 1 ∧ ¬ FE (j + 1) (w A B c) 0 ∧ FE (j + 1) ((fpCR (j + 1)).pw (w A B c) (k + 1)) 1) ∨
    (cls j k A B c = 2 ∧ ¬ FE (j + 1) (w A B c) 0 ∧ ¬ FE (j + 1) ((fpCR (j + 1)).pw (w A B c) (k + 1)) 1) := by
  unfold cls
  cases h1 : isZ (j + 1) (w A B c) with
  | true => exact Or.inl ⟨rfl, isZ_t (j + 1) _ h1⟩
  | false =>
    cases h2 : isZ (j + 1) ((fpCR (j + 1)).sub ((fpCR (j + 1)).pw (w A B c) (k + 1)) 1) with
    | true => exact Or.inr (Or.inl ⟨rfl, isZ_f (j + 1) _ h1, (fpCR (j + 1)).eqv_of_sub0 (isZ_t (j + 1) _ h2)⟩)
    | false => exact Or.inr (Or.inr ⟨rfl, isZ_f (j + 1) _ h1,
        fun e => isZ_f (j + 1) _ h2 ((fpCR (j + 1)).sub_zero_of e)⟩)

theorem sel_t {i m : Nat} (h : cls j k A B m = i) : sel j k A B i (m + 1) = m :: sel j k A B i m := by
  show cond (Nat.beq (cls j k A B m) i) _ _ = _
  rw [h, CR.beq_self']; rfl

theorem sel_f {i i' m : Nat} (h : cls j k A B m = i') (hne : Nat.beq i' i = false) :
    sel j k A B i (m + 1) = sel j k A B i m := by
  show cond (Nat.beq (cls j k A B m) i) _ _ = _
  rw [h, hne]; rfl

/-! ## Counting -/

theorem len_sum : ∀ m, (sel j k A B 0 m).length + (sel j k A B 1 m).length + (sel j k A B 2 m).length = m
  | 0 => rfl
  | m + 1 => by
    have ih := len_sum m
    match cls_cases j k A B m with
    | Or.inl ⟨h, _⟩ =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      show ((sel j k A B 0 m).length + 1) + (sel j k A B 1 m).length + (sel j k A B 2 m).length = m + 1
      revert ih
      generalize (sel j k A B 0 m).length = a
      generalize (sel j k A B 1 m).length = b
      generalize (sel j k A B 2 m).length = c
      intro ih; rw [← ih]; nring
    | Or.inr (Or.inl ⟨h, _⟩) =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      show (sel j k A B 0 m).length + ((sel j k A B 1 m).length + 1) + (sel j k A B 2 m).length = m + 1
      revert ih
      generalize (sel j k A B 0 m).length = a
      generalize (sel j k A B 1 m).length = b
      generalize (sel j k A B 2 m).length = c
      intro ih; rw [← ih]; nring
    | Or.inr (Or.inr ⟨h, _⟩) =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      show (sel j k A B 0 m).length + (sel j k A B 1 m).length + ((sel j k A B 2 m).length + 1) = m + 1
      revert ih
      generalize (sel j k A B 0 m).length = a
      generalize (sel j k A B 1 m).length = b
      generalize (sel j k A B 2 m).length = c
      intro ih; rw [← ih]; nring

/-- **The affine point count** `= |Z| + 2|R|`. -/
theorem count (hp : Factor.EuclidLoop.IsPrime (j + 2)) (hj : j = k + k + 1) :
    ∀ m, Hasse.countXY (j + 2) A B m = (sel j k A B 0 m).length + 2 * (sel j k A B 1 m).length
  | 0 => rfl
  | m + 1 => by
    show Hasse.countXY (j + 2) A B m + Hasse.countY (j + 2) A B m (j + 2) = _
    rw [count hp hj m]
    match cls_cases j k A B m with
    | Or.inl ⟨h, h0⟩ =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, Euler.count0 j hp h0]
      show (_ : Nat) + _ + 1 = _ + 1 + _; nring
    | Or.inr (Or.inl ⟨h, h0, h1⟩) =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, Euler.count1 j hp hj h0 h1]
      show (_ : Nat) + 2 * _ + 2 = _ + 2 * (_ + 1); nring
    | Or.inr (Or.inr ⟨h, h0, h1⟩) =>
      rw [sel_f j k A B h rfl, sel_f j k A B h rfl, Euler.count2 j hp hj h0 h1]
      rfl

/-! ## Distinct points -/

theorem sel_lt (i : Nat) : ∀ m, AllLt m (sel j k A B i m)
  | 0 => trivial
  | m + 1 => by
    show AllLt (m + 1) (cond (Nat.beq (cls j k A B m) i) (m :: sel j k A B i m) (sel j k A B i m))
    cases Nat.beq (cls j k A B m) i with
    | true => exact ⟨Nat.lt_succ_self m, allLt_mono (Nat.le_succ m) _ (sel_lt i m)⟩
    | false => exact allLt_mono (Nat.le_succ m) _ (sel_lt i m)

theorem sel_desc (i : Nat) : ∀ m, Desc (sel j k A B i m)
  | 0 => trivial
  | m + 1 => by
    show Desc (cond (Nat.beq (cls j k A B m) i) (m :: sel j k A B i m) (sel j k A B i m))
    cases Nat.beq (cls j k A B m) i with
    | true => exact ⟨sel_lt j k A B i m, sel_desc i m⟩
    | false => exact sel_desc i m

theorem dist_sel (hp : Factor.EuclidLoop.IsPrime (j + 2)) (i : Nat) :
    (fpDF j hp).R.Dist (sel j k A B i (j + 2)) :=
  dist_desc j hp _ (sel_desc j k A B i _) (sel_lt j k A B i _)

/-- Every point of `sel i m` has class `i`. -/
def AllCls (i : Nat) : List Nat → Prop
  | [] => True
  | c :: L => cls j k A B c = i ∧ AllCls i L

theorem sel_cls (i : Nat) : ∀ m, AllCls j k A B i (sel j k A B i m)
  | 0 => trivial
  | m + 1 => by
    show AllCls j k A B i (cond (Nat.beq (cls j k A B m) i) (m :: sel j k A B i m) (sel j k A B i m))
    cases h : Nat.beq (cls j k A B m) i with
    | true => exact ⟨Nat.eq_of_beq_eq_true h, sel_cls i m⟩
    | false => exact sel_cls i m

/-! ## Polynomials -/

variable (hp : Factor.EuclidLoop.IsPrime (j + 2))

set_option quotPrecheck false in
local notation "SS" => (Fp.fpDF j hp).R
set_option quotPrecheck false in
local notation "PP" => CR.polyCR (Fp.fpDF j hp).R

/-- `f = t³ + At + B` in `F_p[t]`. -/
def fP : List Nat := Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B)
/-- `Y = f^{k+1}`. -/
def yP : List Nat := (PP).pw (fP j A B hp) (k + 1)

theorem peval_f (c : Nat) : (SS).eqv ((SS).peval c (fP j A B hp)) (w A B c) := by
  unfold fP Manin.fF
  refine (SS).trans ((SS).peval_padd _ _ _) ((SS).add_resp ((SS).trans ((SS).peval_padd _ _ _)
    ((SS).add_resp ((SS).trans ((SS).peval_pmul _ _ _) ((SS).mul_resp ((SS).trans ((SS).peval_pmul _ _ _)
      ((SS).mul_resp ((SS).peval_pX c) ((SS).peval_pX c))) ((SS).peval_pX c)))
      ((SS).trans ((SS).peval_pmul _ _ _) ((SS).mul_resp ((SS).peval_pC c A) ((SS).peval_pX c)))))
    ((SS).peval_pC c B))

theorem peval_y (c : Nat) : (SS).eqv ((SS).peval c (yP j k A B hp)) ((SS).pw (w A B c) (k + 1)) :=
  (SS).trans ((SS).peval_pw c _ _) ((SS).pw_resp (peval_f j A B hp c) _)

/-- For a non-square value, `w^{k+1} ≡ −1`. -/
theorem minus_one (hj : j = k + k + 1) {c : Nat} (h0 : ¬ FE (j + 1) (w A B c) 0)
    (h1 : ¬ FE (j + 1) ((SS).pw (w A B c) (k + 1)) 1) :
    (SS).eqv ((SS).add ((SS).pw (w A B c) (k + 1)) (SS).one) (SS).zero := by
  have hs := Euler.sq_root j hp hj (c := 1) (fun h => (Fp.fpDF j hp).one_ne_zero h)
  have hm := Euler.pm1 j hp h0
  have e : j + 1 = (k + 1) + (k + 1) := by rw [hj]; nring
  have e2 : (SS).pw (w A B c) (j + 1) = (SS).pw (w A B c) ((k + 1) + (k + 1)) := congrArg _ e
  rw [e2] at hm
  have hsq : (SS).eqv ((SS).mul ((SS).pw (w A B c) (k + 1)) ((SS).pw (w A B c) (k + 1))) (SS).one :=
    (SS).trans ((SS).symm ((SS).pw_add _ _ _)) hm
  have hz : (SS).eqv ((SS).mul ((SS).sub ((SS).pw (w A B c) (k + 1)) (SS).one)
      ((SS).add ((SS).pw (w A B c) (k + 1)) (SS).one)) (SS).zero := by
    refine (SS).trans ?_ ((SS).sub_zero_of hsq)
    generalize (SS).pw (w A B c) (k + 1) = y
    cring
  clear hs
  cases hz2 : isZ (j + 1) ((SS).add ((SS).pw (w A B c) (k + 1)) (SS).one) with
  | true => exact isZ_t (j + 1) _ hz2
  | false => exact absurd hz ((Fp.fpDF j hp).mul_ne (fun e => h1 ((SS).eqv_of_sub0 e)) (isZ_f (j + 1) _ hz2))

theorem allV_f : ∀ L : List Nat, AllCls j k A B 0 L → (SS).AllV (fP j A B hp) L
  | [], _ => trivial
  | c :: L, ⟨hc, h⟩ => ⟨by
      refine (SS).trans (peval_f j A B hp c) ?_
      match cls_cases j k A B c with
      | Or.inl ⟨_, h0⟩ => exact h0
      | Or.inr (Or.inl ⟨h', _⟩) => exact absurd (hc.symm.trans h') (by decide)
      | Or.inr (Or.inr ⟨h', _⟩) => exact absurd (hc.symm.trans h') (by decide),
    allV_f L h⟩

/-- `Y + 1`. -/
def y1P : List Nat := (PP).add (yP j k A B hp) (PP).one

theorem allV_y (hj : j = k + k + 1) : ∀ L : List Nat, AllCls j k A B 2 L → (SS).AllV (y1P j k A B hp) L
  | [], _ => trivial
  | c :: L, ⟨hc, h⟩ => ⟨by
      refine (SS).trans ((SS).peval_padd _ _ _) ((SS).trans ((SS).add_resp (peval_y j k A B hp c)
        ((SS).peval_pC c _)) ?_)
      match cls_cases j k A B c with
      | Or.inl ⟨h', _⟩ => exact absurd (hc.symm.trans h') (by decide)
      | Or.inr (Or.inl ⟨h', _⟩) => exact absurd (hc.symm.trans h') (by decide)
      | Or.inr (Or.inr ⟨_, h0, h1⟩) => exact minus_one j k A B hp hj h0 h1,
    allV_y hj L h⟩

/-- `Z`, `R`, `Q`: the products of `t − c` over the classes `0`, `1`, `2`. -/
def zP : List Nat := (SS).prodLin (sel j k A B 0 (j + 2))
def rP : List Nat := (SS).prodLin (sel j k A B 1 (j + 2))
def qP : List Nat := (SS).prodLin (sel j k A B 2 (j + 2))
/-- `f₂ = f / Z`, `Y₃ = (Y + 1)/Q`. -/
def f2P : List Nat := (Fp.fpDF j hp).quoL (sel j k A B 0 (j + 2)) (fP j A B hp)
def y3P : List Nat := (Fp.fpDF j hp).quoL (sel j k A B 2 (j + 2)) (y1P j k A B hp)

/-- **`f = Z·f₂`.** -/
theorem f_fac : (PP).eqv (fP j A B hp) ((PP).mul (zP j k A B hp) (f2P j k A B hp)) :=
  (Fp.fpDF j hp).divL _ _ (dist_sel j k A B hp 0) (allV_f j k A B hp _ (sel_cls j k A B 0 _))

/-- **`Y + 1 = Q·Y₃`.** -/
theorem y_fac (hj : j = k + k + 1) : (PP).eqv (y1P j k A B hp) ((PP).mul (qP j k A B hp) (y3P j k A B hp)) :=
  (Fp.fpDF j hp).divL _ _ (dist_sel j k A B hp 2) (allV_y j k A B hp hj _ (sel_cls j k A B 2 _))

omit k A B in
theorem part_step0 (L Pi Z Q R : List Nat) (ih : (PP).eqv Pi ((PP).mul ((PP).mul Z Q) R)) :
    (PP).eqv ((PP).mul L Pi) ((PP).mul ((PP).mul ((PP).mul L Z) Q) R) :=
  (PP).trans ((PP).mul_resp ((PP).refl _) ih) (by cring)
omit k A B in
theorem part_step1 (L Pi Z Q R : List Nat) (ih : (PP).eqv Pi ((PP).mul ((PP).mul Z Q) R)) :
    (PP).eqv ((PP).mul L Pi) ((PP).mul ((PP).mul Z Q) ((PP).mul L R)) :=
  (PP).trans ((PP).mul_resp ((PP).refl _) ih) (by cring)
omit k A B in
theorem part_step2 (L Pi Z Q R : List Nat) (ih : (PP).eqv Pi ((PP).mul ((PP).mul Z Q) R)) :
    (PP).eqv ((PP).mul L Pi) ((PP).mul ((PP).mul Z ((PP).mul L Q)) R) :=
  (PP).trans ((PP).mul_resp ((PP).refl _) ih) (by cring)

theorem part : ∀ m, (PP).eqv ((SS).prodLin (rangeD m)) ((PP).mul ((PP).mul ((SS).prodLin (sel j k A B 0 m))
    ((SS).prodLin (sel j k A B 2 m))) ((SS).prodLin (sel j k A B 1 m)))
  | 0 => by
    show (PP).eqv (PP).one ((PP).mul ((PP).mul (PP).one (PP).one) (PP).one)
    cring
  | m + 1 => by
    have ih := part m
    match cls_cases j k A B m with
    | Or.inl ⟨h, _⟩ =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      exact part_step0 j hp ((SS).lin ((SS).neg m)) _ _ _ _ ih
    | Or.inr (Or.inl ⟨h, _⟩) =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      exact part_step1 j hp ((SS).lin ((SS).neg m)) _ _ _ _ ih
    | Or.inr (Or.inr ⟨h, _⟩) =>
      rw [sel_t j k A B h, sel_f j k A B h rfl, sel_f j k A B h rfl]
      exact part_step2 j hp ((SS).lin ((SS).neg m)) _ _ _ _ ih

/-- **`T − t = Z·Q·R`.** -/
theorem T_fac : (PP).eqv ((PP).sub (FrobP.tT j hp) (SS).pX)
    ((PP).mul ((PP).mul (zP j k A B hp) (qP j k A B hp)) (rP j k A B hp)) :=
  (PP).trans (FrobP.T_sub j hp) (part j k A B hp (j + 2))

end Init

end TDLean.PureReal
