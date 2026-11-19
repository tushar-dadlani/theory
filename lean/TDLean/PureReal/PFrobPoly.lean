/-
  TDLean.PureReal.PFrobPoly -- **H491: Frobenius in `F_p[t]`: `f(t)^p = f(t^p)` for `f = t³ + At + B`, the Frobenius
  point `f·Y² = f(t^p)` with `Y = f^{(p−1)/2}`, and `t^p − t = Π_{c ∈ F_p} (t − c)`, with no axioms at all**
  (move 12).

  `F = F_p` (`Fp.fpDF j hp`, `p = j + 2` prime), `T = t^p` in `F_p[t]`.
  * `FrobP.char_poly` (`p = 0` in `F_p[t]`), `FrobP.pw_cp` (powers of constants), `FrobP.fermat_cp`;
  * **`FrobP.f_pow`**: `f(t)^p = f(T)` (`CR.frob` in `F_p[t]` plus Fermat on the coefficients);
  * **`FrobP.fY`**: for `p = 2k + 3`, `f·Y·Y = f(T)` with `Y = f^{k+1}`: the point `(T, Y)` lies on the twist
    `f(t)Y² = f(X)` (Manin's `P₁`);
  * `FrobP.peval_T` (`T(c) = c`), **`FrobP.T_sub`**: `T − t = Π_{c < p} (t − c)` (a monic polynomial of degree `p`
    with the `p` distinct roots `0, …, p − 1`).

  Guards: `TDLean/Audit/PureRealWave591.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PManinStep
import TDLean.PureReal.PRoots

set_option autoImplicit false

namespace TDLean.PureReal

namespace FrobP

variable (j : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2))

set_option quotPrecheck false in
local notation "FF" => Fp.fpDF j hp
set_option quotPrecheck false in
local notation "SS" => (Fp.fpDF j hp).R
set_option quotPrecheck false in
local notation "PP" => CR.polyCR (Fp.fpDF j hp).R

/-- `t^p`. -/
def tT : List Nat := (PP).pw (SS).pX (j + 2)

theorem char_poly : (PP).eqv ((PP).nc (j + 2)) (PP).zero :=
  (SS).pe_trans ((SS).pe_symm (Manin.cp_nc (SS) (j + 2)))
    ((SS).pe_nil_cons (Fp.char_p (j + 1)) ((SS).pe_refl _))

theorem pw_cp (c : Nat) : ∀ n, (PP).eqv ((PP).pw (CR.pC c) n) (CR.pC ((SS).pw c n))
  | 0 => (SS).pe_refl _
  | n + 1 => (SS).pe_trans ((SS).pmul_resp (pw_cp c n) ((SS).pe_refl _)) ((SS).pe_symm ((SS).cp_mul _ _))

theorem fermat_cp (c : Nat) : (PP).eqv ((PP).pw (CR.pC c) (j + 2)) (CR.pC c) :=
  (SS).pe_trans (pw_cp j hp c (j + 2)) ((SS).cp_resp (Fp.fermat (j + 1) hp c))

/-- **`f(t)^p = f(t^p)`.** -/
theorem f_pow (A B : Nat) : (PP).eqv ((PP).pw (Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B)) (j + 2))
    (Manin.fF (PP) (tT j hp) (CR.pC A) (CR.pC B)) := by
  have fr := fun a b => (PP).frob hp (char_poly j hp) a b
  unfold Manin.fF tT
  refine (PP).trans (fr _ _) ((PP).add_resp ((PP).trans (fr _ _) ((PP).add_resp ?_ ?_)) (fermat_cp j hp B))
  · exact (PP).trans ((PP).pw_mul _ _ _) ((PP).mul_resp ((PP).pw_mul _ _ _) ((PP).refl _))
  · exact (PP).trans ((PP).pw_mul _ _ _) ((PP).mul_resp (fermat_cp j hp A) ((PP).refl _))

/-- **The Frobenius point**: `f·Y·Y = f(T)` for `Y = f^{k+1}`, `p = 2k + 3`. -/
theorem fY (k : Nat) (hj : j = k + k + 1) (A B : Nat) :
    (PP).eqv ((PP).mul ((PP).mul (Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B))
      ((PP).pw (Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B)) (k + 1)))
      ((PP).pw (Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B)) (k + 1)))
    (Manin.fF (PP) (tT j hp) (CR.pC A) (CR.pC B)) := by
  refine (PP).trans ?_ (f_pow j hp A B)
  generalize Manin.fF (PP) (SS).pX (CR.pC A) (CR.pC B) = f
  have e : j + 2 = ((k + 1) + (k + 1)) + 1 := by rw [hj]; nring
  rw [e]
  refine (PP).symm ((PP).trans ((PP).mresp_l _ ((PP).pw_add f (k + 1) (k + 1))) ?_)
  show (PP).eqv ((PP).mul ((PP).mul ((PP).pw f (k + 1)) ((PP).pw f (k + 1))) f) _
  generalize (PP).pw f (k + 1) = y
  cring

/-- `T(c) = c`. -/
theorem peval_T (c : Nat) : (SS).eqv ((SS).peval c (tT j hp)) c :=
  (SS).trans ((SS).peval_pw c _ (j + 2)) ((SS).trans ((SS).pw_resp ((SS).peval_pX c) (j + 2))
    (Fp.fermat (j + 1) hp c))

theorem TE_T : (SS).TE (tT j hp) (j + 2) (SS).one :=
  (SS).TE_resp ((SS).pe_refl _) (Fp.pw_one (j + 1) (j + 2))
    ((SS).TE_idx (Nat.one_mul _) ((SS).TE_pw (SS).TE_X (j + 2)))

theorem allV_T : ∀ m : Nat, (SS).AllV ((PP).sub (tT j hp) (SS).pX) (Fp.rangeD m)
  | 0 => trivial
  | m + 1 => ⟨(SS).trans ((SS).peval_padd _ _ _) ((SS).trans ((SS).add_resp (peval_T j hp m)
      ((SS).trans ((SS).peval_pneg _ _) ((SS).neg_resp ((SS).peval_pX m)))) ((SS).add_neg m)), allV_T m⟩

/-- **`t^p − t = Π_{c < p} (t − c)`.** -/
theorem T_sub : (PP).eqv ((PP).sub (tT j hp) (SS).pX) ((SS).prodLin (Fp.rangeD (j + 2))) := by
  have hT : (SS).TE ((PP).sub (tT j hp) (SS).pX) (j + 2) (SS).one :=
    (SS).TE_resp ((SS).pe_refl _) ((SS).trans ((SS).resp_r _ (SS).neg_zero) ((SS).add_zero _))
      ((SS).TE_sub (TE_T j hp) ((SS).TE_low (Nat.succ_lt_succ (Nat.succ_pos j)) (SS).DL_X))
  have hd := Fp.dist_desc j hp _ (Fp.rangeD_desc (j + 2)) (Fp.rangeD_lt (j + 2))
  exact (FF).eq_prodLin ((Fp.rangeD_len (j + 2)).symm ▸ hT) hd (allV_T j hp (j + 2))

end FrobP

end TDLean.PureReal
