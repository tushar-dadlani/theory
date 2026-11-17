/-
  TDLean.Constructive.CxZPoly -- **integer polynomials as data, and their evaluation at complex points** (Move 9; W845).

  Polynomials are coefficient lists `List Int` (constant term first). `zpAdd`, `zpNeg`, `zpScale`, `zpMul` are
  computable (the kernel evaluates them by `decide`), and `zpEv p z` is Horner evaluation in `Cx`. The evaluation is a
  ring homomorphism up to `Cx.Eqv`: **`zpEv_add`**, **`zpEv_neg`**, **`zpEv_scale`**, **`zpEv_mul`**, and
  **`zpEv_of_zero`** / **`zpEv_eq_of_chk`**: a polynomial whose coefficients all vanish (a Bool check) evaluates to `0`,
  so a kernel-checked identity of coefficient lists gives an identity of complex functions.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaProd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- An integer as a real. -/
abbrev zpc (a : Int) : R := R.ofQ (ofInt a)

def zpAdd : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: zpAdd p q

def zpNeg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: zpNeg p

def zpScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: zpScale c p

def zpMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => zpAdd (zpScale a q) (0 :: zpMul p q)

def zpPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => zpMul (zpPow p k) p

/-- All coefficients vanish. -/
def zpZero : List Int → Bool
  | [] => true
  | a :: p => a == 0 && zpZero p

/-- Two coefficient lists define the same polynomial. -/
def zpEq (p q : List Int) : Bool := zpZero (zpAdd p (zpNeg q))

/-- Horner evaluation in `Cx`. -/
def zpEv : List Int → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | a :: p, z => ofR (zpc a) + z * zpEv p z

theorem zp_I0 (a b : R) (z P Q : Cx) :
    Eqv Q
      ((ofR (R.ofQ 0)) + Q) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 6)
    (e2 := .add (.const (0)) (.var 6))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 7)
    (e2 := .add (.const (0)) (.var 7))
    fun v => by qrc⟩

theorem zp_I0r (a b : R) (z P Q : Cx) :
    Eqv P
      (P + (ofR (R.ofQ 0))) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 4)
    (e2 := .add (.var 4) (.const (0)))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 5)
    (e2 := .add (.var 5) (.const (0)))
    fun v => by qrc⟩

theorem zp_Iadd (a b : R) (z P Q : Cx) :
    Eqv ((ofR (a + b)) + (z * (P + Q)))
      (((ofR a) + (z * P)) + ((ofR b) + (z * Q))) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.add (.var 0) (.var 1)) (.add (.mul (.var 2) (.add (.var 4) (.var 6))) (.neg (.mul (.var 3) (.add (.var 5) (.var 7))))))
    (e2 := .add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.const (0)) (.add (.mul (.var 2) (.add (.var 5) (.var 7))) (.mul (.var 3) (.add (.var 4) (.var 6)))))
    (e2 := .add (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.const (0)) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))
    fun v => by qrc⟩

theorem zp_Ineg (a b : R) (z P Q : Cx) :
    Eqv ((ofR (-a)) + (z * (-P)))
      (-((ofR a) + (z * P))) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.neg (.var 0)) (.add (.mul (.var 2) (.neg (.var 4))) (.neg (.mul (.var 3) (.neg (.var 5))))))
    (e2 := .neg (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.const (0)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.neg (.var 4)))))
    (e2 := .neg (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
    fun v => by qrc⟩

theorem zp_Iscale (a b : R) (z P Q : Cx) :
    Eqv ((ofR (b * a)) + (z * ((ofR b) * P)))
      ((ofR b) * ((ofR a) + (z * P))) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.mul (.var 1) (.var 0)) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const (0)) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 1) (.var 5)) (.mul (.const (0)) (.var 4)))))))
    (e2 := .add (.mul (.var 1) (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.mul (.const (0)) (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.const (0)) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 5)) (.mul (.const (0)) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))))))
    (e2 := .add (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) (.mul (.const (0)) (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qrc⟩

theorem zp_Imul (a b : R) (z P Q : Cx) :
    Eqv (((ofR a) * Q) + ((ofR (R.ofQ 0)) + (z * (P * Q))))
      (((ofR a) + (z * P)) * Q) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.const (0)) (.var 7)))) (.add (.const (0)) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
    (e2 := .add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 6)) (.neg (.mul (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 7))))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.add (.mul (.var 0) (.var 7)) (.mul (.const (0)) (.var 6))) (.add (.const (0)) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
    (e2 := .add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 7)) (.mul (.add (.const (0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 6)))
    fun v => by qrc⟩

theorem zp_Izero (a b : R) (z P Q : Cx) :
    Eqv ((ofR (R.ofQ 0)) + (z * (ofR (R.ofQ 0))))
      (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.const (0)) (.add (.mul (.var 2) (.const (0))) (.neg (.mul (.var 3) (.const (0))))))
    (e2 := .const (0))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .add (.const (0)) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (0)))))
    (e2 := .const (0))
    fun v => by qrc⟩

theorem zp_Isub (a b : R) (z P Q : Cx) :
    Eqv P
      (Q + (P + (-Q))) :=
  ⟨RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 4)
    (e2 := .add (.var 6) (.add (.var 4) (.neg (.var 6))))
    fun v => by qrc,
   RE.eqv [a, b, z.re, z.im, P.re, P.im, Q.re, Q.im] (e1 := .var 5)
    (e2 := .add (.var 7) (.add (.var 5) (.neg (.var 7))))
    fun v => by qrc⟩

theorem zpc_add (a b : Int) : R.Eqv (zpc (a + b)) (zpc a + zpc b) :=
  RE.eqv [] (e1 := .const (ofInt (a + b))) (e2 := .add (.const (ofInt a)) (.const (ofInt b))) fun v => by qrc
theorem zpc_neg (a : Int) : R.Eqv (zpc (-a)) (-zpc a) :=
  RE.eqv [] (e1 := .const (ofInt (-a))) (e2 := .neg (.const (ofInt a))) fun v => by qrc
theorem zpc_mul (b a : Int) : R.Eqv (zpc (b * a)) (zpc b * zpc a) :=
  RE.eqv [] (e1 := .const (ofInt (b * a))) (e2 := .mul (.const (ofInt b)) (.const (ofInt a))) fun v => by qrc
theorem zpc_zero : R.Eqv (zpc 0) (R.ofQ 0) :=
  RE.eqv [] (e1 := .const (ofInt 0)) (e2 := .const 0) fun v => by qrc

theorem ofR_resp {x y : R} (h : R.Eqv x y) : Eqv (ofR x) (ofR y) := ⟨h, R.eqv_refl _⟩

theorem zpEv_add (z : Cx) : ∀ p q : List Int, Eqv (zpEv (zpAdd p q) z) (zpEv p z + zpEv q z)
  | [], q => zp_I0 (R.ofQ 0) (R.ofQ 0) z z (zpEv q z)
  | a :: p, [] => zp_I0r (R.ofQ 0) (R.ofQ 0) z (zpEv (a :: p) z) z
  | a :: p, b :: q => by
    show Eqv (ofR (zpc (a + b)) + z * zpEv (zpAdd p q) z) ((ofR (zpc a) + z * zpEv p z) + (ofR (zpc b) + z * zpEv q z))
    exact eqv_trans (add_respects (ofR_resp (zpc_add a b)) (mul_respects (eqv_refl z) (zpEv_add z p q)))
      (zp_Iadd _ _ z _ _)

theorem zpEv_neg (z : Cx) : ∀ p : List Int, Eqv (zpEv (zpNeg p) z) (-zpEv p z)
  | [] => ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide,
      RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide⟩
  | a :: p => by
    show Eqv (ofR (zpc (-a)) + z * zpEv (zpNeg p) z) (-(ofR (zpc a) + z * zpEv p z))
    exact eqv_trans (add_respects (ofR_resp (zpc_neg a)) (mul_respects (eqv_refl z) (zpEv_neg z p)))
      (zp_Ineg _ (R.ofQ 0) z _ z)

theorem zpEv_scale (z : Cx) (c : Int) : ∀ p : List Int, Eqv (zpEv (zpScale c p) z) (ofR (zpc c) * zpEv p z)
  | [] => ⟨RE.eqv [zpc c] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 0))))
        fun v => by qrc,
      RE.eqv [zpc c] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const 0)))
        fun v => by qrc⟩
  | a :: p => by
    show Eqv (ofR (zpc (c * a)) + z * zpEv (zpScale c p) z) (ofR (zpc c) * (ofR (zpc a) + z * zpEv p z))
    exact eqv_trans (add_respects (ofR_resp (zpc_mul c a)) (mul_respects (eqv_refl z) (zpEv_scale z c p)))
      (zp_Iscale _ _ z _ z)

theorem zpEv_mul (z : Cx) : ∀ p q : List Int, Eqv (zpEv (zpMul p q) z) (zpEv p z * zpEv q z)
  | [], q => ⟨RE.eqv [(zpEv q z).re, (zpEv q z).im] (e1 := .const 0)
        (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qrc,
      RE.eqv [(zpEv q z).re, (zpEv q z).im] (e1 := .const 0)
        (e2 := .add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))) fun v => by qrc⟩
  | a :: p, q => by
    show Eqv (zpEv (zpAdd (zpScale a q) (0 :: zpMul p q)) z) ((ofR (zpc a) + z * zpEv p z) * zpEv q z)
    refine eqv_trans (zpEv_add z _ _) (eqv_trans (add_respects (zpEv_scale z a q) ?_) (zp_Imul _ (R.ofQ 0) z _ _))
    show Eqv (ofR (zpc 0) + z * zpEv (zpMul p q) z) (ofR (R.ofQ 0) + z * (zpEv p z * zpEv q z))
    exact add_respects (ofR_resp zpc_zero) (mul_respects (eqv_refl z) (zpEv_mul z p q))

theorem zpEv_pow (z : Cx) (p : List Int) : ∀ k, Eqv (zpEv (zpPow p k) z) (ihPw (zpEv p z) k)
  | 0 => by
    show Eqv (ofR (zpc 1) + z * ofR (R.ofQ 0)) (ofR (R.ofQ 1))
    exact eqv_trans (add_respects (ofR_resp (RE.eqv [] (e1 := .const (ofInt 1)) (e2 := .const 1) fun v => by qrc))
      (fc6 z)) (zp_I0r (R.ofQ 0) (R.ofQ 0) z _ z |> eqv_symm)
  | k + 1 => eqv_trans (zpEv_mul z _ _) (mul_respects (zpEv_pow z p k) (eqv_refl _))

theorem zpEv_of_zero (z : Cx) : ∀ p : List Int, zpZero p = true → Eqv (zpEv p z) (ofR (R.ofQ 0))
  | [], _ => eqv_refl _
  | a :: p, h => by
    have h' := h
    simp only [zpZero, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨ha, hp⟩ := h'
    subst ha
    show Eqv (ofR (zpc 0) + z * zpEv p z) _
    exact eqv_trans (add_respects (ofR_resp zpc_zero) (mul_respects (eqv_refl z) (zpEv_of_zero z p hp)))
      (zp_Izero (R.ofQ 0) (R.ofQ 0) z z z)

/-- **A kernel-checked coefficient identity gives an identity of complex functions.** -/
theorem zpEv_eq_of_chk {p q : List Int} (h : zpEq p q = true) (z : Cx) : Eqv (zpEv p z) (zpEv q z) := by
  have h0 := zpEv_of_zero z _ h
  have h1 := eqv_trans (eqv_symm (eqv_trans (zpEv_add z p (zpNeg q)) (add_respects (eqv_refl _) (zpEv_neg z q)))) h0
  exact eqv_trans (zp_Isub (R.ofQ 0) (R.ofQ 0) z (zpEv p z) (zpEv q z))
    (eqv_trans (add_respects (eqv_refl _) h1) (eqv_symm (zp_I0r (R.ofQ 0) (R.ofQ 0) z (zpEv q z) z)))

end Cx

end TDLean.Constructive
