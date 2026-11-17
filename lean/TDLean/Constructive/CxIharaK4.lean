/-
  TDLean.Constructive.CxIharaK4 -- **RH for the Ihara zeta of `K₄`, end to end** (Move 9; W847).

  `K₄` is 3-regular (`q = 2`), with `|V| = 4`, `|E| = 6`, `r = 2`, and 12 darts. All of the following are kernel
  computations (`decide +kernel`) on the data `Cx.gK4` (neighbour lists):

  * `χ_A(x) = det(xI − A) = x⁴ − 6x² − 8x − 3 = (x − 3)(x + 1)³` (**`k4_char`**, **`k4_char_factor`**): the spectrum is
    `3, −1, −1, −1`, all real (a rational-root certificate: the factorisation into linear factors);
  * `det(I − Au + 2u²I) = (1 − 3u + 2u²)(1 + u + 2u²)³ = Π(1 − λᵢu + 2u²)` (**`k4_ib`**);
  * **Ihara–Bass for `K₄`**: `det(I − uB) = (1 − u²)^{|E|−|V|} det(I − Au + 2u²I) = (1 − u²)² det(…)`, `B` the 12 × 12 non-backtracking edge
    matrix built from the neighbour lists (**`k4_bass`**);
  * hence `det(I − uB) = (1 − u²)²(1 − u)(1 − 2u) · (1 + u + 2u²)³` (**`k4_split`**), and as complex functions
    `det(I − uB) = ihZinv 1 2 1 0 [−1, −1, −1] u` (**`k4_zinv`**, the determinant form of W843);
  * **`k4_ram`**: the nontrivial eigenvalue `−1` is Ramanujan (`1 ≤ 8`), so by `Cx.ihara_rhz_iff_ram`
    **`k4_rh`**: every zero of the nontrivial part of `det(I − uB)` (every nontrivial pole of `Z_{K₄}`) has
    `|u|² = 1/2`.

  The Ihara zeta is taken in Hashimoto's form `Z(u)⁻¹ = det(I − uB)`; the Euler product over prime cycles is not
  formalised. Determinants are Laplace expansions (`Cx.ldet`). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZDet

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem k4_char_factor : zpEq (charPoly gK4) (zpMul [-3, 1] (zpPow [1, 1] 3)) = true := by decide +kernel

theorem k4_ib : zpEq (ibDet gK4 2) (zpMul [1, -3, 2] (zpPow [1, 1, 2] 3)) = true := by decide +kernel

theorem k4_darts : (gDarts gK4).length = 12 := by decide +kernel

theorem k4_bass : zpEq (iBDet gK4) (zpMul (zpPow [1, 0, -1] 2) (ibDet gK4 2)) = true := by decide +kernel

/-- The trivial part `(1 − u²)²(1 − u)(1 − 2u)`. -/
def k4Triv : List Int := zpMul (zpPow [1, 0, -1] 2) [1, -3, 2]

/-- The nontrivial part `(1 + u + 2u²)³`. -/
def k4NT : List Int := zpPow [1, 1, 2] 3

theorem k4_split : zpEq (iBDet gK4) (zpMul k4Triv k4NT) = true := by decide +kernel

/-- `1 + u + 2u² = ihF 1 (−1) u`. -/
theorem k4_E1 (u : Cx) :
    Eqv (zpEv [1, 1, 2] u)
      (ihF 1 (-R.ofQ 1) u) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))
    (e2 := .add (.add (.const (1)) (.neg (.add (.mul (.neg (.const (1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (1 + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))
    (e2 := .add (.add (.const (0)) (.neg (.add (.mul (.neg (.const (1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (1 + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    fun v => by qrc⟩

theorem k4_E2 (u : Cx) :
    Eqv (zpEv [1, 0, -1] u)
      (ofR (R.ofQ 1) + -(u * u)) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (0))) (.add (.mul (.var 0) (.add (.const (ofInt (-1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (-1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))
    (e2 := .add (.const (1)) (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (-1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (0))) (.add (.mul (.var 0) (.add (.const (ofInt (-1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))
    (e2 := .add (.const (0)) (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))
    fun v => by qrc⟩

theorem k4_E3 (u : Cx) :
    Eqv (zpEv [1, -3, 2] u)
      (ihTP 1 u) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (-3))) (.add (.mul (.var 0) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))
    (e2 := .add (.mul (.add (.const (1)) (.neg (.var 0))) (.add (.const (1)) (.neg (.add (.mul (.const (mq (1 + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1))))))) (.neg (.mul (.add (.const (0)) (.neg (.var 1))) (.add (.const (0)) (.neg (.add (.mul (.const (mq (1 + 1))) (.var 1)) (.mul (.const (0)) (.var 0))))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (-3))) (.add (.mul (.var 0) (.add (.const (ofInt (2))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))
    (e2 := .add (.mul (.add (.const (1)) (.neg (.var 0))) (.add (.const (0)) (.neg (.add (.mul (.const (mq (1 + 1))) (.var 1)) (.mul (.const (0)) (.var 0)))))) (.mul (.add (.const (0)) (.neg (.var 1))) (.add (.const (1)) (.neg (.add (.mul (.const (mq (1 + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1))))))))
    fun v => by qrc⟩

theorem k4_A1 (X Y P : Cx) :
    Eqv (((((ofR (R.ofQ 1)) * X) * X) * Y) * P)
      ((((((ofR (R.ofQ 1)) * X) * X) * ((ofR (R.ofQ 1)) * Y)) * (ofR (R.ofQ 1))) * P) :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im] (e1 := .add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.var 3)) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.var 2))) (.var 5))))
    (e2 := .add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))))) (.const (1))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3)))))) (.const (0))))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))))) (.const (0))) (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3)))))) (.const (1)))) (.var 5))))
    fun v => by qrc,
   RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im] (e1 := .add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.var 3)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.var 3)) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.var 2))) (.var 4)))
    (e2 := .add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))))) (.const (1))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3)))))) (.const (0))))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))))) (.const (0))) (.mul (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 1)))) (.add (.mul (.const (1)) (.var 3)) (.mul (.const (0)) (.var 2)))) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const (1)) (.var 1)) (.mul (.const (0)) (.var 0))) (.var 0))) (.add (.mul (.const (1)) (.var 2)) (.neg (.mul (.const (0)) (.var 3)))))) (.const (1)))) (.var 4)))
    fun v => by qrc⟩

theorem k4_A2 (X Y P : Cx) :
    Eqv ((((ofR (R.ofQ 1)) * P) * P) * P)
      (P * (P * (P * (ofR (R.ofQ 1))))) :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im] (e1 := .add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))) (.var 4)) (.neg (.mul (.add (.mul (.const (1)) (.var 5)) (.mul (.const (0)) (.var 4))) (.var 5)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))) (.var 5)) (.mul (.add (.mul (.const (1)) (.var 5)) (.mul (.const (0)) (.var 4))) (.var 4))) (.var 5))))
    (e2 := .add (.mul (.var 4) (.add (.mul (.var 4) (.add (.mul (.var 4) (.const (1))) (.neg (.mul (.var 5) (.const (0)))))) (.neg (.mul (.var 5) (.add (.mul (.var 4) (.const (0))) (.mul (.var 5) (.const (1)))))))) (.neg (.mul (.var 5) (.add (.mul (.var 4) (.add (.mul (.var 4) (.const (0))) (.mul (.var 5) (.const (1))))) (.mul (.var 5) (.add (.mul (.var 4) (.const (1))) (.neg (.mul (.var 5) (.const (0))))))))))
    fun v => by qrc,
   RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im] (e1 := .add (.mul (.add (.mul (.add (.mul (.const (1)) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))) (.var 4)) (.neg (.mul (.add (.mul (.const (1)) (.var 5)) (.mul (.const (0)) (.var 4))) (.var 5)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.const (1)) (.var 4)) (.neg (.mul (.const (0)) (.var 5)))) (.var 5)) (.mul (.add (.mul (.const (1)) (.var 5)) (.mul (.const (0)) (.var 4))) (.var 4))) (.var 4)))
    (e2 := .add (.mul (.var 4) (.add (.mul (.var 4) (.add (.mul (.var 4) (.const (0))) (.mul (.var 5) (.const (1))))) (.mul (.var 5) (.add (.mul (.var 4) (.const (1))) (.neg (.mul (.var 5) (.const (0)))))))) (.mul (.var 5) (.add (.mul (.var 4) (.add (.mul (.var 4) (.const (1))) (.neg (.mul (.var 5) (.const (0)))))) (.neg (.mul (.var 5) (.add (.mul (.var 4) (.const (0))) (.mul (.var 5) (.const (1)))))))))
    fun v => by qrc⟩

/-- The nontrivial part as an Ihara product. -/
theorem k4_nt_eval (u : Cx) : Eqv (zpEv k4NT u) (ihProd 1 [-R.ofQ 1, -R.ofQ 1, -R.ofQ 1] u) :=
  eqv_trans (zpEv_pow u _ 3) (eqv_trans (mul_respects (mul_respects (mul_respects (eqv_refl _) (k4_E1 u)) (k4_E1 u))
    (k4_E1 u)) (k4_A2 (ofR (R.ofQ 0)) (ofR (R.ofQ 0)) _))

/-- **`det(I − uB)` for `K₄` is the determinant form `ihZinv` of W843.** -/
theorem k4_zinv (u : Cx) : Eqv (zpEv (iBDet gK4) u) (ihZinv 1 2 1 0 [-R.ofQ 1, -R.ofQ 1, -R.ofQ 1] u) := by
  have h1 : Eqv (zpEv (iBDet gK4) u) (zpEv (zpMul k4Triv k4NT) u) := zpEv_eq_of_chk k4_split u
  have h2 : Eqv (zpEv (zpMul k4Triv k4NT) u) (zpEv k4Triv u * zpEv k4NT u) := zpEv_mul u k4Triv k4NT
  have h3 : Eqv (zpEv k4Triv u) (zpEv (zpPow [1, 0, -1] 2) u * zpEv [1, -3, 2] u) :=
    zpEv_mul u (zpPow [1, 0, -1] 2) [1, -3, 2]
  have h4 : Eqv (zpEv (zpPow [1, 0, -1] 2) u) (ihPw (zpEv [1, 0, -1] u) 2) := zpEv_pow u [1, 0, -1] 2
  have h5 : Eqv (ihPw (zpEv [1, 0, -1] u) 2) (ofR (R.ofQ 1) * (ofR (R.ofQ 1) + -(u * u)) * (ofR (R.ofQ 1) + -(u * u))) :=
    mul_respects (mul_respects (eqv_refl _) (k4_E2 u)) (k4_E2 u)
  refine eqv_trans h1 (eqv_trans h2 (eqv_trans (mul_respects (eqv_trans h3 (mul_respects (eqv_trans h4 h5) (k4_E3 u)))
    (k4_nt_eval u)) ?_))
  exact k4_A1 (ofR (R.ofQ 1) + -(u * u)) (ihTP 1 u) (ihProd 1 [-R.ofQ 1, -R.ofQ 1, -R.ofQ 1] u)

/-- The nontrivial eigenvalue `−1` of `K₄` is Ramanujan: `(−1)² ≤ 4q = 8`. -/
theorem k4_ram : IharaRam 1 [-R.ofQ 1, -R.ofQ 1, -R.ofQ 1] := by
  have h : ihRam 1 (-R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.neg (.const 1)) (.neg (.const 1)))
    (e2 := .const 1) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))
  intro lam hl
  rcases hl with _ | ⟨_, _ | ⟨_, _ | ⟨_, hl⟩⟩⟩
  · exact h
  · exact h
  · exact h
  · cases hl

/-- **RH for the Ihara zeta of `K₄`**: every zero of the nontrivial part of `det(I − uB)` lies on `|u|² = 1/2`. -/
theorem k4_rh (u : Cx) (h : Eqv (zpEv k4NT u) (ofR (R.ofQ 0))) : R.Eqv (normSq u) (R.ofQ (invSucc 1)) :=
  ihara_ram_rhz k4_ram u (eqv_trans (eqv_symm (k4_nt_eval u)) h)

end Cx

end TDLean.Constructive
