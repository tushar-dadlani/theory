/-
  TDLean.Constructive.CxIharaProd -- **Ramanujan ⇒ RH for the product form of the Ihara zeta** (Move 9, stage 3; W844).

  Constructively a zero of a product need not be a zero of a factor, so the product form of RH needs a quantitative
  bound: for a Ramanujan eigenvalue (`λ² ≤ 4q`) the Ihara factor `f(u) = 1 − λu + qu²` at `u = x + iy`, with
  `K = q|u|² − 1` and `N = |f(u)|²`, satisfies the polynomial inequality (**`Cx.ihp_main`**)

      `K⁴ ≤ 128 (K + 1)² N + 8 N²`,

  so `f(u)` is bounded away from `0` as soon as `|u|²` is bounded away from `1/q`. With `|Π fᵢ|² = Π |fᵢ|²` this gives
  **`Cx.ihara_ram_rhz`**: Ramanujan ⇒ every zero of `Π(1 − λᵢu + qu²)` lies on `|u|² = 1/q`, and with W843
  **`Cx.ihara_rhz_iff_ram`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaZeta

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


theorem ihp_I1 (g : Nat) (x y lam B A E : R) :
    R.Eqv ((R.ofQ (mq (16 * (g + 1) * (g + 1)))) * ((B * B) + (A * A)))
      (((E * E) * (E * E)) + ((((R.ofQ (mq (8 * (g + 1) * (g + 1)))) * (A * A)) + (((((R.ofQ (mq (4 * (g + 1)))) * B) + (-(E * E))) * (((R.ofQ (mq (4 * (g + 1)))) * B) + (-(E * E)))) + ((R.ofQ (mq 2)) * (((R.ofQ (mq (4 * (g + 1)))) + (-(lam * lam))) * (E * E))))) + ((R.ofQ (mq 2)) * ((((R.ofQ (mq (4 * (g + 1) * (g + 1)))) * (A * A)) + ((R.ofQ (mq (4 * (g + 1)))) * (B * (E * E)))) + (-(((E * E) * (E * E)) + (((R.ofQ (mq (4 * (g + 1)))) + (-(lam * lam))) * (E * E)))))))) :=
  RE.eqv [x, y, lam, B, A, E] (e1 := .mul (.const (mq (16 * (g + 1) * (g + 1)))) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))
    (e2 := .add (.mul (.mul (.var 5) (.var 5)) (.mul (.var 5) (.var 5))) (.add (.add (.mul (.const (mq (8 * (g + 1) * (g + 1)))) (.mul (.var 4) (.var 4))) (.add (.mul (.add (.mul (.const (mq (4 * (g + 1)))) (.var 3)) (.neg (.mul (.var 5) (.var 5)))) (.add (.mul (.const (mq (4 * (g + 1)))) (.var 3)) (.neg (.mul (.var 5) (.var 5))))) (.mul (.const (mq 2)) (.mul (.add (.const (mq (4 * (g + 1)))) (.neg (.mul (.var 2) (.var 2)))) (.mul (.var 5) (.var 5)))))) (.mul (.const (mq 2)) (.add (.add (.mul (.const (mq (4 * (g + 1) * (g + 1)))) (.mul (.var 4) (.var 4))) (.mul (.const (mq (4 * (g + 1)))) (.mul (.var 3) (.mul (.var 5) (.var 5))))) (.neg (.add (.mul (.mul (.var 5) (.var 5)) (.mul (.var 5) (.var 5))) (.mul (.add (.const (mq (4 * (g + 1)))) (.neg (.mul (.var 2) (.var 2)))) (.mul (.var 5) (.var 5)))))))))
    fun v => by qrc

theorem ihp_I2 (g : Nat) (x y lam B A E : R) :
    R.Eqv (((x * x) + (y * y)) * ((x * x) + (y * y)))
      (((x * x) * (x * x)) + ((y * y) * (((x * x) + (y * y)) + (x * x)))) :=
  RE.eqv [x, y, lam, B, A, E] (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 0) (.var 0)))))
    fun v => by qrc

theorem ihp_I3 (g : Nat) (x y lam B A E : R) :
    R.Eqv (((x * E) * (x * E)) * ((x * E) * (x * E)))
      (((x * x) * (x * x)) * ((E * E) * (E * E))) :=
  RE.eqv [x, y, lam, B, A, E] (e1 := .mul (.mul (.mul (.var 0) (.var 5)) (.mul (.var 0) (.var 5))) (.mul (.mul (.var 0) (.var 5)) (.mul (.var 0) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 5) (.var 5)) (.mul (.var 5) (.var 5))))
    fun v => by qrc

theorem ihp_I4 (g : Nat) (x y lam B A E : R) :
    R.Eqv ((((x * x) + (y * y)) * ((x * x) + (y * y))) * ((R.ofQ (mq (16 * (g + 1) * (g + 1)))) * ((B * B) + (A * A))))
      (((R.ofQ (mq 16)) * (((((R.ofQ (mq (g + 1))) * ((x * x) + (y * y))) + (-(R.ofQ (1)))) + (R.ofQ (1))) * ((((R.ofQ (mq (g + 1))) * ((x * x) + (y * y))) + (-(R.ofQ (1)))) + (R.ofQ (1))))) * ((B * B) + (A * A))) :=
  RE.eqv [x, y, lam, B, A, E] (e1 := .mul (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.mul (.const (mq (16 * (g + 1) * (g + 1)))) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))
    (e2 := .mul (.mul (.const (mq 16)) (.mul (.add (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.neg (.const (1)))) (.const (1))) (.add (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.neg (.const (1)))) (.const (1))))) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))
    fun v => by qrc

theorem ihp_I5 (g : Nat) (x y lam B A E : R) :
    R.Eqv (((B * B) + (A * A)) * ((B * B) + (A * A)))
      (((B * B) * (B * B)) + ((A * A) * (((R.ofQ (mq 2)) * (B * B)) + (A * A)))) :=
  RE.eqv [x, y, lam, B, A, E] (e1 := .mul (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))
    (e2 := .add (.mul (.mul (.var 3) (.var 3)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 4) (.var 4)) (.add (.mul (.const (mq 2)) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.var 4)))))
    fun v => by qrc

theorem ihp_Q1 (K B : R) :
    R.Eqv (((R.ofQ (mq 2)) * ((K + B) * (K + B))) + ((R.ofQ (mq 2)) * (B * B)))
      ((K * K) + ((K + ((R.ofQ (mq 2)) * B)) * (K + ((R.ofQ (mq 2)) * B)))) :=
  RE.eqv [K, B] (e1 := .add (.mul (.const (mq 2)) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 0) (.mul (.const (mq 2)) (.var 1))) (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))))
    fun v => by qrc

theorem ihp_Q2 (K B : R) :
    R.Eqv ((R.ofQ (mq 8)) * ((((K + B) * (K + B)) * ((K + B) * (K + B))) + ((B * B) * (B * B))))
      (((((R.ofQ (mq 2)) * ((K + B) * (K + B))) + ((R.ofQ (mq 2)) * (B * B))) * (((R.ofQ (mq 2)) * ((K + B) * (K + B))) + ((R.ofQ (mq 2)) * (B * B)))) + ((R.ofQ (mq 4)) * ((((K + B) * (K + B)) + (-(B * B))) * (((K + B) * (K + B)) + (-(B * B)))))) :=
  RE.eqv [K, B] (e1 := .mul (.const (mq 8)) (.add (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1)))))
    (e2 := .add (.mul (.add (.mul (.const (mq 2)) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1)))) (.add (.mul (.const (mq 2)) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))))) (.mul (.const (mq 4)) (.mul (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.neg (.mul (.var 1) (.var 1)))) (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.neg (.mul (.var 1) (.var 1)))))))
    fun v => by qrc

theorem ihp_Q3 (X Y : R) :
    R.Eqv (Y * Y)
      ((X * X) + ((Y + (-X)) * (Y + X))) :=
  RE.eqv [X, Y] (e1 := .mul (.var 1) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))))
    fun v => by qrc

theorem ihp_sqmono {X Y : R} (hX : R.Le (R.ofQ 0) X) (h : R.Le X Y) : R.Le (X * X) (Y * Y) :=
  ihs_le_of_eq_add (ihp_Q3 X Y) (R.mul_nonneg (R.sub_nonneg h) (R.add_nonneg' (R.le_trans hX h) hX))

theorem ihp_quart (K B : R) :
    R.Le (K * K * (K * K)) (R.ofQ (mq 8) * ((K + B) * (K + B) * ((K + B) * (K + B)) + B * B * (B * B))) := by
  have h1 : R.Le (K * K) (R.ofQ (mq 2) * ((K + B) * (K + B)) + R.ofQ (mq 2) * (B * B)) :=
    ihs_le_of_eq_add (ihp_Q1 K B) (R.mul_self_nonneg _)
  exact R.le_trans (ihp_sqmono (R.mul_self_nonneg K) h1)
    (ihs_le_of_eq_add (ihp_Q2 K B) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.mul_self_nonneg _)))

/-- **The key inequality**: for `λ² ≤ 4q`, `K⁴ ≤ 128 (K + 1)² N + 8 N²` with `K = q|u|² − 1`, `N = |f(u)|²`. -/
theorem ihp_main {g : Nat} {lam : R} (h : ihRam g lam) (x y : R) :
    R.Le ((R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1) * (R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1) *
        ((R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1) * (R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1)))
      (R.ofQ (mq 128) * ((R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1 + R.ofQ 1) *
          (R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1 + R.ofQ 1)) *
          (ihRe g lam x y * ihRe g lam x y + ihIm g lam x y * ihIm g lam x y) +
        R.ofQ (mq 8) * ((ihRe g lam x y * ihRe g lam x y + ihIm g lam x y * ihIm g lam x y) *
          (ihRe g lam x y * ihRe g lam x y + ihIm g lam x y * ihIm g lam x y))) := by
  have k4 := ih_key4 g lam x y
  have k1 := ih_key1 g lam x y
  have hD : R.Le (R.ofQ 0) (R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) := R.sub_nonneg h
  generalize ihRe g lam x y = B at k4 k1 ⊢
  generalize ihIm g lam x y = A at k4 ⊢
  generalize R.ofQ (mq (2 * (g + 1))) * x + -lam = E at k4 k1
  have hR1 : R.Le (R.ofQ 0) (R.ofQ (mq (8 * (g + 1) * (g + 1))) * (A * A) +
      ((R.ofQ (mq (4 * (g + 1))) * B + -(E * E)) * (R.ofQ (mq (4 * (g + 1))) * B + -(E * E)) +
        R.ofQ (mq 2) * ((R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) * (E * E)))) :=
    R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg A))
      (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg hD (R.mul_self_nonneg E))))
  have hE4 := ihs_le_of_eq_add (ihp_I1 g x y lam B A E) (R.le_trans hR1 (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (ihs_mul0 (ihs_sub_self k4))) (RE.eqv [R.ofQ (mq (8 * (g + 1) * (g + 1))) * (A * A) +
      ((R.ofQ (mq (4 * (g + 1))) * B + -(E * E)) * (R.ofQ (mq (4 * (g + 1))) * B + -(E * E)) +
        R.ofQ (mq 2) * ((R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) * (E * E)))]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc)))))
  have hkb : R.Eqv (R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1 + B) (x * E) :=
    R.eqv_trans (R.add_respects k1 (R.eqv_refl B))
      (RE.eqv [x * E, B] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by qrc)
  have hK4B := R.eqv_trans (R.mul_respects (R.mul_respects hkb hkb) (R.mul_respects hkb hkb)) (ihp_I3 g x y lam B A E)
  have hx4 := ihs_le_of_eq_add (ihp_I2 g x y lam B A E) (R.mul_nonneg (R.mul_self_nonneg y)
    (R.add_nonneg' (R.add_nonneg' (R.mul_self_nonneg x) (R.mul_self_nonneg y)) (R.mul_self_nonneg x)))
  have hs2 : R.Le (R.ofQ 0) ((x * x + y * y) * (x * x + y * y)) := R.mul_self_nonneg _
  have hA1 := R.le_trans (R.le_of_eqv hK4B) (R.le_trans (R.mul_le_mul_nonneg hx4
    (R.mul_nonneg (R.mul_self_nonneg E) (R.mul_self_nonneg E))) (R.le_trans (R.mul_le_mul_left' hs2 hE4)
      (R.le_of_eqv (ihp_I4 g x y lam B A E))))
  have hB4 := ihs_le_of_eq_add (ihp_I5 g x y lam B A E) (R.mul_nonneg (R.mul_self_nonneg A)
    (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_self_nonneg B)) (R.mul_self_nonneg A)))
  refine R.le_trans (ihp_quart _ B) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 8) (R.add_le_add hA1 hB4)) (R.le_of_eqv ?_))
  generalize R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1 = Kv
  generalize B * B + A * A = Nv
  exact RE.eqv [Kv, Nv] (e1 := .mul (.const (mq 8)) (.add (.mul (.mul (.const (mq 16)) (.mul (.add (.var 0) (.const 1))
    (.add (.var 0) (.const 1)))) (.var 1)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.mul (.const (mq 128)) (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))) (.var 1))
      (.mul (.const (mq 8)) (.mul (.var 1) (.var 1)))) fun v => by qrc

theorem ihp_L1 (e : Nat) (K N : R) :
    R.Eqv (R.ofQ (1))
      (((K + (R.ofQ (1))) * (K + (R.ofQ (1)))) + ((-K) * ((K + (R.ofQ (1))) + (R.ofQ (1))))) :=
  RE.eqv [K, N] (e1 := .const (1))
    (e2 := .add (.mul (.add (.var 0) (.const (1))) (.add (.var 0) (.const (1)))) (.mul (.neg (.var 0)) (.add (.add (.var 0) (.const (1))) (.const (1)))))
    fun v => by qrc

theorem ihp_L2 (e : Nat) (K N : R) :
    R.Eqv (((R.ofQ (invSucc e)) * (R.ofQ (invSucc e))) * ((R.ofQ (invSucc e)) * (R.ofQ (invSucc e))))
      (((R.ofQ (mq 136)) * (R.ofQ (invSucc (137 * (e * e * e * e + 4 * (e * e * e) + 6 * (e * e) + 4 * e) + 136)))) + (R.ofQ (invSucc (137 * (e * e * e * e + 4 * (e * e * e) + 6 * (e * e) + 4 * e) + 136)))) :=
  RE.eqv [K, N] (e1 := .mul (.mul (.const (invSucc e)) (.const (invSucc e))) (.mul (.const (invSucc e)) (.const (invSucc e))))
    (e2 := .add (.mul (.const (mq 136)) (.const (invSucc (137 * (e * e * e * e + 4 * (e * e * e) + 6 * (e * e) + 4 * e) + 136)))) (.const (invSucc (137 * (e * e * e * e + 4 * (e * e * e) + 6 * (e * e) + 4 * e) + 136))))
    fun v => by qrcN

theorem ihp_L3 (e : Nat) (K N : R) :
    R.Eqv ((-K) * (-K))
      (K * K) :=
  RE.eqv [K, N] (e1 := .mul (.neg (.var 0)) (.neg (.var 0)))
    (e2 := .mul (.var 0) (.var 0))
    fun v => by qrc

theorem ihp_H1 (e : Nat) (K N : R) :
    R.Eqv ((R.ofQ (mq (e + 2))) * K)
      ((K + (R.ofQ (1))) + ((R.ofQ (mq (e + 1))) * (K + (-(R.ofQ (invSucc e)))))) :=
  RE.eqv [K, N] (e1 := .mul (.const (mq (e + 2))) (.var 0))
    (e2 := .add (.add (.var 0) (.const (1))) (.mul (.const (mq (e + 1))) (.add (.var 0) (.neg (.const (invSucc e))))))
    fun v => by qrc

theorem ihp_H2 (e : Nat) (K N : R) :
    R.Eqv (((R.ofQ (mq (e + 1))) * (R.ofQ (mq (e + 1)))) * ((R.ofQ (invSucc e)) * (R.ofQ (invSucc e))))
      (R.ofQ (1)) :=
  RE.eqv [K, N] (e1 := .mul (.mul (.const (mq (e + 1))) (.const (mq (e + 1)))) (.mul (.const (invSucc e)) (.const (invSucc e))))
    (e2 := .const (1))
    fun v => by qrc

theorem ihp_H3 (e : Nat) (K N : R) :
    R.Eqv ((R.ofQ (invSucc e)) * (R.ofQ (invSucc e)))
      (((R.ofQ (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) * (R.ofQ (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e)))) + (R.ofQ (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e)))) :=
  RE.eqv [K, N] (e1 := .mul (.const (invSucc e)) (.const (invSucc e)))
    (e2 := .add (.mul (.const (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) (.const (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e)))) (.const (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e))))
    fun v => by qrc

theorem ihp_H4 (e : Nat) (K N : R) :
    R.Eqv ((((R.ofQ (mq 128)) * (((R.ofQ (mq (e + 2))) * K) * ((R.ofQ (mq (e + 2))) * K))) * N) + ((R.ofQ (mq 8)) * ((((R.ofQ (mq (e + 1))) * (R.ofQ (mq (e + 1)))) * (K * K)) * N)))
      ((R.ofQ (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) * ((K * K) * N)) :=
  RE.eqv [K, N] (e1 := .add (.mul (.mul (.const (mq 128)) (.mul (.mul (.const (mq (e + 2))) (.var 0)) (.mul (.const (mq (e + 2))) (.var 0)))) (.var 1)) (.mul (.const (mq 8)) (.mul (.mul (.mul (.const (mq (e + 1))) (.const (mq (e + 1)))) (.mul (.var 0) (.var 0))) (.var 1))))
    (e2 := .mul (.const (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
    fun v => by qrc

theorem ihp_H5 (e : Nat) (K N : R) :
    R.Eqv ((K * K) * ((R.ofQ (invSucc e)) * (R.ofQ (invSucc e))))
      (((R.ofQ (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) * ((K * K) * (R.ofQ (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e))))) + ((K * K) * (R.ofQ (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e))))) :=
  RE.eqv [K, N] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (invSucc e)) (.const (invSucc e))))
    (e2 := .add (.mul (.const (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))))) (.mul (.mul (.var 0) (.var 0)) (.const (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e))))) (.mul (.mul (.var 0) (.var 0)) (.const (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) + 128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e)))))
    fun v => by qrc

theorem ihp_le_self_add {X T : R} (h : R.Le (X + T) X) : R.Le T (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, T] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
    fun v => by qrc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [X]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)))

theorem ihp_inv_nonpos (t : Nat) (h : R.Le (R.ofQ (invSucc t)) (R.ofQ 0)) : False := by
  have h2 := R.ofQ_le_reflect h
  unfold Q.Le invSucc at h2
  exact absurd h2 (by show ¬ (1 : Int) * ((1 : Nat) : Int) ≤ (0 : Int) * _; simp)

theorem ihp_inv3_nonpos (e t : Nat)
    (h : R.Le (R.ofQ (invSucc e) * R.ofQ (invSucc e) * R.ofQ (invSucc t)) (R.ofQ 0)) : False := by
  have h2 := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc e * invSucc e * invSucc t))
    (e2 := .mul (.mul (.const (invSucc e)) (.const (invSucc e))) (.const (invSucc t))) fun v => by qrc)) h)
  unfold Q.Le invSucc at h2
  simp only [mul_num, mul_den] at h2
  exact absurd h2 (by show ¬ ((1 : Nat) : Int) ≤ 0 * _; simp)

/-- Inside the circle: `K ≤ −ε` forces `N ≥ θ`. -/
theorem ihp_lo {K N : R} (e : Nat)
    (hm : R.Le (K * K * (K * K)) (R.ofQ (mq 128) * ((K + R.ofQ 1) * (K + R.ofQ 1)) * N + R.ofQ (mq 8) * (N * N)))
    (hK : R.Le K (-R.ofQ (invSucc e))) (hK1 : R.Le (R.ofQ 0) (K + R.ofQ 1)) (hN : R.Le (R.ofQ 0) N) :
    R.Le (R.ofQ (invSucc (137 * (e * e * e * e + 4 * (e * e * e) + 6 * (e * e) + 4 * e) + 136))) N := by
  refine R.le_of_not_lt fun hlt => ?_
  have hNt := R.le_of_lt hlt
  have hN1 : R.Le N (R.ofQ 1) := R.le_trans hNt (R.ofQ_le (invSucc_le_one _))
  have he0 : R.Le (R.ofQ 0) (R.ofQ (invSucc e)) := R.ofQ_le (invSucc_nonneg e)
  have hε : R.Le (R.ofQ (invSucc e)) (-K) := ihs_le_of_eq_add (RE.eqv [K, R.ofQ (invSucc e)] (e1 := .neg (.var 0))
    (e2 := .add (.var 1) (.add (.neg (.var 1)) (.neg (.var 0)))) fun v => by qrc) (R.sub_nonneg hK)
  have hK2 : R.Le ((K + R.ofQ 1) * (K + R.ofQ 1)) (R.ofQ 1) :=
    ihs_le_of_eq_add (ihp_L1 e K N) (R.mul_nonneg (R.le_trans he0 hε) (R.add_nonneg' hK1 (R.ofQ_le (by decide))))
  have hε2 := R.le_trans (ihp_sqmono he0 hε) (R.le_of_eqv (ihp_L3 e K N))
  have hε4 := ihp_sqmono (R.mul_nonneg he0 he0) hε2
  have ha := R.mul_le_mul_ofQ (ofInt_nonneg 128) (R.mul_le_mul_nonneg hK2 hN)
  have hb := R.mul_le_mul_ofQ (ofInt_nonneg 8) (R.mul_le_mul_left' hN hN1)
  have hsum := R.le_trans hm (R.le_trans (R.le_of_eqv (RE.eqv [(K + R.ofQ 1) * (K + R.ofQ 1), N]
    (e1 := .add (.mul (.mul (.const (mq 128)) (.var 0)) (.var 1)) (.mul (.const (mq 8)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.const (mq 128)) (.mul (.var 0) (.var 1))) (.mul (.const (mq 8)) (.mul (.var 1) (.var 1))))
    fun v => by qrc)) (R.add_le_add ha hb))
  have hfin := R.le_trans hε4 (R.le_trans hsum (R.le_trans (R.le_of_eqv (RE.eqv [N]
    (e1 := .add (.mul (.const (mq 128)) (.mul (.const 1) (.var 0))) (.mul (.const (mq 8)) (.mul (.var 0) (.const 1))))
    (e2 := .mul (.const (mq 136)) (.var 0)) fun v => by qrc)) (R.mul_le_mul_ofQ (ofInt_nonneg 136) hNt)))
  exact ihp_inv_nonpos _ (ihp_le_self_add (R.le_trans (R.le_of_eqv (R.eqv_symm (ihp_L2 e K N))) hfin))

/-- Outside the circle: `K ≥ ε` forces `N ≥ θ`. -/
theorem ihp_hi {K N : R} (e : Nat)
    (hm : R.Le (K * K * (K * K)) (R.ofQ (mq 128) * ((K + R.ofQ 1) * (K + R.ofQ 1)) * N + R.ofQ (mq 8) * (N * N)))
    (hK : R.Le (R.ofQ (invSucc e)) K) (hN : R.Le (R.ofQ 0) N) :
    R.Le (R.ofQ (invSucc ((128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1))) * (e * e + 2 * e) +
      128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)) + e * e + 2 * e))) N := by
  refine R.le_of_not_lt fun hlt => ?_
  have hNt := R.le_of_lt hlt
  have hN1 : R.Le N (R.ofQ 1) := R.le_trans hNt (R.ofQ_le (invSucc_le_one _))
  have he0 : R.Le (R.ofQ 0) (R.ofQ (invSucc e)) := R.ofQ_le (invSucc_nonneg e)
  have hK0 := R.le_trans he0 hK
  have hK1 : R.Le (R.ofQ 0) (K + R.ofQ 1) := R.add_nonneg' hK0 (R.ofQ_le (by decide))
  have hKe := ihs_le_of_eq_add (ihp_H1 e K N) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.sub_nonneg hK))
  have hK2 := ihp_sqmono hK1 hKe
  have hε2 := ihp_sqmono he0 hK
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (e + 1)) * R.ofQ (mq (e + 1)) * (K * K)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ihp_H2 e K N)))
      (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) hε2)
  have ha := R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg 128) hK2) hN
  have hb := R.mul_le_mul_ofQ (ofInt_nonneg 8) (R.le_trans (R.mul_le_mul_left' hN hN1) (R.le_trans
    (R.le_of_eqv (RE.eqv [N] (e1 := .mul (.var 0) (.const 1)) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc))
    (R.mul_le_mul_nonneg h1 hN)))
  have hC : Q.Le 0 (mq (128 * ((e + 2) * (e + 2)) + 8 * ((e + 1) * (e + 1)))) := ofInt_nonneg _
  have hup := R.le_trans hm (R.le_trans (R.add_le_add ha hb) (R.le_trans (R.le_of_eqv (ihp_H4 e K N))
    (R.mul_le_mul_ofQ hC (R.mul_le_mul_left' (R.mul_self_nonneg K) hNt))))
  have hlo := R.le_trans (R.le_of_eqv (R.eqv_symm (ihp_H5 e K N))) (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg K) hε2) hup)
  have hz := ihp_le_self_add hlo
  exact ihp_inv3_nonpos e _ (R.le_trans (R.mul_le_mul_nonneg hε2 (R.ofQ_le (invSucc_nonneg _))) hz)

theorem ihp_normSq_resp {z w : Cx} (h : Eqv z w) : R.Eqv (normSq z) (normSq w) :=
  R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2)

theorem ihp_normSq_nonneg (z : Cx) : R.Le (R.ofQ 0) (normSq z) := R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)

theorem ihp_inv_mul (a b : Nat) : R.Eqv (R.ofQ (invSucc (a * b + a + b))) (R.ofQ (invSucc a) * R.ofQ (invSucc b)) :=
  RE.eqv [] (e1 := .const (invSucc (a * b + a + b))) (e2 := .mul (.const (invSucc a)) (.const (invSucc b))) fun v => by qrc

/-- The lower bound for `|Π fᵢ|²` from a uniform lower bound for each `|fᵢ|²`. -/
def ihpC (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => t * ihpC t k + t + ihpC t k

theorem ihp_prod_lb {g t : Nat} {u : Cx} : ∀ {lams : List R},
    (∀ lam ∈ lams, R.Le (R.ofQ (invSucc t)) (normSq (ihF g lam u))) →
      R.Le (R.ofQ (invSucc (ihpC t lams.length))) (normSq (ihProd g lams u))
  | [], _ => R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) fun v => by simp only [RE.ev]; decide)
  | lam :: L, h => by
    have ih := ihp_prod_lb (lams := L) fun m hm => h m (.tail _ hm)
    have h0 := h lam (.head _)
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_mul _ _)))
    refine R.le_trans (R.le_of_eqv (ihp_inv_mul t (ihpC t L.length))) (R.le_trans
      (R.mul_le_mul_nonneg h0 (R.ofQ_le (invSucc_nonneg _))) (R.mul_le_mul_left' (ihp_normSq_nonneg _) ih))

/-- **Ramanujan ⇒ RH for the product form of the Ihara zeta.** -/
theorem ihara_ram_rhz {g : Nat} {lams : List R} (h : IharaRam g lams) : IharaRHz g lams := by
  intro u hu
  have h0 : R.Eqv (normSq (ihProd g lams u)) (R.ofQ 0) :=
    R.eqv_trans (ihp_normSq_resp hu) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have hm : ∀ lam ∈ lams, _ := fun lam hl => ihp_main (h lam hl) u.re u.im
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (mq (g + 1)) * (u.re * u.re + u.im * u.im) + -R.ofQ 1 + R.ofQ 1) :=
    R.le_trans (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (ihp_normSq_nonneg u)) (R.le_of_eqv (RE.eqv
      [R.ofQ (mq (g + 1)) * (u.re * u.re + u.im * u.im)] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1)))
        (.const 1)) fun v => by qrc))
  have hq1 : Q.Le 0 (mq g) := ofInt_nonneg g
  refine R.le_antisymm (R.le_of_not_lt fun hlt => ?_) (R.le_of_not_lt fun hlt => ?_)
  · -- outside: `|u|² > 1/q`
    have hg := ih_pos_gap hlt
    generalize hlt.n = e at hg
    have hK : R.Le (R.ofQ (invSucc e)) (R.ofQ (mq (g + 1)) * (u.re * u.re + u.im * u.im) + -R.ofQ 1) :=
      ihs_le_of_eq_add (RE.eqv [u.re * u.re + u.im * u.im]
        (e1 := .add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.const 1)))
        (e2 := .add (.const (invSucc e)) (.add (.mul (.const (mq (g + 1))) (.add (.add (.var 0) (.neg (.const (invSucc g))))
          (.neg (.const (invSucc e))))) (.mul (.const (mq g)) (.const (invSucc e))))) fun v => by qrc)
        (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.sub_nonneg hg))
          (R.mul_nonneg (R.ofQ_le hq1) (R.ofQ_le (invSucc_nonneg e))))
    have hb := ihp_prod_lb (g := g) (u := u) (lams := lams) fun lam hl => ihp_hi e (hm lam hl) hK (ihp_normSq_nonneg _)
    exact ihp_inv_nonpos _ (R.le_trans hb (R.le_of_eqv h0))
  · -- inside: `|u|² < 1/q`
    have hg := ihs_lt_gap' hlt
    generalize hlt.n = e at hg
    have hK : R.Le (R.ofQ (mq (g + 1)) * (u.re * u.re + u.im * u.im) + -R.ofQ 1) (-R.ofQ (invSucc e)) :=
      ihs_le_of_eq_add (RE.eqv [u.re * u.re + u.im * u.im]
        (e1 := .neg (.const (invSucc e)))
        (e2 := .add (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.const 1)))
          (.add (.mul (.const (mq g)) (.const (invSucc e))) (.mul (.const (mq (g + 1)))
            (.add (.add (.const (invSucc g)) (.neg (.const (invSucc e)))) (.neg (.var 0)))))) fun v => by qrc)
        (R.add_nonneg' (R.mul_nonneg (R.ofQ_le hq1) (R.ofQ_le (invSucc_nonneg e)))
          (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.sub_nonneg hg)))
    have hb := ihp_prod_lb (g := g) (u := u) (lams := lams) fun lam hl => ihp_lo e (hm lam hl) hK hs0 (ihp_normSq_nonneg _)
    exact ihp_inv_nonpos _ (R.le_trans hb (R.le_of_eqv h0))

/-- **RH for the Ihara zeta (product form) ⇔ Ramanujan.** -/
theorem ihara_rhz_iff_ram (g : Nat) (lams : List R) : IharaRHz g lams ↔ IharaRam g lams :=
  ⟨ihara_rhz_ram, ihara_ram_rhz⟩

end Cx

end TDLean.Constructive
