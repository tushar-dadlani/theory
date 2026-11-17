/-
  TDLean.Constructive.CxIharaQCert -- **irrational real eigenvalues by quadratic certificates; RH for the Ihara zeta of
  the 5-cycle** (Move 9; W848).

  A real-rootedness certificate that covers quadratic irrationals (all strongly regular graphs, cycles, …): a factor
  `x² + bx + c` of `χ_A` with `D = b² − 4c > 0` has the real roots `λ± = (−b ± √D)/2` (`√D = R.sqrtP D`), and
  **`qc_pair`**: `(1 − λ₊u + qu²)(1 − λ₋u + qu²) = 1 + bu + (2q + c)u² + qbu³ + q²u⁴` (`qcQuart`), an integer
  polynomial the kernel can compare with `det(I − Au + qu²I)`. **`qc_ram`**: rational bounds `dL ≤ √D ≤ dU` and `M`
  with `|±b + √D| ≤ M`, `M² ≤ 16q` give the Ramanujan bound for both roots (decidable rational checks).

  **The 5-cycle** (`q = 1`, `|E| = |V| = 5`): `χ_A = (x − 2)(x² + x − 1)²`, `det(I − Au + u²I) = (1 − u)²(1 + u + u² + u³
  + u⁴)²`, Ihara–Bass `det(I − uB) = det(I − Au + u²I)` (`(1 − u²)⁰`; it is `(1 − u⁵)²`), all kernel-checked, and
  **`c5_rh`**: every nontrivial pole of `Z_{C₅}` lies on `|u| = 1`, through the irrational eigenvalues `(−1 ± √5)/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaK4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `(1 − λ₊u + qu²)(1 − λ₋u + qu²)` for the roots of `x² + bx + c`. -/
def qcQuart (g : Nat) (b c : Int) : List Int :=
  [1, b, 2 * ((g : Int) + 1) + c, ((g : Int) + 1) * b, ((g : Int) + 1) * ((g : Int) + 1)]

theorem qc_I1 (g : Nat) (b c : Int) (d : R) (u : Cx) :
    Eqv ((ihF g ((-R.ofQ (ofInt b) + d) * R.ofQ (invSucc 1)) u) * (ihF g ((-R.ofQ (ofInt b) + -d) * R.ofQ (invSucc 1)) u))
      ((zpEv (qcQuart g b c) u) + ((ofR ((R.ofQ (ofInt (b * b - 4 * c)) + -(d * d)) * R.ofQ (invSucc 3))) * (u * u))) :=
  ⟨RE.eqv [u.re, u.im, d] (e1 := .add (.mul (.add (.add (.const (1)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.var 2)) (.const (invSucc 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))))) (.add (.add (.const (1)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 2))) (.const (invSucc 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))) (.neg (.mul (.add (.add (.const (0)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.var 2)) (.const (invSucc 1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))) (.add (.add (.const (0)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 2))) (.const (invSucc 1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))))))
    (e2 := .add (.add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (b))) (.add (.mul (.var 0) (.add (.const (ofInt (2 * ((g : Int) + 1) + c))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))) (.mul (.var 1) (.add (.const (ofInt (2 * ((g : Int) + 1) + c))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))))))))) (.add (.mul (.mul (.add (.const (ofInt (b * b - 4 * c))) (.neg (.mul (.var 2) (.var 2)))) (.const (invSucc 3))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im, d] (e1 := .add (.mul (.add (.add (.const (1)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.var 2)) (.const (invSucc 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))))) (.add (.add (.const (0)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 2))) (.const (invSucc 1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))) (.mul (.add (.add (.const (0)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.var 2)) (.const (invSucc 1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))) (.add (.add (.const (1)) (.neg (.add (.mul (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 2))) (.const (invSucc 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))))
    (e2 := .add (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))) (.mul (.var 1) (.add (.const (ofInt (2 * ((g : Int) + 1) + c))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))))))))))))) (.mul (.var 1) (.add (.const (ofInt (b))) (.add (.mul (.var 0) (.add (.const (ofInt (2 * ((g : Int) + 1) + c))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (((g : Int) + 1) * b))) (.add (.mul (.var 0) (.add (.const (ofInt (((g : Int) + 1) * ((g : Int) + 1)))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))))))))) (.add (.mul (.mul (.add (.const (ofInt (b * b - 4 * c))) (.neg (.mul (.var 2) (.var 2)))) (.const (invSucc 3))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    fun v => by qrc⟩

/-- **The pair of Ihara factors of a real quadratic factor of `χ_A`.** -/
theorem qc_pair (g : Nat) (b c : Int) {d : R} (hd : R.Eqv (d * d) (R.ofQ (ofInt (b * b - 4 * c)))) (u : Cx) :
    Eqv (ihF g ((-R.ofQ (ofInt b) + d) * R.ofQ (invSucc 1)) u * ihF g ((-R.ofQ (ofInt b) + -d) * R.ofQ (invSucc 1)) u)
      (zpEv (qcQuart g b c) u) := by
  refine eqv_trans (qc_I1 g b c d u) ?_
  have h0 : Eqv (ofR ((R.ofQ (ofInt (b * b - 4 * c)) + -(d * d)) * R.ofQ (invSucc 3))) (ofR (R.ofQ 0)) :=
    ofR_resp (R.eqv_trans (R.mul_comm _ _) (ihs_mul0 (ihs_sub_self hd)))
  exact eqv_trans (add_respects (eqv_refl _) (ih_mul0l _ h0)) (eqv_symm (zp_I0r (R.ofQ 0) (R.ofQ 0) u _ u))

/-- `Y ≥ 0`, `X² ≤ Y²` and `X ≥ Y + ε` are incompatible. -/
theorem qc_sq_core {X Y : R} {n : Nat} (hY : R.Le (R.ofQ 0) Y) (h : R.Le (X * X) (Y * Y))
    (hg : R.Le (R.ofQ (invSucc n)) (X + -Y)) : False := by
  have hs : R.Le (R.ofQ (invSucc n)) (Y + X) := R.le_trans hg (R.le_trans (R.le_of_eqv (RE.eqv [X, Y]
    (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.add (.var 1) (.var 1))))
      fun v => by qrc)) (ihs_sub_le (R.add_nonneg' hY hY)))
  have hp := ihs_le_of_eq_add (ihs_Ii (X + -Y) (Y + X) (R.ofQ (invSucc n)))
    (R.add_nonneg' (R.mul_nonneg (R.sub_nonneg hg) (R.le_trans (R.ofQ_le (invSucc_nonneg n)) hs))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (R.sub_nonneg hs)))
  have hz : R.Le ((X + -Y) * (Y + X)) (R.ofQ 0) := R.le_trans (R.le_of_eqv (RE.eqv [X, Y]
    (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.var 0)))
    (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by qrc))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [Y * Y] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qrc)))
  exact ihs_eps_sq n (R.le_trans hp hz)

theorem qc_sq_leR {X : R} {y : Q} (hy : Q.Le 0 y) (h : R.Le (X * X) (R.ofQ y * R.ofQ y)) : R.Le X (R.ofQ y) :=
  R.le_of_not_lt fun hlt => by
    have hg := ih_pos_gap hlt
    generalize hlt.n = n at hg
    exact qc_sq_core (R.ofQ_le hy) h hg

theorem qc_sq_leL {x : Q} {Y : R} (hY : R.Le (R.ofQ 0) Y) (h : R.Le (R.ofQ x * R.ofQ x) (Y * Y)) : R.Le (R.ofQ x) Y :=
  R.le_of_not_lt fun hlt => by
    have hg := ihs_lt_gap' hlt
    generalize hlt.n = n at hg
    refine qc_sq_core hY h (ihs_le_of_eq_add (RE.eqv [Y, R.ofQ (invSucc n)] (e1 := .add (.const x) (.neg (.var 0)))
      (e2 := .add (.var 1) (.add (.add (.const x) (.neg (.var 1))) (.neg (.var 0)))) fun v => by qrc) (R.sub_nonneg hg))

/-- `−M ≤ x ≤ M` ⇒ `x² ≤ M²`. -/
theorem qc_sq_bd {x : R} {M : Q} (h1 : R.Le (-R.ofQ M) x) (h2 : R.Le x (R.ofQ M)) :
    R.Le (x * x) (R.ofQ (M * M)) :=
  ihs_le_of_eq_add (RE.eqv [x] (e1 := .const (M * M)) (e2 := .add (.mul (.var 0) (.var 0))
    (.mul (.add (.const M) (.neg (.var 0))) (.add (.const M) (.var 0)))) fun v => by qrc)
    (R.mul_nonneg (R.sub_nonneg h2) (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .const 0)
      (e2 := .add (.neg (.const M)) (.const M)) fun v => by qrc)) (R.add_le_add h1 (R.le_refl _)) |>
        fun k => R.le_trans k (R.le_of_eqv (RE.eqv [x] (e1 := .add (.var 0) (.const M))
          (e2 := .add (.const M) (.var 0)) fun v => by qrc))))

/-- **Ramanujan for both roots from rational bounds.** -/
theorem qc_ram {g : Nat} {b c : Int} {d : R} {dL dU M : Q} (hd : R.Eqv (d * d) (R.ofQ (ofInt (b * b - 4 * c))))
    (hd0 : R.Le (R.ofQ 0) d) (hL0 : Q.Le 0 dL) (hL : Q.Le (dL * dL) (ofInt (b * b - 4 * c))) (hU0 : Q.Le 0 dU)
    (hU : Q.Le (ofInt (b * b - 4 * c)) (dU * dU)) (h1 : Q.Le (-M) (ofInt (-b) + dL)) (h2 : Q.Le (ofInt (-b) + dU) M)
    (h3 : Q.Le (-M) (ofInt b + dL)) (h4 : Q.Le (ofInt b + dU) M) (h5 : Q.Le (M * M) (mq (16 * (g + 1)))) :
    ihRam g ((-R.ofQ (ofInt b) + d) * R.ofQ (invSucc 1)) ∧ ihRam g ((-R.ofQ (ofInt b) + -d) * R.ofQ (invSucc 1)) := by
  have hdL : R.Le (R.ofQ dL) d := qc_sq_leL hd0 (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const dL) (.const dL)) (e2 := .const (dL * dL)) fun v => by qrc)) (R.le_trans (R.ofQ_le hL)
      (R.le_of_eqv (R.eqv_symm hd))))
  have hdU : R.Le d (R.ofQ dU) := qc_sq_leR hU0 (R.le_trans (R.le_of_eqv hd) (R.le_trans (R.ofQ_le hU)
    (R.le_of_eqv (RE.eqv [] (e1 := .const (dU * dU)) (e2 := .mul (.const dU) (.const dU)) fun v => by qrc))))
  have key : ∀ s : Int, Q.Le (-M) (ofInt s + dL) → Q.Le (ofInt s + dU) M →
      R.Le ((R.ofQ (ofInt s) + d) * (R.ofQ (ofInt s) + d)) (R.ofQ (mq (16 * (g + 1)))) := fun s k1 k2 =>
    R.le_trans (qc_sq_bd (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const M)) (e2 := .const (-M))
      fun v => by qrc)) (R.ofQ_le k1)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (ofInt s + dL))
        (e2 := .add (.const (ofInt s)) (.const dL)) fun v => by qrc)) (R.add_le_add (R.le_refl _) hdL)))
      (R.le_trans (R.add_le_add (R.le_refl _) hdU) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (ofInt s)) (.const dU)) (e2 := .const (ofInt s + dU)) fun v => by qrc)) (R.ofQ_le k2))))
      (R.ofQ_le h5)
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [d] (e1 := .mul (.mul (.add (.neg (.const (ofInt b))) (.var 0))
      (.const (invSucc 1))) (.mul (.add (.neg (.const (ofInt b))) (.var 0)) (.const (invSucc 1))))
      (e2 := .mul (.const (invSucc 3)) (.mul (.add (.const (ofInt (-b))) (.var 0)) (.add (.const (ofInt (-b))) (.var 0))))
      fun v => by qrc)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) (key (-b) h1 h2)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const (mq (16 * (g + 1))))) (e2 := .const (mq (4 * (g + 1))))
      fun v => by qrc
  · refine R.le_trans (R.le_of_eqv (RE.eqv [d] (e1 := .mul (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 0)))
      (.const (invSucc 1))) (.mul (.add (.neg (.const (ofInt b))) (.neg (.var 0))) (.const (invSucc 1))))
      (e2 := .mul (.const (invSucc 3)) (.mul (.add (.const (ofInt b)) (.var 0)) (.add (.const (ofInt b)) (.var 0))))
      fun v => by qrc)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) (key b h3 h4)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const (mq (16 * (g + 1))))) (e2 := .const (mq (4 * (g + 1))))
      fun v => by qrc

/-! ## The 5-cycle -/

/-- `C₅` (2-regular, `q = 1`, `g = 0`). -/
def gC5 : List (List Nat) := [[1, 4], [0, 2], [1, 3], [2, 4], [3, 0]]

/-- `x² + x − 1`, `b = 1`, `c = −1`, `D = 5`. -/
theorem c5_char : zpEq (charPoly gC5) (zpMul [-2, 1] (zpPow [-1, 1, 1] 2)) = true := by decide +kernel

theorem c5_ib : zpEq (ibDet gC5 1) (zpMul [1, -2, 1] (zpPow (qcQuart 0 1 (-1)) 2)) = true := by decide +kernel

/-- Ihara–Bass for `C₅` (`|E| − |V| = 0`). -/
theorem c5_bass : zpEq (iBDet gC5) (zpMul (zpPow [1, 0, -1] 0) (ibDet gC5 1)) = true := by decide +kernel

theorem c5_split : zpEq (iBDet gC5) (zpMul [1, -2, 1] (zpPow (qcQuart 0 1 (-1)) 2)) = true := by decide +kernel

/-- It is `(1 − u⁵)²` (the two directed 5-cycles). -/
theorem c5_closed : zpEq (iBDet gC5) [1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1] = true := by decide +kernel

def c5_D : R.PosBound (R.ofQ (ofInt (1 * 1 - 4 * (-1)))) :=
  R.posBound_of_ge 0 (R.ofQ_le (by decide))

/-- `√5`. -/
def c5d : R := R.sqrtP _ c5_D

/-- The nontrivial eigenvalues `(−1 ± √5)/2`, each twice. -/
def c5Lams : List R := [(-R.ofQ (ofInt 1) + c5d) * R.ofQ (invSucc 1), (-R.ofQ (ofInt 1) + -c5d) * R.ofQ (invSucc 1),
  (-R.ofQ (ofInt 1) + c5d) * R.ofQ (invSucc 1), (-R.ofQ (ofInt 1) + -c5d) * R.ofQ (invSucc 1)]

theorem c5_A (F G : Cx) :
    Eqv (((ofR (R.ofQ 1)) * (F * G)) * (F * G))
      (F * (G * (F * (G * (ofR (R.ofQ 1)))))) :=
  ⟨RE.eqv [F.re, F.im, G.re, G.im] (e1 := .add (.mul (.add (.mul (.const (1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.add (.mul (.const (1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1)))))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1))))) (.mul (.var 1) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0))))))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1))))) (.mul (.var 1) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))))) (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1))))))))))))
    fun v => by qrc,
   RE.eqv [F.re, F.im, G.re, G.im] (e1 := .add (.mul (.add (.mul (.const (1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.add (.mul (.const (1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1))))) (.mul (.var 1) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))))) (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1)))))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1)))))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const (0))) (.mul (.var 3) (.const (1))))) (.mul (.var 1) (.add (.mul (.var 2) (.const (1))) (.neg (.mul (.var 3) (.const (0))))))))))))
    fun v => by qrc⟩


theorem c5_nt_eval (u : Cx) : Eqv (zpEv (zpPow (qcQuart 0 1 (-1)) 2) u) (ihProd 0 c5Lams u) := by
  have hp := eqv_symm (qc_pair 0 1 (-1) (R.sqrtP_sq _ c5_D) u)
  exact eqv_trans (zpEv_pow u _ 2) (eqv_trans (mul_respects (mul_respects (eqv_refl _) hp) hp) (c5_A _ _))

theorem c5_ram : IharaRam 0 c5Lams := by
  have hd0 : R.Le (R.ofQ 0) c5d :=
    R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.lower_of_pos (R.PosBound.toPos (R.sqrtP_pos _ c5_D)))
  have h := qc_ram (g := 0) (b := 1) (c := -1) (dL := mq 2) (dU := mq 3) (M := mq 4) (R.sqrtP_sq _ c5_D) hd0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro lam hl
  rcases hl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hl⟩⟩⟩⟩
  · exact h.1
  · exact h.2
  · exact h.1
  · exact h.2
  · cases hl

/-- **RH for the Ihara zeta of the 5-cycle**: every zero of the nontrivial part `(1 + u + u² + u³ + u⁴)²` of
  `det(I − uB)` has `|u|² = 1`, obtained through the irrational eigenvalues `(−1 ± √5)/2`. -/
theorem c5_rh (u : Cx) (h : Eqv (zpEv (zpPow (qcQuart 0 1 (-1)) 2) u) (ofR (R.ofQ 0))) :
    R.Eqv (normSq u) (R.ofQ (invSucc 0)) :=
  ihara_ram_rhz c5_ram u (eqv_trans (eqv_symm (c5_nt_eval u)) h)

end Cx

end TDLean.Constructive
