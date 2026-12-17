/-
  TDLean.Constructive.CxZero -- zeros, apartness from zero, and `1/z`.

  * **A zero** of `F` at `z` (`Cx.IsZero F z`) is `F z = 0`: a `∀`-statement, no witness.
  * **Apart from zero** (`Cx.Apart0 z`) is data: a rate `k` with `‖z‖ ≥ 1/(k+1)`. This is the
    positive notion that division and estimates use; `Cx.ZeroFreeOn F S` is a uniform rate on
    a region (the form "no zeros on `Re s = 1`" takes in the PNT argument).
  * **Zero is exactly not-apart** (`Cx.eqv_zero_of_not_apart0`, `Cx.Apart0.not_eqv`): every
    rational reading is decided against `1/(n+1)` (`R.le_zero_of_not_pos`), so no Markov
    principle and no choice is needed.
  * **`1/z`** for `z` apart from `0` (`Cx.inv`, `Cx.mul_inv`): `|re| + |im| ≥ 1/(k+1)` gives
    `re² + im² ≥ 1/(2(k+1)²+1)`.
  * Examples: **`exp` has no zeros**, with the rate `1/(cxB M + 1)` on `‖z‖ ≤ M`
    (`Cx.exp_zeroFree`); `sin π = 0`, `cos (π/2) = 0`; `1 − z` has no zeros on
    `‖z‖ ≤ m/(m+1)`, with the rate `1/(m+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRadiusDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Reals: not positive gives `≤ 0` -/

/-- **Not positive gives `≤ 0`**: each reading `xₙ` is decided against `1/(n+1)`. -/
theorem R.le_zero_of_not_pos {x : R} (h : R.Pos x → False) : R.Le x (R.ofQ 0) := fun n => by
  match Int.decLt ((invSucc n).num * ((x.seq n).den : Int))
      ((x.seq n).num * ((invSucc n).den : Int)) with
  | isTrue h1 => exact (h ⟨n, h1⟩).elim
  | isFalse h1 =>
    exact Q.le_trans (Int.le_of_not_gt h1) (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right
      (invSucc_nonneg n)) (Q.eqv_symm (Q.zero_add_eqv (invSucc n + invSucc n))))

/-- A positivity witness gives an explicit lower bound. -/
theorem R.lower_of_pos {x : R} (hp : R.Pos x) : R.Le (R.ofQ (invSucc hp.toPosBound.c)) x :=
  R.le_of_eventually _ _ (fun _ => hp.toPosBound.K) fun j m hm =>
    Q.le_trans (hp.toPosBound.bound m hm) (Q.le_add_of_nonneg_right (invSucc_nonneg j))

/-- `1 ≤ X (B+1)` gives `X ≥ 1/(B+1)`. -/
theorem R.lower_of_mul_ge {X : R} {B : Nat} (h : R.Le (R.ofQ 1) (X * R.ofQ (mq (B + 1)))) :
    R.Le (R.ofQ (invSucc B)) X :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc B)) (e2 := .mul (.const (invSucc B))
    (.const 1)) fun v => by simp only [RE.ev]; exact Q.eqv_symm (qmul_one _))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg B) h) (R.le_of_eqv (RE.eqv [X]
      (e1 := .mul (.const (invSucc B)) (.mul (.var 0) (.const (mq (B + 1))))) (e2 := .var 0)
      fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring))))

namespace Cx

/-! ## Zeros and apartness -/

/-- `z` is **apart from `0`**: a rate `k` with `‖z‖ ≥ 1/(k+1)`, as data. -/
structure Apart0 (z : Cx) where
  k : Nat
  bound : R.Le (R.ofQ (invSucc k)) (norm z)

/-- `z` and `w` are apart: `z − w` is apart from `0`. -/
def Apart (z w : Cx) : Type := Apart0 (z + -w)

/-- **A zero** of `F` at `z`: `F z = 0`. -/
def IsZero (F : Cx → Cx) (z : Cx) : Prop := Eqv (F z) (ofR (R.ofQ 0))

/-- A positivity witness for `‖z‖` gives apartness. -/
def Apart0.ofPos {z : Cx} (hp : R.Pos (norm z)) : Apart0 z := ⟨_, R.lower_of_pos hp⟩

/-- `0 < ‖z‖` in the order of the reals gives apartness. -/
def Apart0.ofLt {z : Cx} (h : R.Lt (R.ofQ 0) (norm z)) : Apart0 z := Apart0.ofPos h.toPos

/-- Apartness respects equality. -/
def Apart0.congr {z w : Cx} (a : Apart0 z) (h : Eqv z w) : Apart0 w :=
  ⟨a.k, R.le_of_le_of_eqv a.bound (norm_respects h)⟩

/-- **Apart from `0` is not `0`.** -/
theorem Apart0.not_eqv {z : Cx} (a : Apart0 z) (he : Eqv z (ofR (R.ofQ 0))) : False := by
  have c := R.ofQ_le_reflect (R.le_of_le_of_eqv a.bound (norm_zero_eqv he))
  unfold Q.Le at c
  simp only [invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at c
  omega

/-- **Not apart from `0` is `0`**: so a zero is exactly a point not apart from `0`. -/
theorem eqv_zero_of_not_apart0 {z : Cx} (h : Apart0 z → False) : Eqv z (ofR (R.ofQ 0)) :=
  eqv_zero_of_norm (R.le_zero_of_not_pos fun hp => h (Apart0.ofPos hp))

theorem isZero_iff_not_apart0 (F : Cx → Cx) (z : Cx) :
    IsZero F z ↔ (Apart0 (F z) → False) :=
  ⟨fun h a => a.not_eqv h, eqv_zero_of_not_apart0⟩

/-- **No zeros on `S`, uniformly**: one rate `k` with `‖F z‖ ≥ 1/(k+1)` for all `z ∈ S`. -/
structure ZeroFreeOn (F : Cx → Cx) (S : Cx → Prop) where
  k : Nat
  bound : ∀ z, S z → R.Le (R.ofQ (invSucc k)) (norm (F z))

def ZeroFreeOn.apart {F : Cx → Cx} {S : Cx → Prop} (h : ZeroFreeOn F S) {z : Cx} (hz : S z) :
    Apart0 (F z) := ⟨h.k, h.bound z hz⟩

theorem ZeroFreeOn.not_zero {F : Cx → Cx} {S : Cx → Prop} (h : ZeroFreeOn F S) {z : Cx}
    (hz : S z) : ¬ IsZero F z := fun e => (h.apart hz).not_eqv e

/-! ## `1/z` -/

theorem abs_sq_eqv (x : R) : R.Eqv (R.abs x * R.abs x) (x * x) :=
  R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))

theorem sq_le_two_sq (A B : R) : R.Le ((A + B) * (A + B)) ((A * A + B * B) + (A * A + B * B)) :=
  R.le_of_eqv_of_le (RE.eqv [A, B] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.mul_self_nonneg (A + -B))) (RE.eqv [A, B]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by qring))

theorem rate_sq_le (k : Nat) :
    Q.Le (invSucc (2 * (k + 1) * (k + 1))) (invSucc 1 * (invSucc k * invSucc k)) := by
  unfold Q.Le; simp only [mul_num, mul_den, invSucc]; push_cast; iring_nf; omega

/-- **`|z|² ≥ 1/(2(k+1)²+1)`** for `‖z‖ = |re| + |im| ≥ 1/(k+1)`. -/
theorem normSq_lower {z : Cx} (a : Apart0 z) :
    R.Le (R.ofQ (invSucc (2 * (a.k + 1) * (a.k + 1)))) (normSq z) := by
  have hAB : R.Le (R.ofQ (invSucc a.k)) (R.abs z.re + R.abs z.im) := a.bound
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc a.k)) := R.ofQ_le (invSucc_nonneg _)
  have s1 := R.le_trans (R.mul_le_mul_nonneg hAB hc0) (R.le_of_eqv_of_le (R.mul_comm _ _)
    (R.mul_le_mul_nonneg hAB (R.le_trans hc0 hAB)))
  have s2 := R.le_of_le_of_eqv (R.le_trans s1 (sq_le_two_sq _ _)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  have s3 := R.mul_le_mul_ofQ (invSucc_nonneg 1) s2
  change R.Le _ (z.re * z.re + z.im * z.im)
  generalize z.re * z.re + z.im * z.im = N at s3 ⊢
  refine R.le_trans (R.ofQ_le (rate_sq_le a.k)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 1 * (invSucc a.k * invSucc a.k)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc a.k)) (.const (invSucc a.k))))
    fun _ => Q.eqv_refl _)) (R.le_trans s3 (R.le_of_eqv (RE.eqv [N]
      (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring)))))

/-- The positivity data of `|z|²`. -/
def normSqPB {z : Cx} (a : Apart0 z) : R.PosBound (normSq z) :=
  R.posBound_of_ge _ (normSq_lower a)

/-- **`1/z = z̄/|z|²`**, for `z` apart from `0`. -/
def inv (z : Cx) (a : Apart0 z) : Cx :=
  ⟨z.re * R.inv (normSq z) (normSqPB a), -(z.im * R.inv (normSq z) (normSqPB a))⟩

/-- **`z · (1/z) = 1`.** -/
theorem mul_inv_alg (x y I : R) (hI : R.Eqv ((x * x + y * y) * I) (R.ofQ 1)) :
    Eqv (⟨x, y⟩ * ⟨x * I, -(y * I)⟩ : Cx) (ofR (R.ofQ 1)) :=
  ⟨R.eqv_trans (RE.eqv [x, y, I]
      (e1 := .add (.mul (.var 0) (.mul (.var 0) (.var 2)))
        (.neg (.mul (.var 1) (.neg (.mul (.var 1) (.var 2))))))
      (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2))
      fun v => by qring) hI,
    RE.eqv [x, y, I] (e1 := .add (.mul (.var 0) (.neg (.mul (.var 1) (.var 2))))
      (.mul (.var 1) (.mul (.var 0) (.var 2)))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring⟩

theorem mul_inv (z : Cx) (a : Apart0 z) : Eqv (z * inv z a) (ofR (R.ofQ 1)) :=
  mul_inv_alg z.re z.im _ (R.mul_inv (normSq z) (normSqPB a))

/-! ## Examples -/

theorem exp_mul_exp_neg' (z : Cx) : Eqv (exp z * exp (-z)) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (exp_add z (-z)))
    (eqv_trans (exp_respects (show Eqv (z + -z) (ofR (R.ofQ 0)) from
      ⟨R.sub_self_eqv z.re, R.sub_self_eqv z.im⟩)) exp_zero)

/-- **`exp` has no zeros**, with the rate `1/(cxB M + 1)` on `‖z‖ ≤ M`. -/
def exp_zeroFree (M : Nat) : ZeroFreeOn exp (fun z => R.Le (norm z) (R.ofQ (mq M))) where
  k := cxB M
  bound z hz := by
    have hb := R.le_mq_up (norm_exp_le (R.le_of_eqv_of_le (norm_neg z) hz)) (Nat.le_succ (cxB M))
    exact R.lower_of_mul_ge (R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one)
      (R.le_of_eqv_of_le (norm_respects (eqv_symm (exp_mul_exp_neg' z))) (R.le_trans
        (norm_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
          (R.mul_le_mul_nonneg hb (norm_nonneg _)) (R.mul_comm _ _))))))

theorem exp_not_zero (z : Cx) : ¬ IsZero exp z :=
  (exp_zeroFree (cxM z)).not_zero (norm_le_cxM z)

/-- `sin π = 0`. -/
theorem sin_pi_zero : IsZero sin (ofR R.pi) :=
  eqv_trans (sin_ofR R.pi) (show Eqv (ofR (R.sin R.pi)) (ofR (R.ofQ 0)) from
    ⟨R.sin_pi, R.eqv_refl (R.ofQ 0)⟩)

/-- `cos (π/2) = 0`. -/
theorem cos_piHalf_zero : IsZero cos (ofR R.piHalf) :=
  eqv_trans (cos_ofR R.piHalf) (show Eqv (ofR (R.cos R.piHalf)) (ofR (R.ofQ 0)) from
    ⟨R.cos_piHalf, R.eqv_refl (R.ofQ 0)⟩)

theorem one_split (z : Cx) : Eqv (ofR (R.ofQ 1)) ((ofR (R.ofQ 1) + -z) + z) :=
  ⟨RE.eqv [z.re] (e1 := .const 1) (e2 := .add (.add (.const 1) (.neg (.var 0))) (.var 0))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring,
    RE.eqv [z.im] (e1 := .const 0) (e2 := .add (.add (.const 0) (.neg (.var 0))) (.var 0))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`1 − z` has no zeros on `‖z‖ ≤ m/(m+1)`**, with the rate `1/(m+1)`. -/
def one_sub_zeroFree (m : Nat) :
    ZeroFreeOn (fun z => ofR (R.ofQ 1) + -z) (fun z => R.Le (norm z) (R.ofQ (rad m))) where
  k := m
  bound z hz := by
    have h : R.Le (R.ofQ 1) (norm (ofR (R.ofQ 1) + -z) + R.ofQ (rad m)) :=
      R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects
        (one_split z)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) hz)))
    generalize norm (ofR (R.ofQ 1) + -z) = Y at h ⊢
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc m))
      (e2 := .add (.const 1) (.neg (.const (rad m)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, rad,
          invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
        iring)
      (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (-R.ofQ (rad m)))) (RE.eqv [Y]
        (e1 := .add (.add (.var 0) (.const (rad m))) (.neg (.const (rad m)))) (e2 := .var 0)
        fun v => by qring))

end Cx

end TDLean.Constructive
