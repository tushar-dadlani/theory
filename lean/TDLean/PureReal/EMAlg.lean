/-
  TDLean.PureReal.EMAlg -- **F4: the algebra of the second-order Euler–Maclaurin term of `ζ`, with no axioms
  at all.**

  With `A = (n+1)^{−s}` (the character of the factor graph of `n + 1`), the log gap
  `L = log(n+2) − log(n+1)` (`C.gapL`, `0 ≤ L ≤ 1/(n+1)`, `e^L = (n+2)/(n+1)` rational) and `E = e^{−sL}`:
  * the shifted terms (`C.zt_succ`, `C.zt_sub1`, `C.zt_add1`): `(n+2)^{−s} = A E`, `(n+1)^{1−s} = A (n+1)`,
    `(n+1)^{−s−1} = A/(n+1)`;
  * **the Euler–Maclaurin term** `e_n(s) = (n+1)^{−s} − ((n+1)^{1−s} − (n+2)^{1−s})/(s−1) − ½((n+1)^{−s} − (n+2)^{−s})
    − (s/12)((n+1)^{−s−1} − (n+2)^{−s−1})` (`C.emterm`) and **its identity**
    `(s − 1) e_n = A (n+1) F(s, L)` (`C.emterm_id`), with the remainder function
    `F = c₀ + c₁ r + c₂ r² + c₃ E r + c₄ E + c₅ E/r`, `r = e^L`, `cᵢ` quadratic in `s` (`C.emFr`);
  * `F` as exponentials `F = c₀ + Σᵢ cᵢ e^{βᵢ L}`, `βᵢ ∈ {1, 2, 1−s, −s, −s−1}` (`C.emFr_cexp`), and its
    Taylor sum `c₀ + Σᵢ cᵢ g_K(βᵢ L) = c₀ + Σ_{k ≤ K} S_k Lᵏ/k!` with `S_k = Σᵢ cᵢ βᵢᵏ` (`C.emS`, `C.taylor_swap`);
    **`S₀ = −c₀` and `S₁ = S₂ = S₃ = S₄ = 0`** (`C.emS0` … `C.emS4`), so `F = Σ_{5 ≤ k < J+5} S_k Lᵏ/k!` (`C.T5`) `+` the
    five Taylor remainders `Σᵢ cᵢ (e^{βᵢL} − g_{J+4}(βᵢL))` of F2 (`C.emRem`, `C.emFx_split`).
  The identities are proved by the normal forms of `QPoly` (`CE.eqvQ`, `CE.eqvQR`), each stated on its reflected
  expression and connected to the readable form by `rfl` (elaborating the named reflected arguments against a large
  expected type takes minutes; this takes seconds).

  Guards: `TDLean/Audit/PureRealWave31.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.QPoly

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### The log gap and the shifted terms -/

/-- `L = log(n+2) − log(n+1)`. -/
def gapL (n : Nat) : R := R.lnatP (n + 1) + -R.lnatP n

/-- `e^L = (n+2)/(n+1)`. -/
theorem exp_gapL (n : Nat) : R.Eqv (R.exp (gapL n)) (R.ofQ (qn (n + 2) * invSucc n)) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnatP (n + 1)) (R.exp_neg_lnatP n))
    (RE.eqv [] (e1 := .mul (.const (qn (n + 1 + 1))) (.const (invSucc n))) (e2 := .const (qn (n + 2) * invSucc n))
      fun _ => Q.eqv_refl' _))

theorem lnatP_succ (n : Nat) : R.Eqv (R.lnatP (n + 1)) (R.lnatP n + gapL n) :=
  RE.eqv [R.lnatP (n + 1), R.lnatP n] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v =>
    show Q.Eqv (v 0) (v 1 + (v 0 + -v 1)) by generalize v 0 = a; generalize v 1 = b; pring

/-- `0 ≤ L`. -/
theorem gapL_nonneg (n : Nat) : R.Le (R.ofQ 0) (gapL n) :=
  R.le_of_exp_le (R.le_of_eqv_of_le R.exp_zero (R.le_of_le_of_eqv (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))
    (show Q.Eqv (1 + invSucc n) (qn (n + 2) * invSucc n) by pring))) (R.eqv_symm (exp_gapL n))))

/-- `L ≤ 1/(n+1)`: `e^L = 1 + 1/(n+1) ≤ e^{1/(n+1)}`. -/
theorem gapL_le (n : Nat) : R.Le (gapL n) (R.ofQ (invSucc n)) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (exp_gapL n) (R.le_trans (R.ofQ_le (Q.le_of_eqv
    (show Q.Eqv (qn (n + 2) * invSucc n) (1 + invSucc n) by pring))) (R.exp_ge_one_add (Q.invSucc_nonneg n))))

theorem zt_eq_chiL (s : C) (n : Nat) : Eqv (zt s n) (chiL s (R.lnatP n)) := eqv_refl _

/-- **`(n+2)^{−s} = (n+1)^{−s} e^{−sL}`.** -/
theorem zt_succ (s : C) (n : Nat) : Eqv (zt s (n + 1)) (zt s n * chiL s (gapL n)) :=
  eqv_trans (chiL_respects s (lnatP_succ n)) (chiL_add s _ _)

set_option maxHeartbeats 1000000 in
theorem alg_shift (X Y T : R) : Eqv (ofR (X * Y) * rot T) ((ofR X * rot T) * ofR Y) :=
  ⟨RE.eqv [X, Y, R.cos T, R.sin T]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 1))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))) (.const 0)))) fun v => by
      show Q.Eqv (v 0 * v 1 * v 2 + -(0 * v 3)) ((v 0 * v 2 + -(0 * v 3)) * v 1 + -((v 0 * v 3 + 0 * v 2) * 0))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring,
   RE.eqv [X, Y, R.cos T, R.sin T]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.const 0))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))) (.var 1))) fun v => by
      show Q.Eqv (v 0 * v 1 * v 3 + 0 * v 2) ((v 0 * v 2 + -(0 * v 3)) * 0 + (v 0 * v 3 + 0 * v 2) * v 1)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring⟩

/-- **`(n+1)^{1−s} = (n+1)^{−s} (n+1)`.** -/
theorem zt_sub1 (s : C) (n : Nat) : Eqv (zt (s + -one) n) (zt s n * ofR (R.ofQ (qn (n + 1)))) := by
  have e1 : R.Eqv (-((s.re + -R.ofQ 1) * R.lnatP n)) (-(s.re * R.lnatP n) + R.lnatP n) :=
    RE.eqv [s.re, R.lnatP n] (e1 := .neg (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.var 1)) fun v => by
        show Q.Eqv (-((v 0 + -1) * v 1)) (-(v 0 * v 1) + v 1)
        generalize v 0 = a; generalize v 1 = b; pring
  have e2 : R.Eqv (-((s.im + -R.ofQ 0) * R.lnatP n)) (-(s.im * R.lnatP n)) :=
    RE.eqv [s.im, R.lnatP n] (e1 := .neg (.mul (.add (.var 0) (.neg (.const 0))) (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (-((v 0 + -0) * v 1)) (-(v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring
  refine eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects e1) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnatP n))))) (rot_respects e2)) ?_
  exact alg_shift _ _ _

/-- **`(n+1)^{−s−1} = (n+1)^{−s}/(n+1)`.** -/
theorem zt_add1 (s : C) (n : Nat) : Eqv (zt (s + one) n) (zt s n * ofR (R.ofQ (invSucc n))) := by
  have e1 : R.Eqv (-((s.re + R.ofQ 1) * R.lnatP n)) (-(s.re * R.lnatP n) + -R.lnatP n) :=
    RE.eqv [s.re, R.lnatP n] (e1 := .neg (.mul (.add (.var 0) (.const 1)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by
        show Q.Eqv (-((v 0 + 1) * v 1)) (-(v 0 * v 1) + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring
  have e2 : R.Eqv (-((s.im + R.ofQ 0) * R.lnatP n)) (-(s.im * R.lnatP n)) :=
    RE.eqv [s.im, R.lnatP n] (e1 := .neg (.mul (.add (.var 0) (.const 0)) (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (-((v 0 + 0) * v 1)) (-(v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring
  refine eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects e1) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnatP n))))) (rot_respects e2)) ?_
  exact alg_shift _ _ _

/-! ### The Euler–Maclaurin term and its identity -/

def emA (s : C) : C := (s + -one) * ofR (R.ofQ (invSucc 1))
def emB (s : C) : C := (s * (s + -one)) * ofR (R.ofQ (invSucc 11))
def ec0 (s : C) : C := (-emA s) + (-emB s) + (-one)
def ec1 (s : C) : C := emA s + (emB s + emB s)
def ec2 (s : C) : C := -emB s
def ec3 (s : C) : C := (emA s + emB s) + one
def ec4 (s : C) : C := (-emA s) + (-(emB s + emB s))
def ec5 (s : C) : C := emB s

/-- `r = e^L = (n+2)/(n+1)` and `1/r`. -/
def rQ (n : Nat) : Q := qn (n + 2) * invSucc n
def riQ (n : Nat) : Q := qn (n + 1) * invSucc (n + 1)

/-- **The remainder function** `F = c₀ + c₁ r + c₂ r² + c₃ E r + c₄ E + c₅ E ρ`, generic in `r`, `ρ`. -/
def emFrG (s E r ri : C) : C :=
  ec0 s + ec1 s * r + ec2 s * (r * r) + ec3 s * (E * r) + ec4 s * E + ec5 s * (E * ri)

/-- `F(s, L)` with `r = e^L = (n+2)/(n+1)`, `ρ = 1/r`. -/
def emFr (s E : C) (n : Nat) : C := emFrG s E (ofR (R.ofQ (rQ n))) (ofR (R.ofQ (riQ n)))

/-- **The second-order Euler–Maclaurin term** `e_n(s)`. -/
def emterm (s : C) (a : CApart (s + -one)) (n : Nat) : C :=
  zt s n + -((zt (s + -one) n + -zt (s + -one) (n + 1)) * inv (s + -one) a)
    + -(ofR (R.ofQ (invSucc 1)) * (zt s n + -zt s (n + 1)))
    + -((s * ofR (R.ofQ (invSucc 11))) * (zt (s + one) n + -zt (s + one) (n + 1)))


/-! ### The identity, by normal forms -/

theorem memb3 {a b c i : Nat} (h : QP.memb [a, b, c] i = true) : i = a ∨ i = b ∨ i = c := by
  unfold QP.memb at h
  cases h1 : Nat.beq a i with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true h1).symm
  | false =>
    rw [h1] at h
    unfold QP.memb at h
    cases h2 : Nat.beq b i with
    | true => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h2).symm)
    | false =>
      rw [h2] at h
      unfold QP.memb at h
      cases h3 : Nat.beq c i with
      | true => exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h3).symm)
      | false => rw [h3] at h; exact Bool.noConfusion h

/-- `(s − 1)(A − D·ι + P + P′) = (s − 1)(A + P + P′) − D·((s − 1)ι)`. -/
def em1L : CE := .mul (.add (.var 0) (.neg (.ofQ 1))) (.add (.add (.add (.var 1) (.neg (.mul (.var 2) (.var 3)))) (.var 4)) (.var 5))
def em1R : CE := .add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.add (.add (.var 1) (.var 4)) (.var 5)))
  (.neg (.mul (.var 2) (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 3))))

theorem alg_em1 (s A D Iv P P' : C) :
    Eqv ((s + -ofR (R.ofQ 1)) * (A + -(D * Iv) + P + P')) ((s + -ofR (R.ofQ 1)) * (A + P + P') + -(D * ((s + -ofR (R.ofQ 1)) * Iv))) := by
  have h : Eqv (em1L.toC [s, A, D, Iv, P, P']) (em1R.toC [s, A, D, Iv, P, P']) :=
    CE.eqvQ [s, A, D, Iv, P, P'] (by decide +kernel) (by decide +kernel)
  exact h

/-- The multipliers of the two relations `X H = 1`, `(X+1) H₂ = 1` (computed by a Gröbner reduction). -/
def P1e : CE := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 1))) (.var 1)) (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 1))) (.var 1)) (.var 3))) (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 1)))) (.var 1)) (.var 2))) (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 1)))) (.var 1)) (.var 0))) (.mul (.mul (.mul (.neg (.mul (.ofQ (5)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.neg (.mul (.ofQ (5)) (.ofQ (invSucc 11)))) (.var 1)) (.var 3)) (.var 0))) (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 1)))) (.var 1)) (.var 2)) (.var 3))) (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 4)) (.var 0))) (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 3)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 11))) (.var 1)) (.var 4)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.neg (.mul (.ofQ (5)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.var 3)) (.var 0))) (.mul (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 5)))) (.var 1)) (.var 4)) (.var 3)) (.var 0))) (.mul (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.var 3)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 4)) (.var 0)) (.mul (.var 3) (.var 3)))) (.mul (.mul (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 5))) (.var 1)) (.var 4)) (.var 3)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 11))) (.var 1)) (.var 4)) (.mul (.var 3) (.var 3))) (.mul (.var 0) (.var 0))))
def P2e : CE := (.add (.add (.add (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.var 0)) (.mul (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 11))) (.var 1)) (.var 2)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.neg (.mul (.ofQ (1)) (.ofQ (invSucc 11)))) (.var 1)) (.var 2)) (.var 3)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.mul (.ofQ (1)) (.ofQ (invSucc 11))) (.var 1)) (.var 2)) (.var 3)) (.var 0)))


def emL : CE := .add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.add (.add (.var 1) (.neg (.mul (.ofQ (invSucc 1))
        (.add (.var 1) (.neg (.mul (.var 1) (.var 2)))))))
        (.neg (.mul (.mul (.var 0) (.ofQ (invSucc 11))) (.add (.mul (.var 1) (.var 4))
          (.neg (.mul (.mul (.var 1) (.var 2)) (.var 5))))))))
      (.neg (.mul (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.mul (.var 1) (.var 2)) (.add (.var 3) (.ofQ 1))))) (.ofQ 1)))

def emR : CE := .add (.mul (.var 1) (.mul (.var 3) (let A := CE.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))
       let B := CE.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))
       let r := CE.mul (.add (.var 3) (.ofQ 1)) (.var 4)
       let ri := CE.mul (.var 3) (.var 5)
       CE.add (.add (.add (.add (.add (.add (.add (.neg A) (.neg B)) (.neg (.ofQ 1)))
         (.mul (.add A (.add B B)) r)) (.mul (.neg B) (.mul r r)))
         (.mul (.add (.add A B) (.ofQ 1)) (.mul (.var 2) r)))
         (.mul (.add (.neg A) (.neg (.add B B))) (.var 2)))
         (.mul B (.mul (.var 2) ri)))))
      (.add (.mul (.add (.mul (.var 3) (.var 4)) (.neg (.ofQ 1))) P1e)
        (.mul (.add (.mul (.add (.var 3) (.ofQ 1)) (.var 5)) (.neg (.ofQ 1))) P2e))

theorem alg_em2c (s A E X H H2 : C) (hX : R.Eqv X.im (R.ofQ 0)) (hH : R.Eqv H.im (R.ofQ 0)) (hH2 : R.Eqv H2.im (R.ofQ 0)) :
    C.Eqv (emL.toC [s, A, E, X, H, H2]) (emR.toC [s, A, E, X, H, H2]) :=
  CE.eqvQR [s, A, E, X, H, H2] [3, 4, 5] (fun i h => by
      rcases memb3 h with rfl | rfl | rfl
      · exact hX
      · exact hH
      · exact hH2) (by decide +kernel) (by decide +kernel)

theorem emL_eq (s A E X H H2 : C) : emL.toC [s, A, E, X, H, H2] =
    (s + -ofR (R.ofQ 1)) * (A + -(ofR (R.ofQ (invSucc 1)) * (A + -(A * E)))
        + -((s * ofR (R.ofQ (invSucc 11))) * (A * H + -((A * E) * H2))))
      + -((A * X + -((A * E) * (X + ofR (R.ofQ 1)))) * ofR (R.ofQ 1)) := rfl

theorem emR_eq (s A E X H H2 : C) : emR.toC [s, A, E, X, H, H2] =
    A * (X * emFrG s E ((X + ofR (R.ofQ 1)) * H) (X * H2))
        + ((X * H + -ofR (R.ofQ 1)) * CE.toC [s, A, E, X, H, H2] P1e
          + ((X + ofR (R.ofQ 1)) * H2 + -ofR (R.ofQ 1)) * CE.toC [s, A, E, X, H, H2] P2e) := rfl
theorem alg_em2 (s A E X H H2 : C) (hX : R.Eqv X.im (R.ofQ 0)) (hH : R.Eqv H.im (R.ofQ 0)) (hH2 : R.Eqv H2.im (R.ofQ 0)) :
    Eqv ((s + -ofR (R.ofQ 1)) * (A + -(ofR (R.ofQ (invSucc 1)) * (A + -(A * E)))
        + -((s * ofR (R.ofQ (invSucc 11))) * (A * H + -((A * E) * H2))))
      + -((A * X + -((A * E) * (X + ofR (R.ofQ 1)))) * ofR (R.ofQ 1)))
      (A * (X * emFrG s E ((X + ofR (R.ofQ 1)) * H) (X * H2))
        + ((X * H + -ofR (R.ofQ 1)) * CE.toC [s, A, E, X, H, H2] P1e
          + ((X + ofR (R.ofQ 1)) * H2 + -ofR (R.ofQ 1)) * CE.toC [s, A, E, X, H, H2] P2e)) := by
  have h := alg_em2c s A E X H H2 hX hH hH2
  rw [emL_eq, emR_eq] at h
  exact h

/-! ### Rational constants -/

theorem ofQ_mulC {a b c : Q} (h : Q.Eqv (a * b) c) : Eqv (ofR (R.ofQ a) * ofR (R.ofQ b)) (ofR (R.ofQ c)) :=
  eqv_trans (ofR_mul _ _) (ofR_respects (R.eqv_trans (RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b))
    fun _ => Q.eqv_refl' _) (R.ofQ_eqv h)))

theorem ofQ_addC {a b c : Q} (h : Q.Eqv (a + b) c) : Eqv (ofR (R.ofQ a) + ofR (R.ofQ b)) (ofR (R.ofQ c)) :=
  ⟨R.eqv_trans (RE.eqv [] (e1 := .add (.const a) (.const b)) (e2 := .const (a + b)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv h),
   RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (0 + 0) 0 by decide⟩

theorem sub_self_one : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) zero :=
  CE.eqv [] (e1 := .add (.ofQ 1) (.neg (.ofQ 1))) (e2 := .ofQ 0) (fun _ => by cpart) (fun _ => by cpart)

def zz2L : CE := .add (.add (.var 0) (.mul (.add (.mul (.var 1) (.var 2)) (.neg (.ofQ 1))) (.var 3)))
  (.mul (.add (.mul (.var 4) (.var 5)) (.neg (.ofQ 1))) (.var 6))

theorem kill2 (Z0 XH P1 P2 YH2 : C) (h1 : Eqv XH (ofR (R.ofQ 1))) (h2 : Eqv YH2 (ofR (R.ofQ 1))) :
    Eqv (Z0 + ((XH + -ofR (R.ofQ 1)) * P1 + (YH2 + -ofR (R.ofQ 1)) * P2)) Z0 := by
  have e : Eqv (Z0 + ((XH + -ofR (R.ofQ 1)) * P1 + (YH2 + -ofR (R.ofQ 1)) * P2))
      (Z0 + ((ofR (R.ofQ 1) + -ofR (R.ofQ 1)) * P1 + (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) * P2)) :=
    add_respects (eqv_refl _) (add_respects (mul_respects (add_respects h1 (eqv_refl _)) (eqv_refl _))
      (mul_respects (add_respects h2 (eqv_refl _)) (eqv_refl _)))
  refine eqv_trans e ?_
  have k : Eqv ((CE.add (.var 0) (.add (.mul (.add (.ofQ 1) (.neg (.ofQ 1))) (.var 1))
      (.mul (.add (.ofQ 1) (.neg (.ofQ 1))) (.var 2)))).toC [Z0, P1, P2]) ((CE.var 0).toC [Z0, P1, P2]) :=
    CE.eqvQ [Z0, P1, P2] (by decide +kernel) (by decide +kernel)
  exact k

theorem emFrG_respects (s E : C) {r r' ri ri' : C} (hr : Eqv r r') (hi : Eqv ri ri') :
    Eqv (emFrG s E r ri) (emFrG s E r' ri') :=
  add_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) hr))
    (mul_respects (eqv_refl _) (mul_respects hr hr))) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hr)))
    (eqv_refl _)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hi))

/-- **The identity of the Euler–Maclaurin term**: `(s − 1) e_n(s) = (n+1)^{−s} (n+1) F(s, L)`. -/
theorem emterm_id (s : C) (a : CApart (s + -one)) (n : Nat) :
    Eqv ((s + -one) * emterm s a n) (zt s n * (ofR (R.ofQ (qn (n + 1))) * emFr s (chiL s (gapL n)) n)) := by
  have hY : Eqv (ofR (R.ofQ (qn (n + 1))) + ofR (R.ofQ 1)) (ofR (R.ofQ (qn (n + 1 + 1)))) := ofQ_addC (by pring)
  have zA := zt_succ s n
  have zS1 : Eqv (zt (s + -one) (n + 1)) ((zt s n * chiL s (gapL n)) * (ofR (R.ofQ (qn (n + 1))) + ofR (R.ofQ 1))) :=
    eqv_trans (zt_sub1 s (n + 1)) (mul_respects zA (eqv_symm hY))
  have zP1 : Eqv (zt (s + one) (n + 1)) ((zt s n * chiL s (gapL n)) * ofR (R.ofQ (invSucc (n + 1)))) :=
    eqv_trans (zt_add1 s (n + 1)) (mul_respects zA (eqv_refl _))
  have hM := add_respects (add_respects (add_respects (eqv_refl (zt s n))
    (neg_respects (mul_respects (add_respects (zt_sub1 s n) (neg_respects zS1)) (eqv_refl (inv (s + -one) a)))))
    (neg_respects (mul_respects (eqv_refl (ofR (R.ofQ (invSucc 1)))) (add_respects (eqv_refl (zt s n)) (neg_respects zA)))))
    (neg_respects (mul_respects (eqv_refl (s * ofR (R.ofQ (invSucc 11)))) (add_respects (zt_add1 s n) (neg_respects zP1))))
  have hXH : Eqv (ofR (R.ofQ (qn (n + 1))) * ofR (R.ofQ (invSucc n))) (ofR (R.ofQ 1)) := ofQ_mulC (by pring)
  have hYH2 : Eqv ((ofR (R.ofQ (qn (n + 1))) + ofR (R.ofQ 1)) * ofR (R.ofQ (invSucc (n + 1)))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects hY (eqv_refl _)) (ofQ_mulC (by pring))
  have hr : Eqv ((ofR (R.ofQ (qn (n + 1))) + ofR (R.ofQ 1)) * ofR (R.ofQ (invSucc n))) (ofR (R.ofQ (rQ n))) :=
    eqv_trans (mul_respects hY (eqv_refl _)) (ofQ_mulC (by unfold rQ; pring))
  have hri : Eqv (ofR (R.ofQ (qn (n + 1))) * ofR (R.ofQ (invSucc (n + 1)))) (ofR (R.ofQ (riQ n))) :=
    ofQ_mulC (Q.eqv_refl' _)
  refine eqv_trans (mul_respects (eqv_refl _) hM) ?_
  refine eqv_trans (alg_em1 _ _ _ _ _ _) ?_
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (mul_inv _ a)))) ?_
  refine eqv_trans (alg_em2 s _ _ _ _ _ (R.eqv_refl _) (R.eqv_refl _) (R.eqv_refl _)) ?_
  refine eqv_trans (kill2 _ _ _ _ _ hXH hYH2) ?_
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (emFrG_respects s _ hr hri))

/-! ### `F` as exponentials -/

theorem cexp_respects {z w : C} (h : Eqv z w) : Eqv (cexp z) (cexp w) :=
  mul_respects (ofR_respects (R.exp_respects h.1)) (rot_respects h.2)

/-- **`e^{z+w} = e^z e^w`.** -/
theorem cexp_add (z w : C) : Eqv (cexp (z + w)) (cexp z * cexp w) :=
  eqv_trans (mul_respects (ofR_respects (R.exp_add _ _)) (C.rot_add _ _))
    (eqv_trans (mul_respects (eqv_symm (ofR_mul _ _)) (eqv_refl _)) (alg_four _ _ _ _))

/-- `e^{x}` for a real `x`. -/
theorem cexp_ofR (x : R) : Eqv (cexp (ofR x)) (ofR (R.exp x)) :=
  eqv_trans (mul_respects (eqv_refl _) rot_zero) (mul_one' _)

theorem mul_ofR_parts (b : C) (L : R) : Eqv (b * ofR L) ⟨b.re * L, b.im * L⟩ :=
  ⟨RE.eqv [b.re, b.im, L] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * 0)) (v 0 * v 2); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring,
   RE.eqv [b.re, b.im, L] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.var 2)) fun v => by
        show Q.Eqv (v 0 * 0 + v 1 * v 2) (v 1 * v 2); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring⟩

/-- `e^{−sL} = (n+1)^{−s}`-type character: `cexp(−s · L) = chiL s L`. -/
theorem cexp_negs (s : C) (L : R) : Eqv (cexp ((-s) * ofR L)) (chiL s L) :=
  cexp_respects (w := ⟨-(s.re * L), -(s.im * L)⟩) (eqv_trans (mul_ofR_parts _ _)
    ⟨RE.eqv [s.re, L] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (-v 0 * v 1) (-(v 0 * v 1)); generalize v 0 = a; generalize v 1 = b; pring,
     RE.eqv [s.im, L] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (-v 0 * v 1) (-(v 0 * v 1)); generalize v 0 = a; generalize v 1 = b; pring⟩)

theorem cexp_real (c : Q) (L : R) : Eqv (cexp (ofR (R.ofQ c) * ofR L)) (ofR (R.exp (R.ofQ c * L))) :=
  eqv_trans (cexp_respects (ofR_mul _ _)) (cexp_ofR _)

/-- `e^{−L} = (n+1)/(n+2)`. -/
theorem exp_neg_gapL (n : Nat) : R.Eqv (R.exp (-gapL n)) (R.ofQ (riQ n)) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnatP (n + 1), R.lnatP n] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 1) (.neg (.var 0))) fun v => by
      show Q.Eqv (-(v 0 + -v 1)) (v 1 + -v 0); generalize v 0 = a; generalize v 1 = b; pring)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnatP n) (R.exp_neg_lnatP (n + 1))) ?_)
  exact RE.eqv [] (e1 := .mul (.const (qn (n + 1))) (.const (invSucc (n + 1)))) (e2 := .const (riQ n)) fun _ => Q.eqv_refl' _

/-- The exponents `βᵢ`. -/
def bt1 : C := one
def bt2 : C := ofR (R.ofQ 2)
def bt3 (s : C) : C := one + -s
def bt4 (s : C) : C := -s
def bt5 (s : C) : C := -(s + one)

/-- `F = c₀ + Σᵢ cᵢ e^{βᵢ L}`. -/
def emFx (s : C) (L : R) : C :=
  ec0 s + ec1 s * cexp (bt1 * ofR L) + ec2 s * cexp (bt2 * ofR L) + ec3 s * cexp (bt3 s * ofR L)
    + ec4 s * cexp (bt4 s * ofR L) + ec5 s * cexp (bt5 s * ofR L)

theorem two_L (L : R) : Eqv (bt2 * ofR L) (bt1 * ofR L + bt1 * ofR L) :=
  ⟨RE.eqv [L] (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) fun v => by
        show Q.Eqv (2 * v 0 + -(0 * 0)) (1 * v 0 + -(0 * 0) + (1 * v 0 + -(0 * 0))); generalize v 0 = a; pring,
   RE.eqv [L] (e1 := .add (.mul (.const 2) (.const 0)) (.mul (.const 0) (.var 0)))
      (e2 := .add (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0)))) fun v => by
        show Q.Eqv (2 * 0 + 0 * v 0) (1 * 0 + 0 * v 0 + (1 * 0 + 0 * v 0)); generalize v 0 = a; pring⟩

theorem b3_L (s : C) (L : R) : Eqv (bt3 s * ofR L) (bt1 * ofR L + bt4 s * ofR L) :=
  CE.eqvQR [s, ofR L] [1] (fun i h => by
      have : i = 1 := by unfold QP.memb at h; cases h1 : Nat.beq 1 i with
        | true => exact (Nat.eq_of_beq_eq_true h1).symm
        | false => rw [h1] at h; exact Bool.noConfusion h
      subst this; exact R.eqv_refl _)
    (e1 := .mul (.add (.ofQ 1) (.neg (.var 0))) (.var 1)) (e2 := .add (.mul (.ofQ 1) (.var 1)) (.mul (.neg (.var 0)) (.var 1)))
    (by decide +kernel) (by decide +kernel)

theorem b5_L (s : C) (L : R) : Eqv (bt5 s * ofR L) (bt4 s * ofR L + (-bt1) * ofR L) :=
  CE.eqvQR [s, ofR L] [1] (fun i h => by
      have : i = 1 := by unfold QP.memb at h; cases h1 : Nat.beq 1 i with
        | true => exact (Nat.eq_of_beq_eq_true h1).symm
        | false => rw [h1] at h; exact Bool.noConfusion h
      subst this; exact R.eqv_refl _)
    (e1 := .mul (.neg (.add (.var 0) (.ofQ 1))) (.var 1)) (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.ofQ 1)) (.var 1)))
    (by decide +kernel) (by decide +kernel)

/-- **`F` as exponentials**: `F(s, L) = c₀ + Σᵢ cᵢ e^{βᵢ L}` at `L = log((n+2)/(n+1))`. -/
theorem emFr_cexp (s : C) (n : Nat) : Eqv (emFr s (chiL s (gapL n)) n) (emFx s (gapL n)) := by
  have h1 : Eqv (cexp (bt1 * ofR (gapL n))) (ofR (R.ofQ (rQ n))) :=
    eqv_trans (cexp_respects (ofR_mul _ _)) (eqv_trans (cexp_ofR _) (ofR_respects (R.eqv_trans (R.exp_respects
      (RE.eqv [gapL n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0); generalize v 0 = a; pring)) (exp_gapL n))))
  have h4 : Eqv (cexp (bt4 s * ofR (gapL n))) (chiL s (gapL n)) := cexp_negs s _
  have h2 : Eqv (cexp (bt2 * ofR (gapL n))) (ofR (R.ofQ (rQ n)) * ofR (R.ofQ (rQ n))) :=
    eqv_trans (cexp_respects (two_L _)) (eqv_trans (cexp_add _ _) (mul_respects h1 h1))
  have h3 : Eqv (cexp (bt3 s * ofR (gapL n))) (chiL s (gapL n) * ofR (R.ofQ (rQ n))) :=
    eqv_trans (cexp_respects (b3_L _ _)) (eqv_trans (cexp_add _ _) (eqv_trans (mul_respects h1 h4) (mul_comm _ _)))
  have hm : Eqv (cexp ((-bt1) * ofR (gapL n))) (ofR (R.ofQ (riQ n))) :=
    eqv_trans (cexp_respects (eqv_trans (mul_ofR_parts _ _) (eqv_symm (mul_ofR_parts (ofR (-R.ofQ 1)) _))))
      (eqv_trans (cexp_respects (ofR_mul _ _)) (eqv_trans (cexp_ofR _) (ofR_respects (R.eqv_trans (R.exp_respects
        (RE.eqv [gapL n] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0)) fun v => by
          show Q.Eqv (-1 * v 0) (-v 0); generalize v 0 = a; pring)) (exp_neg_gapL n)))))
  have h5 : Eqv (cexp (bt5 s * ofR (gapL n))) (chiL s (gapL n) * ofR (R.ofQ (riQ n))) :=
    eqv_trans (cexp_respects (b5_L _ _)) (eqv_trans (cexp_add _ _) (mul_respects h4 hm))
  exact eqv_symm (add_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) h1)) (mul_respects (eqv_refl _) h2)) (mul_respects (eqv_refl _) h3))
    (mul_respects (eqv_refl _) h4)) (mul_respects (eqv_refl _) h5))

/-! ### The Taylor sum and its coefficients -/

def powC (b : C) : Nat → C
  | 0 => one
  | k + 1 => powC b k * b

/-- **`S_k = Σᵢ cᵢ βᵢᵏ`.** -/
def emS (s : C) (k : Nat) : C :=
  ec1 s * powC bt1 k + ec2 s * powC bt2 k + ec3 s * powC (bt3 s) k + ec4 s * powC (bt4 s) k + ec5 s * powC (bt5 s) k

/-- `Σ_{k ≤ K} βᵏ uᵏ/k!`. -/
def ssum (b u : C) : Nat → C
  | 0 => powC b 0 * tc u 0
  | K + 1 => ssum b u K + powC b (K + 1) * tc u (K + 1)

def tcmL : CE := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.var 4)
def tcmR : CE := .mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 1) (.var 3)) (.var 4))

theorem tc_mul (b u : C) : ∀ k, Eqv (tc (b * u) k) (powC b k * tc u k)
  | 0 => eqv_symm one_mul_one
  | k + 1 => by
    refine eqv_trans (mul_respects (mul_respects (tc_mul b u k) (eqv_refl _)) (eqv_refl _)) ?_
    have h : Eqv (tcmL.toC [powC b k, tc u k, b, u, ofR (R.ofQ (invSucc k))])
        (tcmR.toC [powC b k, tc u k, b, u, ofR (R.ofQ (invSucc k))]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact h

/-- **`g_K(β u) = Σ_{k ≤ K} βᵏ uᵏ/k!`.** -/
theorem gsum_mul (b u : C) : ∀ K, Eqv (gsum (b * u) K) (ssum b u K)
  | 0 => tc_mul b u 0
  | K + 1 => add_respects (gsum_mul b u K) (tc_mul b u (K + 1))

/-- `Σ_{k ≤ K} S_k uᵏ/k!`. -/
def Tsum (s u : C) : Nat → C
  | 0 => emS s 0 * tc u 0
  | K + 1 => Tsum s u K + emS s (K + 1) * tc u (K + 1)

def sw0L : CE := .add (.add (.add (.add (.mul (.var 0) (.mul (.var 5) (.var 10))) (.mul (.var 1) (.mul (.var 6) (.var 10))))
  (.mul (.var 2) (.mul (.var 7) (.var 10)))) (.mul (.var 3) (.mul (.var 8) (.var 10)))) (.mul (.var 4) (.mul (.var 9) (.var 10)))
def sw0R : CE := .mul (.add (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7)))
  (.mul (.var 3) (.var 8))) (.mul (.var 4) (.var 9))) (.var 10)
/-- vars: c₁…c₅ (0–4), Σ₁…Σ₅ (5–9), p₁…p₅ (10–14), t (15), T (16) with T = Σ cᵢΣᵢ. -/
def sw1L : CE := .add (.add (.add (.add (.mul (.var 0) (.add (.var 5) (.mul (.var 10) (.var 15))))
  (.mul (.var 1) (.add (.var 6) (.mul (.var 11) (.var 15))))) (.mul (.var 2) (.add (.var 7) (.mul (.var 12) (.var 15)))))
  (.mul (.var 3) (.add (.var 8) (.mul (.var 13) (.var 15))))) (.mul (.var 4) (.add (.var 9) (.mul (.var 14) (.var 15))))
def sw1R : CE := .add (.add (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7)))
  (.mul (.var 3) (.var 8))) (.mul (.var 4) (.var 9)))
  (.mul (.add (.add (.add (.add (.mul (.var 0) (.var 10)) (.mul (.var 1) (.var 11))) (.mul (.var 2) (.var 12)))
    (.mul (.var 3) (.var 13))) (.mul (.var 4) (.var 14))) (.var 15))

/-- **The swap**: `Σᵢ cᵢ Σ_{k ≤ K} βᵢᵏ uᵏ/k! = Σ_{k ≤ K} S_k uᵏ/k!`. -/
theorem taylor_swap (s u : C) : ∀ K, Eqv (ec1 s * ssum bt1 u K + ec2 s * ssum bt2 u K + ec3 s * ssum (bt3 s) u K
    + ec4 s * ssum (bt4 s) u K + ec5 s * ssum (bt5 s) u K) (Tsum s u K)
  | 0 => by
    have h : Eqv (sw0L.toC [ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, powC bt1 0, powC bt2 0, powC (bt3 s) 0, powC (bt4 s) 0,
        powC (bt5 s) 0, tc u 0]) (sw0R.toC [ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, powC bt1 0, powC bt2 0, powC (bt3 s) 0,
        powC (bt4 s) 0, powC (bt5 s) 0, tc u 0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact h
  | K + 1 => by
    have h : Eqv (sw1L.toC [ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, ssum bt1 u K, ssum bt2 u K, ssum (bt3 s) u K,
        ssum (bt4 s) u K, ssum (bt5 s) u K, powC bt1 (K + 1), powC bt2 (K + 1), powC (bt3 s) (K + 1), powC (bt4 s) (K + 1),
        powC (bt5 s) (K + 1), tc u (K + 1)]) (sw1R.toC [ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, ssum bt1 u K, ssum bt2 u K,
        ssum (bt3 s) u K, ssum (bt4 s) u K, ssum (bt5 s) u K, powC bt1 (K + 1), powC bt2 (K + 1), powC (bt3 s) (K + 1),
        powC (bt4 s) (K + 1), powC (bt5 s) (K + 1), tc u (K + 1)]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact eqv_trans h (add_respects (taylor_swap s u K) (eqv_refl _))

/-! ### The first five coefficients -/

def emSE0 : CE := (.add (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.ofQ 1)) (.mul (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1))) (.mul (.add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1)) (.ofQ 1))) (.mul (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1)))) (.neg (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))))) (.ofQ 1))) (.mul (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.ofQ 1)))
def emSE1 : CE := (.add (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.mul (.ofQ 1) (.ofQ 1))) (.mul (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.mul (.ofQ 1) (.ofQ 2)))) (.mul (.add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1)) (.mul (.ofQ 1) (.add (.ofQ 1) (.neg (.var 0)))))) (.mul (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1)))) (.neg (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))))) (.mul (.ofQ 1) (.neg (.var 0))))) (.mul (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.ofQ 1) (.neg (.add (.var 0) (.ofQ 1))))))
def emSE2 : CE := (.add (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.mul (.mul (.ofQ 1) (.ofQ 1)) (.ofQ 1))) (.mul (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.mul (.mul (.ofQ 1) (.ofQ 2)) (.ofQ 2)))) (.mul (.add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1)) (.mul (.mul (.ofQ 1) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))))) (.mul (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1)))) (.neg (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))))) (.mul (.mul (.ofQ 1) (.neg (.var 0))) (.neg (.var 0))))) (.mul (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.ofQ 1) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1))))))
def emSE3 : CE := (.add (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.mul (.mul (.mul (.ofQ 1) (.ofQ 1)) (.ofQ 1)) (.ofQ 1))) (.mul (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.mul (.mul (.mul (.ofQ 1) (.ofQ 2)) (.ofQ 2)) (.ofQ 2)))) (.mul (.add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1)) (.mul (.mul (.mul (.ofQ 1) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))))) (.mul (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1)))) (.neg (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))))) (.mul (.mul (.mul (.ofQ 1) (.neg (.var 0))) (.neg (.var 0))) (.neg (.var 0))))) (.mul (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.mul (.ofQ 1) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1))))))
def emSE4 : CE := (.add (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.mul (.mul (.mul (.mul (.ofQ 1) (.ofQ 1)) (.ofQ 1)) (.ofQ 1)) (.ofQ 1))) (.mul (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.mul (.mul (.mul (.mul (.ofQ 1) (.ofQ 2)) (.ofQ 2)) (.ofQ 2)) (.ofQ 2)))) (.mul (.add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))) (.ofQ 1)) (.mul (.mul (.mul (.mul (.ofQ 1) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))) (.add (.ofQ 1) (.neg (.var 0)))))) (.mul (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1)))) (.neg (.add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11)))))) (.mul (.mul (.mul (.mul (.ofQ 1) (.neg (.var 0))) (.neg (.var 0))) (.neg (.var 0))) (.neg (.var 0))))) (.mul (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))) (.mul (.mul (.mul (.mul (.ofQ 1) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.var 0) (.ofQ 1))))))
def negc0E : CE := .neg (.add (.add (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))))
  (.neg (.mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))))) (.neg (.ofQ 1)))

/-- **`S₀ = −c₀`.** -/
theorem emS0 (s : C) : Eqv (emS s 0) (-ec0 s) := by
  have h : Eqv (emSE0.toC [s]) (negc0E.toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem emS1 (s : C) : Eqv (emS s 1) zero := by
  have h : Eqv (emSE1.toC [s]) ((CE.ofQ 0).toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem emS2 (s : C) : Eqv (emS s 2) zero := by
  have h : Eqv (emSE2.toC [s]) ((CE.ofQ 0).toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem emS3 (s : C) : Eqv (emS s 3) zero := by
  have h : Eqv (emSE3.toC [s]) ((CE.ofQ 0).toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem emS4 (s : C) : Eqv (emS s 4) zero := by
  have h : Eqv (emSE4.toC [s]) ((CE.ofQ 0).toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-! ### The split of `F` -/

/-- `Σ_{5 ≤ k < J + 5} S_k uᵏ/k!`. -/
def T5 (s u : C) : Nat → C
  | 0 => zero
  | J + 1 => T5 s u J + emS s (J + 5) * tc u (J + 5)

/-- vars: c₀ (0), t₀…t₄ (1–5); the first five terms cancel `c₀`. -/
def ts0L : CE := .add (.var 0) (.add (.add (.add (.add (.mul (.neg (.var 0)) (.ofQ 1)) (.mul (.ofQ 0) (.var 2)))
  (.mul (.ofQ 0) (.var 3))) (.mul (.ofQ 0) (.var 4))) (.mul (.ofQ 0) (.var 5)))

theorem tsum_split (s u : C) : ∀ J, Eqv (ec0 s + Tsum s u (J + 4)) (T5 s u J)
  | 0 => by
    have e : Eqv (ec0 s + Tsum s u 4) (ec0 s + (((((-ec0 s) * tc u 0 + zero * tc u 1) + zero * tc u 2) + zero * tc u 3)
        + zero * tc u 4)) :=
      add_respects (eqv_refl _) (add_respects (add_respects (add_respects (add_respects
        (mul_respects (emS0 s) (eqv_refl _)) (mul_respects (emS1 s) (eqv_refl _))) (mul_respects (emS2 s) (eqv_refl _)))
        (mul_respects (emS3 s) (eqv_refl _))) (mul_respects (emS4 s) (eqv_refl _)))
    have h : Eqv (ts0L.toC [ec0 s, one, tc u 1, tc u 2, tc u 3, tc u 4]) ((CE.ofQ 0).toC [ec0 s, one, tc u 1, tc u 2, tc u 3, tc u 4]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact eqv_trans e h
  | J + 1 => eqv_trans (eqv_symm (add_assoc _ _ _)) (add_respects (tsum_split s u J) (eqv_refl _))

/-- vars: c₀…c₅ (0–5), e₁…e₅ (6–10), g₁…g₅ (11–15). -/
def fxL : CE := .add (.add (.add (.add (.add (.var 0) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 8)))
  (.mul (.var 4) (.var 9))) (.mul (.var 5) (.var 10))
def fxR : CE := .add (.add (.var 0) (.add (.add (.add (.add (.mul (.var 1) (.var 11)) (.mul (.var 2) (.var 12))) (.mul (.var 3) (.var 13)))
  (.mul (.var 4) (.var 14))) (.mul (.var 5) (.var 15))))
  (.add (.add (.add (.add (.mul (.var 1) (.add (.var 6) (.neg (.var 11)))) (.mul (.var 2) (.add (.var 7) (.neg (.var 12)))))
    (.mul (.var 3) (.add (.var 8) (.neg (.var 13))))) (.mul (.var 4) (.add (.var 9) (.neg (.var 14)))))
    (.mul (.var 5) (.add (.var 10) (.neg (.var 15)))))

/-- The five Taylor remainders `Σᵢ cᵢ (e^{βᵢ L} − g_K(βᵢ L))`. -/
def emRem (s : C) (L : R) (K : Nat) : C :=
  ec1 s * (cexp (bt1 * ofR L) + -gsum (bt1 * ofR L) K) + ec2 s * (cexp (bt2 * ofR L) + -gsum (bt2 * ofR L) K)
    + ec3 s * (cexp (bt3 s * ofR L) + -gsum (bt3 s * ofR L) K) + ec4 s * (cexp (bt4 s * ofR L) + -gsum (bt4 s * ofR L) K)
    + ec5 s * (cexp (bt5 s * ofR L) + -gsum (bt5 s * ofR L) K)

/-- **The split of `F`**: `F(s, L) = Σ_{5 ≤ k < J+5} S_k Lᵏ/k! + Σᵢ cᵢ (e^{βᵢ L} − g_{J+4}(βᵢ L))`. -/
theorem emFx_split (s : C) (L : R) (J : Nat) : Eqv (emFx s L) (T5 s (ofR L) J + emRem s L (J + 4)) := by
  have h : Eqv (fxL.toC [ec0 s, ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, cexp (bt1 * ofR L), cexp (bt2 * ofR L),
      cexp (bt3 s * ofR L), cexp (bt4 s * ofR L), cexp (bt5 s * ofR L), gsum (bt1 * ofR L) (J + 4), gsum (bt2 * ofR L) (J + 4),
      gsum (bt3 s * ofR L) (J + 4), gsum (bt4 s * ofR L) (J + 4), gsum (bt5 s * ofR L) (J + 4)])
    (fxR.toC [ec0 s, ec1 s, ec2 s, ec3 s, ec4 s, ec5 s, cexp (bt1 * ofR L), cexp (bt2 * ofR L),
      cexp (bt3 s * ofR L), cexp (bt4 s * ofR L), cexp (bt5 s * ofR L), gsum (bt1 * ofR L) (J + 4), gsum (bt2 * ofR L) (J + 4),
      gsum (bt3 s * ofR L) (J + 4), gsum (bt4 s * ofR L) (J + 4), gsum (bt5 s * ofR L) (J + 4)]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  refine eqv_trans h (add_respects ?_ (eqv_refl _))
  refine eqv_trans (add_respects (eqv_refl _) ?_) (tsum_split s (ofR L) J)
  refine eqv_trans ?_ (taylor_swap s (ofR L) (J + 4))
  exact add_respects (add_respects (add_respects (add_respects (mul_respects (eqv_refl _) (gsum_mul _ _ _))
    (mul_respects (eqv_refl _) (gsum_mul _ _ _))) (mul_respects (eqv_refl _) (gsum_mul _ _ _)))
    (mul_respects (eqv_refl _) (gsum_mul _ _ _))) (mul_respects (eqv_refl _) (gsum_mul _ _ _))

end C

end TDLean.PureReal
