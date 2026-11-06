/-
  TDLean.PureReal.CEuler -- **H44: finite sums and `(a+1)^{−s} (b+1)^{−s} = ((a+1)(b+1))^{−s}`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxEuler` the RH chain uses; the Euler product itself is not needed there).

  * `log (a+1) + log (b+1) = log ((a+1)(b+1))` (`R.lnat_add`), so **`(a+1)^{−s} (b+1)^{−s} = ((a+1)(b+1))^{−s}`**
    (`C.npowN_mul`).
  * Finite sums `Σ_{m < n} f m` (`C.esum` of the tower): `Σ_{n ≤ N} = Σ_{m < N+1}` (`C.dsum_esum`), splitting
    (`C.esum_add`), congruence (`C.esum_congr`) and constant factors (`C.esum_smul`).

  Guards: `TDLean/Audit/PureRealWave84.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaPole

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `log (a+1) + log (b+1) = log ((a+1)(b+1))`. -/
theorem R.lnat_add (a b : Nat) : R.Eqv (R.lnat a + R.lnat b) (R.lnat (a + b + a * b)) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat a) (R.exp_lnat b))
    (R.eqv_trans (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn (a + 1) * qn (b + 1)) (qn (a + b + a * b + 1)) by pring)))
      (R.eqv_symm (R.exp_lnat _)))))

namespace C

def neg2s_algL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2))))
def neg2s_algR : CE := (.neg (.mul (.var 0) (.add (.var 1) (.var 2))))

theorem neg2s_alg (s A B : C) : Eqv ((-((s * A))) + (-((s * B)))) (-((s * (A + B)))) := by
  have e : Eqv (neg2s_algL.toC [s, A, B]) (neg2s_algR.toC [s, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def r4_algL : CE := (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
def r4_algR : CE := (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))

theorem r4_alg (A B Cc D : C) : Eqv ((A + B) + (Cc + D)) ((A + Cc) + (B + D)) := by
  have e : Eqv (r4_algL.toC [A, B, Cc, D]) (r4_algR.toC [A, B, Cc, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def assoc_addL : CE := (.add (.add (.var 0) (.var 1)) (.var 2))
def assoc_addR : CE := (.add (.var 0) (.add (.var 1) (.var 2)))

theorem assoc_add (E e f : C) : Eqv ((E + e) + f) (E + (e + f)) := by
  have e : Eqv (assoc_addL.toC [E, e, f]) (assoc_addR.toC [E, e, f]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def add_zero'L : CE := (.var 0)
def add_zero'R : CE := (.add (.var 0) (.ofQ 0))

theorem add_zero' (x : C) : Eqv x (x + (ofR (R.ofQ 0))) := by
  have e : Eqv (add_zero'L.toC [x]) (add_zero'R.toC [x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem n1_zero_le' : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ 0) := R.le_of_eqv (n1_zero_eqv (eqv_refl _))

/-- **`(a+1)^{−s} (b+1)^{−s} = ((a+1)(b+1))^{−s}`.** -/
theorem npowN_mul (s : C) (a b : Nat) : Eqv (npowN s a * npowN s b) (npowN s (a + b + a * b)) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_trans (neg2s_alg _ _ _) (neg_respects
    (mul_respects (eqv_refl s) (eqv_trans (eqv_symm (ofR_add _ _)) (ofR_respects (R.lnat_add a b)))))))

theorem dsum_esum (f : Nat → C) : ∀ N, Eqv (dsum f N) (esum f (N + 1))
  | 0 => eqv_symm (zero_add' _)
  | N + 1 => add_respects (dsum_esum f N) (eqv_refl _)

theorem esum_add (f : Nat → C) (a : Nat) : ∀ b, Eqv (esum f (a + b)) (esum f a + esum (fun t => f (a + t)) b)
  | 0 => add_zero' _
  | b + 1 => eqv_trans (add_respects (esum_add f a b) (eqv_refl _)) (assoc_add _ _ _)

theorem esum_congr {f g : Nat → C} {n : Nat} (h : ∀ t, t < n → Eqv (f t) (g t)) : ∀ b, b ≤ n → Eqv (esum f b) (esum g b)
  | 0, _ => eqv_refl _
  | b + 1, hb => add_respects (esum_congr h b (Nat.le_of_succ_le hb)) (h b hb)

theorem esum_smul (c : C) (f : Nat → C) : ∀ N, Eqv (esum (fun n => c * f n) N) (c * esum f N)
  | 0 => eqv_symm (mul_zero_eqv c)
  | N + 1 => eqv_trans (add_respects (esum_smul c f N) (eqv_refl _)) (eqv_symm (dist_alg _ _ _))

end C

end TDLean.PureReal
