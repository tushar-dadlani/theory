/-
  TDLean.Constructive.CxMonoSignR -- **a lower bound for a derivative from forward difference quotients**
  (real-variable tools).

  For a function `N` with derivative `N′` in the sense of `R.HasDerivOnR` (a uniform modulus on `|x| ≤ M`):
  * `R.ms_cancel`: `(1/(n+1))·A ≤ (1/(n+1))·B` gives `A ≤ B`.
  * **`R.ms_deriv_ge`**: if `N t + γ·r ≤ N (t + γ)` for every `γ = 1/(n+1)`, then `r ≤ N′ t`. (The difference
    quotient at `γ` is within `1/(k+1)` of `N′ t` once `γ` is below the modulus, so `r − N′ t ≤ 1/(k+1)` for
    every `k`.)
  * `R.ms_deriv_nonneg`: the case `r = 0`: `N t ≤ N (t + 1/(n+1))` for every `n` gives `0 ≤ N′ t`.
  * `R.ms_exp_lin`: `exp u · P ≤ Q` with `u ≥ 0`, `P ≥ 0` gives `P + u·P ≤ Q` (from `1 + u ≤ exp u`).
  * `R.ms_half`, `R.ms_half_nonneg`, `R.ms_nonpos`: `(c + c)·D·P ≤ 2·B` gives `c·D·P ≤ B`; `0 ≤ 2·B` gives `0 ≤ B`;
    `(2/(K+1))·(1/(m+1))·P ≤ 0` gives `P ≤ 0`.

  These are general statements about real functions; nothing here is about `ζ` or `ξ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiFarMono

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false

/-- `(1/(n+1))·A ≤ (1/(n+1))·B` gives `A ≤ B`. -/
theorem R.ms_cancel {A B : R} (n : Nat) (h : R.Le (R.ofQ (invSucc n) * A) (R.ofQ (invSucc n) * B)) : R.Le A B := by
  have h1 : R.Le (R.ofQ (mq (n + 1)) * (R.ofQ (invSucc n) * A)) (R.ofQ (mq (n + 1)) * (R.ofQ (invSucc n) * B)) :=
    R.mul_le_mul_left' (R.ofQ_le (Q.le_trans (by decide) (one_le_mq_succ' n))) h
  have e : ∀ X : R, R.Eqv (R.ofQ (mq (n + 1)) * (R.ofQ (invSucc n) * X)) X := fun X =>
    RE.eqv [X] (e1 := .mul (.const (mq (n + 1))) (.mul (.const (invSucc n)) (.var 0))) (e2 := .var 0)
      fun v => by qrh2
  exact R.le_of_eqv_of_le (R.eqv_symm (e A)) (R.le_of_le_of_eqv h1 (e B))

/-- **A forward difference quotient bounds the derivative from below**: if `N t + γ·r ≤ N (t + γ)` for every
  `γ = 1/(n+1)`, then `r ≤ N′ t`. -/
theorem R.ms_deriv_ge {N N' : R → R} {M : Nat} {ω : Nat → Nat} (hN : R.HasDerivOnR N N' M ω) (hM : 1 ≤ M)
    {t r : R} (ht : R.Le (R.abs t) (R.ofQ (mq M)))
    (hinc : ∀ n : Nat, R.Le (N t + R.ofQ (invSucc n) * r) (N (t + R.ofQ (invSucc n)))) : R.Le r (N' t) := by
  have key : ∀ k : Nat, R.Le (r + -N' t) (R.ofQ (0 + invSucc k)) := fun k => by
    have hh1 : R.Le (R.abs (R.ofQ (invSucc (ω k)))) (R.ofQ (invSucc (ω k))) :=
      R.abs_ofQ_le (Q.le_of_eqv (abs_invSucc _))
    have hhM : R.Le (R.abs (R.ofQ (invSucc (ω k)))) (R.ofQ (mq M)) :=
      R.le_trans hh1 (R.ofQ_le (Q.le_trans (invSucc_le_one _)
        (Q.le_trans (one_le_mq_succ' 0) (ofInt_le (Int.ofNat_le.mpr hM)))))
    have D := hN k t (R.ofQ (invSucc (ω k))) ht hhM hh1
    have D1 : R.Le (N (t + R.ofQ (invSucc (ω k))) + -N t + -(N' t * R.ofQ (invSucc (ω k))))
        (R.ofQ (invSucc k) * R.ofQ (invSucc (ω k))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans D (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg k)) hh1))
    have I : R.Le (N t + R.ofQ (invSucc (ω k)) * r + -N t + -(N' t * R.ofQ (invSucc (ω k))))
        (N (t + R.ofQ (invSucc (ω k))) + -N t + -(N' t * R.ofQ (invSucc (ω k)))) :=
      R.add_le_add (R.add_le_add (hinc (ω k)) (R.le_refl _)) (R.le_refl _)
    have e1 : R.Eqv (R.ofQ (invSucc (ω k)) * (r + -N' t))
        (N t + R.ofQ (invSucc (ω k)) * r + -N t + -(N' t * R.ofQ (invSucc (ω k)))) :=
      RE.eqv [r, N' t, N t, R.ofQ (invSucc (ω k))]
        (e1 := .mul (.var 3) (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.add (.add (.var 2) (.mul (.var 3) (.var 0))) (.neg (.var 2))) (.neg (.mul (.var 1) (.var 3))))
        fun v => by qring
    have e2 : R.Eqv (R.ofQ (invSucc k) * R.ofQ (invSucc (ω k))) (R.ofQ (invSucc (ω k)) * R.ofQ (0 + invSucc k)) :=
      RE.eqv [R.ofQ (invSucc (ω k))] (e1 := .mul (.const (invSucc k)) (.var 0))
        (e2 := .mul (.var 0) (.const (0 + invSucc k))) fun v => by qringc
    have D2 : R.Le (R.ofQ (invSucc (ω k)) * (r + -N' t)) (R.ofQ (invSucc (ω k)) * R.ofQ (0 + invSucc k)) :=
      R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv (R.le_trans I D1) e2)
    exact R.ms_cancel (ω k) D2
  have h0 : R.Le (r + -N' t) (R.ofQ 0) := R.le_of_le_add_all key
  have h1 : R.Le (r + -N' t + N' t) (R.ofQ 0 + N' t) := R.add_le_add h0 (R.le_refl _)
  exact R.le_of_eqv_of_le (RE.eqv [r, N' t] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by qring)
    (R.le_of_le_of_eqv h1 (RE.eqv [N' t] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc))

/-- **Nondecreasing forward steps give a nonnegative derivative**: `N t ≤ N (t + 1/(n+1))` for every `n` gives
  `0 ≤ N′ t`. -/
theorem R.ms_deriv_nonneg {N N' : R → R} {M : Nat} {ω : Nat → Nat} (hN : R.HasDerivOnR N N' M ω) (hM : 1 ≤ M)
    {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M)))
    (hinc : ∀ n : Nat, R.Le (N t) (N (t + R.ofQ (invSucc n)))) : R.Le (R.ofQ 0) (N' t) :=
  R.ms_deriv_ge hN hM ht fun n => R.le_of_eqv_of_le
    (RE.eqv [N t] (e1 := .add (.var 0) (.mul (.const (invSucc n)) (.const 0))) (e2 := .var 0) fun v => by qringc)
    (hinc n)

/-- `exp u · P ≤ Q` with `u ≥ 0` and `P ≥ 0` gives `P + u·P ≤ Q` (from `1 + u ≤ exp u`). -/
theorem R.ms_exp_lin {u P Q' : R} (hu : R.Le (R.ofQ 0) u) (hP : R.Le (R.ofQ 0) P)
    (h : R.Le (R.exp u * P) Q') : R.Le (P + u * P) Q' := by
  have h1 : R.Le ((R.ofQ 1 + u) * P) (R.exp u * P) := R.mul_le_mul_nonneg (R.one_add_le_exp hu) hP
  exact R.le_of_eqv_of_le (RE.eqv [u, P] (e1 := .add (.var 1) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.add (.const 1) (.var 0)) (.var 1)) fun v => by qringc) (R.le_trans h1 h)

/-- `(c + c)·D·P ≤ 2·B` gives `c·D·P ≤ B`, for a rational `c`. -/
theorem R.ms_half {c : Q} {D P B : R} (h : R.Le (R.ofQ (c + c) * D * P) (R.ofQ (mq 2) * B)) :
    R.Le (R.ofQ c * D * P) B := by
  have h1 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (c + c) * D * P)) (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * B)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h
  exact R.le_of_eqv_of_le (RE.eqv [D, P] (e1 := .mul (.mul (.const c) (.var 0)) (.var 1))
      (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (c + c)) (.var 0)) (.var 1))) fun v => by qrh2)
    (R.le_of_le_of_eqv h1 (RE.eqv [B] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by qrh2))

/-- `0 ≤ 2·B` gives `0 ≤ B`. -/
theorem R.ms_half_nonneg {B : R} (h : R.Le (R.ofQ 0) (R.ofQ (mq 2) * B)) : R.Le (R.ofQ 0) B := by
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ 0) (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * B)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun v => by qrh2)
    (R.le_of_le_of_eqv h1 (RE.eqv [B] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by qrh2))

/-- `(2/(K+1))·(1/(m+1))·P ≤ 0` gives `P ≤ 0`. -/
theorem R.ms_nonpos {K m : Nat} {P : R}
    (h : R.Le (R.ofQ (mq 2 * invSucc K) * R.ofQ (invSucc m) * P) (R.ofQ 0)) : R.Le P (R.ofQ 0) := by
  have h1 : R.Le (R.ofQ (invSucc K) * (R.ofQ (invSucc m) * (R.ofQ (mq 2) * P)))
      (R.ofQ (invSucc K) * (R.ofQ (invSucc m) * (R.ofQ (mq 2) * R.ofQ 0))) :=
    R.le_of_eqv_of_le (RE.eqv [P]
        (e1 := .mul (.const (invSucc K)) (.mul (.const (invSucc m)) (.mul (.const (mq 2)) (.var 0))))
        (e2 := .mul (.mul (.const (mq 2 * invSucc K)) (.const (invSucc m))) (.var 0)) fun v => by qringc)
      (R.le_of_le_of_eqv h (RE.eqv [] (e1 := .const 0)
        (e2 := .mul (.const (invSucc K)) (.mul (.const (invSucc m)) (.mul (.const (mq 2)) (.const 0))))
        fun v => by qringc))
  have h2 : R.Le (R.ofQ (mq 2) * P) (R.ofQ (mq 2) * R.ofQ 0) := R.ms_cancel m (R.ms_cancel K h1)
  have h3 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * P)) (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.ofQ 0)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2
  exact R.le_of_eqv_of_le (RE.eqv [P] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) fun v => by qrh2)
    (R.le_of_le_of_eqv h3 (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.const 0)))
      (e2 := .const 0) fun v => by qrh2))

end TDLean.Constructive
