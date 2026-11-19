/-
  TDLean.PureReal.PHasse -- **H498: Hasse's theorem, the Riemann hypothesis for elliptic curves over prime fields,
  `(#E(F_p) − p − 1)² ≤ 4p`, for every odd prime `p` and every nonsingular `y² = x³ + ax + b`, by Manin's
  elementary proof, with no axioms at all** (move 12).

  The point count is the literal one of `PHasseInst` (`Hasse.ptN p a b = 1 + #{(x, y) : 0 ≤ x, y < p,
  y² ≡ x³ + ax + b (mod p)}`), the conclusion is `Hasse.HasseAt p a b`. Proof: on the twist `f(t)Y² = f(X)` over
  `F_p(t)` the points `P_n = P₁ + nP₀` (written only by their x-coordinates in lowest terms) have heights `d_n` with
  `d_{n+1} + d_{n−1} = 2d_n + 2` (`Manin.step`), `d_0 = p` (`x(P₁) = t^p`), `d_{−1} = N + 1` (`PManinInitDeg`,
  where the count `N` enters), so `d_n = n² + (p − N)n + p ≥ 0` for all `n ∈ ℤ` (`Manin.quad_law` both ways); with
  `m = |N − p|`, `m·n ≤ n² + p` for all `n`, and `Hasse.quad_le_odd` gives `m² ≤ 4p`.
  * **`Hasse.hasse`**: `IsPrime p → p ≠ 2 → ¬ p ∣ 4a³ + 27b² → HasseAt p a b`;
  * **`Hasse.hasse_rh`**: the Riemann hypothesis for the numerator `1 − |a_p|T + pT²` of the zeta function of every
    such curve (`Hasse.RHquad`, `PHasseZeta`): every complex zero has `|T| = p^{−1/2}`. (For `a_p < 0` the zeros of
    `1 − a_pT + pT²` are the negatives of these, with the same modulus.) The rationality of `Z(E, T)` itself is not
    formalised here. This is RH for curves over finite fields; the Riemann hypothesis for ζ remains open.

  Guards: `TDLean/Audit/PureRealWave598.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PManinInitBez
import TDLean.PureReal.PHasseZeta

set_option autoImplicit false

namespace TDLean.PureReal

namespace Hasse

/-! ## Arithmetic -/

theorem add_sub_self (p : Nat) : ∀ m, (p + m) - p = m
  | 0 => Nat.sub_self p
  | m + 1 => by
    show (p + m + 1) - p = m + 1
    match p with
    | 0 => show (0 + m + 1) - 0 = m + 1; rw [Nat.zero_add]; rfl
    | q + 1 =>
      have e : q + 1 + m + 1 = (q + m + 1) + 1 := by nring
      rw [e, CR.succ_sub_succ']
      have := add_sub_self q (m + 1)
      exact this

theorem sub_add_self : ∀ (p m : Nat), p - (p + m) = 0
  | 0, m => by show 0 - (0 + m) = 0; exact Nat.zero_sub _
  | q + 1, m => by
    have e : q + 1 + m = (q + m) + 1 := by nring
    rw [e, CR.succ_sub_succ']; exact sub_add_self q m

theorem dist_succ (a b : Nat) : dist (a + 1) (b + 1) = dist a b := by
  show (a + 1 - (b + 1)) + (b + 1 - (a + 1)) = (a - b) + (b - a)
  rw [CR.succ_sub_succ', CR.succ_sub_succ']

theorem dist_add_l (p m : Nat) : dist (p + m) p = m := by
  show ((p + m) - p) + (p - (p + m)) = m
  rw [add_sub_self, sub_add_self]; rfl

theorem dist_add_r (p m : Nat) : dist p (p + m) = m := by
  show (p - (p + m)) + ((p + m) - p) = m
  rw [add_sub_self, sub_add_self]; exact Nat.zero_add m

theorem arith_fwd {N p m : Nat} (hN : N = p + m) (h : ∀ n, n * (N + 1) ≤ n * n + n + (n + 1) * p) :
    ∀ n, m * n ≤ n * n + p := fun n => by
  have h1 := h n
  have e1 : n * (N + 1) = (n * p + n) + m * n := by rw [hN]; nring
  have e2 : n * n + n + (n + 1) * p = (n * p + n) + (n * n + p) := by nring
  rw [e1, e2] at h1
  exact le_cancel_left h1

theorem arith_bwd {N p m : Nat} (hp : p = N + m) (h : ∀ n, n * p ≤ n * n + n + (n + 1) * (N + 1)) :
    ∀ n, m * n ≤ n * n + p
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h1 := h n
    have e1 : n * p = n * N + n * m := by rw [hp]; nring
    have e2 : n * n + n + (n + 1) * (N + 1) = n * N + (n * n + n + n + N + 1) := by nring
    rw [e1, e2] at h1
    have h2 := Nat.add_le_add_right (le_cancel_left h1) m
    have e3 : m * (n + 1) = n * m + m := by nring
    have e4 : (n + 1) * (n + 1) + p = n * n + n + n + N + 1 + m := by rw [hp]; nring
    rw [e3, e4]; exact h2

/-- **From the quadratic law in both directions to Hasse's bound.** -/
theorem bound_of_laws {N p k : Nat} (hp : p = 2 * (k + 1) + 1)
    (hf : ∀ n, n * (N + 1) ≤ n * n + n + (n + 1) * p) (hb : ∀ n, n * p ≤ n * n + n + (n + 1) * (N + 1)) :
    dist N p * dist N p ≤ 4 * p :=
  match Nat.lt_or_ge N p with
  | Or.inl hl =>
    match Fp.ex_le (Nat.le_of_lt hl) with
    | ⟨m, hm⟩ => by
      rw [hm, dist_add_r]
      exact quad_le_odd (j := k + 1) (hm ▸ hp) (hm ▸ arith_bwd hm hb)
  | Or.inr hg =>
    match Fp.ex_le hg with
    | ⟨m, hm⟩ => by
      rw [hm, dist_add_l]
      exact quad_le_odd (j := k + 1) hp (arith_fwd hm (hm ▸ hf))

/-! ## The theorem -/

theorem hasse_core (j k a b : Nat) (hj : j = k + k + 1) (hp : Factor.EuclidLoop.IsPrime (j + 2))
    (hD : ¬ (j + 2) ∣ 4 * a * a * a + 27 * b * b) : HasseAt (j + 2) a b := by
  have hD' : ¬ (Fp.fpDF j hp).R.eqv (Manin.Dl (Fp.fpDF j hp).R a b) (Fp.fpDF j hp).R.zero := fun h => by
    have h1 := Fp.dvd_of_zero (j + 1) h
    have e : Manin.Dl (Fp.fpDF j hp).R a b = 4 * a * a * a + 27 * b * b := by
      show (Fp.fpCR (j + 1)).nc 4 * (a * (a * a)) + (Fp.fpCR (j + 1)).nc 27 * (b * b) = _
      rw [Fp.nc_eq, Fp.nc_eq]; nring
    rw [e] at h1
    exact hD h1
  have h2 : ¬ (Fp.fpDF j hp).R.eqv ((Fp.fpDF j hp).R.nc 2) (Fp.fpDF j hp).R.zero := InitB.two_ne j k hp hj
  have hcnt := Init.count j k a b hp hj (j + 2)
  have hh0 := InitD.hasH_m1 j k a b hp hj
  have hh1 := InitD.hasH_T j hp
  have hb0 := InitB.bez_m1 j k a b hp hj hD'
  have hb1 := InitB.bez_T j hp
  have hq := InitD.bq0 j k a b hp hj
  have hq' := (CR.polyCR (Fp.fpDF j hp).R).trans (Manin.bq_symm _ _ _ _ _ _ _ _) hq
  have hf := Manin.quad_law (Fp.fpDF j hp) hD' h2 hb0 hb1 hq hh0 hh1
  have hb := Manin.quad_law (Fp.fpDF j hp) hD' h2 hb1 hb0 hq' hh1 hh0
  show dist (countXY (j + 2) a b (j + 2) + 1) (j + 2 + 1) * dist (countXY (j + 2) a b (j + 2) + 1) (j + 2 + 1) ≤
    4 * (j + 2)
  rw [dist_succ, hcnt]
  exact bound_of_laws (k := k) (by rw [hj]; nring) hf hb

theorem odd_of_prime {p : Nat} (hp : Factor.EuclidLoop.IsPrime p) (h2 : p ≠ 2) : ∃ k, p = k + k + 3 := by
  match parity p with
  | Or.inl ⟨m, hm⟩ =>
    match hp.2 2 ⟨m, hm⟩ with
    | Or.inl e => exact absurd e (by decide)
    | Or.inr e => exact absurd e.symm h2
  | Or.inr ⟨m, hm⟩ =>
    match m with
    | 0 => exact absurd (hm ▸ hp.1) (by decide)
    | k + 1 => exact ⟨k, by rw [hm]; nring⟩

/-- **Hasse's theorem** (the Riemann hypothesis for elliptic curves over `F_p`): for every odd prime `p` and every
`a, b` with `p ∤ 4a³ + 27b²`, the curve `y² = x³ + ax + b` has `(#E(F_p) − p − 1)² ≤ 4p`. -/
theorem hasse (p a b : Nat) (hp : Factor.EuclidLoop.IsPrime p) (h2 : p ≠ 2)
    (hD : ¬ p ∣ 4 * a * a * a + 27 * b * b) : HasseAt p a b := by
  obtain ⟨k, hk⟩ := odd_of_prime hp h2
  have e : p = (k + k + 1) + 2 := by rw [hk]
  subst e
  exact hasse_core (k + k + 1) k a b rfl hp hD

/-- **RH for the zeta numerator of every such curve**: every complex zero of `1 − |a_p|T + pT²`,
`a_p = p + 1 − #E(F_p)`, has `p·|T|² = 1`. -/
theorem hasse_rh (p a b : Nat) (hp : Factor.EuclidLoop.IsPrime p) (h2 : p ≠ 2)
    (hD : ¬ p ∣ 4 * a * a * a + 27 * b * b) : RHquad (dist (ptN p a b) (p + 1)) (p - 1) := by
  have h := hasse p a b hp h2 hD
  have e : p - 1 + 1 = p := Euler.my_sac p 1 (Nat.le_trans (Nat.le_succ 1) hp.1)
  refine rh_of_le ?_
  rw [e]; exact h

end Hasse

end TDLean.PureReal
