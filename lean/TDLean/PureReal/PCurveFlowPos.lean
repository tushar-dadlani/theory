/-
  TDLean.PureReal.PCurveFlowPos -- **H500: the Weil flow of an elliptic curve over `F_p` is positive exactly when
  `a² ≤ 4p`, and it is positive for every curve by Hasse's theorem, with no axioms at all** (a positive control for
  move 17; this is RH for curves over finite fields, a theorem; RH for ζ is open).

  With `Q = CurveFlow.fq a p` the curve's lattice Weil pairing (`PCurveFlow`: `Q(d) = ⟨c, c⟩_E` for
  `c_i = p^{i/2} d_i`, Toeplitz entries `t(m) = s_|m| / p^{|m|/2}`, `s` the traces of Frobenius defined by their
  recursion; rationality of `Z(E, T)` is not formalised):
  * **`curve_flow_pos_iff`**: `(∀ d n, 0 ≤ Q(d)) ↔ a² ≤ 4p`, for all integers `a, p`. `⇐` from the identity
    `2Q = (2U + aV)² + (4p − a²)V²` (`curve_flow_sos`); `⇒` from one 2×2 section, both directions constructive;
  * **`curve_flow_neg`**: if `a² > 4p` the vector `d = (−a, 2)` (i.e. `c = (−a, 2/√p)`) has `Q(d) = 2(4p − a²) < 0`
    (`fq_dneg`);
  * **`curve_flow_iff_hasse`**: for `y² = x³ + Ax + B` over `F_p` with the literal point count `Hasse.ptN` and
    trace `a = p + 1 − #E(F_p)` (`CurveFlow.trace`), positivity of the flow ⇔ `Hasse.HasseAt p A B`;
  * **`curve_flow_pos`**: for every odd prime `p` and nonsingular `A, B`, the flow is positive (from `Hasse.hasse`).

  **The comparison** (what forces Weil positivity):
  * *Curves* (here): positivity is Hasse's theorem, i.e. Manin's degree `n² + a n + p` (a degree, so `≥ 0`) being a
    quadratic form; the flow is finite-dimensional: the Toeplitz form is that same binary quadratic form
    `2(U² + aUV + pV²)` evaluated on the reduction of the test polynomial mod `X² − aX + p` (rank 2, `= 2g`).
    Positivity ⇔ RH for the curve, with no limiting process.
  * *Davenport–Heilbronn* (Constructive W1188–W1199, `dh_wflow_neg`): a functional equation like ζ's but no Euler
    product; the analogous pairing is negative on an explicit vector. The functional equation does not force
    positivity.
  * *ζ* (Constructive W1158, `rh_iff_wflow_pos`): positivity of the Weil flow is equivalent to RH, which is open.
    No degree making the form nonnegative for free is known, and the flow is infinite-dimensional.

  Guards: `TDLean/Audit/PureRealWave600.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PCurveFlow

set_option autoImplicit false

namespace TDLean.PureReal

namespace CurveFlow

/-! ## Order facts on the pair integers -/

theorem sq_nonneg (x : Z) : Z.Le 0 (x * x) := by
  cases Z.le_total 0 x with
  | inl h => exact Z.mul_nonneg h h
  | inr h =>
    have h0 : x.p + 0 ≤ 0 + x.n := h
    have hn : Z.Le 0 (-x) := by
      show 0 + x.p ≤ x.n + 0
      rw [Nat.zero_add, Nat.add_zero]
      rw [Nat.zero_add, Nat.add_zero] at h0
      exact h0
    exact Z.le_respects (Z.eqv_refl 0) (by zring) (Z.mul_nonneg hn hn)

theorem sub_nonneg {a b : Z} (h : Z.Le a b) : Z.Le 0 (b - a) := by
  have h0 : a.p + b.n ≤ b.p + a.n := h
  show 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
  have e1 : 0 + (b.n + a.p) = a.p + b.n := by nring
  have e2 : (b.p + a.n) + 0 = b.p + a.n := by nring
  rw [e1, e2]; exact h0

theorem le_of_sub_nonneg {a b : Z} (h : Z.Le 0 (b - a)) : Z.Le a b := by
  have h0 : 0 + (b.n + a.p) ≤ (b.p + a.n) + 0 := h
  show a.p + b.n ≤ b.p + a.n
  have e1 : 0 + (b.n + a.p) = a.p + b.n := by nring
  have e2 : (b.p + a.n) + 0 = b.p + a.n := by nring
  rw [e1, e2] at h0; exact h0

theorem cancel2 {x : Z} (h : Z.Le 0 (2 * x)) : Z.Le 0 x := by
  have h0 : 0 + (2 * x.n + x.p * 0) ≤ (2 * x.p + 0 * x.n) + 0 := h
  have e1 : 0 + (2 * x.n + x.p * 0) = 2 * x.n := by nring
  have e2 : (2 * x.p + 0 * x.n) + 0 = 2 * x.p := by nring
  rw [e1, e2] at h0
  show 0 + x.n ≤ x.p + 0
  rw [Nat.zero_add, Nat.add_zero]
  exact Nat.le_of_mul_le_mul_left h0 (by decide)

theorem lt_of_le_succ {a b : Z} (h : Z.Le (a + 1) b) : Z.Lt a b := by
  have h0 : (a.p + 1) + b.n ≤ b.p + (a.n + 0) := h
  show a.p + b.n + 1 ≤ b.p + a.n
  have e1 : (a.p + 1) + b.n = a.p + b.n + 1 := by nring
  have e2 : b.p + (a.n + 0) = b.p + a.n := by nring
  rw [e1, e2] at h0; exact h0

theorem le_succ_of_lt {a b : Z} (h : Z.Lt a b) : Z.Le (a + 1) b := by
  have h0 : a.p + b.n + 1 ≤ b.p + a.n := h
  show (a.p + 1) + b.n ≤ b.p + (a.n + 0)
  have e1 : (a.p + 1) + b.n = a.p + b.n + 1 := by nring
  have e2 : b.p + (a.n + 0) = b.p + a.n := by nring
  rw [e1, e2]; exact h0

theorem one_nonneg : Z.Le 0 1 := Nat.le_succ 0

/-! ## Positivity from `a² ≤ 4p` -/

/-- **`a² ≤ 4p` ⇒ the curve's Weil pairing is positive**, via `2Q = (2U + aV)² + (4p − a²)V²`. -/
theorem curve_flow_nonneg (a p : Z) (h : Z.Le (a * a) (4 * p)) (d : Nat → Z) (n : Nat) :
    Z.Le 0 (fq a p d n) := by
  apply cancel2
  have hs := curve_flow_sos a p d n
  have hp : Z.Le 0 (4 * p - a * a) := sub_nonneg h
  have hsum := Z.add_le_add (sq_nonneg (2 * fU a p d n + a * fV a p d n))
    (Z.mul_nonneg hp (sq_nonneg (fV a p d n)))
  exact Z.le_respects (by zring) (Z.eqv_symm hs) hsum

/-! ## The 2×2 section -/

/-- The test vector `d = (−a, 2)` (in the `c`-coordinates `c = (−a, 2/√p)`). -/
def dneg (a : Z) : Nat → Z
  | 0 => -a
  | 1 => 2
  | _ + 2 => 0

/-- `Q(−a, 2) = 2(4p − a²)`. -/
theorem fq_dneg (a p : Z) : Z.Eqv (fq a p (dneg a) 2) (2 * (4 * p - a * a)) := by
  show Z.Eqv ((0 + ((0 + -a * -a * 2) + -a * 2 * a)) + ((0 + 2 * -a * a) + 2 * 2 * (p * 2))) _
  zring

/-- **`a² > 4p` ⇒ an explicit vector of negative pairing**: `Q(−a, 2) < 0`. -/
theorem curve_flow_neg (a p : Z) (h : Z.Lt (4 * p) (a * a)) : Z.Lt (fq a p (dneg a) 2) 0 := by
  apply lt_of_le_succ
  apply le_of_sub_nonneg
  have hY : Z.Le 0 (a * a - (4 * p + 1)) := sub_nonneg (le_succ_of_lt h)
  have h3 := Z.add_le_add (Z.add_le_add hY hY) one_nonneg
  refine Z.le_respects (by zring) ?_ h3
  have e := fq_dneg a p
  refine Z.eqv_trans ?_ (Z.sub_respects (Z.eqv_refl 0) (Z.add_respects (Z.eqv_symm e) (Z.eqv_refl 1)))
  zring

/-- **The curve flow is positive exactly when `a² ≤ 4p`** (for all integers `a`, `p`). -/
theorem curve_flow_pos_iff (a p : Z) :
    (∀ (d : Nat → Z) (n : Nat), Z.Le 0 (fq a p d n)) ↔ Z.Le (a * a) (4 * p) :=
  ⟨fun h => le_of_sub_nonneg (cancel2 (Z.le_respects (Z.eqv_refl 0) (fq_dneg a p) (h (dneg a) 2))),
   fun h d n => curve_flow_nonneg a p h d n⟩

/-! ## Elliptic curves: the literal point count and Hasse -/

/-- **The trace of Frobenius** `a = p + 1 − #E(F_p)` of `y² = x³ + Ax + B`, with the literal count `Hasse.ptN`. -/
def trace (p A B : Nat) : Z := Z.ofNat (p + 1) - Z.ofNat (Hasse.ptN p A B)

theorem sq_dist (x y : Nat) :
    Z.Eqv ((Z.ofNat y - Z.ofNat x) * (Z.ofNat y - Z.ofNat x)) (Z.ofNat (Hasse.dist x y * Hasse.dist x y)) := by
  cases Nat.le_total x y with
  | inl h =>
    obtain ⟨m, hm⟩ := Nat.le.dest h
    subst hm
    rw [Hasse.dist_add_r]
    show Z.Eqv ((Z.ofNat x + Z.ofNat m - Z.ofNat x) * (Z.ofNat x + Z.ofNat m - Z.ofNat x)) _
    exact Z.eqv_trans (by zring) (Z.eqv_symm (Z.ofNat_mul m m))
  | inr h =>
    obtain ⟨m, hm⟩ := Nat.le.dest h
    subst hm
    rw [Hasse.dist_add_l]
    show Z.Eqv ((Z.ofNat y - (Z.ofNat y + Z.ofNat m)) * (Z.ofNat y - (Z.ofNat y + Z.ofNat m))) _
    exact Z.eqv_trans (by zring) (Z.eqv_symm (Z.ofNat_mul m m))

/-- `a² ≤ 4p` on `Z` is Hasse's bound `(#E − p − 1)² ≤ 4p` on `ℕ`. -/
theorem trace_sq_le_iff (p A B : Nat) :
    Z.Le (trace p A B * trace p A B) (4 * Z.ofNat p) ↔ Hasse.HasseAt p A B := by
  have e1 := sq_dist (Hasse.ptN p A B) (p + 1)
  have e2 : Z.Eqv (Z.ofNat (4 * p)) (4 * Z.ofNat p) := Z.ofNat_mul 4 p
  exact ⟨fun h => Z.ofNat_le_iff (Z.le_respects e1 (Z.eqv_symm e2) h),
    fun h => Z.le_respects (Z.eqv_symm e1) e2 (Z.ofNat_le h)⟩

/-- **Positivity of the curve's Weil flow ⇔ Hasse's bound**, for the literal point count (no hypotheses). -/
theorem curve_flow_iff_hasse (p A B : Nat) :
    (∀ (d : Nat → Z) (n : Nat), Z.Le 0 (fq (trace p A B) (Z.ofNat p) d n)) ↔ Hasse.HasseAt p A B :=
  (curve_flow_pos_iff _ _).trans (trace_sq_le_iff p A B)

/-- **The Weil flow of every elliptic curve over `F_p` is positive** (`p` an odd prime, `p ∤ 4A³ + 27B²`): RH for
the curve (Hasse's theorem, `Hasse.hasse`) in Weil-positivity form. RH for ζ is open. -/
theorem curve_flow_pos (p A B : Nat) (hp : Factor.EuclidLoop.IsPrime p) (h2 : p ≠ 2)
    (hD : ¬ p ∣ 4 * A * A * A + 27 * B * B) (d : Nat → Z) (n : Nat) :
    Z.Le 0 (fq (trace p A B) (Z.ofNat p) d n) :=
  (curve_flow_iff_hasse p A B).2 (Hasse.hasse p A B hp h2 hD) d n

end CurveFlow

end TDLean.PureReal
