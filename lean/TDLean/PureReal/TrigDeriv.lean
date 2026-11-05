/-
  TDLean.PureReal.TrigDeriv -- **C3: the derivative of a power series, `cos' = −sin`, `sin' = cos`,
  with no axioms at all.**

  `exp' = exp` (R6) came from the addition law through a Cauchy product. Here a direct estimate,
  for every series with bounded coefficients at once:
  * the term remainder `Dₖ = (a+h)^{k+1}/(k+1)! − a^{k+1}/(k+1)! − h aᵏ/k!` (`dtm`) satisfies
    `D₀ = 0` and **`D_{k+1} = (h² aᵏ/k! + (a+h) Dₖ)/(k+2)`** (`dtm_succ`), so
    `|D_{k+1}| ≤ h² Nᵏ/k!` for `|a|, |a+h| ≤ N` (`abs_dtm_le`);
  * the series remainder is `Σ c(k+1) Dₖ` exactly at finite degree, so
    `|S_c(a+h) − S_c(a) − h S_{c↑}(a)| ≤ h² T_K(N)` (`tys_deriv`), with `c↑ k = c (k+1)` the shifted
    coefficients;
  * **at real points**: `(ser c)' = ser c↑` on `[−M, M]` (`R.ser_hasDerivR`), the readings brought to
    a common degree by the tail bound, as in R6;
  * **`cos' = −sin`, `sin' = cos`** (`R.cos_hasDerivR`, `R.sin_hasDerivR`): the shift of the
    coefficients `iᵏ` is multiplication by `i`.

  Guards: `TDLean/Audit/PureRealWave11.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Trig

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### The term remainder -/

/-- `Dₖ = (a+h)^{k+1}/(k+1)! − a^{k+1}/(k+1)! − h aᵏ/k!`. -/
def dtm (a h : Q) (k : Nat) : Q := tm (a + h) (k + 1) - tm a (k + 1) - h * tm a k

theorem dtm_zero (a h : Q) : Q.Eqv (dtm a h 0) 0 := by
  show Q.Eqv (tm (a + h) (0 + 1) - tm a (0 + 1) - h * tm a 0) 0
  pring

/-- **The recursion of the remainder**: `D_{k+1} = (h² aᵏ/k! + (a+h) Dₖ)/(k+2)`. -/
theorem dtm_succ (a h : Q) (k : Nat) :
    Q.Eqv (dtm a h (k + 1)) ((h * h * tm a k + (a + h) * dtm a h k) * invSucc (k + 1)) := by
  show Q.Eqv (tm (a + h) (k + 1 + 1) - tm a (k + 1 + 1) - h * tm a (k + 1))
    ((h * h * tm a k + (a + h) * (tm (a + h) (k + 1) - tm a (k + 1) - h * tm a k)) * invSucc (k + 1))
  pring

/-- `|(x + y) · i| ≤ (|x| + |y|) · i` for `i = 1/(k+1)`. -/
theorem abs_sum_inv_le (x y : Q) (k : Nat) :
    Q.Le (Q.abs ((x + y) * invSucc k)) ((Q.abs x + Q.abs y) * invSucc k) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_mul _ _)
      (Q.mul_respects (Q.eqv_refl' _) (Q.abs_of_nonneg (Q.invSucc_nonneg k)))))
    (Q.mul_le_mul (Q.abs_nonneg _) (Q.abs_add_le _ _) (Q.invSucc_nonneg k) (Q.le_refl _))

/-- **The remainder is quadratic**: `|D_{k+1}| ≤ h² Nᵏ/k!` for `|a|, |a+h| ≤ N`. -/
theorem abs_dtm_le {a h : Q} {N : Nat} (ha : Q.Le (Q.abs a) (qn N)) (hah : Q.Le (Q.abs (a + h)) (qn N)) :
    ∀ k, Q.Le (Q.abs (dtm a h (k + 1))) ((Q.abs h * Q.abs h) * tm (qn N) k)
  | 0 => by
    have e : Q.Eqv (dtm a h (0 + 1)) (h * h * invSucc 1) := by
      show Q.Eqv (tm (a + h) (0 + 1 + 1) - tm a (0 + 1 + 1) - h * tm a (0 + 1)) (h * h * invSucc 1)
      pring
    have E : Q.Eqv (Q.abs (dtm a h (0 + 1))) (Q.abs h * Q.abs h * invSucc 1) :=
      Q.eqv_trans' (Q.abs_respects e) (Q.eqv_trans' (Q.abs_mul _ _)
        (Q.mul_respects (Q.abs_mul _ _) (Q.abs_of_nonneg (Q.invSucc_nonneg 1))))
    show Q.Le (Q.abs (dtm a h (0 + 1))) ((Q.abs h * Q.abs h) * 1)
    exact Q.le_of_eqv_of_le (Q.eqv_symm' E)
      (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) (Q.le_refl _) (Q.invSucc_nonneg 1)
        (Q.invSucc_le_one 1))
  | k + 1 => by
    have H0 := Q.mul_nonneg (Q.abs_nonneg h) (Q.abs_nonneg h)
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (dtm_succ a h (k + 1))))
      (abs_sum_inv_le (h * h * tm a (k + 1)) ((a + h) * dtm a h (k + 1)) (k + 1 + 1))
    have p1 : Q.Le (Q.abs (h * h * tm a (k + 1))) ((Q.abs h * Q.abs h) * tm (qn N) (k + 1)) :=
      Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_mul _ _) (Q.eqv_refl' _))))
        (Q.mul_le_mul H0 (Q.le_refl _) (Q.abs_nonneg _) (abs_tm_le ha (k + 1)))
    have p2 : Q.Le (Q.abs ((a + h) * dtm a h (k + 1))) (qn N * ((Q.abs h * Q.abs h) * tm (qn N) k)) :=
      Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
        (Q.mul_le_mul (Q.abs_nonneg _) hah (Q.abs_nonneg _) (abs_dtm_le ha hah k))
    have s2 := Q.le_trans s1 (Q.mul_le_mul (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))
      (Q.add_le_add p1 p2) (Q.invSucc_nonneg _) (Q.le_refl _))
    have e3 : Q.Eqv (((Q.abs h * Q.abs h) * tm (qn N) (k + 1) + qn N * ((Q.abs h * Q.abs h) * tm (qn N) k)) *
        invSucc (k + 1 + 1)) (((Q.abs h * Q.abs h) * tm (qn N) (k + 1)) * (qn (k + 1 + 1) * invSucc (k + 1 + 1))) := by
      show Q.Eqv (((Q.abs h * Q.abs h) * (tm (qn N) k * qn N * invSucc k) + qn N * ((Q.abs h * Q.abs h) * tm (qn N) k)) *
        invSucc (k + 1 + 1)) (((Q.abs h * Q.abs h) * (tm (qn N) k * qn N * invSucc k)) * (qn (k + 1 + 1) * invSucc (k + 1 + 1)))
      pring
    have i1 : Q.Le (qn (k + 1 + 1) * invSucc (k + 1 + 1)) 1 :=
      Q.ofNat_mul_invSucc_le (m := 0) (by rw [Nat.zero_add, Nat.mul_one]; exact Nat.le_succ _)
    exact Q.le_trans (Q.le_of_le_of_eqv s2 e3) (Q.le_of_le_of_eqv
      (Q.mul_le_mul (Q.mul_nonneg H0 (tm_nonneg N _)) (Q.le_refl _)
        (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)) i1) (by pring))

/-! ### The series remainder -/

/-- The shifted coefficients `c↑ k = c (k+1)`: the coefficients of the derivative. -/
def shiftC (c : Nat → Q) (k : Nat) : Q := c (k + 1)

theorem shiftC_bd {c : Nat → Q} (hc : CB c) : CB (shiftC c) := fun k => hc (k + 1)

/-- **The series remainder**: `|S_c(a+h) − S_c(a) − h S_{c↑}(a)| ≤ h² T_K(N)` at degrees `K+2`, `K+1`,
for `|a|, |a+h| ≤ N`. -/
theorem tys_deriv {c : Nat → Q} (hc : CB c) {a h : Q} {N : Nat} (ha : Q.Le (Q.abs a) (qn N))
    (hah : Q.Le (Q.abs (a + h)) (qn N)) :
    ∀ K, Q.Le (Q.abs (tys c (a + h) (K + 2) - tys c a (K + 2) - h * tys (shiftC c) a (K + 1)))
      ((Q.abs h * Q.abs h) * tay (qn N) K)
  | 0 => by
    have e : Q.Eqv (tys c (a + h) (0 + 2) - tys c a (0 + 2) - h * tys (shiftC c) a (0 + 1))
        (c 2 * dtm a h (0 + 1)) := by
      show Q.Eqv ((c 0 * 1 + c 1 * (1 * (a + h) * invSucc 0) + c 2 * (1 * (a + h) * invSucc 0 * (a + h) * invSucc 1)) -
          (c 0 * 1 + c 1 * (1 * a * invSucc 0) + c 2 * (1 * a * invSucc 0 * a * invSucc 1)) -
          h * (c 1 * 1 + c 2 * (1 * a * invSucc 0)))
        (c 2 * ((1 * (a + h) * invSucc 0 * (a + h) * invSucc 1) - (1 * a * invSucc 0 * a * invSucc 1) -
          h * (1 * a * invSucc 0)))
      pring
    have b := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (hc 2) (Q.abs_nonneg _) (abs_dtm_le ha hah 0))
        (show Q.Eqv (1 * ((Q.abs h * Q.abs h) * tm (qn N) 0)) ((Q.abs h * Q.abs h) * tay (qn N) 0) by pring))
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e)) b
  | K + 1 => by
    have e : Q.Eqv (tys c (a + h) (K + 1 + 2) - tys c a (K + 1 + 2) - h * tys (shiftC c) a (K + 1 + 1))
        ((tys c (a + h) (K + 2) - tys c a (K + 2) - h * tys (shiftC c) a (K + 1)) + c (K + 2 + 1) * dtm a h (K + 2)) := by
      show Q.Eqv ((tys c (a + h) (K + 2) + c (K + 2 + 1) * tm (a + h) (K + 2 + 1)) -
          (tys c a (K + 2) + c (K + 2 + 1) * tm a (K + 2 + 1)) -
          h * (tys (shiftC c) a (K + 1) + c (K + 2 + 1) * tm a (K + 2)))
        ((tys c (a + h) (K + 2) - tys c a (K + 2) - h * tys (shiftC c) a (K + 1)) +
          c (K + 2 + 1) * (tm (a + h) (K + 2 + 1) - tm a (K + 2 + 1) - h * tm a (K + 2)))
      generalize tys c (a + h) (K + 2) = A
      generalize tys c a (K + 2) = B
      generalize tys (shiftC c) a (K + 1) = S
      generalize tm (a + h) (K + 2 + 1) = T1
      generalize tm a (K + 2 + 1) = T2
      generalize tm a (K + 2) = T3
      generalize c (K + 2 + 1) = g
      pring
    have b2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (hc (K + 2 + 1)) (Q.abs_nonneg _) (abs_dtm_le ha hah (K + 1)))
        (show Q.Eqv (1 * ((Q.abs h * Q.abs h) * tm (qn N) (K + 1))) ((Q.abs h * Q.abs h) * tm (qn N) (K + 1)) by pring))
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add (tys_deriv hc ha hah K) b2)
        (show Q.Eqv ((Q.abs h * Q.abs h) * tay (qn N) K + (Q.abs h * Q.abs h) * tm (qn N) (K + 1))
          ((Q.abs h * Q.abs h) * tay (qn N) (K + 1)) by
          show Q.Eqv _ ((Q.abs h * Q.abs h) * (tay (qn N) K + tm (qn N) (K + 1)))
          generalize tay (qn N) K = A; generalize tm (qn N) (K + 1) = B; pring)))

/-! ### At real points -/

theorem Zs_eqv (D θ : Q) (C M : Nat) :
    Q.Eqv (D + ((θ + qn C * θ) + (θ + (qn C * θ + qn M * (θ + qn C * θ)))))
      (D + qn (2 + 2 * C + M + M * C) * θ) := by pring

/-- **The rational core at real points**: the readings `S_c` at `u₁` and `a`, `S_{c↑}` at `u₃` and the
reading `h_r`, each within `θ` (tails, and `u₁ ≈ a + η`, `u₃ ≈ a`, `h_r ≈ η`) of the exact estimate. -/
theorem ser_core {c : Nat → Q} (hc : CB c) {M : Nat} {u1 a u3 hr η θ : Q} {K1 K2 K3 e : Nat}
    (ha : Q.Le (Q.abs a) (qn M)) (hη : Q.Le (Q.abs η) (qn M)) (hu1 : Q.Le (Q.abs u1) (qn M))
    (haη : Q.Le (Q.abs (a + η)) (qn M)) (hu3 : Q.Le (Q.abs u3) (qn M))
    (t1 : Q.Le (Q.abs (tys c u1 K1 - tys c u1 (e + 2))) θ)
    (t2 : Q.Le (Q.abs (tys c a K2 - tys c a (e + 2))) θ)
    (t3 : Q.Le (Q.abs (tys (shiftC c) u3 K3 - tys (shiftC c) u3 (e + 1))) θ)
    (d1 : Q.Le (Q.abs (u1 - (a + η))) θ) (d3 : Q.Le (Q.abs (u3 - a)) θ) (dh : Q.Le (Q.abs (hr - η)) θ) :
    Q.Le (Q.abs ((tys c u1 K1 + -tys c a K2) + -(tys (shiftC c) u3 K3 * hr)))
      (qn (Cbd M) * (Q.abs η * Q.abs η) + qn (2 + 2 * Cbd M + M + M * Cbd M) * θ) := by
  have hc' := shiftC_bd hc
  have core0 := tys_deriv hc ha haη e
  have core : Q.Le (Q.abs (tys c (a + η) (e + 2) - tys c a (e + 2) - tys (shiftC c) a (e + 1) * η))
      (qn (Cbd M) * (Q.abs η * Q.abs η)) := by
    have E : Q.Eqv (tys c (a + η) (e + 2) - tys c a (e + 2) - tys (shiftC c) a (e + 1) * η)
        (tys c (a + η) (e + 2) - tys c a (e + 2) - η * tys (shiftC c) a (e + 1)) := by
      generalize tys c (a + η) (e + 2) = A; generalize tys c a (e + 2) = B
      generalize tys (shiftC c) a (e + 1) = S; pring
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects E)) (Q.le_trans core0 ?_)
    exact Q.le_of_le_of_eqv (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) (Q.le_refl _)
      (tay_nonneg M e) (tay_le_Cbd M e)) (Q.mul_comm _ _)
  have lipθ : ∀ {d : Nat → Q} (hd : CB d) {L : Nat} {p q : Q}, Q.Le (Q.abs p) (qn M) → Q.Le (Q.abs q) (qn M) →
      Q.Le (Q.abs (p - q)) θ → Q.Le (Q.abs (tys d p L - tys d q L)) (qn (Cbd M) * θ) :=
    fun hd _ _ _ hp hq hd' => Q.le_trans (tys_lip hd hp hq _)
      (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.abs_nonneg _) hd')
  have tri : ∀ (p q w : Q), Q.Le (Q.abs (p - w)) (Q.abs (p - q) + Q.abs (q - w)) := fun p q w =>
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_split p q w))) (Q.abs_add_le _ _)
  have e1 := Q.le_trans (tri _ (tys c u1 (e + 2)) _) (Q.add_le_add t1 (lipθ hc hu1 haη d1))
  have e3a := Q.le_trans (tri _ (tys (shiftC c) u3 (e + 1)) _) (Q.add_le_add t3 (lipθ hc' hu3 ha d3))
  have e3 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects
      (Q.mul_sub_mul (tys (shiftC c) u3 K3) hr (tys (shiftC c) a (e + 1)) η)))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
      (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
        (Q.mul_le_mul (Q.abs_nonneg _) (abs_tys_le_Cbd hc' hu3 K3) (Q.abs_nonneg _) dh))
      (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
        (Q.mul_le_mul (Q.abs_nonneg _) hη (Q.abs_nonneg _) e3a))))
  have tot := Q.le_trans (close3 _ _ _ (tys c (a + η) (e + 2)) (tys c a (e + 2))
    (tys (shiftC c) a (e + 1) * η)) (Q.add_le_add core (Q.add_le_add e1 (Q.add_le_add t2 e3)))
  exact Q.le_of_le_of_eqv tot (Zs_eqv _ _ _ _)

/-- The error constant of the series at real points. -/
def dZs (M : Nat) : Nat := 2 + 2 * dC M + dM2 M + dM2 M * dC M

/-- **The derivative of a series at real points**: `(ser c)' = ser c↑` on `[−M, M]`, with
`ω k = C(k+1)`, `C = Cbd (2(M + 2))`. -/
theorem R.ser_hasDerivR {c : Nat → Q} (hc : CB c) (M : Nat) :
    R.HasDerivOnR (R.ser c hc) (R.ser (shiftC c) (shiftC_bd hc)) M (fun k => dC M * (k + 1)) := by
  intro k x h hx hh hsm
  have hc' := shiftC_bd hc
  refine R.le_of_eventually _ _ (fun j => (2 * (dM2 M * dC M) + 4 * dZs M) * (j + 1)) fun j m hm => ?_
  have hm' : (2 * (dM2 M * dC M) + 4 * dZs M) * (j + 1) ≤ m + 1 := Nat.le_succ_of_le hm
  show Q.Le (Q.abs ((tys c (x.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1) +
        h.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))
        (deg (R.bound (x + h)) (2 * (2 * m + 1) + 1)) +
      -tys c (x.seq (expIdx (R.bound x) (2 * (2 * m + 1) + 1))) (deg (R.bound x) (2 * (2 * m + 1) + 1))) +
      -(tys (shiftC c) (x.seq (expIdx (R.bound x) (R.midx (R.bound (R.ser (shiftC c) hc' x) + R.bound h) (2 * m + 1))))
          (deg (R.bound x) (R.midx (R.bound (R.ser (shiftC c) hc' x) + R.bound h) (2 * m + 1))) *
        h.seq (R.midx (R.bound (R.ser (shiftC c) hc' x) + R.bound h) (2 * m + 1)))))
    (invSucc k * Q.abs (h.seq (R.midx (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) m)) + invSucc j)
  have hB1 : 1 ≤ R.bound (R.ser (shiftC c) hc' x) + R.bound h := Nat.le_trans (R.one_le_bound h) (Nat.le_add_left _ _)
  have hB2 : 1 ≤ R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h) :=
    Nat.le_trans (R.one_le_bound _) (Nat.le_add_right _ _)
  have hr := Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (R.le_midx (2 * m + 1) hB1)
  have hi := R.le_midx m hB2
  generalize R.midx (R.bound (R.ser (shiftC c) hc' x) + R.bound h) (2 * m + 1) = r at hr ⊢
  generalize R.midx (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) m = i at hi ⊢
  have hP : m ≤ 2 * (2 * m + 1) + 1 := le_two_succ_of (le_two_succ_of (Nat.le_refl m))
  generalize 2 * (2 * m + 1) + 1 = P at hP ⊢
  have hq1 := le_two_succ_of (Nat.le_trans hP (le_expIdx (R.bound (x + h)) P))
  have hp2 := Nat.le_trans hP (le_expIdx (R.bound x) P)
  have hp3 := Nat.le_trans hr (le_expIdx (R.bound x) r)
  have bu1 : Q.Le (Q.abs (x.seq (2 * expIdx (R.bound (x + h)) P + 1) + h.seq (2 * expIdx (R.bound (x + h)) P + 1)))
      (qn (R.bound (x + h))) := R.bound_spec (x + h) (expIdx (R.bound (x + h)) P)
  have bu2 := R.bound_spec x (expIdx (R.bound x) P)
  have bu3 := R.bound_spec x (expIdx (R.bound x) r)
  have ha := mq_up (read_le hx (expIdx (R.bound x) P))
  have hη := mq_up (read_le hh i)
  have hu1 := mq_sum (read_le hx (2 * expIdx (R.bound (x + h)) P + 1)) (read_le hh (2 * expIdx (R.bound (x + h)) P + 1))
  have haη := mq_sum (read_le hx (expIdx (R.bound x) P)) (read_le hh i)
  have hu3 := mq_up (read_le hx (expIdx (R.bound x) r))
  obtain ⟨e, -, k1, k2, k3⟩ : ∃ e, 0 ≤ e ∧ deg (R.bound (x + h)) P ≤ e ∧
      deg (R.bound x) P ≤ e ∧ deg (R.bound x) r ≤ e := ⟨_, sum4_le rfl⟩
  have tailθ : ∀ {d : Nat → Q} (hd : CB d) {q : Q} {B K L : Nat}, Q.Le (Q.abs q) (qn B) → m ≤ K → deg B K ≤ L →
      Q.Le (Q.abs (tys d q (deg B K) - tys d q L)) (R.err4 m) := fun {d} hd {q B K L} hq hK hL =>
    Q.le_trans (Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tys_close hd hq (le_deg B K) hL)) (tm_deg_le B K)) (Q.invSucc_anti (le_two_succ_of hK)))
      (im_le_err4 m)
  have t1 := tailθ hc bu1 hP (Nat.le_succ_of_le (Nat.le_succ_of_le k1))
  have t2 := tailθ hc bu2 hP (Nat.le_succ_of_le (Nat.le_succ_of_le k2))
  have t3 := tailθ hc' bu3 hr (Nat.le_succ_of_le k3)
  have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
      Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
    Q.le_trans (z.reg p q) (Q.add_le_add (Q.invSucc_anti hp) (Q.invSucc_anti hq))
  have d1 : Q.Le (Q.abs ((x.seq (2 * expIdx (R.bound (x + h)) P + 1) + h.seq (2 * expIdx (R.bound (x + h)) P + 1)) -
      (x.seq (expIdx (R.bound x) P) + h.seq i))) (R.err4 m) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (rg x hq1 hp2) (rg h hq1 hi)))
  have d3 := Q.le_trans (x.reg (expIdx (R.bound x) r) (expIdx (R.bound x) P)) (two_le_err4 hp3 hp2)
  have dh := Q.le_trans (h.reg r i) (two_le_err4 hr hi)
  have core := ser_core hc ha hη hu1 haη hu3 t1 t2 t3 d1 d3 dh
  have conv := quad_to_lin (C2 := dC M) (k := k) (w := dC M * (k + 1))
    (M := dM2 M) (Nat.le_succ _)
    (show Q.Le (Q.abs (h.seq i)) (invSucc (dC M * (k + 1)) + (invSucc i + invSucc i)) from hsm i)
    hη (Q.add_nonneg (Q.invSucc_nonneg i) (Q.invSucc_nonneg i))
  have s2 := Q.le_of_le_of_eqv (Q.le_trans core (Q.add_le_add conv (Q.le_refl _))) (Q.add_assoc _ _ _)
  have piece := Q.le_trans (Q.add_le_add (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))
      (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
        (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
        (Q.add_le_add (Q.invSucc_anti hi) (Q.invSucc_anti hi)))) (Q.le_refl _))
    (Q.le_of_eqv (final_err_eqv (dM2 M) (dC M) (dZs M) m))
  exact Q.le_trans s2 (Q.add_le_add (Q.le_refl _) (Q.le_trans piece (Q.ofNat_mul_invSucc_le hm')))

/-! ### `cos' = −sin`, `sin' = cos` -/

/-- Negated coefficients give the negated series. -/
theorem tys_neg (c : Nat → Q) (q : Q) : ∀ K, Q.Eqv (tys (fun k => -c k) q K) (-tys c q K)
  | 0 => by show Q.Eqv (-c 0 * tm q 0) (-(c 0 * tm q 0)); generalize tm q 0 = t; pring
  | K + 1 => by
    show Q.Eqv (tys (fun k => -c k) q K + -c (K + 1) * tm q (K + 1)) (-(tys c q K + c (K + 1) * tm q (K + 1)))
    have ih := tys_neg c q K
    generalize tys (fun k => -c k) q K = A at ih
    generalize tys c q K = B at ih
    generalize tm q (K + 1) = t
    exact Q.eqv_trans' (Q.add_respects ih (Q.eqv_refl' _)) (by pring)

theorem negC_bd {c : Nat → Q} (hc : CB c) : CB (fun k => -c k) := fun k => Q.le_of_eqv_of_le (Q.abs_neg _) (hc k)

/-- `ser (−c) = −ser c`. -/
theorem R.ser_neg {c : Nat → Q} (hc : CB c) (x : R) :
    R.Eqv (R.ser (fun k => -c k) (negC_bd hc) x) (-R.ser c hc x) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm' (tys_neg c _ _)) (Q.eqv_refl' _)))
    (Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **`cos' = −sin`** on `[−M, M]`. -/
theorem R.cos_hasDerivR (M : Nat) : R.HasDerivOnR R.cos (fun t => -R.sin t) M (fun k => dC M * (k + 1)) :=
  R.HasDerivOnR.congr (R.ser_hasDerivR cosC_bd M) fun t => R.ser_neg sinC_bd t

/-- **`sin' = cos`** on `[−M, M]`. -/
theorem R.sin_hasDerivR (M : Nat) : R.HasDerivOnR R.sin R.cos M (fun k => dC M * (k + 1)) :=
  R.ser_hasDerivR sinC_bd M

end TDLean.PureReal
