/-
  TDLean.Constructive.CxBeurlingLim -- **W1395: the Euler product for infinitely many generalized primes, and the
  rearrangement into a sum over the generated integers** (move 21, explicit formula, step E7h).

  UNCONDITIONAL.
  * `Cx.Lgs_lip`: `‖Σ_{k≥1} zᵏ/k‖ ≤ (m+1)‖z‖` on `‖z‖ ≤ m/(m+1)`; so for generalized primes with
    `‖x_i‖ ≤ K(i+1)^{−1−δ}` (`x_i = N_i^{−w}`) the prime series `L = Σ_i Σ_k x_iᵏ/k` converges (`Cx.Lfull`).
  * **`Cx.euler_inf`**: `‖Π_{i ≤ N}(1 − x_i) · exp(L) − 1‖ ≤ (2/(k+1)) e²` once `N ≥ dμ(k)`: the Euler product of
    infinitely many generalized primes converges to `exp(L)^{−1}`, i.e. `ζ_P = exp(L) = lim Π (1 − N_i^{−w})^{−1}`
    (from `Cx.finite_euler` and `Π_{i≤N}(1 − x_i) exp(L) = exp(L − L_N)`).
  * The generated integers with exponents `≤ N` are the exponent vectors `v ∈ [0, N]^r` (`Cx.vecs`), with monomial
    `Π x_i^{vᵢ}` (`Cx.monoV`); **`Cx.monoV_exp`**: for `x_i = e^{−λ_i w}` the monomial is `N(v)^{−w}` with
    `log N(v) = Σ vᵢ λ_i` (`Cx.vlog`).
  * **`Cx.boxsum_prod`**: `Σ_{v ∈ [0,N]^r} Π x_i^{vᵢ} = Π_{i<r} Σ_{n ≤ N} x_iⁿ` (distributivity over the box);
    **`Cx.box_euler`**: `= exp(L_r) · Π_{i<r}(1 − x_i^{N+1})` exactly; **`Cx.box_close`**:
    `‖Σ_{v ∈ [0,N]^r} N(v)^{−w} − exp(L_r)‖ ≤ ‖exp(L_r)‖ (2ʳ − 1)(m/(m+1))^{N+1}` (`Cx.gprod_close`), so the sum over the
    generated integers of the first `r` primes converges to `exp(L_r)`.
  Together with W1392–W1394: for a generalized prime system, `exp(prime series)` = the Euler product = the sum over the
  generated integers (first `r` primes, `N → ∞`; then `r → ∞` on the product side).
  Not here: a single ordering of all generated integers of infinitely many primes as one series.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeurlingLink
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Cx

/-! ## `‖Σ_{k≥1} zᵏ/k‖ ≤ (m+1)‖z‖` -/

theorem lco_term1 {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (rad m))) (n : Nat) :
    R.Le (norm (lco (n + 1) * pow z (n + 1))) (norm z * R.ofQ (Constructive.qpw (rad m) n)) :=
  R.le_trans (ev_nmul (lco_le (n + 1)) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_nonneg (pow_bound_q (rad_nonneg m) hz n) (norm_nonneg z))))
    (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const 1) (.mul (.const (Constructive.qpw (rad m) n)) (.var 0)))
      (e2 := .mul (.var 0) (.const (Constructive.qpw (rad m) n))) fun v => by qringc))

theorem lco_psum_le {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (rad m))) :
    ∀ N, R.Le (norm (psumN lco z (N + 1))) (norm z * R.ofQ (Constructive.qsum (Constructive.qpw (rad m)) N))
  | 0 => by
    have h0 : Eqv (psumN lco z (0 + 1)) (lco 1 * pow z 1) :=
      CE.eqv [lco 1 * pow z 1, pow z 0] (e1 := .add (.mul (.const 0) (.var 1)) (.var 0)) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering)
    exact R.le_of_eqv_of_le (norm_respects h0) (lco_term1 hz 0)
  | N + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (lco_psum_le hz N) (lco_term1 hz (N + 1)))
      (R.le_of_eqv (RE.eqv [norm z] (e1 := .add (.mul (.var 0) (.const (Constructive.qsum (Constructive.qpw (rad m)) N)))
        (.mul (.var 0) (.const (Constructive.qpw (rad m) (N + 1)))))
        (e2 := .mul (.var 0) (.const (Constructive.qsum (Constructive.qpw (rad m)) N + Constructive.qpw (rad m) (N + 1))))
        fun v => by
          simp only [RE.ev]; generalize Constructive.qsum (Constructive.qpw (rad m)) N = A
          generalize Constructive.qpw (rad m) (N + 1) = W; generalize v 0 = u
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)))

/-- **`‖Σ_{k≥1} zᵏ/k‖ ≤ (m+1)‖z‖`** on `‖z‖ ≤ m/(m+1)`. -/
theorem Lgs_lip {m : Nat} {z : Cx} (hz : Dkr m z) : R.Le (norm (Lgs m z hz)) (norm z * R.ofQ (mq (m + 1))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e : R.Le (norm (psumN lco z (radμ 1 m k + 1) + -Lgs m z hz)) (R.ofQ (invSucc k + invSucc k)) :=
    psumRho_spec one_nonneg lco_rho hz k _ (Nat.le_succ _)
  have b := R.le_trans (lco_psum_le (Dkr_le1 hz) (radμ 1 m k)) (R.mul_le_mul_left' (norm_nonneg z)
    (R.ofQ_le (geo_sum_le m (radμ 1 m k))))
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [psumN lco z (radμ 1 m k + 1), Lgs m z hz]
    (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add b (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [norm z] (e1 := .add (.mul (.var 0) (.const (mq (m + 1)))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.mul (.var 0) (.const (mq (m + 1)))) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring

/-! ## Infinitely many primes -/

section Inf

variable {m K j : Nat} (x : Nat → Cx) (hx : ∀ i, Dkr m (x i))
  (hX : ∀ i, R.Le (norm (x i)) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) i))

include hX in
theorem Lgs_dbd : DBound (fun i => Lgs m (x i) (hx i)) (K * (m + 1)) j := fun i =>
  R.le_trans (Lgs_lip (hx i)) (R.le_trans (R.mul_le_mul_nonneg (hX i) (R.ofQ_le (ofInt_nonneg _)))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) i]
      (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq (m + 1)))) (e2 := .mul (.const (mq (K * (m + 1)))) (.var 0))
      fun v => by qringc)))

/-- **The prime series of infinitely many primes**, `Σ_i Σ_{k≥1} x_iᵏ/k`. -/
def Lfull : Cx := dLim (fun i => Lgs m (x i) (hx i)) (Lgs_dbd x hx hX)

theorem blsum_dsum : ∀ N, Eqv (blsum x hx (N + 1)) (dsum (fun i => Lgs m (x i) (hx i)) N)
  | 0 => CE.eqv [Lgs m (x 0) (hx 0)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  | N + 1 => add_respects (blsum_dsum N) (eqv_refl _)

theorem inf_alg (P E U : Cx) : Eqv (P * (E * U) + -ofR (R.ofQ 1)) ((P * E) * U + -ofR (R.ofQ 1)) :=
  CE.eqv [P, E, U] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.const 1)))
    (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.const 1))) (fun v => by cering) (fun v => by cering)

/-- **The Euler product for infinitely many generalized primes**: with `Σ ‖x_i‖ < ∞` (here `‖x_i‖ ≤ K(i+1)^{−1−δ}`),
  `‖Π_{i ≤ N}(1 − x_i) · exp(L) − 1‖ ≤ (2/(k+1)) e²` once `N ≥ dμ(k)`, so `ζ_P = exp(L) = lim Π (1 − x_i)^{−1}`. -/
theorem euler_inf (k N : Nat) (hN : dμ (K * (m + 1)) j k ≤ N) :
    R.Le (norm (bprod x (N + 1) * exp (Lfull x hx hX) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc k + invSucc k) * R.ofQ (mq (eB 2))) := by
  have e : R.Le (norm (dsum (fun i => Lgs m (x i) (hx i)) N + -Lfull x hx hX)) (R.ofQ (invSucc k + invSucc k)) :=
    dLim_spec (Lgs_dbd x hx hX) k N hN
  have hu : R.Le (norm (Lfull x hx hX + -dsum (fun i => Lgs m (x i) (hx i)) N)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (CE.eqv
      [dsum (fun i => Lgs m (x i) (hx i)) N, Lfull x hx hX] (e1 := .add (.var 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))) (norm_neg _)) e
  have hsplit : Eqv (Lfull x hx hX) (blsum x hx (N + 1) + (Lfull x hx hX + -dsum (fun i => Lgs m (x i) (hx i)) N)) :=
    eqv_trans (CE.eqv [Lfull x hx hX, dsum (fun i => Lgs m (x i) (hx i)) N] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))
      (add_respects (eqv_symm (blsum_dsum x hx N)) (eqv_refl _))
  have e1 : Eqv (bprod x (N + 1) * exp (Lfull x hx hX) + -ofR (R.ofQ 1))
      (exp (Lfull x hx hX + -dsum (fun i => Lgs m (x i) (hx i)) N) + -ofR (R.ofQ 1)) :=
    eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_trans (exp_respects hsplit) (exp_add _ _))) (eqv_refl _))
      (eqv_trans (inf_alg _ _ _) (add_respects (eqv_trans (mul_respects (finite_euler x hx (N + 1)) (eqv_refl _))
        (CE.eqv [exp (Lfull x hx hX + -dsum (fun i => Lgs m (x i) (hx i)) N)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
          (fun v => by cering) (fun v => by cering))) (eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects e1) (ev_em1 hu (ev_expB (R.ofQ_le ?_)))
  exact Q.le_trans (Q.add_le_add (invSucc_le_one k) (invSucc_le_one k)) (by unfold Q.Le mq ofInt; decide)

end Inf

/-! ## The sum over generated integers -/

/-- `Π_{i<r} f(i)`. -/
def gprodC (f : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | r + 1 => gprodC f r * f r

theorem cprod_shift (f : Nat → Cx) : ∀ r, Eqv (gprodC f (r + 1)) (f 0 * gprodC (fun i => f (i + 1)) r)
  | 0 => CE.eqv [f 0] (e1 := .mul (.const 1) (.var 0)) (e2 := .mul (.var 0) (.const 1)) (fun v => by cering) (fun v => by cering)
  | r + 1 => eqv_trans (mul_respects (cprod_shift f r) (eqv_refl _))
      (CE.eqv [f 0, gprodC (fun i => f (i + 1)) r, f (r + 1)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))

theorem cprod_mul (f g : Nat → Cx) : ∀ r, Eqv (gprodC f r * gprodC g r) (gprodC (fun i => f i * g i) r)
  | 0 => CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  | r + 1 => eqv_trans (CE.eqv [gprodC f r, f r, gprodC g r, g r]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
      (mul_respects (cprod_mul f g r) (eqv_refl _))

theorem cprod_congr {f g : Nat → Cx} (h : ∀ i, Eqv (f i) (g i)) : ∀ r, Eqv (gprodC f r) (gprodC g r)
  | 0 => eqv_refl _
  | r + 1 => mul_respects (cprod_congr h r) (h r)

theorem bprod_cprod (x : Nat → Cx) : ∀ r, Eqv (bprod x r) (gprodC (fun i => ofR (R.ofQ 1) + -x i) r)
  | 0 => eqv_refl _
  | r + 1 => mul_respects (bprod_cprod x r) (eqv_refl _)

/-- The sum of a list. -/
def lsumC : List Cx → Cx
  | [] => ofR (R.ofQ 0)
  | a :: l => a + lsumC l

theorem lsumC_append : ∀ l l' : List Cx, Eqv (lsumC (l ++ l')) (lsumC l + lsumC l')
  | [], l' => CE.eqv [lsumC l'] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (fun v => by cering) (fun v => by cering)
  | a :: l, l' => eqv_trans (add_respects (eqv_refl a) (lsumC_append l l'))
      (CE.eqv [a, lsumC l, lsumC l'] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem lsumC_cmul (c : Cx) {α : Type} (g : α → Cx) : ∀ l : List α,
    Eqv (lsumC (l.map (fun a => c * g a))) (c * lsumC (l.map g))
  | [] => CE.eqv [c] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) (fun v => by cering) (fun v => by cering)
  | a :: l => eqv_trans (add_respects (eqv_refl _) (lsumC_cmul c g l))
      (CE.eqv [c, g a, lsumC (l.map g)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))

theorem lsumC_flatMap {α β : Type} (f : α → List β) (g : β → Cx) : ∀ l : List α,
    Eqv (lsumC ((l.flatMap f).map g)) (lsumC (l.map (fun a => lsumC ((f a).map g))))
  | [] => eqv_refl _
  | a :: l => by
    rw [List.flatMap_cons, List.map_append]
    exact eqv_trans (lsumC_append _ _) (add_respects (eqv_refl _) (lsumC_flatMap f g l))

/-- Exponent vectors `(v₀, …, v_{r−1})` with every `vᵢ ≤ N`: the generalized integers `Π N_i^{vᵢ}` of the first `r`
  primes, with exponents at most `N`. -/
def vecs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | r + 1, N => (List.range (N + 1)).flatMap (fun n => (vecs r N).map (fun v => n :: v))

/-- The monomial `Π xᵢ^{vᵢ}`. -/
def monoV : (Nat → Cx) → List Nat → Cx
  | _, [] => ofR (R.ofQ 1)
  | x, n :: v => pow (x 0) n * monoV (fun i => x (i + 1)) v

/-- `Σ_{v ∈ [0, N]^r} Π xᵢ^{vᵢ}`. -/
def boxsum (x : Nat → Cx) (r N : Nat) : Cx := lsumC ((vecs r N).map (monoV x))

theorem range_geo (z B : Cx) : ∀ N,
    Eqv (lsumC ((List.range (N + 1)).map (fun n => pow z n * B))) (psumN (fun _ => ofR (R.ofQ 1)) z N * B)
  | 0 => CE.eqv [pow z 0, B] (e1 := .add (.mul (.var 0) (.var 1)) (.const 0)) (e2 := .mul (.mul (.const 1) (.var 0)) (.var 1))
      (fun v => by cering) (fun v => by cering)
  | N + 1 => by
    rw [List.range_succ, List.map_append]
    refine eqv_trans (lsumC_append _ _) (eqv_trans (add_respects (range_geo z B N) (eqv_refl _)) ?_)
    exact CE.eqv [psumN (fun _ => ofR (R.ofQ 1)) z N, pow z (N + 1), B]
      (e1 := .add (.mul (.var 0) (.var 2)) (.add (.mul (.var 1) (.var 2)) (.const 0)))
      (e2 := .mul (.add (.var 0) (.mul (.const 1) (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering)

/-- **The sum over the box is the product of the geometric sums**: `Σ_{v ∈ [0,N]^r} Π xᵢ^{vᵢ} = Π_{i<r} Σ_{n≤N} xᵢⁿ`. -/
theorem boxsum_prod : ∀ (r : Nat) (x : Nat → Cx) (N : Nat),
    Eqv (boxsum x r N) (gprodC (fun i => psumN (fun _ => ofR (R.ofQ 1)) (x i) N) r)
  | 0, x, N => CE.eqv [] (e1 := .add (.const 1) (.const 0)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  | r + 1, x, N => by
    unfold boxsum vecs
    refine eqv_trans (lsumC_flatMap _ _ _) ?_
    have hin : ∀ n, Eqv (lsumC (((vecs r N).map (fun v => n :: v)).map (monoV x)))
        (pow (x 0) n * boxsum (fun i => x (i + 1)) r N) := fun n => by
      rw [List.map_map]
      exact lsumC_cmul (pow (x 0) n) (monoV (fun i => x (i + 1))) (vecs r N)
    have e2 : Eqv (lsumC ((List.range (N + 1)).map (fun n => lsumC (((vecs r N).map (fun v => n :: v)).map (monoV x)))))
        (lsumC ((List.range (N + 1)).map (fun n => pow (x 0) n * boxsum (fun i => x (i + 1)) r N))) := by
      generalize List.range (N + 1) = l
      induction l with
      | nil => exact eqv_refl _
      | cons a l ih => exact add_respects (hin a) ih
    refine eqv_trans e2 (eqv_trans (range_geo _ _ N) ?_)
    exact eqv_trans (mul_respects (eqv_refl _) (boxsum_prod r (fun i => x (i + 1)) N))
      (eqv_symm (cprod_shift (fun i => psumN (fun _ => ofR (R.ofQ 1)) (x i) N) r))

section Box

variable {m : Nat} (x : Nat → Cx) (hx : ∀ i, Dkr m (x i))

/-- **The sum over generated integers, exactly**: `Σ_{v ∈ [0,N]^r} Π xᵢ^{vᵢ} = exp(L_r) · Π_{i<r}(1 − xᵢ^{N+1})`. -/
theorem box_euler (r N : Nat) :
    Eqv (boxsum x r N) (exp (blsum x hx r) * gprodC (fun i => ofR (R.ofQ 1) + -pow (x i) (N + 1)) r) := by
  have h1 : Eqv (bprod x r * boxsum x r N) (gprodC (fun i => ofR (R.ofQ 1) + -pow (x i) (N + 1)) r) :=
    eqv_trans (mul_respects (bprod_cprod x r) (boxsum_prod r x N))
      (eqv_trans (cprod_mul _ _ r) (cprod_congr (fun i => geo_partial (x i) N) r))
  have hf := finite_euler x hx r
  refine eqv_trans (CE.eqv [boxsum x r N] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (fun v => by cering)
    (fun v => by cering)) (eqv_trans (mul_respects (eqv_symm hf) (eqv_refl _)) (eqv_trans (CE.eqv
      [bprod x r, exp (blsum x hx r), boxsum x r N] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_refl _) h1)))

theorem gp_step_alg (P y : Cx) : Eqv (P * (ofR (R.ofQ 1) + -y) + -ofR (R.ofQ 1))
    ((P + -ofR (R.ofQ 1)) * (ofR (R.ofQ 1) + -y) + -y) :=
  CE.eqv [P, y] (e1 := .add (.mul (.var 0) (.add (.const 1) (.neg (.var 1)))) (.neg (.const 1)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.const 1) (.neg (.var 1)))) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- `‖Π_{i<r}(1 − yᵢ) − 1‖ ≤ (2ʳ − 1) ε` for `‖yᵢ‖ ≤ ε ≤ 1`. -/
theorem gprod_close {y : Nat → Cx} {ε : Q} (hε0 : Q.Le 0 ε) (hε1 : Q.Le ε 1) (hy : ∀ i, R.Le (norm (y i)) (R.ofQ ε)) :
    ∀ r, R.Le (norm (gprodC (fun i => ofR (R.ofQ 1) + -y i) r + -ofR (R.ofQ 1))) (R.ofQ (mq (2 ^ r - 1) * ε))
  | 0 => R.le_of_eqv_of_le (norm_zero_eqv (sub_self_zero _)) (R.ofQ_le (mul_nonneg (ofInt_nonneg _) hε0))
  | r + 1 => by
    have ih := gprod_close hε0 hε1 hy r
    have h1y : R.Le (norm (ofR (R.ofQ 1) + -y r)) (R.ofQ (mq 2)) :=
      R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv norm_ofR_one)
        (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (hy r) (R.ofQ_le hε1))))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))
    refine R.le_of_eqv_of_le (norm_respects (gp_step_alg _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (ev_nmul ih h1y) (R.le_of_eqv_of_le (norm_neg _) (hy r))) (R.le_of_eqv ?_)))
    have hp : 2 ^ (r + 1) - 1 = (2 ^ r - 1) * 2 + 1 := by
      have := Nat.one_le_two_pow (n := r); rw [Nat.pow_succ]; omega
    rw [hp]
    exact RE.eqv [] (e1 := .add (.mul (.const (mq (2 ^ r - 1) * ε)) (.const (mq 2))) (.const ε))
      (e2 := .const (mq ((2 ^ r - 1) * 2 + 1) * ε)) fun v => by
        simp only [RE.ev]; generalize 2 ^ r - 1 = a; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-- **The sum over generated integers converges to `ζ_P`**: `‖Σ_{v ∈ [0,N]^r} Π xᵢ^{vᵢ} − exp(L_r)‖ ≤
  ‖exp(L_r)‖ (2ʳ − 1)(m/(m+1))^{N+1}`. -/
theorem box_close (r N : Nat) :
    R.Le (norm (boxsum x r N + -exp (blsum x hx r)))
      (norm (exp (blsum x hx r)) * R.ofQ (mq (2 ^ r - 1) * Constructive.qpw (rad m) (N + 1))) := by
  have hc := gprod_close (y := fun i => pow (x i) (N + 1)) (qpw_nonneg' (rad_nonneg m) (N + 1))
    (by have h := qpw_anti m 0 (N + 1); rw [Nat.zero_add] at h; exact h) (fun i => pow_bound_q (rad_nonneg m) (Dkr_le1 (hx i)) (N + 1)) r
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (box_euler x hx r N) (eqv_refl _)) (CE.eqv
    [exp (blsum x hx r), gprodC (fun i => ofR (R.ofQ 1) + -pow (x i) (N + 1)) r]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.const 1))))
    (fun v => by cering) (fun v => by cering)))) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hc))

end Box

/-- `(e^{−A w})ⁿ = e^{−(nA) w}`. -/
theorem pow_expC (A w : Cx) : ∀ n, Eqv (pow (exp (-(A * w))) n) (exp (-((ofR (R.ofQ (mq n)) * A) * w)))
  | 0 => eqv_symm (eqv_trans (exp_respects (CE.eqv [A, w] (e1 := .neg (.mul (.mul (.const (mq 0)) (.var 0)) (.var 1)))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering))) exp_zero)
  | n + 1 => eqv_trans (mul_respects (pow_expC A w n) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
      (exp_respects (CE.eqv [A, w] (e1 := .add (.neg (.mul (.mul (.const (mq n)) (.var 0)) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
        (e2 := .neg (.mul (.mul (.const (mq (n + 1))) (.var 0)) (.var 1))) (fun v => by cering) (fun v => by cering))))

/-- `log N(v) = Σ vᵢ log Nᵢ` (as a complex number with zero imaginary part). -/
def vlog : (Nat → R) → List Nat → Cx
  | _, [] => ofR (R.ofQ 0)
  | lam, n :: v => ofR (R.ofQ (mq n)) * ofR (lam 0) + vlog (fun i => lam (i + 1)) v

/-- **Each monomial is a generalized integer**: `Π (N_i^{−w})^{vᵢ} = N(v)^{−w}` with `log N(v) = Σ vᵢ log Nᵢ`. -/
theorem monoV_exp (w : Cx) : ∀ (lam : Nat → R) (v : List Nat),
    Eqv (monoV (fun i => exp (-(ofR (lam i) * w))) v) (exp (-(vlog lam v * w)))
  | _, [] => eqv_symm (eqv_trans (exp_respects (CE.eqv [w] (e1 := .neg (.mul (.const 0) (.var 0))) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering))) exp_zero)
  | lam, n :: v => eqv_trans (mul_respects (pow_expC _ w n) (monoV_exp w (fun i => lam (i + 1)) v))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (CE.eqv [ofR (R.ofQ (mq n)), ofR (lam 0), vlog (fun i => lam (i + 1)) v, w]
        (e1 := .add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.neg (.mul (.var 2) (.var 3))))
        (e2 := .neg (.mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))) (fun v => by cering) (fun v => by cering))))

end Cx

end TDLean.Constructive
