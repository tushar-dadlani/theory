/-
  TDLean.Constructive.CxMulFun -- **A1 (Selberg): multiplicative functions from local data**.

  A function on the positive integers given by local data `c i k` (its value at `p_i^k`, `c i 0 = 1`) is
  `mulN c N = ∏_i c i (v_i(N))`, read off the factorisation graph of `N` (`TDLean.Factor`). Its Dirichlet
  convolution with another one is the one whose local data is the **Cauchy product** of the local data
  (`Cx.conv_div`: `Σ_{d ∣ N} f(d) g(N/d) = (c ⋆ c')(N)`), proved on exponent boxes as Möbius inversion was
  (`conv_vec`). Integer valued, so every identity is an exact equality.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.Mertens

namespace TDLean.Constructive

open TDLean.Factor TDLean.Factor.FactorGraph

namespace Cx

/-- `∏_{i<n} f i` in `ℤ`. -/
def zprod (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => zprod f n * f n

theorem zprod_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → zprod f n = zprod g n
  | 0, _ => rfl
  | n + 1, h => by
    show zprod f n * f n = zprod g n * g n
    rw [zprod_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem zprod_stable {f : Nat → Int} {m : Nat} (h : ∀ i, m ≤ i → f i = 1) : ∀ k, zprod f (m + k) = zprod f m
  | 0 => rfl
  | k + 1 => by
    show zprod f (m + k) * f (m + k) = _
    rw [zprod_stable h k, h (m + k) (Nat.le_add_right m k), Int.mul_one]

/-- The multiplicative function with local data `c` on an exponent vector over the first `n` primes. -/
def mulV (c : Nat → Nat → Int) (n : Nat) (v : Nat → Nat) : Int := zprod (fun i => c i (v i)) n

/-- **The multiplicative function with local data `c`**: `mulN c N = ∏_i c i (v_i(N))`. -/
def mulN (c : Nat → Nat → Int) (N : Nat) : Int := mulV c N (exp (ofNat N))

/-- **The Cauchy product of local data**: `(c ⋆ c') i e = Σ_{k ≤ e} c i k · c' i (e − k)`. -/
def cconv (c c' : Nat → Nat → Int) (i e : Nat) : Int :=
  lsum (fun k => c i k * c' i (e - k)) (List.range (e + 1))

theorem mulV_congr (c : Nat → Nat → Int) {n : Nat} {v w : Nat → Nat} (h : ∀ i, i < n → v i = w i) :
    mulV c n v = mulV c n w := zprod_congr n fun i hi => by rw [h i hi]

/-- Lengthening the box past the support changes nothing. -/
theorem mulV_len (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) {m : Nat} {v : Nat → Nat} (hv : ∀ i, m ≤ i → v i = 0)
    {n : Nat} (hn : m ≤ n) : mulV c n v = mulV c m v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  exact zprod_stable (fun i hi => by rw [hv i hi, hc i]) k

theorem mulV_setAt (c : Nat → Nat → Int) (n : Nat) (v : Nat → Nat) (k : Nat) :
    mulV c (n + 1) (setAt v n k) = mulV c n v * c n k := by
  show zprod _ n * c n (if n = n then k else v n) = _
  rw [if_pos rfl]
  exact congrArg (· * c n k) (zprod_congr n fun i hi => by
    show c i (if i = n then k else v i) = c i (v i); rw [if_neg (by omega)])

theorem mulV_sub_setAt (c : Nat → Nat → Int) (n : Nat) (e v : Nat → Nat) (k : Nat) :
    mulV c (n + 1) (fun i => e i - setAt v n k i) = mulV c n (fun i => e i - v i) * c n (e n - k) := by
  show zprod _ n * c n (e n - (if n = n then k else v n)) = _
  rw [if_pos rfl]
  exact congrArg (· * c n (e n - k)) (zprod_congr n fun i hi => by
    show c i (e i - if i = n then k else v i) = c i (e i - v i); rw [if_neg (by omega)])

theorem int_mul4 (A a B b : Int) : A * a * (B * b) = A * B * (a * b) := by
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm a B b]

/-- **Convolution on a box**: `Σ_{v ≤ e} f(v) g(e − v) = (c ⋆ c')(e)` over the first `n` primes. -/
theorem conv_vec (c c' : Nat → Nat → Int) (e : Nat → Nat) : ∀ n,
    lsum (fun v => mulV c n v * mulV c' n (fun i => e i - v i)) (subs e n) = mulV (cconv c c') n e
  | 0 => by show mulV c 0 _ * mulV c' 0 _ + 0 = mulV _ 0 e; rfl
  | n + 1 => by
    show lsum _ ((subs e n).flatMap _) = mulV (cconv c c') n e * cconv c c' n (e n)
    rw [lsum_flatMap]
    rw [lsum_congr (g := fun v => (mulV c n v * mulV c' n (fun i => e i - v i)) * cconv c c' n (e n)) _ (fun v _ => by
      rw [lsum_map]
      rw [lsum_congr (g := fun k => (mulV c n v * mulV c' n (fun i => e i - v i)) * (c n k * c' n (e n - k))) _
        (fun k _ => by
          show mulV c (n + 1) (setAt v n k) * mulV c' (n + 1) (fun i => e i - setAt v n k i) = _
          rw [mulV_setAt, mulV_sub_setAt, int_mul4])]
      rw [lsum_mul_left]; rfl)]
    rw [lsum_mul_right, conv_vec c c' e n]

/-- The value at a sub-graph is the box value. -/
theorem mulN_gOf (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) {N : Nat} {w : Nat → Nat} (hw : ∀ i, N ≤ i → w i = 0) :
    mulN c (eval (gOf N w)) = mulV c N w := by
  unfold mulN
  rw [ZGraph.ofNat_eval]
  have hpos : 0 < eval (gOf N w) := eval_pos _
  have hst := ofNat_stage hpos
  rw [ZGraph.ofNat_eval] at hst
  have h1 : ∀ i, N ≤ i → exp (gOf N w) i = 0 := fun i hi => by rw [exp_gOf, if_neg (by omega)]
  rcases Nat.le_total (eval (gOf N w)) N with h | h
  · rw [mulV_len c hc hst (Nat.le_refl _), ← mulV_len c hc hst h]
    exact mulV_congr c fun i hi => by rw [exp_gOf, if_pos hi]
  · rw [mulV_len c hc h1 h]
    exact mulV_congr c fun i hi => by rw [exp_gOf, if_pos hi]

theorem gOf_ofNat {N : Nat} (hN : 0 < N) : gOf N (exp (ofNat N)) = ofNat N := ext fun i => by
  rw [exp_gOf]; split
  · rfl
  · exact (ofNat_stage hN i (by omega)).symm

theorem gOf_mul_sub {N : Nat} {e v : Nat → Nat} (hv : ∀ i, v i ≤ e i) :
    gOf N v * gOf N (fun i => e i - v i) = gOf N e := ext fun i => by
  rw [exp_mul', exp_gOf, exp_gOf, exp_gOf]; split
  · have := hv i; omega
  · rfl

/-- **Dirichlet convolution of multiplicative functions**: `Σ_{d ∣ N} f(d) g(N/d) = (c ⋆ c')(N)`. -/
theorem conv_div (c c' : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) (hc' : ∀ i, c' i 0 = 1) {N : Nat} (hN : 0 < N) :
    lsum (fun d => mulN c d * mulN c' (N / d)) (divList N) = mulN (cconv c c') N := by
  unfold divList
  rw [lsum_map]
  have hst := ofNat_stage hN
  rw [lsum_congr (g := fun v => mulV c N v * mulV c' N (fun i => exp (ofNat N) i - v i)) _ (fun v hv => by
    have hvle := subs_le _ N v hv
    have hvz := subs_vanish _ N v hv
    have hprod : eval (gOf N v) * eval (gOf N (fun i => exp (ofNat N) i - v i)) = N := by
      rw [← eval_mul, gOf_mul_sub hvle, gOf_ofNat hN, eval_ofNat N hN]
    have hdiv : N / eval (gOf N v) = eval (gOf N (fun i => exp (ofNat N) i - v i)) :=
      Nat.div_eq_of_eq_mul_left (eval_pos _) (by rw [Nat.mul_comm]; exact hprod.symm)
    show mulN c (eval (gOf N v)) * mulN c' (N / eval (gOf N v)) = _
    rw [hdiv, mulN_gOf c hc hvz, mulN_gOf c' hc' (fun i hi => by rw [hst i hi]; exact Nat.zero_sub _)])]
  exact conv_vec c c' _ N

/-- The same in range form: `Σ_{d ≤ N, d ∣ N} f(d) g(N/d) = (c ⋆ c')(N)`. -/
theorem conv_range (c c' : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) (hc' : ∀ i, c' i 0 = 1) {N : Nat} (hN : 0 < N) :
    zsum (fun d => if N % d = 0 then mulN c d * mulN c' (N / d) else 0) N = mulN (cconv c c') N := by
  rw [← dsum_eq_range (fun d => mulN c d * mulN c' (N / d)) hN, conv_div c c' hc hc' hN]

end Cx

end TDLean.Constructive
