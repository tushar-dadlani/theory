import TDLean.Millennium.BSDSharp
import TDLean.Constructive.CxPsiGTail
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxLchDef
import TDLean.Factor.Reflection
import TDLean.Constructive.CxSelLow

/-!
# The Euler product of `L(E, s)` inside the Constructive tower, choice-free

**`euler_product_explicit`**: on `Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`,

  `‖Π_{i<I} (1 − a_{p_i} p_i^{−s} + 1_{p_i ∤ Δ} p_i^{1−2s}) · L(E, s) − 1‖`
  `≤ 2K_m(j+1)·(p_I − 1)^{−1/(j+1)}`,

so the partial products times `L` tend to `1` (`euler_product_small`), with `L = Lsharp` and the
factors in closed form (`facC`). Tier `[propext, Quot.sound]`. Inverse-free, like the tower's
`CxEuler.euler_product` for ζ; `Audit/BridgeBSDL.Lsharp_euler` is the classical `HasProd` form.

ζ's proof sieves one prime at a time and uses complete multiplicativity; `aₙ` is only
multiplicative, so this one goes through Dirichlet convolution of local data instead:

* rough series `L^{(I)} = Σ a^{(I)}_n n^{−s}`: the local data `cR` of `aₙ` with the first `I`
  primes switched off; Euler factors as finite Dirichlet series with local data `cF`
  (`1, −a_p, 1_{good} p` at `p_I`, `δ` elsewhere);
* **`cconv_step`**: `cF ⋆ cR^{(I)} = cR^{(I+1)}`: at `p_I` this is the recursion
  `a_{p^{k+2}} = a_p a_{p^{k+1}} − 1_{good} p a_{pᵏ}`; with `dmul_lim`, `dconv_int`, `conv_range`
  this is **`fac_rough`**: `F_{p_I} · L^{(I)} = L^{(I+1)}`, hence `eulP_mul`:
  `Π_{i<I} F_{p_i} · L = L^{(I)}`;
* the tail: `a^{(I)}_1 = 1` and `a^{(I)}_n = 0` for `1 < n < p_I` (`rough_coeff_small`: such
  `n` has a prime factor below `p_I`), so `L^{(I)} − 1` is a tail of an absolutely convergent
  series (`dclose`, `dlim_tail_R`);
* `fac_eq`: each factor series is `1 − a_p p^{−s} + 1_{good} p · p^{−2s}` (`cF_val`: its
  coefficients are `1, −a_p, 1_{good}p` at `1, p, p²` and `0` elsewhere).

The rough series and the factors reuse the divisor bound of `BSDSharp` (`dbound_gen`,
`mulN_pow_le`, `cR_maj`), and `|a_p| ≤ p` (`cF_bound`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Local data: the rough series and the Euler factors -/

section Local

variable (W : WeierstrassCurve ℤ)

/-- `δ k`: the local data of the constant `1`. -/
def dlt (k : ℕ) : ℤ := if k = 0 then 1 else 0

/-- The Euler polynomial `1 − a_p X + 1_{good} p X²`, as local data at `p`. -/
def fL (p k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 1 then -apZ W p else if k = 2 then (if goodZ W p then (p : ℤ) else 0)
  else 0

/-- **Rough local data**: `aₙ` with the first `I` primes switched off. -/
def cR (I i k : ℕ) : ℤ := if i < I then dlt k else cW W i k

/-- **The `I`-th Euler factor** as local data: the polynomial at `p_I`, `δ` elsewhere. -/
def cF (I i k : ℕ) : ℤ := if i = I then fL W (nthPrime I) k else dlt k

theorem lsum_delta_left (g : ℕ → ℤ) (e : ℕ) :
    lsum (fun k => dlt k * g (e - k)) (List.range (e + 1)) = g e := by
  rw [lsum_range_succ', lsum_range_congr (g := fun _ => (0 : ℤ)) _ fun k _ => by
    simp only [dlt, if_neg (Nat.succ_ne_zero k), Int.zero_mul], lsum_range_const, Int.mul_zero,
    Int.add_zero]
  change (if (0 : ℕ) = 0 then (1 : ℤ) else 0) * g (e - 0) = g e
  rw [if_pos rfl, Int.one_mul, Nat.sub_zero]

/-- **The Euler step on local data**: `f^{(I)} ⋆ a^{(I)} = a^{(I+1)}`; at `p_I` this is the
recursion of `a_{pᵏ}`. -/
theorem cconv_step (I i e : ℕ) : cconv (cF W I) (cR W I) i e = cR W (I + 1) i e := by
  unfold cconv
  rcases Nat.lt_trichotomy i I with h | rfl | h
  · simp only [cF, cR, if_neg (Nat.ne_of_lt h), if_pos h, if_pos (Nat.lt_succ_of_lt h)]
    exact lsum_delta_left dlt e
  · simp only [cF, cR, Nat.lt_irrefl, if_pos (Nat.lt_succ_self i), ↓reduceIte]
    -- `Σ_k f_k a_{e−k} = δ_e`, by the recursion
    match e with
    | 0 => rfl
    | 1 =>
      change fL W (nthPrime i) 0 * apkZ W (nthPrime i) 1 +
        (fL W (nthPrime i) 1 * apkZ W (nthPrime i) 0 + 0) = dlt 1
      simp only [fL, dlt, if_neg (show (1 : ℕ) ≠ 0 by omega), ↓reduceIte]
      change 1 * apZ W (nthPrime i) + (-apZ W (nthPrime i) * 1 + 0) = 0
      ring
    | k + 2 =>
      rw [lsum_range_succ', lsum_range_succ', lsum_range_succ', lsum_range_congr
        (g := fun _ => (0 : ℤ)) _ fun l _ => by
          simp only [fL, if_neg (show l + 1 + 1 + 1 ≠ 0 by omega),
            if_neg (show l + 1 + 1 + 1 ≠ 1 by omega), if_neg (show l + 1 + 1 + 1 ≠ 2 by omega),
            Int.zero_mul], lsum_range_const, Int.mul_zero, Int.add_zero]
      simp only [fL, dlt, cW, if_true, if_neg (show (1 : ℕ) ≠ 0 by omega),
        if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
        if_neg (show k + 2 ≠ 0 by omega), show k + 2 - 0 = k + 2 by rfl,
        show k + 2 - (0 + 1) = k + 1 by omega, show k + 2 - (0 + 1 + 1) = k by omega]
      change 1 * apkZ W (nthPrime i) (k + 2) + (-apZ W (nthPrime i) * apkZ W (nthPrime i) (k + 1) +
        ((if goodZ W (nthPrime i) then (nthPrime i : ℤ) else 0) * apkZ W (nthPrime i) k)) = 0
      rw [show apkZ W (nthPrime i) (k + 2) = apZ W (nthPrime i) * apkZ W (nthPrime i) (k + 1) -
        (if goodZ W (nthPrime i) then (nthPrime i : ℤ) else 0) * apkZ W (nthPrime i) k from rfl]
      ring
  · simp only [cF, cR, if_neg (Nat.ne_of_gt h), if_neg (Nat.not_lt_of_gt h),
      if_neg (show ¬ i < I + 1 by omega)]
    exact lsum_delta_left (cW W i) e

end Local

/-! ## 2. Bounds on the local data -/

section Bounds

variable (W : WeierstrassCurve ℤ)

theorem one_le_cMaj (m i k : ℕ) : 1 ≤ cMaj m i k := by
  unfold cMaj cid
  have h1 : (1 : ℤ) ≤ ((nthPrime i : ℤ) ^ k) ^ (m + 1) :=
    one_le_pow' (one_le_pow' (by have := (nthPrime_prime i).two_le; omega) k) _
  have h2 : (1 : ℤ) ≤ (if i < 4 ^ m then Bm m else 1) := by
    split
    · exact one_le_Bm m
    · exact Int.le_refl 1
  have := Int.mul_le_mul h1 h2 (by decide) (Int.le_trans (by decide) h1)
  rwa [Int.one_mul] at this

/-- The rough local data satisfy the local divisor bound. -/
theorem cR_maj (I m i k : ℕ) : (cR W I i k ^ 2) ^ m ≤ cMaj m i k := by
  unfold cR
  split
  · have h : (dlt k ^ 2) ^ m ≤ 1 := by
      unfold dlt; split
      · exact Int.le_of_eq (by rw [one_pow, one_pow])
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; exact Int.le_of_eq (pow_zero _)
        · rw [show ((0 : ℤ) ^ 2) ^ m = 0 by rw [zero_pow (by decide), zero_pow (by omega)]]
          decide
    exact Int.le_trans h (one_le_cMaj m i k)
  · exact local_maj W m i k

theorem zprod_single_le (q : ℤ) (hq : 1 ≤ q) (I : ℕ) : ∀ n,
    zprod (fun i => if i = I then q else 1) n ≤ q
  | 0 => hq
  | n + 1 => by
    change zprod _ n * (if n = I then q else 1) ≤ q
    have hall : ∀ n, zprod (fun i => if i = I then q else 1) n = if I < n then q else 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change zprod _ n * (if n = I then q else 1) = _
        rw [ih]
        by_cases h : n = I
        · subst h; rw [if_pos rfl, if_neg (Nat.lt_irrefl n), if_pos (Nat.lt_succ_self n),
            Int.one_mul]
        · rw [if_neg h, Int.mul_one]
          by_cases h' : I < n
          · rw [if_pos h', if_pos (Nat.lt_succ_of_lt h')]
          · rw [if_neg h', if_neg (by omega)]
    rw [show zprod (fun i => if i = I then q else 1) n * (if n = I then q else 1) =
      zprod (fun i => if i = I then q else 1) (n + 1) from rfl, hall]
    split
    · exact Int.le_refl q
    · exact hq

/-- The coefficients of the `I`-th Euler factor are at most `p_I`. -/
theorem cF_bound (I : ℕ) (n : ℕ) : ((mulN (cF W I) n).natAbs : ℤ) ≤ nthPrime I := by
  have hp := isPrime_nth I
  have hp1 : (1 : ℤ) ≤ nthPrime I := by have := hp.1; omega
  have hb := apZ_bound W hp
  refine Int.le_trans (mulN_abs_le (c' := fun i _ => if i = I then (nthPrime I : ℤ) else 1)
    (fun i k => ?_) n) (zprod_single_le _ hp1 I n)
  unfold cF
  by_cases hi : i = I
  · subst hi
    simp only [if_true]
    unfold fL
    split
    · constructor <;> omega
    split
    · constructor <;> omega
    split
    · split <;> constructor <;> omega
    · constructor <;> omega
  · simp only [if_neg hi]
    unfold dlt; split <;> constructor <;> omega

end Bounds

/-! ## 3. The series -/

section Series

variable (W : WeierstrassCurve ℤ)

/-- `Re s ≥ 1 + 1/(j+1)` follows from `ZSharp t j s`. -/
theorem zhalf_of_sharp {t j : ℕ} {s : Cx} (hs : ZSharp t j s) : ZHalf j s := by
  have h0 : Q.Le 0 (hq t) := by
    unfold Q.Le hq; simp only; change (0 : ℤ) * _ ≤ _ * 1; omega
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le h0)
    (R.le_refl _)) (R.le_refl _)) hs)
  exact RE.eqv [] (e1 := .add (.const 1) (.const (Q.invSucc j)))
    (e2 := .add (.add (.const 0) (.const 1)) (.const (Q.invSucc j))) fun _ => by qemS

/-- The terms of the rough series `L^{(I)}(s) = Σ a^{(I)}_n n^{−s}`. -/
abbrev rT (I : ℕ) (s : Cx) (n : ℕ) : Cx := cxInt (mulN (cR W I) (n + 1)) * npow s n

theorem rT_dbound (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    DBound (rT W I s) (2 * KmN (2 ^ t)) j :=
  dbound_gen (fun n => mulN (cR W I) n) t j
    (fun n => mulN_pow_le (cR W I) _ (cR_maj W I _) (Nat.succ_pos n)) hs

/-- The rough series. -/
def rough (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) : Cx := dLim (rT W I s) (rT_dbound W I t j hs)

theorem norm_cxInt_le {a : ℤ} {B : ℕ} (h : (a.natAbs : ℤ) ≤ B) :
    R.Le (norm (cxInt a)) (R.ofQ (mq B)) := by
  have e2 : R.Eqv (norm (ofR (R.ofQ (Q.ofInt a)))) (R.abs (R.ofQ (Q.ofInt a))) := norm_ofR _
  have hq : Q.Le (Q.abs (Q.ofInt a)) (mq B) := by
    unfold Q.Le Q.abs mq Q.ofInt; simp only
    change (a.natAbs : ℤ) * 1 ≤ (B : ℤ) * 1
    rw [Int.mul_one, Int.mul_one]; exact h
  exact R.le_of_eqv_of_le e2 (absQle hq)

/-- The terms of the `I`-th Euler factor, as a (finite) Dirichlet series. -/
abbrev fT (I : ℕ) (s : Cx) : ℕ → Cx := lchT (fun n => cxInt (mulN (cF W I) (n + 1))) s

theorem fT_dbound (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    DBound (fT W I s) (nthPrime I * 2) j :=
  lchT_dbound (fun n => norm_cxInt_le (cF_bound W I (n + 1))) (zhalf_of_sharp hs)

/-- **The `I`-th Euler factor** `1 − a_p p^{−s} + 1_{good} p^{1−2s}`, `p = p_I`, as a series. -/
def fac (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) : Cx := dLim (fT W I s) (fT_dbound W I t j hs)

/-- `n^{−s} m^{−s} = (nm)^{−s}`, in the tower's indexing. -/
theorem npow_mul' (s : Cx) {d e n : ℕ} (h : (d + 1) * (e + 1) = n + 1) :
    Eqv (npow s d * npow s e) (npow s n) := by
  have h' : d + e + d * e + 1 = n + 1 := by rw [← h]; ring
  have : d + e + d * e = n := by omega
  rw [← this]; exact npow_mul s d e

theorem cF_zero (I i : ℕ) : cF W I i 0 = 1 := by
  unfold cF fL dlt; split <;> rfl

theorem cR_zero (I i : ℕ) : cR W I i 0 = 1 := by
  unfold cR dlt; split
  · rfl
  · rfl

/-- **The Euler step**: `F_{p_I}(s) · L^{(I)}(s) = L^{(I+1)}(s)`. -/
theorem fac_rough (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    Eqv (fac W I t j hs * rough W I t j hs) (rough W (I + 1) t j hs) := by
  have hterm : ∀ n, Eqv (dconv (fT W I s) (rT W I s) n) (rT W (I + 1) s n) := fun n => by
    refine eqv_trans (dconv_int (fun m => mulN (cF W I) m) (fun m => mulN (cR W I) m)
      (npow s) (npow s) (npow s) (fun d e n h => npow_mul' s h) n) ?_
    rw [conv_range _ _ (cF_zero W I) (cR_zero W I) (Nat.succ_pos n)]
    rw [show cconv (cF W I) (cR W I) = cR W (I + 1) from
      funext fun i => funext fun e => cconv_step W I i e]
    exact eqv_refl _
  have hc : DBound (dconv (fT W I s) (rT W I s)) (2 * KmN (2 ^ t)) j := fun n =>
    R.le_of_eqv_of_le (norm_respects (hterm n)) (rT_dbound W (I + 1) t j hs n)
  exact eqv_trans (dmul_lim (fT_dbound W I t j hs) (rT_dbound W I t j hs) hc)
    (dLim_congr hc (rT_dbound W (I + 1) t j hs) hterm)

/-- The rough series at `I = 0` is `L(E, s)`. -/
theorem rough_zero (t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    Eqv (rough W 0 t j hs) (Lsharp W t j hs) :=
  dLim_congr (rT_dbound W 0 t j hs) (lT_dbound_sharp W t j hs) fun n => by
    have : cR W 0 = cW W := funext fun i => funext fun k => by
      unfold cR; rw [if_neg (Nat.not_lt_zero i)]
    change Eqv (cxInt (mulN (cR W 0) (n + 1)) * npow s n) (cxInt (mulN (cW W) (n + 1)) * npow s n)
    rw [this]; exact eqv_refl _

/-- The partial Euler product `Π_{i<I} F_{p_i}(s)`. -/
def eulP (t j : ℕ) {s : Cx} (hs : ZSharp t j s) : ℕ → Cx
  | 0 => ofR (R.ofQ 1)
  | I + 1 => eulP t j hs I * fac W I t j hs

/-- **`Π_{i<I} F_{p_i}(s) · L(E, s) = L^{(I)}(s)`.** -/
theorem eulP_mul (t j : ℕ) {s : Cx} (hs : ZSharp t j s) :
    ∀ I, Eqv (eulP W t j hs I * Lsharp W t j hs) (rough W I t j hs)
  | 0 => by
    change Eqv (ofR (R.ofQ 1) * Lsharp W t j hs) _
    refine eqv_trans ?_ (eqv_symm (rough_zero W t j hs))
    exact CE.eqv [Lsharp W t j hs] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)
  | I + 1 => by
    change Eqv ((eulP W t j hs I * fac W I t j hs) * Lsharp W t j hs) _
    refine eqv_trans ?_ (fac_rough W I t j hs)
    refine eqv_trans (CE.eqv [eulP W t j hs I, fac W I t j hs, Lsharp W t j hs]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)) ?_
    exact mul_respects (eqv_refl _) (eulP_mul t j hs I)

end Series

/-! ## 4. The tail: `L^{(I)}(s) − 1` only sees `n ≥ p_I` -/

/-- `cering`, tolerant of goals that close before `ring`. -/
macro "cering'" : tactic =>
  `(tactic| ((simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [Q.add_num, Q.add_den,
    Q.neg_num, Q.neg_den,
    Q.mul_num, Q.mul_den, mq, Q.ofInt, Q.invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl])
    <;> push_cast <;> ring))

section Tail

variable (W : WeierstrassCurve ℤ)

theorem zprod_zero_of {f : ℕ → ℤ} {i : ℕ} (hf : f i = 0) : ∀ n, i < n → zprod f n = 0
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    change zprod f n * f n = 0
    by_cases hi : i = n
    · subst hi; rw [hf, Int.mul_zero]
    · rw [zprod_zero_of hf n (by omega), Int.zero_mul]

/-- A number `m ≥ 2` has a prime factor among the first `m` primes. -/
theorem exists_exp_pos {m : ℕ} (hm : 2 ≤ m) : ∃ i, i < m ∧ 1 ≤ FactorGraph.exp (ofNat m) i := by
  by_cases h : ∃ i, i < m ∧ 1 ≤ FactorGraph.exp (ofNat m) i
  · exact h
  · exfalso
    have hst := ofNat_stage (show 0 < m by omega)
    have h1 : ofNat m = 1 := FactorGraph.ext fun i => by
      change FactorGraph.exp (ofNat m) i = FactorGraph.exp one i
      rw [FactorGraph.exp_one]
      by_cases hi : i < m
      · have : ¬ 1 ≤ FactorGraph.exp (ofNat m) i := fun h' => h ⟨i, hi, h'⟩
        omega
      · exact hst i (by omega)
    have := eval_ofNat m (by omega)
    rw [h1, eval_one] at this
    omega

/-- **The rough coefficients vanish on `1 < m < p_I`.** -/
theorem rough_coeff_small (I : ℕ) {m : ℕ} (h2 : 2 ≤ m) (hm : m < nthPrime I) :
    mulN (cR W I) m = 0 := by
  obtain ⟨i, him, he⟩ := exists_exp_pos h2
  have hdvd : nthPrime i ∣ m := by
    have := ZGraph.prime_dvd_eval he; rwa [eval_ofNat m (by omega)] at this
  have hle : nthPrime i ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hiI : i < I := by
    rcases Nat.lt_or_ge i I with h | h
    · exact h
    · exfalso
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := nthPrime_strictMono h'; omega
  unfold mulN mulV
  refine zprod_zero_of (i := i) ?_ m him
  show cR W I i (FactorGraph.exp (ofNat m) i) = 0
  unfold cR dlt
  rw [if_pos hiI, if_neg (by omega)]

theorem rough_coeff_one (I : ℕ) : mulN (cR W I) 1 = 1 := mulN_at_one _ (cR_zero W I)

/-- The partial sums of the rough series below `p_I` are `1`. -/
theorem rough_dsum (I : ℕ) (s : Cx) : ∀ N, N + 1 < nthPrime I →
    Eqv (dsum (rT W I s) N) (ofR (R.ofQ 1))
  | 0, _ => by
    change Eqv (cxInt (mulN (cR W I) 1) * npow s 0) _
    rw [rough_coeff_one]
    refine eqv_trans (mul_respects (eqv_refl _) (npow_zero s)) ?_
    exact CE.eqv [] (e1 := .mul (.const (Q.ofInt 1)) (.const 1)) (e2 := .const 1)
      (fun v => by cering') (fun v => by cering')
  | N + 1, h => by
    change Eqv (dsum (rT W I s) N + cxInt (mulN (cR W I) (N + 1 + 1)) * npow s (N + 1)) _
    rw [rough_coeff_small W I (by omega) (by omega)]
    refine eqv_trans (add_respects (rough_dsum I s N (by omega)) (eqv_refl _)) ?_
    exact CE.eqv [npow s (N + 1)] (e1 := .add (.const 1) (.mul (.const (Q.ofInt 0)) (.var 0)))
      (e2 := .const 1) (fun v => by cering) (fun v => by cering)

/-- A tail bound for `dLim`, with a real bound. -/
theorem dlim_tail_R {f : ℕ → Cx} {K j : ℕ} (hf : DBound f K j) (M : ℕ) {Y : R}
    (h : ∀ d, R.Le (norm (dsum f (M + d) + -dsum f M)) Y) :
    R.Le (norm (dLim f hf + -dsum f M)) Y :=
  R.le_of_le_add_small (c := 2) fun k => by
    have s := dLim_spec hf k (M + dμ K j k) (Nat.le_add_left _ _)
    have t := h (dμ K j k)
    have e : Eqv (dLim f hf + -dsum f M)
        (-(dsum f (M + dμ K j k) + -dLim f hf) + (dsum f (M + dμ K j k) + -dsum f M)) :=
      CE.eqv [dLim f hf, dsum f M, dsum f (M + dμ K j k)] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1))))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) s) t) (R.le_of_eqv ?_)))
    exact RE.eqv [Y] (e1 := .add (.const (Q.invSucc k + Q.invSucc k)) (.var 0))
      (e2 := .add (.var 0) (.const (Q.ofInt ((2 : Nat) : Int) * Q.invSucc k))) fun v => by qemS

/-- **The Euler product of `L(E, s)`, choice-free, with a rate**: on
`Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`,
`‖Π_{i<I} (1 − a_{p_i} p_i^{−s} + 1_{good} p_i^{1−2s}) · L(E, s) − 1‖`
`≤ 2K_m(j+1)·(p_I − 1)^{−1/(j+1)}`. -/
theorem euler_product (t j : ℕ) {s : Cx} (hs : ZSharp t j s) (I : ℕ) :
    R.Le (norm (eulP W t j hs I * Lsharp W t j hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * KmN (2 ^ t) * (j + 1))) *
        R.rpowNeg (R.ofQ (Q.invSucc j)) (nthPrime I - 2)) := by
  have hp2 := (nthPrime_prime I).two_le
  have hM : nthPrime I - 2 + 1 < nthPrime I := by omega
  have e : Eqv (eulP W t j hs I * Lsharp W t j hs + -ofR (R.ofQ 1))
      (rough W I t j hs + -dsum (rT W I s) (nthPrime I - 2)) :=
    add_respects (eulP_mul W t j hs I) (neg_respects (eqv_symm (rough_dsum W I s _ hM)))
  exact R.le_of_eqv_of_le (norm_respects e)
    (dlim_tail_R (rT_dbound W I t j hs) _ fun d =>
      dclose (rT_dbound W I t j hs) (Nat.le_add_right _ _))

end Tail

/-! ## 5. The Euler factors in closed form -/

section Factor

variable (W : WeierstrassCurve ℤ)

/-- `1_{good} p`. -/
def gW (p : ℕ) : ℤ := if goodZ W p then (p : ℤ) else 0

/-- The coefficients of `1 − a_p p^{−s} + 1_{good} p^{1−2s}`. -/
def vF (p m : ℕ) : ℤ :=
  if m = 1 then 1 else if m = p then -apZ W p else if m = p * p then gW W p else 0

theorem zprod_single_val (x : ℤ) (I : ℕ) : ∀ n,
    zprod (fun i => if i = I then x else 1) n = if I < n then x else 1
  | 0 => rfl
  | n + 1 => by
    change zprod _ n * (if n = I then x else 1) = _
    rw [zprod_single_val x I n]
    by_cases h : n = I
    · subst h; rw [if_pos rfl, if_neg (Nat.lt_irrefl n), if_pos (Nat.lt_succ_self n), Int.one_mul]
    · rw [if_neg h, Int.mul_one]
      by_cases h' : I < n
      · rw [if_pos h', if_pos (Nat.lt_succ_of_lt h')]
      · rw [if_neg h', if_neg (by omega)]

theorem exp_single_ne {I e i : ℕ} (h : i ≠ I) : FactorGraph.exp (single I e) i = 0 := by
  rw [exp_single, if_neg h]

/-- **The coefficients of the `I`-th Euler factor.** -/
theorem cF_val (I : ℕ) {m : ℕ} (hm : 1 ≤ m) : mulN (cF W I) m = vF W (nthPrime I) m := by
  set p := nthPrime I
  have hp2 : 2 ≤ p := (nthPrime_prime I).two_le
  have hIp : I < p := lt_nthPrime' I
  -- the exponent vectors of `1, p, p²`
  have hs : ∀ e, ofNat (p ^ e) = single I e := fun e => ofNat_prime_pow I e
  by_cases hex : ∃ i, i < m ∧ (i ≠ I ∧ 1 ≤ FactorGraph.exp (ofNat m) i)
  · obtain ⟨i, him, hiI, he⟩ := hex
    have h0 : mulN (cF W I) m = 0 := by
      unfold mulN mulV
      refine zprod_zero_of (i := i) ?_ m him
      change cF W I i (FactorGraph.exp (ofNat m) i) = 0
      unfold cF dlt; rw [if_neg hiI, if_neg (by omega)]
    rw [h0]
    have hnot : ∀ e, m ≠ p ^ e := by
      intro e he'
      rw [he', hs e, exp_single_ne hiI] at he; omega
    unfold vF
    rw [if_neg (by have := hnot 0; rwa [pow_zero] at this),
      if_neg (by have := hnot 1; rwa [pow_one] at this),
      if_neg (by have := hnot 2; rwa [sq] at this)]
  · -- `m = p^e`
    set e := FactorGraph.exp (ofNat m) I
    have hst := ofNat_stage (show 0 < m by omega)
    have hg : ofNat m = single I e := FactorGraph.ext fun i => by
      by_cases hi : i = I
      · subst hi; rw [exp_single, if_pos rfl]
      · rw [exp_single_ne hi]
        by_cases him : i < m
        · have : ¬ 1 ≤ FactorGraph.exp (ofNat m) i := fun h' => hex ⟨i, him, hi, h'⟩
          omega
        · exact hst i (by omega)
    have hmp : m = p ^ e := by
      have := eval_ofNat m (by omega); rw [hg, eval_single] at this; exact this.symm
    have hval : mulN (cF W I) m = if I < m then fL W p e else 1 := by
      unfold mulN mulV
      rw [hg]
      rw [zprod_congr m (g := fun i => if i = I then fL W p e else 1) fun i _ => by
        change cF W I i _ = if i = I then fL W p e else 1
        by_cases hi : i = I
        · rw [hi, if_pos rfl]; unfold cF; rw [exp_single, if_pos rfl, if_pos rfl]
        · rw [if_neg hi]; unfold cF; rw [exp_single_ne hi, if_neg hi]; rfl]
      exact zprod_single_val _ I m
    rw [hval]
    have hp1 : p ≠ 1 := by omega
    have hpp : p ≠ p * p := by
      intro h; have := Nat.mul_le_mul_left p hp2; omega
    have hp4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    match e, hmp with
    | 0, hmp =>
      rw [pow_zero] at hmp; subst hmp
      unfold vF; rw [if_pos rfl]; split <;> rfl
    | 1, hmp =>
      rw [pow_one] at hmp; subst hmp
      rw [if_pos hIp]; unfold vF fL; simp only [if_neg hp1, ↓reduceIte]
      rw [if_neg (show (1 : ℕ) ≠ 0 by decide)]
    | 2, hmp =>
      rw [sq] at hmp; subst hmp
      rw [if_pos (Nat.lt_of_lt_of_le hIp (Nat.le_mul_of_pos_right p (by omega)))]
      unfold vF fL
      simp only [if_neg (show p * p ≠ 1 by omega), if_neg (Ne.symm hpp), ↓reduceIte]
      rw [if_neg (show (2 : ℕ) ≠ 0 by decide), if_neg (show (2 : ℕ) ≠ 1 by decide)]; rfl
    | k + 3, hmp =>
      have hbig : p * p < m := by
        have h1 : 1 ≤ p ^ k := Nat.pow_pos (by omega)
        have h3 : p * p * 2 ≤ p * p * p := Nat.mul_le_mul_left _ hp2
        have h4 : p * p * p ≤ p ^ (k + 3) := by
          rw [pow_succ, pow_succ, pow_succ]
          have := Nat.mul_le_mul_right p (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p h1))
          rwa [Nat.one_mul] at this
        have h5 : p * p * 2 = p * p + p * p := by ring
        rw [hmp]; omega
      have hpp' : p < p * p := Nat.lt_of_le_of_ne (Nat.le_mul_of_pos_right p (by omega)) hpp
      have hIm : I < m := Nat.lt_trans hIp (Nat.lt_trans hpp' hbig)
      rw [if_pos hIm]
      unfold vF fL
      rw [if_neg (show m ≠ 1 by omega), if_neg (show m ≠ p by omega),
        if_neg (show m ≠ p * p by omega), if_neg (show k + 3 ≠ 0 by omega),
        if_neg (show k + 3 ≠ 1 by omega), if_neg (show k + 3 ≠ 2 by omega)]

/-- A sequence with a single nonzero term. -/
def sgl (a : ℕ) (x : Cx) (n : ℕ) : Cx := if n = a then x else ofR (R.ofQ 0)

theorem dsum_sgl_lt (a : ℕ) (x : Cx) : ∀ N, N < a → Eqv (dsum (sgl a x) N) (ofR (R.ofQ 0))
  | 0, h => by change Eqv (if 0 = a then x else _) _; rw [if_neg (by omega)]; exact eqv_refl _
  | N + 1, h => by
    change Eqv (dsum (sgl a x) N + (if N + 1 = a then x else _)) _
    rw [if_neg (by omega)]
    exact eqv_trans (add_respects (dsum_sgl_lt a x N (by omega)) (eqv_refl _))
      (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
        (fun v => by cering') (fun v => by cering'))

theorem dsum_sgl_ge (a : ℕ) (x : Cx) : ∀ N, a ≤ N → Eqv (dsum (sgl a x) N) x
  | 0, h => by
    change Eqv (if 0 = a then x else _) _; rw [if_pos (by omega)]; exact eqv_refl _
  | N + 1, h => by
    change Eqv (dsum (sgl a x) N + (if N + 1 = a then x else _)) _
    by_cases ha : N + 1 = a
    · rw [if_pos ha]
      refine eqv_trans (add_respects (dsum_sgl_lt a x N (by omega)) (eqv_refl _)) ?_
      exact CE.eqv [x] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        (fun v => by cering') (fun v => by cering')
    · rw [if_neg ha]
      refine eqv_trans (add_respects (dsum_sgl_ge a x N (by omega)) (eqv_refl _)) ?_
      exact CE.eqv [x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        (fun v => by cering') (fun v => by cering')

/-- The closed form `1 − a_p p^{−s} + 1_{good} p · p^{−2s}`
(tower indexing: `npow s (p−1) = p^{−s}`). -/
def facC (I : ℕ) (s : Cx) : Cx :=
  ofR (R.ofQ 1) + (cxInt (-apZ W (nthPrime I)) * npow s (nthPrime I - 1) +
    cxInt (gW W (nthPrime I)) * npow s (nthPrime I * nthPrime I - 1))

theorem fT_split (I : ℕ) (s : Cx) (n : ℕ) :
    Eqv (fT W I s n) (sgl 0 (ofR (R.ofQ 1)) n +
      (sgl (nthPrime I - 1) (cxInt (-apZ W (nthPrime I)) * npow s (nthPrime I - 1)) n +
        sgl (nthPrime I * nthPrime I - 1)
          (cxInt (gW W (nthPrime I)) * npow s (nthPrime I * nthPrime I - 1)) n)) := by
  have hp2 : 2 ≤ nthPrime I := (nthPrime_prime I).two_le
  change Eqv (cxInt (mulN (cF W I) (n + 1)) * npow s n) _
  rw [cF_val W I (by omega)]
  unfold vF sgl
  generalize nthPrime I = p at *
  have hp4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
  have hpp : p < p * p := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left p hp2)
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega)]
    refine eqv_trans (mul_respects (eqv_refl _) (npow_zero s)) ?_
    exact CE.eqv [] (e1 := .mul (.const (Q.ofInt 1)) (.const 1))
      (e2 := .add (.const 1) (.add (.const 0) (.const 0)))
      (fun v => by cering') (fun v => by cering')
  by_cases h1 : n = p - 1
  · subst h1
    rw [if_neg (by omega), if_pos (by omega), if_neg h0, if_pos rfl, if_neg (by omega)]
    exact CE.eqv [cxInt (-apZ W p) * npow s (p - 1)] (e1 := .var 0)
      (e2 := .add (.const 0) (.add (.var 0) (.const 0))) (fun v => by cering') (fun v => by cering')
  by_cases h2 : n = p * p - 1
  · subst h2
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h0, if_neg h1, if_pos rfl]
    exact CE.eqv [cxInt (gW W p) * npow s (p * p - 1)] (e1 := .var 0)
      (e2 := .add (.const 0) (.add (.const 0) (.var 0))) (fun v => by cering') (fun v => by cering')
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h0, if_neg h1, if_neg h2]
  exact CE.eqv [npow s n] (e1 := .mul (.const (Q.ofInt 0)) (.var 0))
    (e2 := .add (.const 0) (.add (.const 0) (.const 0))) (fun v => by cering') (fun v => by cering')

theorem dsum_fT (I : ℕ) (s : Cx) {N : ℕ} (hN : nthPrime I * nthPrime I - 1 ≤ N) :
    Eqv (dsum (fT W I s) N) (facC W I s) := by
  have hp2 : 2 ≤ nthPrime I := (nthPrime_prime I).two_le
  have hpp : nthPrime I ≤ nthPrime I * nthPrime I := Nat.le_mul_of_pos_right _ (by omega)
  refine eqv_trans (dsum_respects (fT_split W I s) N) ?_
  refine eqv_trans (dsum_add' _ _ N) ?_
  refine add_respects (dsum_sgl_ge _ _ N (Nat.zero_le _)) ?_
  refine eqv_trans (dsum_add' _ _ N) ?_
  exact add_respects (dsum_sgl_ge _ _ N (by omega)) (dsum_sgl_ge _ _ N hN)

/-- **Each Euler factor in closed form**: `F_{p_I}(s) = 1 − a_p p^{−s} + 1_{good} p · p^{−2s}`. -/
theorem fac_eq (I t j : ℕ) {s : Cx} (hs : ZSharp t j s) : Eqv (fac W I t j hs) (facC W I s) := by
  set N0 := nthPrime I * nthPrime I - 1
  have h : R.Le (norm (fac W I t j hs + -dsum (fT W I s) N0)) (R.ofQ 0) := by
    refine dlim_tail_R (fT_dbound W I t j hs) N0 fun d => ?_
    have e : Eqv (dsum (fT W I s) (N0 + d) + -dsum (fT W I s) N0) (ofR (R.ofQ 0)) := by
      refine eqv_trans (add_respects (dsum_fT W I s (Nat.le_add_right _ _))
        (neg_respects (dsum_fT W I s (Nat.le_refl _)))) ?_
      exact CE.eqv [facC W I s] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
        (fun v => by cering') (fun v => by cering')
    exact R.le_of_eqv_of_le (norm_respects e) norm_zero_le'
  exact eqv_trans (eqv_of_norm_sub h) (dsum_fT W I s (Nat.le_refl _))

/-- The partial Euler product in closed form,
`Π_{i<I} (1 − a_{p_i} p_i^{−s} + 1_{good} p_i^{1−2s})`. -/
def eulC (s : Cx) : ℕ → Cx
  | 0 => ofR (R.ofQ 1)
  | I + 1 => eulC s I * facC W I s

theorem eulP_eq (t j : ℕ) {s : Cx} (hs : ZSharp t j s) : ∀ I, Eqv (eulP W t j hs I) (eulC W s I)
  | 0 => eqv_refl _
  | I + 1 => mul_respects (eulP_eq t j hs I) (fac_eq W I t j hs)

/-- **The Euler product of `L(E, s)` in the Constructive tower, choice-free, with a rate**: on
`Re s ≥ 3/2 + 2^{−(t+1)} + 1/(j+1)`,
`‖Π_{i<I} (1 − a_{p_i} p_i^{−s} + 1_{good} p_i^{1−2s}) · L(E, s) − 1‖`
`≤ 2K_m(j+1)·(p_I − 1)^{−1/(j+1)}`. -/
theorem euler_product_explicit (t j : ℕ) {s : Cx} (hs : ZSharp t j s) (I : ℕ) :
    R.Le (norm (eulC W s I * Lsharp W t j hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * KmN (2 ^ t) * (j + 1))) *
        R.rpowNeg (R.ofQ (Q.invSucc j)) (nthPrime I - 2)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_symm (eulP_eq W t j hs I))
    (eqv_refl _)) (eqv_refl _))) (euler_product W t j hs I)

/-- **The partial products converge**: past `I = (k+1)^{j+1}` the error is at most
`2K_m(j+1)/(k+1)`. -/
theorem euler_product_small (t j : ℕ) {s : Cx} (hs : ZSharp t j s) (k I : ℕ)
    (hI : (k + 1) ^ (j + 1) ≤ I) :
    R.Le (norm (eulC W s I * Lsharp W t j hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * KmN (2 ^ t) * (j + 1))) * R.ofQ (Q.invSucc k)) := by
  have hp := lt_nthPrime' I
  have hp2 := (nthPrime_prime I).two_le
  refine R.le_trans (euler_product_explicit W t j hs I)
    (R.mul_le_mul_left' (R.ofQ_le (Q.ofInt_nonneg _)) (R.rpow_small j k _ (by omega)))

end Factor

end TDLean.Millennium.BSD.CF
