/-
  TDLean.Constructive.CxMulLoc -- **A2 (Selberg): the local data of `μ`, `ζ^{−1/2}` and friends**.

  * `cMu`: the local data of `μ`, and `mulN cMu = μ` (`mulN_cMu`).
  * Catalan numbers by their convolution recurrence (`cat_succ`), `0 ≤ C_m ≤ 4ᵐ`.
  * `aLoc k = 4ᵏ·[xᵏ](1 − x)^{1/2}` (`1`, then `−2C_{k−1}`): **`aLoc ⋆ aLoc = 4ᵉ·cMu`** (`aLoc_sq`), i.e. the
    coefficients of `ζ^{−1/2}` scaled by `4^{Ω(n)}` convolve to `4^{Ω(n)}μ(n)`; dominated by `bLoc k = 2·4^{k−1}`.
  * Restricting local data to the primes outside a set (`restr`) commutes with the Cauchy product (`cconv_restr`);
    pointwise products of local data give products of functions (`mulN_mul`); exponential data are
    multiplicative along divisor pairs (`mulN_div_exp`); `|mulN c| ≤ mulN c'` from local bounds (`mulN_abs_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMulFun
import TDLean.Core.Ring
import Mathlib.Tactic.Ring

namespace TDLean.Constructive

open TDLean.Factor TDLean.Factor.FactorGraph TDLean.NumberTheory TDLean.Factor.INF

namespace Cx

/-! ## Sums over ranges -/

theorem lsum_range_succ (f : Nat → Int) (n : Nat) : lsum f (List.range (n + 1)) = lsum f (List.range n) + f n := by
  rw [List.range_succ, lsum_append]; show _ + (f n + 0) = _; rw [Int.add_zero]

theorem lsum_range_succ' (f : Nat → Int) : ∀ n, lsum f (List.range (n + 1)) = f 0 + lsum (fun k => f (k + 1)) (List.range n)
  | 0 => by show f 0 + 0 = f 0 + 0; rfl
  | n + 1 => by
    rw [lsum_range_succ, lsum_range_succ' f n, lsum_range_succ, Int.add_assoc]

theorem lsum_range_congr {f g : Nat → Int} : ∀ n, (∀ k, k < n → f k = g k) → lsum f (List.range n) = lsum g (List.range n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [lsum_range_succ, lsum_range_succ, lsum_range_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem lsum_add (f g : Nat → Int) : ∀ l : List Nat, lsum (fun k => f k + g k) l = lsum f l + lsum g l
  | [] => rfl
  | a :: l => by
    show f a + g a + lsum _ l = f a + lsum f l + (g a + lsum g l)
    rw [lsum_add f g l]; ac_rfl

theorem lsum_range_add (f : Nat → Int) (a : Nat) : ∀ b,
    lsum f (List.range (a + b)) = lsum f (List.range a) + lsum (fun j => f (j + a)) (List.range b)
  | 0 => by show _ = _ + 0; rw [Int.add_zero]; rfl
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from rfl, lsum_range_succ, lsum_range_add f a b, lsum_range_succ, Int.add_assoc,
      Nat.add_comm b a]

theorem lsum_range_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    lsum (fun k => c * f k) (List.range n) = c * lsum f (List.range n) := lsum_mul_left c f _

/-! ## Möbius -/

/-- The local data of `μ`: `1, −1, 0, 0, …`. -/
def cMu (_ : Nat) (k : Nat) : Int := if k = 0 then 1 else if k = 1 then -1 else 0

theorem val_symOf (i : Nat) : ∀ k, val (symOf k) = cMu i k
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem zprod_val (f : Nat → Sym3) : ∀ n, val (prodSym f n) = zprod (fun i => val (f i)) n
  | 0 => rfl
  | n + 1 => by show val (Sym3.op _ _) = _ * _; rw [val_op, zprod_val f n]

/-- **`mulN cMu = μ`.** -/
theorem mulN_cMu {N : Nat} (hN : 0 < N) : mulN cMu N = muNat N := by
  show _ = val (muSym (ofNat N))
  rw [muSym_eq (ofNat_stage hN), zprod_val]
  exact zprod_congr N fun i _ => (val_symOf i _).symm

/-! ## Catalan numbers -/

/-- Catalan numbers up to `n` (course of values): `C₀ = 1`, `C_{m+1} = Σ_{i≤m} Cᵢ C_{m−i}`. -/
def catUpTo : Nat → Nat → Int
  | 0 => fun _ => 1
  | n + 1 => fun m => if m ≤ n then catUpTo n m else lsum (fun i => catUpTo n i * catUpTo n (n - i)) (List.range (n + 1))

/-- **The Catalan numbers.** -/
def cat (m : Nat) : Int := catUpTo m m

theorem catUpTo_eq : ∀ n m, m ≤ n → catUpTo n m = cat m
  | 0, m, h => by rw [Nat.le_zero.mp h]; rfl
  | n + 1, m, h => by
    by_cases hm : m ≤ n
    · show (if m ≤ n then _ else _) = _; rw [if_pos hm]; exact catUpTo_eq n m hm
    · have : m = n + 1 := by omega
      subst this; rfl

theorem cat_zero : cat 0 = 1 := rfl

/-- **`C_{m+1} = Σ_{i≤m} Cᵢ C_{m−i}`.** -/
theorem cat_succ (m : Nat) : cat (m + 1) = lsum (fun i => cat i * cat (m - i)) (List.range (m + 1)) := by
  show (if m + 1 ≤ m then _ else _) = _
  rw [if_neg (by omega)]
  exact lsum_range_congr _ fun i hi => by rw [catUpTo_eq m i (by omega), catUpTo_eq m (m - i) (by omega)]

theorem lsum_range_nonneg {f : Nat → Int} : ∀ n, (∀ k, k < n → 0 ≤ f k) → 0 ≤ lsum f (List.range n)
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    rw [lsum_range_succ]; exact Int.add_nonneg (lsum_range_nonneg n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem lsum_range_le {f g : Nat → Int} : ∀ n, (∀ k, k < n → f k ≤ g k) → lsum f (List.range n) ≤ lsum g (List.range n)
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    rw [lsum_range_succ, lsum_range_succ]
    exact Int.add_le_add (lsum_range_le n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem lsum_range_const (c : Int) : ∀ n, lsum (fun _ => c) (List.range n) = n * c
  | 0 => by show (0 : Int) = (0 : Nat) * c; rw [Int.ofNat_zero, Int.zero_mul]
  | n + 1 => by
    rw [lsum_range_succ, lsum_range_const c n, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem cat_nonneg : ∀ n m, m ≤ n → 0 ≤ cat m
  | 0, m, h => by rw [Nat.le_zero.mp h]; decide
  | n + 1, m, h => by
    by_cases hm : m ≤ n
    · exact cat_nonneg n m hm
    · have hm' : m = n + 1 := by omega
      subst hm'
      rw [cat_succ]; exact lsum_range_nonneg _ fun k hk => Int.mul_nonneg (cat_nonneg n k (by omega)) (cat_nonneg n (n - k) (by omega))

theorem cat_nn (m : Nat) : 0 ≤ cat m := cat_nonneg m m (Nat.le_refl m)

/-- Reindexing a triangle: `Σ_{m≤N} Σ_{i≤m} g(i, m−i) = Σ_{i≤N} Σ_{j≤N−i} g(i, j)`. -/
theorem tri_reindex (g : Nat → Nat → Int) : ∀ N,
    lsum (fun m => lsum (fun i => g i (m - i)) (List.range (m + 1))) (List.range (N + 1)) =
      lsum (fun i => lsum (fun j => g i j) (List.range (N - i + 1))) (List.range (N + 1))
  | 0 => rfl
  | N + 1 => by
    rw [lsum_range_succ, tri_reindex g N, lsum_range_succ (fun i => lsum (fun j => g i j) (List.range (N + 1 - i + 1))),
      lsum_range_succ (fun i => g i (N + 1 - i))]
    rw [lsum_range_congr (f := fun i => lsum (fun j => g i j) (List.range (N + 1 - i + 1)))
      (g := fun i => lsum (fun j => g i j) (List.range (N - i + 1)) + g i (N + 1 - i)) _ fun i hi => by
        dsimp only
        rw [show N + 1 - i + 1 = (N - i + 1) + 1 by omega, lsum_range_succ]; congr 2; omega]
    rw [lsum_add]
    rw [Nat.sub_self, show lsum (fun j => g (N + 1) j) (List.range (0 + 1)) = g (N + 1) 0 + 0 from rfl, Int.add_zero,
      Int.add_assoc]

/-- A triangle of nonnegative terms is at most the square: `4ᴺ Σ_{i+j≤N} CᵢCⱼ4^{N−i−j} ≤ (Σ_{i≤N} Cᵢ4^{N−i})²`. -/
theorem lsum_sq (f : Nat → Int) (n : Nat) :
    lsum f (List.range n) * lsum f (List.range n) = lsum (fun i => lsum (fun j => f i * f j) (List.range n)) (List.range n) := by
  rw [← lsum_mul_right]
  exact lsum_congr _ fun i _ => (lsum_mul_left (f i) f _).symm

/-- **`Σ_{m≤N} C_m 4^{N−m} ≤ 2·4ᴺ`**, from `C(x) = 1 + xC(x)²` at `x = 1/4`. -/
theorem cat_W : ∀ N, lsum (fun m => cat m * 4 ^ (N - m)) (List.range (N + 1)) ≤ 2 * 4 ^ N
  | 0 => by decide
  | N + 1 => by
    have ih := cat_W N
    -- the shifted sum is the triangle
    have hshift : lsum (fun m => cat m * 4 ^ (N + 1 - m)) (List.range (N + 1 + 1)) =
        4 ^ (N + 1) + lsum (fun m => lsum (fun i => cat i * cat (m - i) * 4 ^ (N - m)) (List.range (m + 1))) (List.range (N + 1)) := by
      rw [lsum_range_succ']
      congr 1
      · rw [cat_zero, Nat.sub_zero, Int.one_mul]
      refine lsum_range_congr _ fun m hm => ?_
      rw [show N + 1 - (m + 1) = N - m by omega, cat_succ, ← lsum_mul_right]
    rw [hshift]
    have htri := tri_reindex (fun i j => cat i * cat j * 4 ^ (N - (i + j))) N
    have hfix : lsum (fun m => lsum (fun i => cat i * cat (m - i) * 4 ^ (N - m)) (List.range (m + 1))) (List.range (N + 1)) =
        lsum (fun m => lsum (fun i => (fun i j => cat i * cat j * 4 ^ (N - (i + j))) i (m - i)) (List.range (m + 1)))
          (List.range (N + 1)) :=
      lsum_range_congr _ fun m _ => lsum_range_congr _ fun i hi => by
        show _ = cat i * cat (m - i) * 4 ^ (N - (i + (m - i))); rw [show i + (m - i) = m by omega]
    rw [hfix, htri]
    -- bound by the square
    have hsq : 4 ^ N * lsum (fun i => lsum (fun j => cat i * cat j * 4 ^ (N - (i + j))) (List.range (N - i + 1))) (List.range (N + 1)) ≤
        lsum (fun m => cat m * 4 ^ (N - m)) (List.range (N + 1)) * lsum (fun m => cat m * 4 ^ (N - m)) (List.range (N + 1)) := by
      rw [lsum_sq, ← lsum_range_mul_left]
      refine lsum_range_le _ fun i hi => ?_
      rw [← lsum_range_mul_left]
      have hsplit : lsum (fun j => cat i * 4 ^ (N - i) * (cat j * 4 ^ (N - j))) (List.range (N + 1)) =
          lsum (fun j => cat i * 4 ^ (N - i) * (cat j * 4 ^ (N - j))) (List.range (N - i + 1)) +
          lsum (fun j => cat i * 4 ^ (N - i) * (cat (j + (N - i + 1)) * 4 ^ (N - (j + (N - i + 1))))) (List.range i) := by
        rw [← lsum_range_add _ (N - i + 1) i, show N - i + 1 + i = N + 1 by omega]
      rw [hsplit]
      refine Int.le_trans (lsum_range_le _ fun j hj => Int.le_of_eq ?_) (Int.le_add_of_nonneg_right (lsum_range_nonneg _ fun j _ =>
        Int.mul_nonneg (Int.mul_nonneg (cat_nn _) (Int.pow_nonneg (by decide))) (Int.mul_nonneg (cat_nn _) (Int.pow_nonneg (by decide)))))
      have : (4 : Int) ^ N * 4 ^ (N - (i + j)) = 4 ^ (N - i) * 4 ^ (N - j) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      calc (4 : Int) ^ N * (cat i * cat j * 4 ^ (N - (i + j))) = cat i * cat j * (4 ^ N * 4 ^ (N - (i + j))) := by iring
        _ = _ := by rw [this]; iring
    have h4 : (0 : Int) < 4 ^ N := Int.pow_pos (by decide)
    have hW0 : 0 ≤ lsum (fun m => cat m * 4 ^ (N - m)) (List.range (N + 1)) :=
      lsum_range_nonneg _ fun m _ => Int.mul_nonneg (cat_nn m) (Int.pow_nonneg (by decide))
    have hsq2 := Int.le_trans hsq (Int.mul_le_mul ih ih hW0 (by omega))
    have : lsum (fun i => lsum (fun j => cat i * cat j * 4 ^ (N - (i + j))) (List.range (N - i + 1))) (List.range (N + 1)) ≤ 4 ^ (N + 1) := by
      refine Int.le_of_mul_le_mul_left ?_ h4
      calc _ ≤ 2 * 4 ^ N * (2 * 4 ^ N) := hsq2
        _ = 4 ^ N * 4 ^ (N + 1) := by rw [Int.pow_succ]; iring
    rw [Int.pow_succ] at this ⊢
    omega

/-- **`0 ≤ C_m ≤ 2·4ᵐ`.** -/
theorem cat_le (m : Nat) : cat m ≤ 2 * 4 ^ m := by
  refine Int.le_trans ?_ (cat_W m)
  rw [lsum_range_succ, Nat.sub_self, Int.pow_zero, Int.mul_one]
  exact Int.le_add_of_nonneg_left (lsum_range_nonneg _ fun k _ => Int.mul_nonneg (cat_nn k) (Int.pow_nonneg (by decide)))

/-! ## The coefficients of `ζ^{−1/2}` -/

/-- **`4ᵏ·[xᵏ](1 − x)^{1/2}`**: `1`, then `−2C_{k−1}`. -/
def aLoc (_ : Nat) (k : Nat) : Int := if k = 0 then 1 else -2 * cat (k - 1)

/-- **`aLoc ⋆ aLoc = 4ᵉ·cMu`**: `((1 − 4x)^{1/2})² = 1 − 4x`. -/
theorem aLoc_sq (i : Nat) : ∀ e, cconv aLoc aLoc i e = 4 ^ e * cMu i e
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    unfold cconv
    rw [lsum_range_succ', lsum_range_succ]
    have hmid : lsum (fun k => aLoc i (k + 1) * aLoc i (m + 2 - (k + 1))) (List.range (m + 1)) = 4 * cat (m + 1) := by
      rw [cat_succ, ← lsum_range_mul_left]
      refine lsum_range_congr _ fun k hk => ?_
      show (if k + 1 = 0 then 1 else -2 * cat (k + 1 - 1)) * (if m + 2 - (k + 1) = 0 then 1 else -2 * cat (m + 2 - (k + 1) - 1)) = _
      rw [if_neg (by omega), if_neg (by omega), show k + 1 - 1 = k by omega, show m + 2 - (k + 1) - 1 = m - k by omega]
      iring
    rw [hmid]
    show (if (0:Nat) = 0 then (1:Int) else -2 * cat (0 - 1)) * (if m + 2 - 0 = 0 then 1 else -2 * cat (m + 2 - 0 - 1)) + (4 * cat (m + 1) +
      (if m + 1 + 1 = 0 then 1 else -2 * cat (m + 1 + 1 - 1)) * (if m + 2 - (m + 1 + 1) = 0 then 1 else -2 * cat (m + 2 - (m + 1 + 1) - 1))) =
      4 ^ (m + 2) * (if m + 2 = 0 then 1 else if m + 2 = 1 then -1 else 0)
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      show m + 2 - 0 - 1 = m + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega]
    iring

/-- The dominating local data: `1, 2, 4², 4³, …`. -/
def bLoc (_ : Nat) (k : Nat) : Int := if k = 0 then 1 else if k = 1 then 2 else 4 ^ k

theorem aLoc_le (i k : Nat) : -bLoc i k ≤ aLoc i k ∧ aLoc i k ≤ bLoc i k := by
  unfold aLoc bLoc
  by_cases h0 : k = 0
  · rw [if_pos h0, if_pos h0]; exact ⟨by decide, by decide⟩
  · rw [if_neg h0, if_neg h0]
    have hc := cat_nn (k - 1)
    by_cases h1 : k = 1
    · subst h1; rw [if_pos rfl]; exact ⟨by decide, by decide⟩
    · rw [if_neg h1]
      have hle := cat_le (k - 1)
      have : (4 : Int) ^ k = 4 * 4 ^ (k - 1) := by
        rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
      have hp : (0 : Int) ≤ 4 ^ k := Int.pow_nonneg (by decide)
      constructor <;> omega

/-! ## Operations on local data -/

/-- Local data with the primes in `S` removed. -/
def restr (S : Nat → Bool) (c : Nat → Nat → Int) (i k : Nat) : Int := if S i then (if k = 0 then 1 else 0) else c i k

theorem cconv_unit (e : Nat) :
    lsum (fun k => (if k = 0 then (1 : Int) else 0) * (if e - k = 0 then 1 else 0)) (List.range (e + 1)) = if e = 0 then 1 else 0 := by
  rw [lsum_range_succ']
  rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun k _ => by rw [if_neg (by omega), Int.zero_mul], lsum_range_const,
    Int.mul_zero, Int.add_zero, if_pos rfl, Int.one_mul, Nat.sub_zero]

/-- **Restriction commutes with the Cauchy product.** -/
theorem cconv_restr (S : Nat → Bool) (c c' : Nat → Nat → Int) (i e : Nat) :
    cconv (restr S c) (restr S c') i e = restr S (cconv c c') i e := by
  unfold cconv restr
  by_cases h : S i = true
  · simp only [h, if_true]; exact cconv_unit e
  · simp only [h]; rfl

theorem zprod_mul (f g : Nat → Int) : ∀ n, zprod (fun i => f i * g i) n = zprod f n * zprod g n
  | 0 => rfl
  | n + 1 => by show zprod _ n * (f n * g n) = zprod f n * f n * (zprod g n * g n); rw [zprod_mul f g n]; iring

/-- **Pointwise products of local data.** -/
theorem mulN_mul (c c' : Nat → Nat → Int) (N : Nat) :
    mulN (fun i k => c i k * c' i k) N = mulN c N * mulN c' N := zprod_mul _ _ N

theorem zprod_natAbs_le {f g : Nat → Int} (h : ∀ i, ((f i).natAbs : Int) ≤ g i) : ∀ n, ((zprod f n).natAbs : Int) ≤ zprod g n
  | 0 => show ((1:Int).natAbs : Int) ≤ 1 from Int.le_refl _
  | n + 1 => by
    show (((zprod f n) * f n).natAbs : Int) ≤ zprod g n * g n
    rw [Int.natAbs_mul, Int.natCast_mul]
    exact Int.mul_le_mul (zprod_natAbs_le h n) (h n) (Int.ofNat_nonneg _)
      (Int.le_trans (Int.ofNat_nonneg _) (zprod_natAbs_le h n))

/-- **`|mulN c| ≤ mulN c'`** from local bounds. -/
theorem mulN_abs_le {c c' : Nat → Nat → Int} (h : ∀ i k, -c' i k ≤ c i k ∧ c i k ≤ c' i k) (N : Nat) :
    ((mulN c N).natAbs : Int) ≤ mulN c' N :=
  zprod_natAbs_le (fun i => by have := h i (exp (ofNat N) i); omega) N

theorem zprod_add_exp (c : Nat → Nat → Int) (hexp : ∀ i k l, c i (k + l) = c i k * c i l) (v w : Nat → Nat) : ∀ n,
    mulV c n (fun i => v i + w i) = mulV c n v * mulV c n w
  | 0 => rfl
  | n + 1 => by
    show zprod _ n * c n (v n + w n) = zprod _ n * c n (v n) * (zprod _ n * c n (w n))
    have := zprod_add_exp c hexp v w n
    unfold mulV at this
    rw [this, hexp]; iring

/-- **Exponential local data are multiplicative along divisor pairs**: `f(d) f(N/d) = f(N)`. -/
theorem mulN_div_exp (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) (hexp : ∀ i k l, c i (k + l) = c i k * c i l) {N d : Nat}
    (hN : 0 < N) (hd : d ∣ N) : mulN c d * mulN c (N / d) = mulN c N := by
  have hmem := (mem_divList hN d).mpr hd
  unfold divList at hmem
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
  have hst := ofNat_stage hN
  have hvle := subs_le _ N v hv
  have hvz := subs_vanish _ N v hv
  have hprod : eval (gOf N v) * eval (gOf N (fun i => exp (ofNat N) i - v i)) = N := by
    rw [← eval_mul, gOf_mul_sub hvle, gOf_ofNat hN, eval_ofNat N hN]
  have hdiv : N / eval (gOf N v) = eval (gOf N (fun i => exp (ofNat N) i - v i)) :=
    Nat.div_eq_of_eq_mul_left (eval_pos _) (by rw [Nat.mul_comm]; exact hprod.symm)
  rw [hdiv, mulN_gOf c hc hvz, mulN_gOf c hc (fun i hi => by rw [hst i hi]; exact Nat.zero_sub _), ← zprod_add_exp c hexp]
  exact mulV_congr c fun i _ => by have := hvle i; omega

/-- `4^{Ω(n)}` as local data. -/
def c4 (_ : Nat) (k : Nat) : Int := 4 ^ k

theorem c4_exp (i k l : Nat) : c4 i (k + l) = c4 i k * c4 i l := Int.pow_add 4 k l

theorem mulN_pos_of {c : Nat → Nat → Int} (h : ∀ i k, 0 < c i k) (N : Nat) : 0 < mulN c N := by
  unfold mulN mulV
  generalize exp (ofNat N) = v
  induction N with
  | zero => show (0:Int) < 1; decide
  | succ n ih => exact Int.mul_pos ih (h n (v n))

end Cx

end TDLean.Constructive
