/-
  TDLean.Constructive.CxDHCoef -- **W1189: the Davenport–Heilbronn coefficients — `κ`, `a(n)` and the Dirichlet
  coefficients `c(n)` of `−f′/f`, with an interval certificate scheme (the DH control, step 2)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function `f(s) = Σ a(n) n^{−s}` is a function KNOWN TO
  VIOLATE ITS OWN Riemann hypothesis. It has a functional equation of ζ's kind but no Euler product. Moves
  W1188–W1192 use it to show that the Weil-positivity criterion of moves 16–18 is a real constraint which the
  functional equation alone does not imply. Nothing here says anything about ζ; RH stays open.

  * **`Cx.dhK`** `= (√(10 − 2√5) − 2)(√5 + 1)/4` (`= (√(10−2√5) − 2)/(√5 − 1) = tan θ ≈ 0.2840790438`, the DH
    constant; `Cx.dhK_alg`: `dhK·(√5 − 1) = √(10−2√5) − 2`), with `√5 = Cx.dhS5`, `√(10 − 2√5) = Cx.dhW5`
    (`R.sqrtP`), and the enclosure **`Cx.dhK_in`** (width `3·10⁻²¹`).
  * **`Cx.dhA n`**: the coefficients `a(n) = 1, κ, −κ, −1, 0` for `n ≡ 1, 2, 3, 4, 0 (mod 5)`; `Cx.dhA_in`.
  * **`Cx.cDH n`**: the coefficients of `−f′/f = Σ c(n) n^{−s}`, defined by the divisor recursion
    `c(n) = a(n) log n − Σ_{d | n, 1 < d < n} c(d) a(n/d)` (from `−f′ = (−f′/f)·f`, `a(1) = 1`; well-founded
    recursion). They are NOT supported on prime powers (`c(6) = (1 + κ²) log 6`).
  * The certificate scheme: `Cx.dhDSI`, `Cx.cStepI` (rounded interval recursion, `2⁻⁶⁰`), **`Cx.cDH_step`** and
    **`Cx.cDH_tab`**: a table `T` with `cOKB T LB n = true` for `2 ≤ n ≤ N`, and brackets `LB n ∋ log n`, give
    `c(n) ∈ T n` for `2 ≤ n ≤ N`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHConst
import TDLean.Constructive.CxPolyLow
import TDLean.Constructive.CxZFParts
import TDLean.Constructive.CxSpecGEnc
import TDLean.Constructive.CxWeilConst
import TDLean.Constructive.ArcSin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Interval inclusion -/

theorem dh_sub {x : R} {I J : Q × Q} (h : InIv x I) (h1 : Q.Le J.1 I.1) (h2 : Q.Le I.2 J.2) : InIv x J :=
  ⟨R.le_trans (R.ofQ_le h1) h.1, R.le_trans h.2 (R.ofQ_le h2)⟩

/-- `I ⊆ J`, as a Boolean. -/
def dhSubB (I J : Q × Q) : Bool := decide (Q.Le J.1 I.1) && decide (Q.Le I.2 J.2)

theorem dh_subB {x : R} {I J : Q × Q} (h : InIv x I) (hb : dhSubB I J = true) : InIv x J := by
  simp only [dhSubB, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact dh_sub h hb.1 hb.2

/-! ## Square roots -/

/-- `√y ∈ [a, b]` from `a² ≤ y ≤ b²` (`a, b > 0`). -/
theorem dh_sqrt_in {y : R} (hy : R.PosBound y) {Y : Q × Q} (hY : InIv y Y) {a b : Q} (ha : 0 < a.num)
    (hb : 0 < b.num) (h1 : Q.Le (a * a) Y.1) (h2 : Q.Le Y.2 (b * b)) : InIv (R.sqrtP y hy) (a, b) := by
  have hn : R.Le (R.ofQ 0) (R.sqrtP y hy) := R.exp_nonneg _
  have hsq := R.sqrtP_sq y hy
  exact ⟨R.le_of_sq_ge_q ha hn (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 a a)))
      (R.le_trans (R.ofQ_le h1) (R.le_trans hY.1 (R.le_of_eqv (R.eqv_symm hsq))))),
    R.le_of_sq_le_q hb hn (R.le_trans (R.le_of_eqv hsq) (R.le_trans hY.2
      (R.le_trans (R.ofQ_le h2) (R.le_of_eqv (ofQ_mul2 b b)))))⟩

def dhPB5 : R.PosBound (R.ofQ 5) := R.posBound_of_ge 0 (R.ofQ_le (by decide))

/-- **`√5`**. -/
def dhS5 : R := R.sqrtP (R.ofQ 5) dhPB5

abbrev dhS5I : Q × Q :=
  (⟨22360679774997896964090, 10000000000000000000000, by decide⟩,
   ⟨22360679774997896964093, 10000000000000000000000, by decide⟩)

theorem dhS5_in : InIv dhS5 dhS5I :=
  dh_sqrt_in dhPB5 (const_in 5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- `10 − 2√5`. -/
abbrev dhY5 : R := R.ofQ 10 + -(R.ofQ 2 * dhS5)

theorem dhY5_in : InIv dhY5 (iva (10, 10) (ivNegR (ivMulR (2, 2) dhS5I))) :=
  iva_spec (const_in _) (iv_in_negR (ivMulR_spec (const_in _) dhS5_in))

def dhPBY : R.PosBound dhY5 := R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (by decide +kernel)) dhY5_in.1)

/-- **`√(10 − 2√5)`**. -/
def dhW5 : R := R.sqrtP dhY5 dhPBY

abbrev dhW5I : Q × Q :=
  (⟨23511410091698925166746, 10000000000000000000000, by decide⟩,
   ⟨23511410091698925166751, 10000000000000000000000, by decide⟩)

theorem dhW5_in : InIv dhW5 dhW5I :=
  dh_sqrt_in dhPBY dhY5_in (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- **The DH constant** `κ = (√(10−2√5) − 2)(√5 + 1)/4 = (√(10−2√5) − 2)/(√5 − 1) = tan θ`. -/
def dhK : R := (dhW5 + R.ofQ (-2)) * (dhS5 + R.ofQ 1) * R.ofQ (invSucc 3)

abbrev dhKI : Q × Q :=
  (⟨2840790438404122960271, 10000000000000000000000, by decide⟩,
   ⟨2840790438404122960294, 10000000000000000000000, by decide⟩)

theorem dhK_in : InIv dhK dhKI :=
  dh_subB (ivMulR_spec (ivMulR_spec (iva_spec dhW5_in (const_in _)) (iva_spec dhS5_in (const_in _))) (const_in _))
    (by decide +kernel)

local macro "dq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (5 : Q).num = 5 from rfl,
    show (5 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl,
    show (-2 : Q).num = -2 from rfl, show (-2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-- **`κ(√5 − 1) = √(10 − 2√5) − 2`** (so `dhK` is the classical `(√(10−2√5) − 2)/(√5 − 1)`). -/
theorem dhK_alg : R.Eqv (dhK * (dhS5 + R.ofQ (-1))) (dhW5 + R.ofQ (-2)) := by
  have e1 : R.Eqv (dhK * (dhS5 + R.ofQ (-1)))
      ((dhW5 + R.ofQ (-2)) * (R.ofQ (invSucc 3) * (dhS5 * dhS5) + R.ofQ (-invSucc 3))) :=
    RE.eqv [dhW5, dhS5]
      (e1 := .mul (.mul (.mul (.add (.var 0) (.const (-2))) (.add (.var 1) (.const 1))) (.const (invSucc 3)))
        (.add (.var 1) (.const (-1))))
      (e2 := .mul (.add (.var 0) (.const (-2))) (.add (.mul (.const (invSucc 3)) (.mul (.var 1) (.var 1)))
        (.const (-invSucc 3)))) fun v => by dq
  refine R.eqv_trans e1 (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.sqrtP_sq _ _)) (R.eqv_refl _))) ?_)
  exact RE.eqv [dhW5] (e1 := .mul (.add (.var 0) (.const (-2))) (.add (.mul (.const (invSucc 3)) (.const 5))
      (.const (-invSucc 3)))) (e2 := .add (.var 0) (.const (-2))) fun _ => by dq

/-! ## The coefficients `a(n)` -/

/-- **`a(n)`**: `1, κ, −κ, −1, 0` for `n ≡ 1, 2, 3, 4, 0 (mod 5)`. -/
def dhAr : Nat → R
  | 1 => R.ofQ 1
  | 2 => dhK
  | 3 => -dhK
  | 4 => R.ofQ (-1)
  | _ => R.ofQ 0

def dhA (n : Nat) : R := dhAr (n % 5)

def dhAIr : Nat → Q × Q
  | 1 => (1, 1)
  | 2 => dhKI
  | 3 => ivNegR dhKI
  | 4 => (-1, -1)
  | _ => (0, 0)

def dhAI (n : Nat) : Q × Q := dhAIr (n % 5)

theorem dhAr_in : ∀ r, InIv (dhAr r) (dhAIr r)
  | 0 => const_in 0
  | 1 => const_in 1
  | 2 => dhK_in
  | 3 => iv_in_negR dhK_in
  | 4 => const_in (-1)
  | _ + 5 => const_in 0

theorem dhA_in (n : Nat) : InIv (dhA n) (dhAI n) := dhAr_in (n % 5)

/-! ## The coefficients of `−f′/f` -/

/-- `Σ_{d < k, 1 < d, d | n} c(d)·a(n/d)`. -/
def dhDS (n : Nat) (c : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | k + 1 => dhDS n c k + (if 1 < k ∧ n % k = 0 then c k * dhA (n / k) else R.ofQ 0)

/-- **`c(n)`, the Dirichlet coefficients of `−f′/f`**: `c(n) = a(n) log n − Σ_{d | n, 1 < d < n} c(d) a(n/d)`. -/
def cDH (n : Nat) : R :=
  dhA n * R.lnat (n - 1) + -(dhDS n (fun d => if h : d < n then cDH d else R.ofQ 0) n)
termination_by n
decreasing_by exact h

theorem cDH_eq (n : Nat) :
    cDH n = dhA n * R.lnat (n - 1) + -(dhDS n (fun d => if h : d < n then cDH d else R.ofQ 0) n) := by
  rw [cDH]

/-! ## The interval recursion -/

def dhDSI (n : Nat) (T : Nat → Q × Q) : Nat → Q × Q
  | 0 => (0, 0)
  | k + 1 => geRnd (iva (dhDSI n T k) (if 1 < k ∧ n % k = 0 then ivMulR (T k) (dhAI (n / k)) else (0, 0)))

theorem dhDS_in (n : Nat) (c : Nat → R) (T : Nat → Q × Q) :
    ∀ k, (∀ d, d < k → 1 < d → n % d = 0 → InIv (c d) (T d)) → InIv (dhDS n c k) (dhDSI n T k)
  | 0, _ => const_in 0
  | k + 1, h => by
    have ih := dhDS_in n c T k (fun d hd => h d (Nat.lt_succ_of_lt hd))
    show InIv (dhDS n c k + (if 1 < k ∧ n % k = 0 then c k * dhA (n / k) else R.ofQ 0))
      (geRnd (iva (dhDSI n T k) (if 1 < k ∧ n % k = 0 then ivMulR (T k) (dhAI (n / k)) else (0, 0))))
    refine geRnd_in (iva_spec ih ?_)
    by_cases hk : 1 < k ∧ n % k = 0
    · rw [if_pos hk, if_pos hk]; exact ivMulR_spec (h k (Nat.lt_succ_self k) hk.1 hk.2) (dhA_in _)
    · rw [if_neg hk, if_neg hk]; exact const_in 0

/-- The interval of `c(n)` from the table `T` (divisors) and the bracket `LB n ∋ log n`. -/
def cStepI (T LB : Nat → Q × Q) (n : Nat) : Q × Q :=
  geRnd (iva (geRnd (ivMulR (dhAI n) (LB n))) (ivNegR (dhDSI n T n)))

/-- **One step**: `c(n) ∈ cStepI T LB n` from the divisors' intervals and the bracket of `log n`. -/
theorem cDH_step (n : Nat) (T LB : Nat → Q × Q) (hL : InIv (R.lnat (n - 1)) (LB n))
    (hT : ∀ d, d < n → 1 < d → n % d = 0 → InIv (cDH d) (T d)) : InIv (cDH n) (cStepI T LB n) := by
  rw [cDH_eq]
  refine geRnd_in (iva_spec (geRnd_in (ivMulR_spec (dhA_in n) hL)) (iv_in_negR ?_))
  refine dhDS_in n _ T n (fun d hd h1 h2 => ?_)
  show InIv (if h : d < n then cDH d else R.ofQ 0) (T d)
  rw [dif_pos hd]; exact hT d hd h1 h2

/-- The table check at `n`. -/
def cOKB (T LB : Nat → Q × Q) (n : Nat) : Bool := dhSubB (cStepI T LB n) (T n)

theorem cDH_tab_aux (T LB : Nat → Q × Q) (N : Nat)
    (hL : ∀ n, 2 ≤ n → n ≤ N → InIv (R.lnat (n - 1)) (LB n))
    (hc : ∀ n, 2 ≤ n → n ≤ N → cOKB T LB n = true) :
    ∀ K n, n < K → 2 ≤ n → n ≤ N → InIv (cDH n) (T n)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | K + 1, n, h, h2, hN =>
    dh_subB (cDH_step n T LB (hL n h2 hN) (fun d hd h1 _ =>
      cDH_tab_aux T LB N hL hc K d (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ h)) h1
        (Nat.le_trans (Nat.le_of_lt hd) hN))) (hc n h2 hN)

/-- **The table certificate**: `c(n) ∈ T n` for `2 ≤ n ≤ N`. -/
theorem cDH_tab (T LB : Nat → Q × Q) (N : Nat)
    (hL : ∀ n, 2 ≤ n → n ≤ N → InIv (R.lnat (n - 1)) (LB n))
    (hc : ∀ n, 2 ≤ n → n ≤ N → cOKB T LB n = true) :
    ∀ n, 2 ≤ n → n ≤ N → InIv (cDH n) (T n) :=
  fun n => cDH_tab_aux T LB N hL hc (n + 1) n (Nat.lt_succ_self n)

end Cx

end TDLean.Constructive
