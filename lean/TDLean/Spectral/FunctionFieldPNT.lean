/-
  TDLean.Spectral.FunctionFieldPNT

  ORACLE: spectral-theory/FunctionFieldPNT.v

  WHAT IS PROVED. All 8 Rocq results and the definitions `powq`, `Jff`. With
  `J_q(n) = (q^· ∗ μ)(n) = Σ_{d ∣ n} q^d μ(n/d)`:
  * `ff_count`: `Σ_{d ∣ n} J_q(d) = q^n` for `n ≥ 1` (Möbius inversion);
  * `Jff_R`: the real divisor-sum form of `J_q(n)`;
  * `ff_error`: `|J_q(n) − q^n| ≤ n·q^{⌊n/2⌋}` for `q ≥ 2`, `n ≥ 1`;
  * `B_cv0`: `n·q^{−(n − ⌊n/2⌋)} → 0`; `ff_pnt`: `J_q(n)/q^n → 1`.
  Plus the `Rls` helpers `Rls_add`, `Rls_minus`, `Rls_const`.

  TRANSCRIPTION. `Rls l f` is `RealMobius.Rls`, `divisors` is `VonMangoldtGlobal.divisors`
  (`= Nat.divisors`, `RealMobius.Rls_divisors`), `dconv`/`mu`/`done` are `DirichletConv`'s,
  `IZR`/`INR` are casts, `Un_cv` is `Tendsto … atTop (𝓝 ·)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `toAF_Jff`: `toAF (Jff q) = toAF (powq q) * μ` in `ArithmeticFunction ℤ`;
  * `ff_count_divisors`: `Σ_{d ∈ n.divisors} J_q(d) = q^n`
    (`ArithmeticFunction.moebius_mul_coe_zeta`);
  * `Jff_eq_sum_divisors`: `J_q(n) = Σ_{d ∈ n.divisors} q^d μ(n/d)` with mathlib's `μ`.

  FINDINGS. All true; nothing vacuous. The names over-claim: the file never mentions `F_q[t]`
  or polynomials. `J_q(n)` is DEFINED as the Möbius sum; that it equals `n` times the number of
  monic irreducibles of degree `n` over `F_q` (Gauss's count) is neither proved in Rocq nor
  here (mathlib has no such count). "Proved by a pure group action" is also inaccurate: the
  proof is Möbius inversion plus the trivial bound `|μ| ≤ 1`; no group acts. So `ff_pnt` is the
  arithmetic statement `(q^· ∗ μ)(n) ~ q^n`. Axioms: the standard three.
-/
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.MobiusBound
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MuLog
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.CEulerProductFull
import TDLean.Spectral.ZetaSquareAnalytic
import TDLean.Spectral.GammaFunction

namespace TDLean.Spectral.FunctionFieldPNT

open Filter Topology Finset
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_divisors)
open TDLean.Spectral.DirichletConv (dconv mu done toAF toAF_dconv toAF_mu toAF_done
  toAF_apply_of_pos dconv_eq_mul dconv_eq_sum_divisors mu_eq_moebius)

/-! ## `Rls` helpers -/

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : Rls_add. -/
theorem Rls_add (l : List ℕ) (f g : ℕ → ℝ) : Rls l (fun x => f x + g x) = Rls l f + Rls l g := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : Rls_minus. -/
theorem Rls_minus (l : List ℕ) (f g : ℕ → ℝ) :
    Rls l (fun x => f x - g x) = Rls l f - Rls l g := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : Rls_const. -/
theorem Rls_const (l : List ℕ) (c : ℝ) : Rls l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, ih, List.length_cons]; push_cast; ring

/-! ## The arithmetic functions -/

/-- ORACLE (definition): spectral-theory/FunctionFieldPNT.v : powq. `n ↦ q^n`. -/
def powq (q n : ℕ) : ℤ := ((q ^ n : ℕ) : ℤ)

/-- ORACLE (definition): spectral-theory/FunctionFieldPNT.v : Jff. `J_q = q^· ∗ μ`. -/
def Jff (q : ℕ) : ℕ → ℤ := dconv (powq q) mu

/-- `J_q` in mathlib's `ArithmeticFunction ℤ`: `toAF J_q = toAF q^· * μ`. -/
theorem toAF_Jff (q : ℕ) : toAF (Jff q) = toAF (powq q) * ArithmeticFunction.moebius := by
  rw [Jff, toAF_dconv, toAF_mu]

/-- `J_q(n) = Σ_{d ∣ n} q^d μ(n/d)` with mathlib's `μ` (every `n`). -/
theorem Jff_eq_sum_divisors (q n : ℕ) :
    Jff q n = ∑ d ∈ n.divisors, ((q ^ d : ℕ) : ℤ) * ArithmeticFunction.moebius (n / d) := by
  rw [Jff, dconv_eq_sum_divisors]
  exact sum_congr rfl fun d _ => by rw [powq, mu_eq_moebius]

/-! ## (1) the exact count -/

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : ff_count.
`Σ_{d ∣ n} J_q(d) = q^n` for `n ≥ 1` (Möbius inversion). -/
theorem ff_count (q n : ℕ) (hn : 1 ≤ n) : dconv (Jff q) done n = powq q n := by
  rw [dconv_eq_mul, toAF_Jff, toAF_done, mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta,
    mul_one, toAF_apply_of_pos _ hn]

/-- `ff_count` over `Nat.divisors`: `Σ_{d ∈ n.divisors} J_q(d) = q^n`, `n ≥ 1`. -/
theorem ff_count_divisors (q n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, Jff q d = ((q ^ n : ℕ) : ℤ) := by
  have h := ff_count q n hn
  rw [dconv_eq_sum_divisors] at h
  simpa [done, powq] using h

/-! ## (2) the real divisor form -/

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : Jff_R. -/
theorem Jff_R (q n : ℕ) (_hn : 1 ≤ n) :
    (Jff q n : ℝ) = Rls (VonMangoldtGlobal.divisors n)
      (fun d => ((q ^ d : ℕ) : ℝ) * (mu (n / d) : ℝ)) := by
  rw [Rls_divisors, Jff, dconv_eq_sum_divisors]
  push_cast [powq]
  rfl

/-! ## (3) the error bound -/

theorem proper_divisor_le_half {n d : ℕ} (hd : d ∈ n.properDivisors) : d ≤ n / 2 := by
  obtain ⟨⟨k, rfl⟩, hlt⟩ := Nat.mem_properDivisors.1 hd
  have hk : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hlt
    · simp at hlt
    · omega
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : ff_error.
`|J_q(n) − q^n| ≤ n·q^{⌊n/2⌋}` for `q ≥ 2`, `n ≥ 1`. -/
theorem ff_error (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    |(Jff q n : ℝ) - ((q ^ n : ℕ) : ℝ)| ≤ (n : ℝ) * ((q ^ (n / 2) : ℕ) : ℝ) := by
  have hJ : (Jff q n : ℝ) = ∑ d ∈ n.divisors,
      ((q ^ d : ℕ) : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ) := by
    rw [Jff_eq_sum_divisors]; push_cast; rfl
  rw [hJ, ← Nat.cons_self_properDivisors (by omega), sum_cons, Nat.div_self (by omega),
    ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one, add_sub_cancel_left]
  calc |∑ d ∈ n.properDivisors, ((q ^ d : ℕ) : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)|
      ≤ ∑ d ∈ n.properDivisors,
          |((q ^ d : ℕ) : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.properDivisors, ((q ^ (n / 2) : ℕ) : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hmu : |(ArithmeticFunction.moebius (n / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hpow : ((q ^ d : ℕ) : ℝ) ≤ ((q ^ (n / 2) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (proper_divisor_le_half hd)
        calc ((q ^ d : ℕ) : ℝ) * |(ArithmeticFunction.moebius (n / d) : ℝ)|
            ≤ ((q ^ d : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hmu (by positivity)
          _ ≤ _ := by rw [mul_one]; exact hpow
    _ = (n.properDivisors.card : ℝ) * ((q ^ (n / 2) : ℕ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((q ^ (n / 2) : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : n.properDivisors.card ≤ n := by
          unfold Nat.properDivisors
          exact (card_filter_le _ _).trans (by simp)
        exact_mod_cast this

/-! ## (4) the asymptotic -/

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : B_cv0. `n·(1/q)^{n − ⌊n/2⌋} → 0`, `q ≥ 2`. -/
theorem B_cv0 (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((q : ℝ)⁻¹) ^ (n - n / 2)) atTop (𝓝 0) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set r : ℝ := (q : ℝ)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsr0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hsr1 : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hlim := tendsto_self_mul_const_pow_of_lt_one hsr0 hsr1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  calc r ^ (n - n / 2) = Real.sqrt r ^ (2 * (n - n / 2)) := by
        rw [pow_mul, Real.sq_sqrt hr0]
    _ ≤ Real.sqrt r ^ n := pow_le_pow_of_le_one hsr0 hsr1.le (by omega)

/-- ORACLE: spectral-theory/FunctionFieldPNT.v : ff_pnt.
`J_q(n)/q^n → 1` for `q ≥ 2` (here `J_q = q^· ∗ μ`; see the header). -/
theorem ff_pnt (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n => (Jff q n : ℝ) / ((q ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hkey : ∀ n, 1 ≤ n →
      |(Jff q n : ℝ) / ((q ^ n : ℕ) : ℝ) - 1| ≤ (n : ℝ) * ((q : ℝ)⁻¹) ^ (n - n / 2) := by
    intro n hn
    have hqn : (0 : ℝ) < ((q ^ n : ℕ) : ℝ) := by positivity
    rw [show (Jff q n : ℝ) / ((q ^ n : ℕ) : ℝ) - 1
        = ((Jff q n : ℝ) - ((q ^ n : ℕ) : ℝ)) / ((q ^ n : ℕ) : ℝ) by field_simp,
      abs_div, abs_of_pos hqn, div_le_iff₀ hqn]
    refine (ff_error q n hq hn).trans (le_of_eq ?_)
    have hsplit : n = n / 2 + (n - n / 2) := by omega
    push_cast
    conv_rhs => rw [hsplit, pow_add]
    rw [inv_pow, ← hsplit]
    field_simp
  have h0 : Tendsto (fun n => (Jff q n : ℝ) / ((q ^ n : ℕ) : ℝ) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun n hn => by
      rw [Real.norm_eq_abs]; exact hkey n hn⟩) (B_cv0 q hq)
  simpa using h0.add_const 1

end TDLean.Spectral.FunctionFieldPNT
