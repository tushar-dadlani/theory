/-
  TDLean.Constructive.CxEulerEnc -- **W886–W887: Euler's constant as a limit of `H_{N+1} − log(N+2)`, and
  telescoping log certificates for its tail**.

  * `Cx.cterm_one`: the term of `Cx.eulerGamma = η(1)` is `cₙ(1) = 1/(n+1) − (log(n+2) − log(n+1))`;
    `Cx.dsum_cterm_one`, `Cx.gamS_eqv`: the partial sums are `g(N) = H_{N+1} − log(N+2)` (`Cx.gN`), and
    **`Cx.gam_close`**: `|g(N) − Re γ| ≤ 2/(k+1)` once `N ≥ dμ(2 Kb 1, 0, k)` (from `eta_spec`).
  * Symbolic `exp` bounds at rationals `0 ≤ a ≤ 1`: **`Cx.tay_le_exp`** `T_K(a) ≤ eᵃ` (an "eventually"
    argument on the degree `deg M n ≥ log₂(2n+2)`), **`Cx.exp_le_tay`** `eᵃ ≤ T_K(a) + 2a^{K+1}/(K+1)!`
    (the terms at least halve); at `a = 1/(n+1)` in normal form (`Cx.exp_inv_le`, `Cx.exp_inv_ge`, with
    `expNum`, `expDen` the numerator and denominator of `T_K(1/(n+1))`).
  * Log steps by exponentiation: **`Cx.lnat_lin`**, **`Cx.lnat_lin_ge`** compare `c + Σ log(pᵢ+1)` with
    `Σ log(qᵢ+1)` from `e^c ≤ E` (resp. `≥`) and one rational inequality; `Cx.lnat_sub_le` is
    `log((b+c+1)/(b+1)) ≤ c/(b+1)`.
  * The rearrangements `Cx.rearr_up`, `Cx.rearr_lo` turn one exponentiated step into
    `Φ(m+1) ≤ Φ(m)` for `Φ(m) = g(N+m) + log((A_m+1)/(B_m+1))`; `Cx.rtele_dn`, `Cx.rtele_up` telescope.
  * `Cx.num_up`, `Cx.num_lo`: the final comparison of `Φ(0)` with a rational, through one `exp` enclosure.

  The certificates themselves are in `CxEulerVal`.  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTeleCert
import TDLean.Constructive.CxZetaCont
import TDLean.Constructive.CxExpFix
import TDLean.Constructive.CxPsi1B
import TDLean.Constructive.CxMertensSeries
import TDLean.Constructive.CxDeriv
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.CxTailSum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

macro "glq" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

/-- `c ≤ X` from `c − 1/(i+1) ≤ X` for every `i`. -/
theorem R.ge_of_all_sub {X : R} {c : Q} (h : ∀ i, R.Le (R.ofQ (c + -invSucc i)) X) : R.Le (R.ofQ c) X :=
  fun n => le_of_forall_le_add_frac fun j => by
    have : Q.Le (c + -invSucc j) (X.seq n + (invSucc n + invSucc n)) := h j n
    have e : Q.Eqv (c + -invSucc j + invSucc j) c := by glq
    exact Q.le_of_eqv_of_le e (Q.add_le_add this (invSucc_le_six j))

namespace Cx

/-! ## The terms of `γ = η(1)` -/

theorem phi_zero_one : Eqv (phi (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (psum_at_zero phi_exp) (eqv_symm (show Eqv (ofR (R.ofQ 1)) (phiCoef 0) from ⟨R.ofQ_eqv (by
      unfold Q.Eqv; simp only [alt, tm, mul_num, mul_den, invSucc, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide), R.eqv_refl _⟩))

/-- **`cₙ(1) = 1/(n+1) − L(n)`**. -/
theorem cterm_one (n : Nat) : Eqv (cterm (ofR (R.ofQ 1)) n) (ofR (R.ofQ (invSucc n) + -lgap n)) := by
  have hnp : Eqv (npow (ofR (R.ofQ 1)) n) (ofR (R.ofQ (invSucc n))) :=
    eqv_trans (npow_real 1 n) ⟨rpow_one_eqv n, R.eqv_refl _⟩
  have hw : Eqv (wgap (ofR (R.ofQ 1)) n) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) (sub_self_zero _)) (mul_zero_eqv _)
  have hph : Eqv (phi (wgap (ofR (R.ofQ 1)) n)) (ofR (R.ofQ 1)) := eqv_trans (phi_respects hw) phi_zero_one
  have hb : Eqv (bracket (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1 + -xgap n)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) hph))) ?_
    exact ⟨RE.eqv [xgap n] (e1 := .add (.const 1) (.neg (.add (.mul (.var 0) (.const 1))
              (.neg (.mul (.const 0) (.const 0))))))
            (e2 := .add (.const 1) (.neg (.var 0))) fun v => by simp only [RE.ev]; glq,
           RE.eqv [xgap n] (e1 := .add (.const 0) (.neg (.add (.mul (.var 0) (.const 0))
              (.mul (.const 0) (.const 1)))))
            (e2 := .const 0) fun v => by simp only [RE.ev]; glq⟩
  refine eqv_trans (mul_respects hnp hb) (eqv_trans (ofR_mulR _ _) ⟨?_, R.eqv_refl _⟩)
  exact RE.eqv [lgap n] (e1 := .mul (.const (invSucc n)) (.add (.const 1) (.neg (.mul (.const (mq (n + 1)))
      (.var 0))))) (e2 := .add (.const (invSucc n)) (.neg (.var 0))) fun v => by simp only [RE.ev]; glq

/-- `Σ_{n ≤ N} (1/(n+1) − L(n))`. -/
def gamS : Nat → R
  | 0 => R.ofQ (invSucc 0) + -lgap 0
  | N + 1 => gamS N + (R.ofQ (invSucc (N + 1)) + -lgap (N + 1))

theorem dsum_cterm_one : ∀ N, Eqv (dsum (cterm (ofR (R.ofQ 1))) N) (ofR (gamS N))
  | 0 => cterm_one 0
  | N + 1 => eqv_trans (add_respects (dsum_cterm_one N) (cterm_one (N + 1))) (eqv_symm (ofR_add' _ _))

/-- **`g(N) = H_{N+1} − log(N+2)`**, `H_{N+1} = Σ_{k ≤ N} 1/(k+1)`. -/
def gN (N : Nat) : R := R.ofQ (tqsum invSucc N) + -R.lnat (N + 1)

theorem gamS_eqv : ∀ N, R.Eqv (gamS N) (gN N)
  | 0 => R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects R.lnat_zero))))
      (RE.eqv [R.lnat 1] (e1 := .add (.const (invSucc 0)) (.neg (.add (.var 0) (.neg (.const 0)))))
        (e2 := .add (.const (invSucc 0)) (.neg (.var 0))) fun v => by simp only [RE.ev]; glq)
  | N + 1 => R.eqv_trans (R.add_respects (gamS_eqv N) (R.eqv_refl _))
      (RE.eqv [R.lnat (N + 1), R.lnat (N + 1 + 1)]
        (e1 := .add (.add (.const (tqsum invSucc N)) (.neg (.var 0)))
          (.add (.const (invSucc (N + 1))) (.neg (.add (.var 1) (.neg (.var 0))))))
        (e2 := .add (.const (tqsum invSucc N + invSucc (N + 1))) (.neg (.var 1)))
        fun v => by simp only [RE.ev]; glq)

/-- **`|g(N) − Re γ| ≤ 2/(k+1)`** for `N ≥ dμ(2 Kb 1, 0, k)`. -/
theorem gam_close (k N : Nat) (hN : dμ (2 * Kb 1) 0 k ≤ N) :
    R.Le (R.abs (gN N + -eulerGamma.re)) (R.ofQ (invSucc k + invSucc k)) := by
  have h := eta_spec one_strip norm_one_le k N hN
  have h2 := R.le_trans (abs_re_le _) h
  refine R.le_of_eqv_of_le (R.abs_respects ?_) h2
  exact R.add_respects (R.eqv_symm (R.eqv_trans (dsum_cterm_one N).1 (gamS_eqv N))) (R.eqv_refl _)

theorem ga_up {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le y (x + R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by simp only [RE.ev]; glq)) (R.add_le_add (R.le_refl x) (R.le_trans (R.neg_le_abs _) h))

theorem ga_dn {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) : R.Le (x + -R.ofQ c) y :=
  R.le_trans (R.add_le_add (R.le_refl x) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) h)))
    (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      fun v => by simp only [RE.ev]; glq))

/-! ## `exp` at small rationals -/

theorem tay_mono' {a : Q} (h0 : Q.Le 0 a) (K : Nat) : ∀ d, Q.Le (tay a K) (tay a (K + d))
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (tay_mono' h0 K d) (Q.le_add_of_nonneg_right (tm_nonneg' h0 _))

theorem two_inv_le {n : Nat} (hn : 1 ≤ n) {a : Q} (h0 : Q.Le 0 a) (h1 : Q.Le a 1) :
    Q.Le (a * invSucc n + a * invSucc n) 1 := by
  have e : Q.Le (a * invSucc n) (1 * invSucc n) := Q.mul_le_mul h0 h1 (invSucc_nonneg n) (Q.le_refl _)
  refine Q.le_trans (Q.add_le_add e e) ?_
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  apply le_of_sub_eq_nat (n' * n' + 2 * n'); push_cast; iring

/-- For `0 ≤ a ≤ 1` and `n ≥ 1`, `2 aⁿ⁺¹/(n+1)! ≤ aⁿ/n!`. -/
theorem tm_halve {a : Q} (h0 : Q.Le 0 a) (h1 : Q.Le a 1) {n : Nat} (hn : 1 ≤ n) :
    Q.Le (tm a (n + 1) + tm a (n + 1)) (tm a n) := by
  have hx := tm_nonneg' h0 n
  have e : Q.Eqv (tm a n * a * invSucc n + tm a n * a * invSucc n)
      (tm a n * (a * invSucc n + a * invSucc n)) := by glq
  have m := Q.mul_le_mul hx (Q.le_refl _) (Q.add_nonneg (Q.mul_nonneg h0 (invSucc_nonneg n))
    (Q.mul_nonneg h0 (invSucc_nonneg n))) (two_inv_le hn h0 h1)
  have e1 : Q.Eqv (tm a n * 1) (tm a n) := by glq
  exact Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.le_of_le_of_eqv m e1)

theorem tay_tail2 {a : Q} (h0 : Q.Le 0 a) (h1 : Q.Le a 1) (K : Nat) : ∀ d,
    Q.Le (tay a (K + d) + (tm a (K + d + 1) + tm a (K + d + 1))) (tay a K + (tm a (K + 1) + tm a (K + 1)))
  | 0 => Q.le_refl _
  | d + 1 => by
    have ih := tay_tail2 h0 h1 K d
    have hh := tm_halve h0 h1 (n := K + d + 1) (by omega)
    have e : Q.Eqv (tay a (K + d) + tm a (K + d + 1) + tm a (K + d + 1))
        (tay a (K + d) + (tm a (K + d + 1) + tm a (K + d + 1))) := Q.add_assoc _ _ _
    exact Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) hh) e) ih

/-- **`eᵃ ≤ T_K(a) + 2a^{K+1}/(K+1)!`** for `0 ≤ a ≤ 1`. -/
theorem exp_le_tay {a : Q} (h0 : Q.Le 0 a) (h1 : Q.Le a 1) (K : Nat) :
    R.Le (R.exp (R.ofQ a)) (R.ofQ (tay a K + (tm a (K + 1) + tm a (K + 1)))) := fun n => by
  show Q.Le (tay a (deg (R.bound (R.ofQ a)) n)) (tay a K + (tm a (K + 1) + tm a (K + 1)) + (invSucc n + invSucc n))
  refine Q.le_add_of_le ?_ (Q.add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))
  have hT : Q.Le 0 (tm a (K + 1) + tm a (K + 1)) := Q.add_nonneg (tm_nonneg' h0 _) (tm_nonneg' h0 _)
  rcases Nat.le_total K (deg (R.bound (R.ofQ a)) n) with h | h
  · obtain ⟨d, hd⟩ : ∃ d, deg (R.bound (R.ofQ a)) n = K + d := ⟨deg (R.bound (R.ofQ a)) n - K, by omega⟩
    rw [hd]
    exact Q.le_trans (Q.le_add_of_nonneg_right (Q.add_nonneg (tm_nonneg' h0 _) (tm_nonneg' h0 _)))
      (tay_tail2 h0 h1 K d)
  · obtain ⟨d, hd⟩ : ∃ d, K = deg (R.bound (R.ofQ a)) n + d := ⟨K - deg (R.bound (R.ofQ a)) n, by omega⟩
    have := tay_mono' h0 (deg (R.bound (R.ofQ a)) n) d
    rw [← hd] at this
    exact Q.le_trans this (Q.le_add_of_nonneg_right hT)

/-- **`T_K(a) ≤ eᵃ`** for `a ≥ 0`. -/
theorem tay_le_exp {a : Q} (h0 : Q.Le 0 a) (K : Nat) : R.Le (R.ofQ (tay a K)) (R.exp (R.ofQ a)) :=
  R.le_of_eventually _ _ (fun _ => 2 ^ K) fun j m hm => by
    show Q.Le (tay a K) (tay a (deg (R.bound (R.ofQ a)) m) + invSucc j)
    have hm' : 2 ^ K ≤ m := hm
    have hA := ceilQ_pos (tm (mq (R.bound (R.ofQ a))) (2 * R.bound (R.ofQ a)))
    have h1 : 2 ^ K ≤ Abd (R.bound (R.ofQ a)) * (2 * m + 1 + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (2 * m + 1 + 1) hA)
    have h2 := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos K) h1))).2 h1
    obtain ⟨d, hd⟩ : ∃ d, deg (R.bound (R.ofQ a)) m = K + d :=
      ⟨deg (R.bound (R.ofQ a)) m - K, by unfold deg; omega⟩
    rw [hd]
    exact Q.le_add_of_le (tay_mono' h0 K d) (invSucc_nonneg j)

/-- Denominator of `T_K(1/(n+1))`: `(n+1)^K K!`. -/
def expDen (n : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => expDen n K * ((n + 1) * (K + 1))

/-- Numerator of `T_K(1/(n+1))`: `Σ_{i ≤ K} (n+1)^{K−i} K!/i!`. -/
def expNum (n : Nat) : Nat → Nat
  | 0 => 1
  | K + 1 => expNum n K * ((n + 1) * (K + 1)) + 1

theorem expDen_pos (n : Nat) : ∀ K, 0 < expDen n K
  | 0 => Nat.one_pos
  | K + 1 => Nat.mul_pos (expDen_pos n K) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos K))

theorem tm_inv (n : Nat) : ∀ K, Q.Eqv (tm (invSucc n) K) ⟨1, expDen n K, expDen_pos n K⟩
  | 0 => rfl
  | K + 1 => Q.eqv_trans (Q.mul_respects (Q.mul_respects (tm_inv n K) (Q.eqv_refl _)) (Q.eqv_refl _))
      (by unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, expDen]; push_cast; iring)

theorem tay_inv (n : Nat) : ∀ K, Q.Eqv (tay (invSucc n) K) ⟨expNum n K, expDen n K, expDen_pos n K⟩
  | 0 => rfl
  | K + 1 => Q.eqv_trans (Q.add_respects (tay_inv n K) (tm_inv n (K + 1)))
      (by unfold Q.Eqv; simp only [add_num, add_den, expNum, expDen]; push_cast; iring)

/-- **`e^{1/(n+1)} ≤ (expNum·(n+1)(K+1) + 2)/dK_{K+1}`**. -/
theorem exp_inv_le (n K : Nat) : R.Le (R.exp (R.ofQ (invSucc n)))
    (R.ofQ ⟨((expNum n K * ((n + 1) * (K + 1)) + 2 : Nat) : Int), expDen n (K + 1), expDen_pos n (K + 1)⟩) := by
  refine R.le_trans (exp_le_tay (invSucc_nonneg n) (invSucc_le_one n) K) (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) ?_))
  exact Q.eqv_trans (Q.add_respects (tay_inv n K) (Q.add_respects (tm_inv n (K + 1)) (tm_inv n (K + 1))))
    (by unfold Q.Eqv; simp only [add_num, add_den, expDen]; push_cast; iring)

/-- **`expNum/expDen ≤ e^{1/(n+1)}`**. -/
theorem exp_inv_ge (n K : Nat) :
    R.Le (R.ofQ ⟨(expNum n K : Int), expDen n K, expDen_pos n K⟩) (R.exp (R.ofQ (invSucc n))) :=
  R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (tay_inv n K))))
    (tay_le_exp (invSucc_nonneg n) K)

/-! ## Logarithm steps by exponentiation -/

theorem exp_lnat3 (p1 p2 p3 : Nat) : R.Eqv (R.exp (R.lnat p1 + (R.lnat p2 + R.lnat p3)))
    (R.ofQ (mq ((p1 + 1) * (p2 + 1) * (p3 + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat p1)
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat p2) (R.exp_lnat p3))))
    (RE.eqv [] (e1 := .mul (.const (mq (p1 + 1))) (.mul (.const (mq (p2 + 1))) (.const (mq (p3 + 1)))))
      (e2 := .const (mq ((p1 + 1) * (p2 + 1) * (p3 + 1)))) fun v => by simp only [RE.ev]; glq))

theorem ofQ_mul_eqv (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun v => by
    simp only [RE.ev]; exact Q.eqv_refl _

/-- **`c + Σ log(pᵢ+1) ≤ Σ log(qᵢ+1)`** from `e^c ≤ E` and `E Π(pᵢ+1) ≤ Π(qᵢ+1)`. -/
theorem lnat_lin {c E : Q} {p1 p2 p3 q1 q2 q3 : Nat} (hE : R.Le (R.exp (R.ofQ c)) (R.ofQ E))
    (h : Q.Le (E * mq ((p1 + 1) * (p2 + 1) * (p3 + 1))) (mq ((q1 + 1) * (q2 + 1) * (q3 + 1)))) :
    R.Le (R.ofQ c + (R.lnat p1 + (R.lnat p2 + R.lnat p3))) (R.lnat q1 + (R.lnat q2 + R.lnat q3)) := by
  apply R.le_of_exp_le
  refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (exp_lnat3 p1 p2 p3))) ?_
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (exp_lnat3 q1 q2 q3))
  refine R.le_trans (R.mul_le_mul_nonneg hE (R.ofQ_le (ofInt_nonneg _))) ?_
  exact R.le_of_eqv_of_le (ofQ_mul_eqv _ _) (R.ofQ_le h)

/-- **`Σ log(qᵢ+1) ≤ c + Σ log(pᵢ+1)`** from `E ≤ e^c` and `Π(qᵢ+1) ≤ E Π(pᵢ+1)`. -/
theorem lnat_lin_ge {c E : Q} {p1 p2 p3 q1 q2 q3 : Nat} (hE : R.Le (R.ofQ E) (R.exp (R.ofQ c)))
    (h : Q.Le (mq ((q1 + 1) * (q2 + 1) * (q3 + 1))) (E * mq ((p1 + 1) * (p2 + 1) * (p3 + 1)))) :
    R.Le (R.lnat q1 + (R.lnat q2 + R.lnat q3)) (R.ofQ c + (R.lnat p1 + (R.lnat p2 + R.lnat p3))) := by
  apply R.le_of_exp_le
  refine R.le_of_eqv_of_le (exp_lnat3 q1 q2 q3) ?_
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
    (exp_lnat3 p1 p2 p3))))
  refine R.le_trans (R.ofQ_le h) ?_
  exact R.le_of_eqv_of_le (R.eqv_symm (ofQ_mul_eqv _ _)) (R.mul_le_mul_nonneg hE (R.ofQ_le (ofInt_nonneg _)))

/-- **`log((b+c+1)/(b+1)) ≤ c/(b+1)`**. -/
theorem lnat_sub_le (b c : Nat) :
    R.Le (R.lnat (b + c) + -R.lnat b) (R.ofQ ⟨(c : Int), b + 1, Nat.succ_pos b⟩) := by
  apply R.le_of_exp_le
  have ht : Q.Le 0 (⟨(c : Int), b + 1, Nat.succ_pos b⟩ : Q) := tq_nonneg_of (Int.natCast_nonneg _)
  refine R.le_trans ?_ (R.one_add_le_exp (R.ofQ_le ht))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat _) (R.exp_neg_lnat b))) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (b + c + 1))) (.const (invSucc b)))
    (e2 := .add (.const 1) (.const ⟨(c : Int), b + 1, Nat.succ_pos b⟩)) fun v => by simp only [RE.ev]; glq)

/-! ## Rearrangements and telescoping -/

theorem rearr_up {H c : Q} {l1 l2 a1 a0 b1 b0 : R} (h : R.Le (R.ofQ c + (l1 + (a1 + b0))) (l2 + (a0 + b1))) :
    R.Le (R.ofQ (H + c) + -l2 + (a1 + -b1)) (R.ofQ H + -l1 + (a0 + -b0)) := by
  have hz := R.add_le_add (R.le_refl (R.ofQ H + -l1 + -l2 + -b0 + -b1)) h
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hz ?_)
  · exact RE.eqv [l1, l2, a1, a0, b1, b0]
      (e1 := .add (.add (.const (H + c)) (.neg (.var 1))) (.add (.var 2) (.neg (.var 4))))
      (e2 := .add (.add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 1))) (.neg (.var 5)))
        (.neg (.var 4))) (.add (.const c) (.add (.var 0) (.add (.var 2) (.var 5))))) fun v => by
        simp only [RE.ev]; glq
  · exact RE.eqv [l1, l2, a1, a0, b1, b0]
      (e1 := .add (.add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 1))) (.neg (.var 5)))
        (.neg (.var 4))) (.add (.var 1) (.add (.var 3) (.var 4))))
      (e2 := .add (.add (.const H) (.neg (.var 0))) (.add (.var 3) (.neg (.var 5)))) fun v => by
        simp only [RE.ev]; glq

theorem rearr_lo {H c : Q} {l1 l2 a1 a0 b1 b0 : R} (h : R.Le (l2 + (a0 + b1)) (R.ofQ c + (l1 + (a1 + b0)))) :
    R.Le (R.ofQ H + -l1 + (a0 + -b0)) (R.ofQ (H + c) + -l2 + (a1 + -b1)) := by
  have hz := R.add_le_add (R.le_refl (R.ofQ H + -l1 + -l2 + -b0 + -b1)) h
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hz ?_)
  · exact RE.eqv [l1, l2, a1, a0, b1, b0]
      (e1 := .add (.add (.const H) (.neg (.var 0))) (.add (.var 3) (.neg (.var 5))))
      (e2 := .add (.add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 1))) (.neg (.var 5)))
        (.neg (.var 4))) (.add (.var 1) (.add (.var 3) (.var 4)))) fun v => by
        simp only [RE.ev]; glq
  · exact RE.eqv [l1, l2, a1, a0, b1, b0]
      (e1 := .add (.add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 1))) (.neg (.var 5)))
        (.neg (.var 4))) (.add (.const c) (.add (.var 0) (.add (.var 2) (.var 5)))))
      (e2 := .add (.add (.const (H + c)) (.neg (.var 1))) (.add (.var 2) (.neg (.var 4)))) fun v => by
        simp only [RE.ev]; glq

theorem rtele_dn {Φ : Nat → R} (h : ∀ m, R.Le (Φ (m + 1)) (Φ m)) : ∀ d, R.Le (Φ d) (Φ 0)
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (h d) (rtele_dn h d)

theorem rtele_up {Φ : Nat → R} (h : ∀ m, R.Le (Φ m) (Φ (m + 1))) : ∀ d, R.Le (Φ 0) (Φ d)
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (rtele_up h d) (h d)

/-! ## The final comparison with a rational -/

theorem num_up {H u E : Q} {a b l : Nat} (hE : R.Le (R.exp (R.ofQ (H + -u))) (R.ofQ E))
    (h : Q.Le (E * mq ((a + 1) * (0 + 1) * (0 + 1))) (mq ((l + 1) * (b + 1) * (0 + 1)))) :
    R.Le (R.ofQ H + -R.lnat l + (R.lnat a + -R.lnat b)) (R.ofQ u) := by
  have h1 := lnat_lin (p1 := a) (p2 := 0) (p3 := 0) (q1 := l) (q2 := b) (q3 := 0) hE h
  have z := R.lnat_zero
  have h2 : R.Le (R.ofQ (H + -u) + (R.lnat a + (R.ofQ 0 + R.ofQ 0))) (R.lnat l + (R.lnat b + R.ofQ 0)) :=
    R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.add_respects (R.eqv_symm z) (R.eqv_symm z))))
      (R.le_of_le_of_eqv h1 (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) z)))
  have hz := R.add_le_add (R.le_refl (R.ofQ H + -R.lnat l + -R.lnat b + -R.ofQ (H + -u))) h2
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hz ?_)
  · exact RE.eqv [R.lnat l, R.lnat a, R.lnat b]
      (e1 := .add (.add (.const H) (.neg (.var 0))) (.add (.var 1) (.neg (.var 2))))
      (e2 := .add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 2))) (.neg (.const (H + -u))))
        (.add (.const (H + -u)) (.add (.var 1) (.add (.const 0) (.const 0))))) fun v => by simp only [RE.ev]; glq
  · exact RE.eqv [R.lnat l, R.lnat a, R.lnat b]
      (e1 := .add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 2))) (.neg (.const (H + -u))))
        (.add (.var 0) (.add (.var 2) (.const 0))))
      (e2 := .const u) fun v => by simp only [RE.ev]; glq

theorem num_lo {H w E : Q} {a b l : Nat} (hE : R.Le (R.ofQ E) (R.exp (R.ofQ (H + -w))))
    (h : Q.Le (mq ((l + 1) * (b + 1) * (0 + 1))) (E * mq ((a + 1) * (0 + 1) * (0 + 1)))) :
    R.Le (R.ofQ w) (R.ofQ H + -R.lnat l + (R.lnat a + -R.lnat b)) := by
  have h1 := lnat_lin_ge (p1 := a) (p2 := 0) (p3 := 0) (q1 := l) (q2 := b) (q3 := 0) hE h
  have z := R.lnat_zero
  have h2 : R.Le (R.lnat l + (R.lnat b + R.ofQ 0)) (R.ofQ (H + -w) + (R.lnat a + (R.ofQ 0 + R.ofQ 0))) :=
    R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.eqv_symm z)))
      (R.le_of_le_of_eqv h1 (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
        (R.add_respects z z))))
  have hz := R.add_le_add (R.le_refl (R.ofQ H + -R.lnat l + -R.lnat b + -R.ofQ (H + -w))) h2
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv hz ?_)
  · exact RE.eqv [R.lnat l, R.lnat a, R.lnat b]
      (e1 := .const w)
      (e2 := .add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 2))) (.neg (.const (H + -w))))
        (.add (.var 0) (.add (.var 2) (.const 0)))) fun v => by simp only [RE.ev]; glq
  · exact RE.eqv [R.lnat l, R.lnat a, R.lnat b]
      (e1 := .add (.add (.add (.add (.const H) (.neg (.var 0))) (.neg (.var 2))) (.neg (.const (H + -w))))
        (.add (.const (H + -w)) (.add (.var 1) (.add (.const 0) (.const 0)))))
      (e2 := .add (.add (.const H) (.neg (.var 0))) (.add (.var 1) (.neg (.var 2)))) fun v => by simp only [RE.ev]; glq

end Cx

end TDLean.Constructive
