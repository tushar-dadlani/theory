/-
  TDLean.Constructive.CxJgEFar -- **W1088: the far region `t ≥ 1` of the CNV form `E_M`** (move 15, P4 (C)).

  With `Q_k = P̂_M^{(k)}(t) = Σ_{m≤M} e^{−X_m} p_k(X_m)` (`Cx.jeQh`, `X_m = A_m eᵗ`, `A_m = π(m+1)²`), the form
  `Ê_M = Q₀Q₁ + t(Q₁² − Q₀Q₂)` (`Cx.jeGh M t Cx.jeE`) is nonnegative for every `t ≥ 1` and every `M ≥ 0`:

      **`Cx.je_far : ∀ M, 1 ≤ t → 0 ≤ jeGh M t jeE`**.

  Proof. For the `m = 0` term, with `X = X₀ = πeᵗ ≥ 8` and `P_k = p_k(X)`:
  `P₁² − P₀P₂ = X³((X − 3/2)² + 3/2) =: A ≥ 0` and `P₀P₁ + A = (9/4)X²(X² − (5/3)X + 5/4) =: B > 0`, so the
  `m = 0` part is `e^{−2X}(B + (t − 1)A)`. The terms `m ≥ 1` are bounded crudely: `|e^{−Y}p_k(Y)| ≤ K_k e^{−3Y/4}`
  (from `Yⁱ ≤ 4ⁱ i! e^{Y/4}`, `Cx.jf_h_bd`), and `e^{−3X_{m+1}/4} ≤ e^{−3X_m/4}/2`, so the tail is at most
  `2K_k e^{−3X₁/4} = 2K_k e^{−3X}` (`Cx.jf_tail`). Every cross term is then `≤ e^{−4X}·poly(X)`, and `e^{−2X} ≤ 2^{−16}`;
  the resulting polynomial inequalities (`Cx.jf_polyA`, `Cx.jf_polyB`) are checked exactly after the shift
  `X = 8 + y` (all coefficients positive). The combination is the division-free generic lemma `Cx.jf_key`.

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEDef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx


/-! ## Horner lists -/

/-- The Horner expression of a list, as an `RE`. -/
def jfRE : List Q → RE → RE
  | [], _ => .const 0
  | c :: p, x => .add (.const c) (.mul x (jfRE p x))

/-- Ring normalisation of `RE` identities with Horner lists. -/
macro "jfqr" : tactic =>
  `(tactic| (simp only [RE.ev, TDLean.Constructive.Cx.jfRE]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl,
    show (8 : Q).num = 8 from rfl, show (8 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "jfqrN" : tactic =>
  `(tactic| (simp only [RE.ev, TDLean.Constructive.Cx.jfRE]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl,
    show (8 : Q).num = 8 from rfl, show (8 : Q).den = 1 from rfl]; (try iring)))

theorem jf_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

theorem jf_pv_xresp {x x' : R} (h : R.Eqv x x') : ∀ p : List Q, R.Eqv (jePv p x) (jePv p x')
  | [] => R.eqv_refl _
  | _ :: p => R.add_respects (R.eqv_refl _) (R.mul_respects h (jf_pv_xresp h p))

/-- Entrywise equality of two lists. -/
def jfLE : List Q → List Q → Bool
  | [], [] => true
  | a :: p, b :: q => decide (Q.Eqv a b) && jfLE p q
  | _, _ => false

theorem jf_pv_lresp (x : R) : ∀ (p q : List Q), jfLE p q = true → R.Eqv (jePv p x) (jePv q x)
  | [], [], _ => R.eqv_refl _
  | a :: p, b :: q, h => by
    have h2 := jf_and h
    exact R.add_respects (R.ofQ_eqv (of_decide_eq_true h2.1)) (R.mul_respects (R.eqv_refl _) (jf_pv_lresp x p q h2.2))
  | [], _ :: _, h => by simp [jfLE] at h
  | _ :: _, [], h => by simp [jfLE] at h

/-- `|aᵢ| ≤ bᵢ` entrywise. -/
def jfAB : List Q → List Q → Bool
  | [], [] => true
  | a :: p, b :: q => decide (Q.Le (-b) a) && decide (Q.Le a b) && jfAB p q
  | _, _ => false

/-- **`|p(x)| ≤ b(x)`** for `x ≥ 0` when `|aᵢ| ≤ bᵢ`. -/
theorem jf_pv_abs {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ (p b : List Q), jfAB p b = true →
    R.Le (R.abs (jePv p x)) (jePv b x)
  | [], [], _ => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | a :: p, c :: q, h => by
    have h1 := jf_and h
    have h2 := jf_and h1.1
    have ih := jf_pv_abs hx p q h1.2
    have hc := abs_le_bothQ (R.ofQ_le (of_decide_eq_true h2.1)) (R.ofQ_le (of_decide_eq_true h2.2))
    refine R.le_trans (R.abs_add_le _ _) (R.add_le_add hc ?_)
    exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects
      (R.abs_of_nonneg hx) (R.eqv_refl _))) (R.mul_le_mul_left' hx ih))
  | [], _ :: _, h => by simp [jfAB] at h
  | _ :: _, [], h => by simp [jfAB] at h

/-- Nonnegative entries. -/
def jfNN : List Q → Bool
  | [] => true
  | a :: p => decide (Q.Le 0 a) && jfNN p

theorem jf_zero_add : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) :=
  RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by jfqr

theorem jf_pv_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ p : List Q, jfNN p = true → R.Le (R.ofQ 0) (jePv p x)
  | [], _ => R.le_refl _
  | _ :: p, h => by
    have h1 := jf_and h
    exact R.le_trans (R.le_of_eqv jf_zero_add)
      (R.add_le_add (R.ofQ_le (of_decide_eq_true h1.1)) (R.mul_nonneg hx (jf_pv_nonneg hx p h1.2)))

/-! ## `Yⁱ ≤ 4ⁱ i! e^{Y/4}` and the one-term bound -/

/-- `Σ bᵢ 4^{i+j} (i+j)!`. -/
def jfK : List Q → Nat → Q
  | [], _ => 0
  | c :: p, i => c * mq (4 ^ i * fact i) + jfK p (i + 1)

theorem jf_ofQ_mul (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _

theorem jf_pw4 : ∀ i, R.Eqv (R.pw (R.ofQ (mq 4)) i) (R.ofQ (mq (4 ^ i)))
  | 0 => R.ofQ_eqv (by decide)
  | i + 1 => R.eqv_trans (R.mul_respects (jf_pw4 i) (R.eqv_refl _))
      (R.eqv_trans (jf_ofQ_mul _ _) (R.ofQ_eqv (TDLean.Constructive.mq_mul _ _)))

theorem jf_quarter_alg (y : R) : R.Eqv y (R.ofQ (mq 4) * (R.ofQ (invSucc 3) * y)) :=
  RE.eqv [y] (e1 := .var 0) (e2 := .mul (.const (mq 4)) (.mul (.const (invSucc 3)) (.var 0))) fun v => by jfqr

theorem jf_assoc3 (a b c : R) : R.Eqv (a * (b * c)) ((a * b) * c) :=
  RE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    fun v => by jfqr

theorem jf_pw_bd {y : R} (hy : R.Le (R.ofQ 0) y) (i : Nat) :
    R.Le (R.pw y i) (R.ofQ (mq (4 ^ i * fact i)) * R.exp (R.ofQ (invSucc 3) * y)) := by
  have hz : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * y) := R.mul_nonneg (R.ofQ_le (by decide)) hy
  have hf := pw_le_fact_exp hz i
  have e1 : R.Eqv (R.pw y i) (R.ofQ (mq (4 ^ i)) * R.pw (R.ofQ (invSucc 3) * y) i) :=
    R.eqv_trans (R.pw_respects (jf_quarter_alg y) i) (R.eqv_trans (R.pw_mul _ _ i)
      (R.mul_respects (jf_pw4 i) (R.eqv_refl _)))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hf) (R.le_of_eqv ?_))
  exact R.eqv_trans (jf_assoc3 _ _ _) (R.mul_respects (R.eqv_trans (jf_ofQ_mul _ _) (R.ofQ_eqv (TDLean.Constructive.mq_mul _ _)))
    (R.eqv_refl _))

theorem jf_pv_exp_alg (P y V : R) (c : Q) :
    R.Eqv (P * (R.ofQ c + y * V)) (R.ofQ c * P + (P * y) * V) :=
  RE.eqv [P, y, V] (e1 := .mul (.var 0) (.add (.const c) (.mul (.var 1) (.var 2))))
    (e2 := .add (.mul (.const c) (.var 0)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by jfqr

theorem jf_pv_exp_alg2 (E : R) (c a b : Q) :
    R.Eqv (R.ofQ c * (R.ofQ a * E) + R.ofQ b * E) (R.ofQ (c * a + b) * E) :=
  RE.eqv [E] (e1 := .add (.mul (.const c) (.mul (.const a) (.var 0))) (.mul (.const b) (.var 0)))
    (e2 := .mul (.const (c * a + b)) (.var 0)) fun v => by jfqr

theorem jf_mul_zero_alg (P E : R) : R.Eqv (P * R.ofQ 0) (R.ofQ 0 * E) :=
  RE.eqv [P, E] (e1 := .mul (.var 0) (.const 0)) (e2 := .mul (.const 0) (.var 1)) fun v => by jfqr

/-- **`yⁱ·b(y) ≤ K_i(b)·e^{y/4}`** for a nonnegative list `b` and `y ≥ 0`. -/
theorem jf_pv_exp {y : R} (hy : R.Le (R.ofQ 0) y) : ∀ (p : List Q) (i : Nat), jfNN p = true →
    R.Le (R.pw y i * jePv p y) (R.ofQ (jfK p i) * R.exp (R.ofQ (invSucc 3) * y))
  | [], i, _ => R.le_of_eqv (jf_mul_zero_alg _ _)
  | c :: p, i, h => by
    have h1 := jf_and h
    have hc : Q.Le 0 c := of_decide_eq_true h1.1
    have ih := jf_pv_exp hy p (i + 1) h1.2
    refine R.le_trans (R.le_of_eqv (jf_pv_exp_alg _ _ _ c)) (R.le_trans (R.add_le_add
      (R.mul_le_mul_left' (R.ofQ_le hc) (jf_pw_bd hy i)) ih) (R.le_of_eqv (jf_pv_exp_alg2 _ _ _ _)))

/-- The exponent `3/4`. -/
abbrev jfq34 : Q := ⟨3, 4, by decide⟩

theorem jf_exp_alg (Y : R) : R.Eqv (-Y + R.ofQ (invSucc 3) * Y) (-(R.ofQ jfq34 * Y)) :=
  RE.eqv [Y] (e1 := .add (.neg (.var 0)) (.mul (.const (invSucc 3)) (.var 0))) (e2 := .neg (.mul (.const jfq34) (.var 0)))
    fun v => by jfqr

theorem jf_one_mul (a : R) : R.Eqv (R.ofQ 1 * a) a :=
  RE.eqv [a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by jfqr

theorem jf_comm3 (a b c : R) : R.Eqv (a * (b * c)) (b * (a * c)) :=
  RE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    fun v => by jfqr

/-- **`|e^{−Y} p(Y)| ≤ K e^{−3Y/4}`** for `Y ≥ 0`. -/
theorem jf_h_bd {p b : List Q} (hpb : jfAB p b = true) (hb : jfNN b = true) {Y : R} (hY : R.Le (R.ofQ 0) Y) :
    R.Le (R.abs (R.exp (-Y) * jePv p Y)) (R.ofQ (jfK b 0) * R.exp (-(R.ofQ jfq34 * Y))) := by
  have he := R.exp_nonneg (-Y)
  have h1 : R.Le (R.abs (R.exp (-Y) * jePv p Y)) (R.exp (-Y) * jePv b Y) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg he)
      (R.eqv_refl _))) (R.mul_le_mul_left' he (jf_pv_abs hY p b hpb)))
  have h2 : R.Le (jePv b Y) (R.ofQ (jfK b 0) * R.exp (R.ofQ (invSucc 3) * Y)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (jf_one_mul _))) (jf_pv_exp hY b 0 hb)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' he h2) (R.le_of_eqv ?_))
  refine R.eqv_trans (jf_comm3 _ _ _) (R.mul_respects (R.eqv_refl _) ?_)
  exact R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (jf_exp_alg Y))

/-! ## The tail `m ≥ 1` -/

/-- **`Σ_{1≤m≤M} e^{−X_m} p_k(X_m)`.** -/
def jfR (k : Nat) (t : R) : Nat → R
  | 0 => R.ofQ 0
  | M + 1 => jfR k t M + jeH (jePk k) (M + 1) t

theorem jf_add_zero (a : R) : R.Eqv a (a + R.ofQ 0) :=
  RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by jfqr

theorem jf_assoc_add (a b c : R) : R.Eqv ((a + b) + c) (a + (b + c)) :=
  RE.eqv [a, b, c] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    fun v => by jfqr

/-- **`P̂_M^{(k)} = (m = 0 term) + tail`.** -/
theorem jf_Q_split (k : Nat) (t : R) : ∀ M, R.Eqv (jeQh k t M) (jeH (jePk k) 0 t + jfR k t M)
  | 0 => jf_add_zero _
  | M + 1 => R.eqv_trans (R.add_respects (jf_Q_split k t M) (R.eqv_refl _)) (jf_assoc_add _ _ _)

theorem jf_geo_alg (A K G : R) : R.Eqv (A + K * G + K * G) (A + (K + K) * G) :=
  RE.eqv [A, K, G] (e1 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 2)))
    (e2 := .add (.var 0) (.mul (.add (.var 1) (.var 1)) (.var 2))) fun v => by jfqr

theorem jf_half_alg (K : Q) (H : R) :
    R.Eqv (R.ofQ (K + K) * (R.ofQ (invSucc 1) * H)) (R.ofQ K * H) :=
  RE.eqv [H] (e1 := .mul (.const (K + K)) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .mul (.const K) (.var 0))
    fun v => by jfqr

theorem jf_KK (K : Q) : R.Eqv (R.ofQ K + R.ofQ K) (R.ofQ (K + K)) := R.ofQ_add

/-- **Geometric tail**: `|S_M| ≤ 2K g₁` when `S_{M+1} = S_M + f_{M+1}`, `|f_m| ≤ K g_m`, `g_{m+1} ≤ g_m/2`. -/
theorem jf_geo {S f g : Nat → R} {K : Q} (hK : Q.Le 0 K) (hS0 : R.Eqv (S 0) (R.ofQ 0))
    (hS : ∀ M, R.Eqv (S (M + 1)) (S M + f (M + 1))) (hf : ∀ m, R.Le (R.abs (f m)) (R.ofQ K * g m))
    (hg : ∀ m, R.Le (g (m + 1)) (R.ofQ (invSucc 1) * g m)) (hg0 : ∀ m, R.Le (R.ofQ 0) (g m)) :
    ∀ M, R.Le (R.abs (S M)) (R.ofQ (K + K) * g 1) := by
  have hKK : Q.Le 0 (K + K) := Q.add_nonneg hK hK
  have inv : ∀ M, R.Le (R.abs (S M) + R.ofQ (K + K) * g (M + 1)) (R.ofQ (K + K) * g 1) := by
    intro M
    induction M with
    | zero =>
      refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects hS0) (R.abs_of_nonneg (R.le_refl _))))
        (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ (K + K) * g 1] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by jfqr
    | succ M ih =>
      have h1 : R.Le (R.abs (S (M + 1))) (R.abs (S M) + R.ofQ K * g (M + 1)) :=
        R.le_trans (R.le_of_eqv (R.abs_respects (hS M))) (R.le_trans (R.abs_add_le _ _)
          (R.add_le_add (R.le_refl _) (hf (M + 1))))
      have h2 : R.Le (R.ofQ (K + K) * g (M + 1 + 1)) (R.ofQ K * g (M + 1)) :=
        R.le_trans (R.mul_le_mul_left' (R.ofQ_le hKK) (hg (M + 1))) (R.le_of_eqv (jf_half_alg K _))
      refine R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv ?_) ih)
      exact R.eqv_trans (jf_geo_alg _ _ _) (R.add_respects (R.eqv_refl _) (R.mul_respects (jf_KK K) (R.eqv_refl _)))
  intro M
  refine R.le_trans ?_ (inv M)
  refine R.le_trans (R.le_of_eqv (jf_add_zero _)) (R.add_le_add (R.le_refl _) ?_)
  exact R.mul_nonneg (R.ofQ_le hKK) (hg0 _)

/-! ## The exponents `X_m = A_m eᵗ` -/

theorem jf_et1 {t : R} (ht : R.Le (R.ofQ 1) t) : R.Le (R.ofQ 1) (R.exp t) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.exp_mono (R.le_trans (R.ofQ_le (by decide)) ht))

theorem jf_step_alg (P E : R) (m : Nat) :
    R.Eqv (-(R.ofQ jfq34 * ((P * (R.ofQ (mq (m + 1 + 1)) * R.ofQ (mq (m + 1 + 1)))) * E)))
      ((-(R.ofQ jfq34 * ((P * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) * E)) + -R.ofQ (mq 1)) +
        -(R.ofQ jfq34 * ((P * R.ofQ (mq (2 * m + 3))) * E) + -R.ofQ (mq 1))) :=
  RE.eqv [P, E]
    (e1 := .neg (.mul (.const jfq34) (.mul (.mul (.var 0) (.mul (.const (mq (m + 1 + 1))) (.const (mq (m + 1 + 1)))))
      (.var 1))))
    (e2 := .add (.add (.neg (.mul (.const jfq34) (.mul (.mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
      (.var 1)))) (.neg (.const (mq 1)))) (.neg (.add (.mul (.const jfq34) (.mul (.mul (.var 0) (.const (mq (2 * m + 3))))
      (.var 1))) (.neg (.const (mq 1))))))
    fun v => by jfqr

theorem jf_le_of_sub {a b c : R} (e : R.Eqv a (b + -c)) (hc : R.Le (R.ofQ 0) c) : R.Le a b := by
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hc)) (R.le_of_eqv ?_))
  exact RE.eqv [b] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by jfqr

theorem jf_lin {d : R} (hd : R.Le (R.ofQ 2) d) : R.Le (R.ofQ 0) (R.ofQ jfq34 * d + -R.ofQ (mq 1)) := by
  have h1 := R.mul_le_mul_left' (R.ofQ_le (by decide : Q.Le 0 jfq34)) hd
  refine R.le_trans ?_ (R.add_le_add h1 (R.le_refl _))
  exact R.le_trans (R.ofQ_le (by decide : Q.Le 0 (jfq34 * 2 + -mq 1))) (R.le_of_eqv
    (RE.eqv [] (e1 := .const (jfq34 * 2 + -mq 1)) (e2 := .add (.mul (.const jfq34) (.const 2)) (.neg (.const (mq 1))))
      fun v => Q.eqv_refl _))

theorem jf_mulexp_alg (a b : R) : R.Eqv (a * b) (b * a) := R.mul_comm _ _

/-- **`g_{m+1} ≤ g_m/2`** for `g_m = e^{−(3/4)X_m}`. -/
theorem jf_gstep {t : R} (ht : R.Le (R.ofQ 1) t) (m : Nat) :
    R.Le (R.exp (-(R.ofQ jfq34 * (jmA (m + 1) * R.exp t))))
      (R.ofQ (invSucc 1) * R.exp (-(R.ofQ jfq34 * (jmA m * R.exp t)))) := by
  have hE := jf_et1 ht
  have hm : R.Le (R.ofQ 1) (R.ofQ (mq (2 * m + 3))) := R.ofQ_le (Q.le_trans (by decide : Q.Le 1 (mq 1)) (li_mq_le (by omega)))
  have hd : R.Le (R.ofQ 2) ((R.pi * R.ofQ (mq (2 * m + 3))) * R.exp t) := by
    have h1 := rmul_le2 R.two_le_pi hm (R.le_trans (R.ofQ_le (by decide)) R.two_le_pi) (R.ofQ_le (by decide))
    have h2 := rmul_le2 h1 hE (R.mul_nonneg (R.le_trans (R.ofQ_le (by decide)) R.two_le_pi) (R.ofQ_le (ofInt_nonneg _)))
      (R.ofQ_le (by decide))
    refine R.le_trans (R.le_of_eqv ?_) h2
    exact RE.eqv [] (e1 := .const 2) (e2 := .mul (.mul (.const 2) (.const 1)) (.const 1)) fun v => by jfqr
  have hx : ∀ n, R.Eqv (-(R.ofQ jfq34 * (jmA n * R.exp t)))
      (-(R.ofQ jfq34 * ((R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) * R.exp t))) := fun n =>
    R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.exp_Lm n) (R.eqv_refl _)))
  have hexp : R.Le (-(R.ofQ jfq34 * (jmA (m + 1) * R.exp t)))
      (-(R.ofQ jfq34 * (jmA m * R.exp t)) + -R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv (hx (m + 1))) (R.le_trans ?_ (R.le_of_eqv (R.add_respects (R.eqv_symm (hx m))
      (R.eqv_refl _))))
    exact jf_le_of_sub (jf_step_alg R.pi (R.exp t) m) (jf_lin hd)
  refine R.le_trans (R.exp_mono hexp) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.le_trans (R.exp_neg_le_pow2 1) (R.ofQ_le (by decide))))
    (R.le_of_eqv (jf_mulexp_alg _ _))

theorem jf_g1_alg (P E : R) :
    R.Eqv (-(R.ofQ jfq34 * ((P * (R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)))) * E)))
      (-((P * (R.ofQ (mq (0 + 1)) * R.ofQ (mq (0 + 1)))) * E) +
        (-((P * (R.ofQ (mq (0 + 1)) * R.ofQ (mq (0 + 1)))) * E) + -((P * (R.ofQ (mq (0 + 1)) * R.ofQ (mq (0 + 1)))) * E))) :=
  RE.eqv [P, E]
    (e1 := .neg (.mul (.const jfq34) (.mul (.mul (.var 0) (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1))))) (.var 1))))
    (e2 := .add (.neg (.mul (.mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (.var 1)))
      (.add (.neg (.mul (.mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (.var 1)))
        (.neg (.mul (.mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (.var 1)))))
    fun v => by jfqr

/-- **`g₁ = e^{−3X₀}`.** -/
theorem jf_g1 (t : R) :
    R.Eqv (R.exp (-(R.ofQ jfq34 * (jmA 1 * R.exp t))))
      (R.exp (-(jmA 0 * R.exp t)) * (R.exp (-(jmA 0 * R.exp t)) * R.exp (-(jmA 0 * R.exp t)))) := by
  have h0 : R.Eqv (-(jmA 0 * R.exp t)) (-((R.pi * (R.ofQ (mq (0 + 1)) * R.ofQ (mq (0 + 1)))) * R.exp t)) :=
    R.neg_respects (R.mul_respects (R.exp_Lm 0) (R.eqv_refl _))
  have h1 : R.Eqv (-(R.ofQ jfq34 * (jmA 1 * R.exp t)))
      (-(jmA 0 * R.exp t) + (-(jmA 0 * R.exp t) + -(jmA 0 * R.exp t))) :=
    R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.exp_Lm 1) (R.eqv_refl _))))
      (R.eqv_trans (jf_g1_alg R.pi (R.exp t)) (R.add_respects (R.eqv_symm h0)
        (R.add_respects (R.eqv_symm h0) (R.eqv_symm h0))))
  exact R.eqv_trans (R.exp_respects h1) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))

theorem jf_X_nonneg (m : Nat) (t : R) : R.Le (R.ofQ 0) (jmA m * R.exp t) :=
  R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

theorem jf_K_nonneg : ∀ (p : List Q) (i : Nat), jfNN p = true → Q.Le 0 (jfK p i)
  | [], _, _ => Q.le_refl _
  | _ :: p, i, h => by
    have h1 := jf_and h
    exact Q.add_nonneg (Q.mul_nonneg (of_decide_eq_true h1.1) (ofInt_nonneg _)) (jf_K_nonneg p (i + 1) h1.2)

/-- **The tail bound**: `|Σ_{1≤m≤M} e^{−X_m}p_k(X_m)| ≤ 2K e^{−3X₀}`. -/
theorem jf_tail (k : Nat) {b : List Q} (hpb : jfAB (jePk k) b = true) (hb : jfNN b = true)
    {t : R} (ht : R.Le (R.ofQ 1) t) (M : Nat) :
    R.Le (R.abs (jfR k t M)) (R.ofQ (jfK b 0 + jfK b 0) *
      (R.exp (-(jmA 0 * R.exp t)) * (R.exp (-(jmA 0 * R.exp t)) * R.exp (-(jmA 0 * R.exp t))))) := by
  refine R.le_trans (jf_geo (S := jfR k t) (f := fun m => jeH (jePk k) m t)
    (g := fun m => R.exp (-(R.ofQ jfq34 * (jmA m * R.exp t)))) (jf_K_nonneg b 0 hb) (R.eqv_refl _)
    (fun M => R.eqv_refl _) (fun m => jf_h_bd hpb hb (jf_X_nonneg m t)) (fun m => jf_gstep ht m)
    (fun m => R.exp_nonneg _) M) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (jf_g1 t)))

/-! ## Products of bounded terms -/

theorem jf_negneg (X : R) : R.Eqv (-(-X)) X :=
  RE.eqv [X] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by jfqr

theorem jf_absprod {x y a b : R} (hx : R.Le (R.abs x) a) (hy : R.Le (R.abs y) b) :
    R.Le (-(a * b)) (-(R.abs (x * y))) :=
  R.le_trans (R.neg_le_neg (rmul_le2 hx hy (R.le_trans (R.abs_nonneg x) hx) (R.abs_nonneg y)))
    (R.le_of_eqv (R.neg_respects (R.eqv_symm (R.abs_mul_eqv x y))))

/-- `−ab ≤ xy` for `|x| ≤ a`, `|y| ≤ b`. -/
theorem jf_pge {x y a b : R} (hx : R.Le (R.abs x) a) (hy : R.Le (R.abs y) b) : R.Le (-(a * b)) (x * y) :=
  R.le_trans (jf_absprod hx hy) (R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv (jf_negneg _)))

/-- `−ab ≤ −xy` for `|x| ≤ a`, `|y| ≤ b`. -/
theorem jf_pgeN {x y a b : R} (hx : R.Le (R.abs x) a) (hy : R.Le (R.abs y) b) : R.Le (-(a * b)) (-(x * y)) :=
  R.le_trans (jf_absprod hx hy) (R.neg_le_neg (R.le_abs_self' _))

theorem jf_abound {u P B : R} (hu : R.Le (R.ofQ 0) u) (h : R.Le (R.abs P) B) : R.Le (R.abs (u * P)) (u * B) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg hu)
    (R.eqv_refl _))) (R.mul_le_mul_left' hu h))

theorem jf_add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv jf_zero_add) (R.add_le_add ha hb)

theorem jf_mono {w C C' : R} {ε : Q} (hw0 : R.Le (R.ofQ 0) w) (hw : R.Le w (R.ofQ ε)) (hε : Q.Le 0 ε)
    (hC : R.Le (R.ofQ 0) C) (hC' : R.Le (R.ofQ 0) C') :
    R.Le (w * C + w * w * C') (R.ofQ ε * C + R.ofQ ε * R.ofQ ε * C') :=
  R.add_le_add (R.mul_le_mul_nonneg hw hC) (R.mul_le_mul_nonneg (rmul_le2 hw hw (R.ofQ_le hε) hw0) hC')

/-- The form `Q₀Q₁ + t(Q₁² − Q₀Q₂)` exactly as `jeGh · t jeE` unfolds. -/
abbrev jfForm (Q0 Q1 Q2 t : R) : R :=
  R.ofQ 1 * (R.pw t 0 * (Q0 * Q1)) + (R.ofQ 1 * (R.pw t 1 * (Q1 * Q1)) +
    (R.ofQ (-1) * (R.pw t 1 * (Q0 * Q2)) + R.ofQ 0))

theorem jf_form_resp {Q0 Q1 Q2 Q0' Q1' Q2' : R} (t : R) (h0 : R.Eqv Q0 Q0') (h1 : R.Eqv Q1 Q1') (h2 : R.Eqv Q2 Q2') :
    R.Eqv (jfForm Q0 Q1 Q2 t) (jfForm Q0' Q1' Q2' t) :=
  R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects h0 h1)))
    (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects h1 h1)))
      (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects h0 h2)))
        (R.eqv_refl _)))

theorem jf_key_alg1 (u P0 P1 P2 B0 B1 B2 : R) (ρ : Q) :
    R.Eqv ((u * u) * ((P1 * P1 + -(P0 * P2)) + -((u * u) * (R.ofQ ρ * (B1 + B1 + B0 + B2)) +
        (u * u) * (u * u) * (R.ofQ ρ * R.ofQ ρ * R.ofQ 2))))
      (((u * P1) * (u * P1) + -((u * P0) * (u * P2))) +
        (-((u * B1) * (R.ofQ ρ * (u * (u * u)))) + -((u * B1) * (R.ofQ ρ * (u * (u * u)))) +
          -((R.ofQ ρ * (u * (u * u))) * (R.ofQ ρ * (u * (u * u)))) + -((u * B0) * (R.ofQ ρ * (u * (u * u)))) +
          -((R.ofQ ρ * (u * (u * u))) * (u * B2)) + -((R.ofQ ρ * (u * (u * u))) * (R.ofQ ρ * (u * (u * u)))))) :=
  RE.eqv [u, P0, P1, P2, B0, B1, B2]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.neg (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.const ρ) (.add (.add (.add (.var 5) (.var 5)) (.var 4)) (.var 6))))
        (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.const ρ) (.const ρ)) (.const 2)))))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 3)))))
      (.add (.add (.add (.add (.add
        (.neg (.mul (.mul (.var 0) (.var 5)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0))))))
        (.neg (.mul (.mul (.var 0) (.var 5)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.var 0) (.var 4)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.var 6)))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0))))))))
    fun v => by jfqr

theorem jf_key_alg2 (u P0 P1 P2 B0 B1 B2 : R) (ρ : Q) :
    R.Eqv ((u * u) * ((P0 * P1 + (P1 * P1 + -(P0 * P2))) + -((u * u) * (R.ofQ ρ * (B0 + B1 + (B1 + B1 + B0 + B2))) +
        (u * u) * (u * u) * (R.ofQ ρ * R.ofQ ρ * R.ofQ 3))))
      (((u * P0) * (u * P1) + (-((u * B0) * (R.ofQ ρ * (u * (u * u)))) + -((R.ofQ ρ * (u * (u * u))) * (u * B1)) +
          -((R.ofQ ρ * (u * (u * u))) * (R.ofQ ρ * (u * (u * u)))))) +
       (((u * P1) * (u * P1) + -((u * P0) * (u * P2))) +
        (-((u * B1) * (R.ofQ ρ * (u * (u * u)))) + -((u * B1) * (R.ofQ ρ * (u * (u * u)))) +
          -((R.ofQ ρ * (u * (u * u))) * (R.ofQ ρ * (u * (u * u)))) + -((u * B0) * (R.ofQ ρ * (u * (u * u)))) +
          -((R.ofQ ρ * (u * (u * u))) * (u * B2)) + -((R.ofQ ρ * (u * (u * u))) * (R.ofQ ρ * (u * (u * u))))))) :=
  RE.eqv [u, P0, P1, P2, B0, B1, B2]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.add (.mul (.var 1) (.var 2)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.neg (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.const ρ) (.add (.add (.var 4) (.var 5))
          (.add (.add (.add (.var 5) (.var 5)) (.var 4)) (.var 6)))))
        (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.const ρ) (.const ρ)) (.const 3)))))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (.add (.add (.neg (.mul (.mul (.var 0) (.var 4)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0))))))
          (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.var 5)))))
          (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0))))))))
      (.add (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 3)))))
      (.add (.add (.add (.add (.add
        (.neg (.mul (.mul (.var 0) (.var 5)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0))))))
        (.neg (.mul (.mul (.var 0) (.var 5)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.var 0) (.var 4)) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.var 6)))))
        (.neg (.mul (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))) (.mul (.const ρ) (.mul (.var 0) (.mul (.var 0) (.var 0)))))))))
    fun v => by jfqr

theorem jf_key_alg3 (u P0 P1 P2 r0 r1 r2 t : R) :
    R.Eqv (jfForm (u * P0 + r0) (u * P1 + r1) (u * P2 + r2) t)
      ((((u * P0) * (u * P1) + ((u * P0) * r1 + r0 * (u * P1) + r0 * r1)) +
        (((u * P1) * (u * P1) + -((u * P0) * (u * P2))) + ((u * P1) * r1 + (u * P1) * r1 + r1 * r1 +
          -((u * P0) * r2) + -(r0 * (u * P2)) + -(r0 * r2)))) +
       (t + -R.ofQ 1) * (((u * P1) * (u * P1) + -((u * P0) * (u * P2))) + ((u * P1) * r1 + (u * P1) * r1 + r1 * r1 +
          -((u * P0) * r2) + -(r0 * (u * P2)) + -(r0 * r2)))) :=
  RE.eqv [u, P0, P1, P2, r0, r1, r2, t]
    (e1 := .add (.mul (.const 1) (.mul (.const 1) (.mul (.add (.mul (.var 0) (.var 1)) (.var 4)) (.add (.mul (.var 0) (.var 2)) (.var 5)))))
      (.add (.mul (.const 1) (.mul (.mul (.const 1) (.var 7)) (.mul (.add (.mul (.var 0) (.var 2)) (.var 5)) (.add (.mul (.var 0) (.var 2)) (.var 5)))))
        (.add (.mul (.const (-1)) (.mul (.mul (.const 1) (.var 7)) (.mul (.add (.mul (.var 0) (.var 1)) (.var 4)) (.add (.mul (.var 0) (.var 3)) (.var 6)))))
          (.const 0))))
    (e2 := .add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
          (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 5)) (.mul (.var 4) (.mul (.var 0) (.var 2)))) (.mul (.var 4) (.var 5))))
        (.add (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 3)))))
          (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 2)) (.var 5)) (.mul (.mul (.var 0) (.var 2)) (.var 5))) (.mul (.var 5) (.var 5)))
            (.neg (.mul (.mul (.var 0) (.var 1)) (.var 6)))) (.neg (.mul (.var 4) (.mul (.var 0) (.var 3))))) (.neg (.mul (.var 4) (.var 6))))))
      (.mul (.add (.var 7) (.neg (.const 1)))
        (.add (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 3)))))
          (.add (.add (.add (.add (.add (.mul (.mul (.var 0) (.var 2)) (.var 5)) (.mul (.mul (.var 0) (.var 2)) (.var 5))) (.mul (.var 5) (.var 5)))
            (.neg (.mul (.mul (.var 0) (.var 1)) (.var 6)))) (.neg (.mul (.var 4) (.mul (.var 0) (.var 3))))) (.neg (.mul (.var 4) (.var 6)))))))
    fun v => by jfqr

/-- **The division-free combination.** If `|P_k| ≤ B_k`, `|r_k| ≤ ρu³`, `u² ≤ ε`, `t ≥ 1` and the two polynomial
  inequalities hold, then `Q₀Q₁ + t(Q₁² − Q₀Q₂) ≥ 0` for `Q_k = uP_k + r_k`. -/
theorem jf_key {u P0 P1 P2 B0 B1 B2 r0 r1 r2 t : R} {ρ ε : Q} (hρ : Q.Le 0 ρ) (hε : Q.Le 0 ε)
    (hu : R.Le (R.ofQ 0) u) (hw : R.Le (u * u) (R.ofQ ε))
    (hP0 : R.Le (R.abs P0) B0) (hP1 : R.Le (R.abs P1) B1) (hP2 : R.Le (R.abs P2) B2)
    (hr0 : R.Le (R.abs r0) (R.ofQ ρ * (u * (u * u)))) (hr1 : R.Le (R.abs r1) (R.ofQ ρ * (u * (u * u))))
    (hr2 : R.Le (R.abs r2) (R.ofQ ρ * (u * (u * u)))) (ht : R.Le (R.ofQ 1) t)
    (hA : R.Le (R.ofQ ε * (R.ofQ ρ * (B1 + B1 + B0 + B2)) + R.ofQ ε * R.ofQ ε * (R.ofQ ρ * R.ofQ ρ * R.ofQ 2))
      (P1 * P1 + -(P0 * P2)))
    (hB : R.Le (R.ofQ ε * (R.ofQ ρ * (B0 + B1 + (B1 + B1 + B0 + B2))) +
        R.ofQ ε * R.ofQ ε * (R.ofQ ρ * R.ofQ ρ * R.ofQ 3)) (P0 * P1 + (P1 * P1 + -(P0 * P2)))) :
    R.Le (R.ofQ 0) (jfForm (u * P0 + r0) (u * P1 + r1) (u * P2 + r2) t) := by
  have ha0 := jf_abound hu hP0
  have ha1 := jf_abound hu hP1
  have ha2 := jf_abound hu hP2
  have hF0 := R.add_le_add (R.add_le_add (jf_pge ha0 hr1) (jf_pge hr0 ha1)) (jf_pge hr0 hr1)
  have l11 := jf_pge ha1 hr1
  have hF1 := R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add l11 l11) (jf_pge hr1 hr1))
    (jf_pgeN ha0 hr2)) (jf_pgeN hr0 ha2)) (jf_pgeN hr0 hr2)
  have hw0 : R.Le (R.ofQ 0) (u * u) := R.mul_nonneg hu hu
  have hB0 := R.le_trans (R.abs_nonneg _) hP0
  have hB1 := R.le_trans (R.abs_nonneg _) hP1
  have hB2 := R.le_trans (R.abs_nonneg _) hP2
  have hρ' : R.Le (R.ofQ 0) (R.ofQ ρ) := R.ofQ_le hρ
  have hS : R.Le (R.ofQ 0) (B1 + B1 + B0 + B2) := jf_add_nn (jf_add_nn (jf_add_nn hB1 hB1) hB0) hB2
  have hCA : R.Le (R.ofQ 0) (R.ofQ ρ * (B1 + B1 + B0 + B2)) := R.mul_nonneg hρ' hS
  have hCB : R.Le (R.ofQ 0) (R.ofQ ρ * (B0 + B1 + (B1 + B1 + B0 + B2))) :=
    R.mul_nonneg hρ' (jf_add_nn (jf_add_nn hB0 hB1) hS)
  have hC2 : R.Le (R.ofQ 0) (R.ofQ ρ * R.ofQ ρ * R.ofQ 2) := R.mul_nonneg (R.mul_nonneg hρ' hρ') (R.ofQ_le (by decide))
  have hC3 : R.Le (R.ofQ 0) (R.ofQ ρ * R.ofQ ρ * R.ofQ 3) := R.mul_nonneg (R.mul_nonneg hρ' hρ') (R.ofQ_le (by decide))
  have hG1 := R.le_trans (R.mul_nonneg hw0 (R.sub_nonneg (R.le_trans (jf_mono hw0 hw hε hCA hC2) hA)))
    (R.le_trans (R.le_of_eqv (jf_key_alg1 u P0 P1 P2 B0 B1 B2 ρ)) (R.add_le_add (R.le_refl _) hF1))
  have hG01 := R.le_trans (R.mul_nonneg hw0 (R.sub_nonneg (R.le_trans (jf_mono hw0 hw hε hCB hC3) hB)))
    (R.le_trans (R.le_of_eqv (jf_key_alg2 u P0 P1 P2 B0 B1 B2 ρ))
      (R.add_le_add (R.add_le_add (R.le_refl _) hF0) (R.add_le_add (R.le_refl _) hF1)))
  refine R.le_trans (jf_add_nn hG01 (R.mul_nonneg (R.sub_nonneg ht) hG1))
    (R.le_of_eqv (R.eqv_symm (jf_key_alg3 u P0 P1 P2 r0 r1 r2 t)))

/-! ## The polynomials `p₀, p₁, p₂` and the two polynomial inequalities -/

/-- `p₀ = [0, −3/2, 1]`. -/
def jfL0 : List Q := [0, ⟨-3, 2, by decide⟩, 1]
/-- `p₁ = [0, −15/8, 15/4, −1]`. -/
def jfL1 : List Q := [0, ⟨-15, 8, by decide⟩, ⟨15, 4, by decide⟩, ⟨-1, 1, by decide⟩]
/-- `p₂ = [0, −75/32, 165/16, −7, 1]`. -/
def jfL2 : List Q := [0, ⟨-75, 32, by decide⟩, ⟨165, 16, by decide⟩, ⟨-7, 1, by decide⟩, 1]
/-- `|p₀|`. -/
def jfB0 : List Q := [0, ⟨3, 2, by decide⟩, 1]
/-- `|p₁|`. -/
def jfB1 : List Q := [0, ⟨15, 8, by decide⟩, ⟨15, 4, by decide⟩, 1]
/-- `|p₂|`. -/
def jfB2 : List Q := [0, ⟨75, 32, by decide⟩, ⟨165, 16, by decide⟩, ⟨7, 1, by decide⟩, 1]

/-- The tail constant `ρ = 18343 ≥ 2K_k` (`K₀ = 38`, `K₁ = 1023/2`, `K₂ = 73371/8`). -/
abbrev jfRho : Q := ⟨18343, 1, by decide⟩
/-- `ε = 2^{−16}`. -/
abbrev jfEps : Q := invSucc 65535

/-- `(A − ε C_A − ε² C_A′)(8 + y)`. -/
def jfSA : List Q := [⟨42111446241551, 2147483648, by decide⟩, ⟨29177162011, 2097152, by decide⟩,
  ⟨4073507365, 1048576, by decide⟩, ⟨35145281, 65536, by decide⟩, ⟨2406489, 65536, by decide⟩, 1]
/-- `(B − ε C_B − ε² C_B′)(8 + y)`. -/
def jfSB : List Q := [⟨19111071159085, 4294967296, by decide⟩, ⟨5691249703, 2097152, by decide⟩,
  ⟨624495121, 1048576, by decide⟩, ⟨1851213, 32768, by decide⟩, ⟨129113, 65536, by decide⟩]

theorem jf_le_add {a c : R} (hc : R.Le (R.ofQ 0) c) : R.Le a (a + c) :=
  R.le_trans (R.le_of_eqv (jf_add_zero a)) (R.add_le_add (R.le_refl _) hc)

theorem jf_y_nonneg {X : R} (hX : R.Le (R.ofQ 8) X) : R.Le (R.ofQ 0) (X + -R.ofQ 8) := R.sub_nonneg hX

theorem jf_polyA_eqv (X : R) :
    R.Eqv (jePv jfL1 X * jePv jfL1 X + -(jePv jfL0 X * jePv jfL2 X))
      ((R.ofQ jfEps * (R.ofQ jfRho * (jePv jfB1 X + jePv jfB1 X + jePv jfB0 X + jePv jfB2 X)) +
        R.ofQ jfEps * R.ofQ jfEps * (R.ofQ jfRho * R.ofQ jfRho * R.ofQ 2)) + jePv jfSA (X + -R.ofQ 8)) :=
  RE.eqv [X]
    (e1 := .add (.mul (jfRE jfL1 (.var 0)) (jfRE jfL1 (.var 0))) (.neg (.mul (jfRE jfL0 (.var 0)) (jfRE jfL2 (.var 0)))))
    (e2 := .add (.add (.mul (.const jfEps) (.mul (.const jfRho) (.add (.add (.add (jfRE jfB1 (.var 0)) (jfRE jfB1 (.var 0)))
        (jfRE jfB0 (.var 0))) (jfRE jfB2 (.var 0)))))
      (.mul (.mul (.const jfEps) (.const jfEps)) (.mul (.mul (.const jfRho) (.const jfRho)) (.const 2))))
      (jfRE jfSA (.add (.var 0) (.neg (.const 8)))))
    fun v => by simp only [jfL0, jfL1, jfL2, jfB0, jfB1, jfB2, jfSA]; jfqrN

theorem jf_polyB_eqv (X : R) :
    R.Eqv (jePv jfL0 X * jePv jfL1 X + (jePv jfL1 X * jePv jfL1 X + -(jePv jfL0 X * jePv jfL2 X)))
      ((R.ofQ jfEps * (R.ofQ jfRho * (jePv jfB0 X + jePv jfB1 X +
          (jePv jfB1 X + jePv jfB1 X + jePv jfB0 X + jePv jfB2 X))) +
        R.ofQ jfEps * R.ofQ jfEps * (R.ofQ jfRho * R.ofQ jfRho * R.ofQ 3)) + jePv jfSB (X + -R.ofQ 8)) :=
  RE.eqv [X]
    (e1 := .add (.mul (jfRE jfL0 (.var 0)) (jfRE jfL1 (.var 0)))
      (.add (.mul (jfRE jfL1 (.var 0)) (jfRE jfL1 (.var 0))) (.neg (.mul (jfRE jfL0 (.var 0)) (jfRE jfL2 (.var 0))))))
    (e2 := .add (.add (.mul (.const jfEps) (.mul (.const jfRho) (.add (.add (jfRE jfB0 (.var 0)) (jfRE jfB1 (.var 0)))
        (.add (.add (.add (jfRE jfB1 (.var 0)) (jfRE jfB1 (.var 0))) (jfRE jfB0 (.var 0))) (jfRE jfB2 (.var 0))))))
      (.mul (.mul (.const jfEps) (.const jfEps)) (.mul (.mul (.const jfRho) (.const jfRho)) (.const 3))))
      (jfRE jfSB (.add (.var 0) (.neg (.const 8)))))
    fun v => by simp only [jfL0, jfL1, jfL2, jfB0, jfB1, jfB2, jfSB]; jfqrN

/-- **`ε C_A + ε² C_A′ ≤ p₁² − p₀p₂`** for `X ≥ 8`. -/
theorem jf_polyA {X : R} (hX : R.Le (R.ofQ 8) X) :
    R.Le (R.ofQ jfEps * (R.ofQ jfRho * (jePv jfB1 X + jePv jfB1 X + jePv jfB0 X + jePv jfB2 X)) +
        R.ofQ jfEps * R.ofQ jfEps * (R.ofQ jfRho * R.ofQ jfRho * R.ofQ 2))
      (jePv jfL1 X * jePv jfL1 X + -(jePv jfL0 X * jePv jfL2 X)) :=
  R.le_trans (jf_le_add (jf_pv_nonneg (jf_y_nonneg hX) jfSA (by decide)))
    (R.le_of_eqv (R.eqv_symm (jf_polyA_eqv X)))

/-- **`ε C_B + ε² C_B′ ≤ p₀p₁ + p₁² − p₀p₂`** for `X ≥ 8`. -/
theorem jf_polyB {X : R} (hX : R.Le (R.ofQ 8) X) :
    R.Le (R.ofQ jfEps * (R.ofQ jfRho * (jePv jfB0 X + jePv jfB1 X +
          (jePv jfB1 X + jePv jfB1 X + jePv jfB0 X + jePv jfB2 X))) +
        R.ofQ jfEps * R.ofQ jfEps * (R.ofQ jfRho * R.ofQ jfRho * R.ofQ 3))
      (jePv jfL0 X * jePv jfL1 X + (jePv jfL1 X * jePv jfL1 X + -(jePv jfL0 X * jePv jfL2 X))) :=
  R.le_trans (jf_le_add (jf_pv_nonneg (jf_y_nonneg hX) jfSB (by decide)))
    (R.le_of_eqv (R.eqv_symm (jf_polyB_eqv X)))

/-! ## `X₀ = πeᵗ ≥ 8` and `e^{−2X₀} ≤ 2^{−16}` -/

theorem jf_mul11 (P : R) : R.Eqv P (P * (R.ofQ (mq (0 + 1)) * R.ofQ (mq (0 + 1)))) :=
  RE.eqv [P] (e1 := .var 0) (e2 := .mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) fun v => by jfqr

/-- **`X₀ = A₀eᵗ ≥ 8`** for `t ≥ 1` (`π ≥ 78/25`, `e ≥ 27/10`). -/
theorem jf_X8 {t : R} (ht : R.Le (R.ofQ 1) t) : R.Le (R.ofQ 8) (jmA 0 * R.exp t) := by
  have hpi : R.Le (R.ofQ (⟨78, 25, by decide⟩ : Q)) (jmA 0) :=
    R.le_trans pi_ge_312 (R.le_of_eqv (R.eqv_trans (jf_mul11 R.pi) (R.eqv_symm (R.exp_Lm 0))))
  have he : R.Le (R.ofQ (⟨27, 10, by decide⟩ : Q)) (R.exp t) :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge 1 (K := 12) (by decide +kernel))) (R.exp_mono ht)
  have h := rmul_le2 hpi he (R.le_trans (R.ofQ_le (by decide)) hpi) (R.ofQ_le (by decide))
  exact R.le_trans (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm (jf_ofQ_mul _ _)))) h

theorem jf_two_alg (X : R) : R.Eqv (-X + -X) (-(R.ofQ (mq 16)) + (R.ofQ 8 + -X + (R.ofQ 8 + -X))) :=
  RE.eqv [X] (e1 := .add (.neg (.var 0)) (.neg (.var 0)))
    (e2 := .add (.neg (.const (mq 16))) (.add (.add (.const 8) (.neg (.var 0))) (.add (.const 8) (.neg (.var 0)))))
    fun v => by jfqr

/-- **`u² ≤ 2^{−16}`** for `u = e^{−X₀}`. -/
theorem jf_u2 {t : R} (ht : R.Le (R.ofQ 1) t) :
    R.Le (R.exp (-(jmA 0 * R.exp t)) * R.exp (-(jmA 0 * R.exp t))) (R.ofQ jfEps) := by
  have h8 := jf_X8 ht
  have hn : R.Le (R.ofQ 8 + -(jmA 0 * R.exp t)) (R.ofQ 0) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h8)) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const 8) (.neg (.const 8))) (e2 := .const 0) fun v => by jfqr))
  have hexp : R.Le (-(jmA 0 * R.exp t) + -(jmA 0 * R.exp t)) (-(R.ofQ (mq 16))) := by
    refine R.le_trans (R.le_of_eqv (jf_two_alg _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add hn hn))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.neg (.const (mq 16))) (.add (.const 0) (.const 0))) (e2 := .neg (.const (mq 16)))
      fun v => by jfqr
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono hexp)
    (R.le_trans (R.exp_neg_le_pow2 16) (R.ofQ_le (by decide))))

/-! ## Assembly -/

theorem jf_cube_nonneg {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (u * (u * u)) :=
  R.mul_nonneg hu (R.mul_nonneg hu hu)

/-- **The far region: `Q₀Q₁ + t(Q₁² − Q₀Q₂) ≥ 0` for `t ≥ 1` and every `M`.** -/
theorem je_far (M : Nat) {t : R} (ht : R.Le (R.ofQ 1) t) : R.Le (R.ofQ 0) (jeGh M t jeE) := by
  have hX8 := jf_X8 ht
  have hX0 : R.Le (R.ofQ 0) (jmA 0 * R.exp t) := jf_X_nonneg 0 t
  have hu := R.exp_nonneg (-(jmA 0 * R.exp t))
  have hu3 := jf_cube_nonneg hu
  have hr0 := R.le_trans (jf_tail 0 (b := jfB0) (by decide +kernel) (by decide) ht M)
    (R.mul_le_mul_nonneg (R.ofQ_le (by decide +kernel : Q.Le (jfK jfB0 0 + jfK jfB0 0) jfRho)) hu3)
  have hr1 := R.le_trans (jf_tail 1 (b := jfB1) (by decide +kernel) (by decide) ht M)
    (R.mul_le_mul_nonneg (R.ofQ_le (by decide +kernel : Q.Le (jfK jfB1 0 + jfK jfB1 0) jfRho)) hu3)
  have hr2 := R.le_trans (jf_tail 2 (b := jfB2) (by decide +kernel) (by decide) ht M)
    (R.mul_le_mul_nonneg (R.ofQ_le (by decide +kernel : Q.Le (jfK jfB2 0 + jfK jfB2 0) jfRho)) hu3)
  have e0 := jf_pv_lresp (jmA 0 * R.exp t) jfL0 (jePk 0) (by decide +kernel)
  have e1 := jf_pv_lresp (jmA 0 * R.exp t) jfL1 (jePk 1) (by decide +kernel)
  have e2 := jf_pv_lresp (jmA 0 * R.exp t) jfL2 (jePk 2) (by decide +kernel)
  have hA := R.le_trans (jf_polyA hX8) (R.le_of_eqv (R.add_respects (R.mul_respects e1 e1)
    (R.neg_respects (R.mul_respects e0 e2))))
  have hB := R.le_trans (jf_polyB hX8) (R.le_of_eqv (R.add_respects (R.mul_respects e0 e1)
    (R.add_respects (R.mul_respects e1 e1) (R.neg_respects (R.mul_respects e0 e2)))))
  have key := jf_key (by decide) (by decide) hu (jf_u2 ht)
    (jf_pv_abs hX0 (jePk 0) jfB0 (by decide +kernel)) (jf_pv_abs hX0 (jePk 1) jfB1 (by decide +kernel))
    (jf_pv_abs hX0 (jePk 2) jfB2 (by decide +kernel)) hr0 hr1 hr2 ht hA hB
  show R.Le (R.ofQ 0) (jfForm (jeQh 0 t M) (jeQh 1 t M) (jeQh 2 t M) t)
  exact R.le_trans key (R.le_of_eqv (jf_form_resp t (R.eqv_symm (jf_Q_split 0 t M))
    (R.eqv_symm (jf_Q_split 1 t M)) (R.eqv_symm (jf_Q_split 2 t M))))

end Cx

end TDLean.Constructive
