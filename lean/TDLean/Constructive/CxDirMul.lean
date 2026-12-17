/-
  TDLean.Constructive.CxDirMul -- multiplying Dirichlet series, with an explicit rate.

  * Finite sums in `Cx` (`esum`): termwise sums, zero tails, single terms, the swap of a double
    sum, the product of two sums, and `‖Σ‖ ≤ Σ ‖·‖`; real counterparts on `R.fsum`.
  * Real powers: `(d+1)^{−σ} (e+1)^{−σ} = ((d+1)(e+1))^{−σ}` (`R.rpow_mul_nat`), the split
    `n^{−1−2η} = n^{−1−η} n^{−η}` (`R.rpow_split`), and `Σ_{n ≤ N} (n+1)^{−1−η} ≤ 1 + 1/η`
    (`R.rpow_sum_le'`).
  * **The Dirichlet product** `c_n = Σ_{(d+1)(e+1) = n+1} a_d b_e` (`Cx.dconv`). The square
    `Σ_{d,e ≤ N} a_d b_e` splits along the hyperbola `(d+1)(e+1) ≤ N+1`: the part below it is
    exactly `Σ_{n ≤ N} c_n` (`Cx.tri_collapse`, by indicators, a swap and single terms), and the
    part above it is at most `C (N+1)^{−η}` because `((d+1)(e+1))^{−η} ≤ (N+1)^{−η}` there and the
    rest factorises (`Cx.out_bound`). Hence (`Cx.dmul_finite`)
    `‖(Σ_{≤N} a)(Σ_{≤N} b) − Σ_{≤N} c‖ ≤ (N+1)^{−η} · Ka(2j+3) · Kb(2j+3)` for terms bounded by
    `K (n+1)^{−1−1/(j+1)}`, and **`(Σ a)(Σ b) = Σ c`** (`Cx.dmul_lim`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogDeriv
import TDLean.Constructive.VonMangoldt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Real powers -/

theorem R.rpow_mono_n {σ : R} (hσ : R.Le (R.ofQ 0) σ) {n m : Nat} (h : n ≤ m) :
    R.Le (R.rpowNeg σ m) (R.rpowNeg σ n) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' hσ (R.lnat_le h)))

/-- **`(d+1)^{−σ} (e+1)^{−σ} = ((d+1)(e+1))^{−σ}`.** -/
theorem R.rpow_mul_nat (σ : R) (d e : Nat) :
    R.Eqv (R.rpowNeg σ d * R.rpowNeg σ e) (R.rpowNeg σ (d + e + d * e)) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  refine R.eqv_trans ?_ (R.neg_respects (R.mul_respects (R.eqv_refl σ) (R.lnat_add d e)))
  exact RE.eqv [σ, R.lnat d, R.lnat e] (e1 := .add (.neg (.mul (.var 0) (.var 1)))
    (.neg (.mul (.var 0) (.var 2)))) (e2 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
    fun v => by qring

/-- `(n+1)^{−1−1/(j+1)} = (n+1)^{−1−η} (n+1)^{−η}` with `η = 1/(2j+2)`. -/
theorem R.rpow_split (j n : Nat) :
    R.Eqv (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n *
        R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) n) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  exact RE.eqv [R.lnat n] (e1 := .neg (.mul (.add (.const 1) (.const (invSucc j))) (.var 0)))
    (e2 := .add (.neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0)))
      (.neg (.mul (.const (invSucc (2 * j + 1))) (.var 0)))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
        neg_den, mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem R.one_add_inv_nonneg (j : Nat) : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg j)))

theorem R.rpow_sum_le (j : Nat) : ∀ N,
    R.Le (R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) +
      R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (mq (j + 2)))
  | 0 => R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.zero_add0 _)
      (Cx.rpow_le_one _ (R.one_add_inv_nonneg j) 0)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (Cx.rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) 0))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const 1) (.mul (.const (mq (j + 1))) (.const 1)))
          (e2 := .const (mq (j + 2))) fun v => by qringc))
  | N + 1 => by
    have T := R.rpow_tele' j N
    have ih := R.rpow_sum_le j N
    change R.Le ((R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) +
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1)) +
        R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) (N + 1)) _
    generalize R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) = F at ih ⊢
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1) = X at T ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) N = a at T ih ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) (N + 1) = b at T ⊢
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl F) T) (R.le_refl _))
      (R.le_of_eqv_of_le ?_ ih)
    exact RE.eqv [F, a, b] (e1 := .add (.add (.var 0) (.mul (.const (mq (j + 1)))
      (.add (.var 1) (.neg (.var 2))))) (.mul (.const (mq (j + 1))) (.var 2)))
      (e2 := .add (.var 0) (.mul (.const (mq (j + 1))) (.var 1))) fun v => by qringc

/-- **`Σ_{n ≤ N} (n+1)^{−1−1/(j+1)} ≤ j + 2`.** -/
theorem R.rpow_sum_le' (j N : Nat) :
    R.Le (R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1))
      (R.ofQ (mq (j + 2))) :=
  R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add (R.le_refl _)
    (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.rpow_nonneg _ N)))) (R.rpow_sum_le j N)

theorem R.fsum_le {f g : Nat → R} (h : ∀ i, R.Le (f i) (g i)) : ∀ n, R.Le (R.fsum f n) (R.fsum g n)
  | 0 => R.le_refl _
  | n + 1 => R.add_le_add (R.fsum_le h n) (h n)

theorem R.fsum_prod (f g : Nat → R) (B : Nat) : ∀ A,
    R.Eqv (R.fsum f A * R.fsum g B) (R.fsum (fun a => R.fsum (fun b => f a * g b) B) A)
  | 0 => RE.eqv [R.fsum g B] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc
  | A + 1 => R.eqv_trans (RE.eqv [R.fsum f A, f A, R.fsum g B]
      (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by qring)
      (R.add_respects (R.fsum_prod f g B A) (R.fsum_smul (f A) g B))

namespace Cx

/-! ## Identities -/

theorem rd_alg (A B G : Cx) : Eqv ((A + B) * G) (A * G + B * G) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, G.re, G.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3))
      (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var
      2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, G.re, G.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var
      4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2)
      (.var 5)) (.mul (.var 3) (.var 4)))))
    fun v => by qring⟩

theorem addsub_alg (T O : Cx) : Eqv ((T + O) + -T) O :=
  ⟨RE.eqv [T.re, T.im, O.re, O.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
    (e2 := (.var 2))
    fun v => by qring,
  RE.eqv [T.re, T.im, O.re, O.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
    (e2 := (.var 3))
    fun v => by qring⟩

theorem lim3_alg (A B C X Y CN : Cx) :
    Eqv (A * B + -C) ((((A + -X) * B + X * (B + -Y)) + (X * Y + -CN)) + (CN + -C)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, X.re, X.im, Y.re, Y.im, CN.re, CN.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 4))))
    (e2 := (.add (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 6))) (.var 2)) (.neg (.mul
      (.add (.var 1) (.neg (.var 7))) (.var 3)))) (.add (.mul (.var 6) (.add (.var 2) (.neg (.var
      8)))) (.neg (.mul (.var 7) (.add (.var 3) (.neg (.var 9))))))) (.add (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.neg (.var 10)))) (.add (.var 10) (.neg (.var
      4)))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, X.re, X.im, Y.re, Y.im, CN.re, CN.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 5))))
    (e2 := (.add (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 6))) (.var 3)) (.mul (.add
      (.var 1) (.neg (.var 7))) (.var 2))) (.add (.mul (.var 6) (.add (.var 3) (.neg (.var 9))))
      (.mul (.var 7) (.add (.var 2) (.neg (.var 8)))))) (.add (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8))) (.neg (.var 11)))) (.add (.var 11) (.neg (.var 5)))))
    fun v => by qring⟩

/-! ## Finite sums in `Cx` -/

theorem esum_plus (f g : Nat → Cx) : ∀ n,
    Eqv (esum (fun i => f i + g i) n) (esum f n + esum g n)
  | 0 => eqv_symm (zero_add' _)
  | n + 1 => eqv_trans (add_respects (esum_plus f g n) (eqv_refl _)) (r4_alg _ _ _ _)

theorem esum_zero {f : Nat → Cx} {n : Nat} (h : ∀ i, i < n → Eqv (f i) (ofR (R.ofQ 0))) :
    ∀ m, m ≤ n → Eqv (esum f m) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | m + 1, hm => eqv_trans (add_respects (esum_zero h m (by omega)) (h m (by omega)))
      (zero_add' _)

theorem esum_tail {f : Nat → Cx} {A : Nat} (h : ∀ i, A ≤ i → Eqv (f i) (ofR (R.ofQ 0))) :
    ∀ t, Eqv (esum f (A + t)) (esum f A)
  | 0 => eqv_refl _
  | t + 1 => eqv_trans (add_respects (esum_tail h t) (h (A + t) (Nat.le_add_right _ _)))
      (eqv_symm (add_zero' _))

theorem esum_tail' {f : Nat → Cx} {A B : Nat} (h : ∀ i, A ≤ i → Eqv (f i) (ofR (R.ofQ 0)))
    (hAB : A ≤ B) : Eqv (esum f B) (esum f A) := by
  obtain ⟨t, rfl⟩ : ∃ t, B = A + t := ⟨B - A, by omega⟩
  exact esum_tail h t

theorem esum_single {f : Nat → Cx} {q : Nat} :
    ∀ n, q < n → (∀ i, i < n → i ≠ q → Eqv (f i) (ofR (R.ofQ 0))) → Eqv (esum f n) (f q)
  | 0, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, hq, h => by
    change Eqv (esum f n + f n) (f q)
    cases Nat.decEq q n with
    | isTrue e =>
      subst e
      exact eqv_trans (add_respects (esum_zero (n := q) (fun i hi => h i (by omega) (by omega))
        q (Nat.le_refl _)) (eqv_refl _)) (zero_add' _)
    | isFalse e =>
      exact eqv_trans (add_respects (esum_single n (by omega) (fun i hi hne => h i (by omega) hne))
        (h n (by omega) (fun h' => e h'.symm))) (eqv_symm (add_zero' _))

theorem esum_swap (f : Nat → Nat → Cx) (B : Nat) : ∀ A,
    Eqv (esum (fun a => esum (fun b => f a b) B) A) (esum (fun b => esum (fun a => f a b) A) B)
  | 0 => eqv_symm (esum_zero (n := B) (fun _ _ => eqv_refl _) B (Nat.le_refl _))
  | A + 1 => eqv_trans (add_respects (esum_swap f B A) (eqv_refl _))
      (eqv_symm (esum_plus (fun b => esum (fun a => f a b) A) (fun b => f A b) B))

theorem esum_prod (f g : Nat → Cx) (B : Nat) : ∀ A,
    Eqv (esum f A * esum g B) (esum (fun a => esum (fun b => f a * g b) B) A)
  | 0 => zero_mul_eqv _
  | A + 1 => eqv_trans (rd_alg _ _ _) (add_respects (esum_prod f g B A)
      (eqv_symm (esum_smul (f A) g B)))

theorem esum_norm_le (f : Nat → Cx) : ∀ n,
    R.Le (norm (esum f n)) (R.fsum (fun i => norm (f i)) n)
  | 0 => norm_zero_le'
  | n + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (esum_norm_le f n) (R.le_refl _))

/-! ## The square, the hyperbola and the product -/

/-- **The Dirichlet product** `c_n = Σ_{(d+1)(e+1) = n+1} a_d b_e`. -/
def dconv (a b : Nat → Cx) (n : Nat) : Cx :=
  esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (a d * b e)
    (ofR (R.ofQ 0))) (n + 1)) (n + 1)

theorem cond_split (P : Prop) [Decidable P] (x : Cx) :
    Eqv x (cond (decide P) x (ofR (R.ofQ 0)) + cond (decide ¬P) x (ofR (R.ofQ 0))) := by
  by_cases h : P
  · rw [decide_eq_true h, decide_eq_false (fun h' => h' h)]; exact add_zero' _
  · rw [decide_eq_false h, decide_eq_true h]; exact eqv_symm (zero_add' _)

/-- The square splits along the hyperbola `(d+1)(e+1) ≤ N+1`. -/
theorem rect_split (F : Nat → Nat → Cx) (N : Nat) :
    Eqv (esum (fun d => esum (fun e => F d e) (N + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) ≤ N + 1)) (F d e)
          (ofR (R.ofQ 0))) (N + 1)) (N + 1) +
        esum (fun d => esum (fun e => cond (decide ¬((d + 1) * (e + 1) ≤ N + 1)) (F d e)
          (ofR (R.ofQ 0))) (N + 1)) (N + 1)) :=
  eqv_trans (esum_congr (fun _ _ => eqv_trans (esum_congr (fun _ _ => cond_split _ _) _
    (Nat.le_refl _)) (esum_plus _ _ _)) _ (Nat.le_refl _)) (esum_plus _ _ _)

theorem hyp_term_zero (F : Nat → Nat → Cx) {n d e : Nat} (h : n + 1 < (d + 1) * (e + 1)) :
    Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) := by
  rw [decide_eq_false (by omega)]; exact eqv_refl _

/-- The inner double sum of `c_n` may run over the whole square `d, e ≤ N` for `n ≤ N`. -/
theorem dconv_extend (F : Nat → Nat → Cx) {n N : Nat} (hn : n < N + 1) :
    Eqv (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e)
        (ofR (R.ofQ 0))) (n + 1)) (n + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e)
        (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  have hin : ∀ d, Eqv (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e)
      (ofR (R.ofQ 0))) (N + 1)) (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e)
      (ofR (R.ofQ 0))) (n + 1)) := fun d =>
    esum_tail' (fun e he => hyp_term_zero F (by
      have : 1 * (e + 1) ≤ (d + 1) * (e + 1) := Nat.mul_le_mul_right _ (by omega)
      omega)) (by omega)
  refine eqv_trans (esum_congr (fun d _ => eqv_symm (hin d)) _ (Nat.le_refl _))
    (eqv_symm (esum_tail' (fun d hd => esum_zero (fun e _ => hyp_term_zero F (by
      have : (d + 1) * 1 ≤ (d + 1) * (e + 1) := Nat.mul_le_mul_left _ (by omega)
      omega)) _ (Nat.le_refl _)) (by omega)))

theorem hyp_single (x : Cx) (d e N : Nat) :
    Eqv (esum (fun n => cond (decide ((d + 1) * (e + 1) = n + 1)) x (ofR (R.ofQ 0))) (N + 1))
      (cond (decide ((d + 1) * (e + 1) ≤ N + 1)) x (ofR (R.ofQ 0))) := by
  have hpos : 1 ≤ (d + 1) * (e + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos e)
  by_cases h : (d + 1) * (e + 1) ≤ N + 1
  · rw [decide_eq_true h]
    refine eqv_trans (esum_single (q := (d + 1) * (e + 1) - 1) _ (by omega) (fun i _ hne => by
      rw [decide_eq_false (by omega)]; exact eqv_refl _)) ?_
    rw [decide_eq_true (by omega)]; exact eqv_refl _
  · rw [decide_eq_false h]
    exact esum_zero (fun i hi => by rw [decide_eq_false (by omega)]; exact eqv_refl _) _
      (Nat.le_refl _)

/-- **Below the hyperbola**: `Σ_{n ≤ N} c_n = Σ_{d, e ≤ N, (d+1)(e+1) ≤ N+1} a_d b_e`. -/
theorem tri_collapse (F : Nat → Nat → Cx) (N : Nat) :
    Eqv (esum (fun n => esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
        (F d e) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) ≤ N + 1)) (F d e)
        (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  refine eqv_trans (esum_congr (fun n hn => dconv_extend F hn) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_swap (fun n d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
    (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1) (N + 1)) ?_
  refine esum_congr (fun d _ => ?_) _ (Nat.le_refl _)
  refine eqv_trans (esum_swap (fun n e => cond (decide ((d + 1) * (e + 1) = n + 1))
    (F d e) (ofR (R.ofQ 0))) (N + 1) (N + 1)) ?_
  exact esum_congr (fun e _ => hyp_single (F d e) d e N) _ (Nat.le_refl _)

/-- One term above the hyperbola: `‖a_d b_e‖ ≤ (N+1)^{−η} · Ka (d+1)^{−1−η} · Kb (e+1)^{−1−η}`. -/
theorem out_term {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N d e : Nat) :
    R.Le (norm (cond (decide ¬((d + 1) * (e + 1) ≤ N + 1)) (a d * b e) (ofR (R.ofQ 0))))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d) *
          (R.ofQ (mq Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e))) := by
  have hη := R.ofQ_le (invSucc_nonneg (2 * j + 1))
  have hA := R.ofQ_mul_nonneg (ofInt_nonneg Ka)
    (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d)
  have hB := R.ofQ_mul_nonneg (ofInt_nonneg Kb)
    (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e)
  have h0 := R.mul_nonneg (R.rpow_nonneg (R.ofQ (invSucc (2 * j + 1))) N) (R.mul_nonneg hA hB)
  by_cases hP : (d + 1) * (e + 1) ≤ N + 1
  · rw [decide_eq_false (fun h => h hP)]; exact R.le_trans norm_zero_le' h0
  · rw [decide_eq_true hP]
    have hm := R.rpow_mono_n hη (show N ≤ d + e + d * e by
      have : (d + 1) * (e + 1) = d + e + d * e + 1 := by iring
      omega)
    have hab : R.Le (norm (a d * b e))
        ((R.ofQ (mq Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) *
        (R.ofQ (mq Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) e)) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (ha d) (norm_nonneg _))
        (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg Ka) (R.rpow_nonneg _ d)) (hb e)))
    refine R.le_trans hab (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.rpow_split j d)) (R.mul_respects (R.eqv_refl _) (R.rpow_split j e))) ?_)
    have hde := R.rpow_mul_nat (R.ofQ (invSucc (2 * j + 1))) d e
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d = pd at hA ⊢
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e = pe at hB ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) d = qd at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) e = qe at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) (d + e + d * e) = qde at hde hm
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N = qN at hm h0 ⊢
    refine R.le_of_eqv_of_le (RE.eqv [pd, pe, qd, qe]
      (e1 := .mul (.mul (.const (mq Ka)) (.mul (.var 0) (.var 2)))
        (.mul (.const (mq Kb)) (.mul (.var 1) (.var 3))))
      (e2 := .mul (.mul (.var 2) (.var 3)) (.mul (.mul (.const (mq Ka)) (.var 0))
        (.mul (.const (mq Kb)) (.var 1)))) fun v => by qring)
      (R.le_of_eqv_of_le (R.mul_respects hde (R.eqv_refl _))
        (R.mul_le_mul_nonneg hm (R.mul_nonneg hA hB)))

/-- **Above the hyperbola**: the part of the square with `(d+1)(e+1) > N+1` is at most
  `(N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem out_bound {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N : Nat) :
    R.Le (norm (esum (fun d => esum (fun e => cond (decide ¬((d + 1) * (e + 1) ≤ N + 1))
        (a d * b e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.ofQ (mq (2 * j + 1 + 2))) *
          (R.ofQ (mq Kb) * R.ofQ (mq (2 * j + 1 + 2))))) := by
  have h1 := R.le_trans (esum_norm_le _ _) (R.fsum_le (fun d => R.le_trans (esum_norm_le _ _)
    (R.fsum_le (fun e => out_term ha hb N d e) (N + 1))) (N + 1))
  refine R.le_trans h1 (R.le_of_eqv_of_le (R.eqv_trans (R.fsum_congr (fun d _ =>
    R.eqv_symm (R.fsum_smul _ _ _)) _ (Nat.le_refl _)) (R.eqv_symm (R.fsum_smul _ _ _))) ?_)
  refine R.mul_le_mul_left' (R.rpow_nonneg _ N)
    (R.le_of_eqv_of_le (R.eqv_symm (R.fsum_prod _ _ _ _)) ?_)
  have hS := R.rpow_sum_le' (2 * j + 1) N
  have hS0 := R.fsum_nonneg (fun n => R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n)
    (N + 1)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.fsum_smul _ _ _))
    (R.eqv_symm (R.fsum_smul _ _ _))) ?_
  generalize R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) (N + 1) = S
    at hS hS0 ⊢
  exact R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) hS)
    (R.ofQ_mul_nonneg (ofInt_nonneg _) hS0)) (R.mul_le_mul_left'
      (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hS))

/-- **The finite Dirichlet product**:
  `‖(Σ_{≤N} a)(Σ_{≤N} b) − Σ_{≤N} c‖ ≤ (N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem dmul_finite {a b : Nat → Cx} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (N : Nat) :
    R.Le (norm (esum a (N + 1) * esum b (N + 1) + -esum (dconv a b) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (mq Ka) * R.ofQ (mq (2 * j + 1 + 2))) *
          (R.ofQ (mq Kb) * R.ofQ (mq (2 * j + 1 + 2))))) := by
  have hR := eqv_trans (esum_prod a b (N + 1) (N + 1)) (rect_split (fun d e => a d * b e) N)
  have hT := tri_collapse (fun d e => a d * b e) N
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects hR (neg_respects hT))
    (addsub_alg _ _)))) (out_bound ha hb N)

theorem dmul_bound {A B C X Y CN : Cx} {k Ba Bb D : Nat} {r : R}
    (eA : R.Le (norm (X + -A)) (R.ofQ (invSucc k + invSucc k)))
    (eB : R.Le (norm (Y + -B)) (R.ofQ (invSucc k + invSucc k)))
    (eC : R.Le (norm (CN + -C)) (R.ofQ (invSucc k + invSucc k)))
    (hB : R.Le (norm B) (R.ofQ (mq Bb))) (hX : R.Le (norm X) (R.ofQ (mq Ba)))
    (eF : R.Le (norm (X * Y + -CN)) r) (hr : R.Le r (R.ofQ (mq D) * R.ofQ (invSucc k))) :
    R.Le (norm (A * B + -C))
      (R.ofQ 0 + R.ofQ (ofInt ((2 * Bb + 2 * Ba + D + 2 : Nat) : Int) * invSucc k)) := by
  have eA' := R.le_of_eqv_of_le (norm_sub_comm A X) eA
  have eB' := R.le_of_eqv_of_le (norm_sub_comm B Y) eB
  refine R.le_of_eqv_of_le (norm_respects (lim3_alg A B C X Y CN)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_mul_le_of eA') (R.mul_le_mul_ofQ
        (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)) hB))
        (R.le_trans (norm_mul_le_of hX) (R.mul_le_mul_ofQ (ofInt_nonneg _) eB'))))
      (R.le_trans eF hr))) eC) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (invSucc k + invSucc k)) (.const (mq Bb)))
    (.mul (.const (mq Ba)) (.const (invSucc k + invSucc k))))
    (.mul (.const (mq D)) (.const (invSucc k)))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((2 * Bb + 2 * Ba + D + 2 : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **`(Σ a)(Σ b) = Σ c`** for the Dirichlet product `c = a ∗ b`, when `c` has a bound too. -/
theorem dmul_lim {a b : Nat → Cx} {Ka Kb j Kc jc : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j)
    (hc : DBound (dconv a b) Kc jc) :
    Eqv ((dSeq a Ka j ha).lim * (dSeq b Kb j hb).lim) (dSeq (dconv a b) Kc jc hc).lim := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2 * (Kb + Kb * (j + 1) + 2) +
    2 * (Ka + Ka * (j + 1)) + Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2)) + 2) fun k => ?_)
  obtain ⟨N, h1, h2, h3, h4⟩ : ∃ N, dμ Ka j k ≤ N ∧ dμ Kb j k ≤ N ∧ dμ Kc jc k ≤ N ∧
      (k + 1) ^ (2 * j + 1 + 1) ≤ N + 1 :=
    ⟨dμ Ka j k + dμ Kb j k + dμ Kc jc k + (k + 1) ^ (2 * j + 1 + 1), by omega, by omega, by omega,
      by omega⟩
  have eA : R.Le (norm (dsum a N + -(dSeq a Ka j ha).lim)) (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq a Ka j ha).lim_spec k N h1
  have eB : R.Le (norm (dsum b N + -(dSeq b Kb j hb).lim)) (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq b Kb j hb).lim_spec k N h2
  have eC : R.Le (norm (dsum (dconv a b) N + -(dSeq (dconv a b) Kc jc hc).lim))
      (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq (dconv a b) Kc jc hc).lim_spec k N h3
  have eF := R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (dsum_esum a N)
    (dsum_esum b N)) (neg_respects (dsum_esum (dconv a b) N)))) (dmul_finite ha hb N)
  have hr := R.rpow_small (2 * j + 1) k N h4
  refine dmul_bound eA eB eC (dlim_norm_le hb) (dsum_norm_le ha N) eF (R.le_trans
    (R.mul_le_mul_nonneg hr (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le
      (ofInt_nonneg _))) (R.ofQ_mul_nonneg (ofInt_nonneg _) (R.ofQ_le (ofInt_nonneg _)))))
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.mul (.mul (.const (mq Ka))
    (.const (mq (2 * j + 1 + 2)))) (.mul (.const (mq Kb)) (.const (mq (2 * j + 1 + 2))))))
    (e2 := .mul (.const (mq (Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2))))) (.const (invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
