/-
  TDLean.PureReal.CDirMul -- **H46: multiplying Dirichlet series, with an explicit rate and no axioms at all** (the port
  of `TDLean.Constructive.CxDirMul`).

  * Finite sums in `C` (`C.esum`): termwise sums, zero tails, single terms, the swap of a double sum, the product of
    two sums, and `n1 Σ ≤ Σ n1`; real counterparts on `R.fsum`.
  * Real powers: `(d+1)^{−σ} (e+1)^{−σ} = ((d+1)(e+1))^{−σ}` (`R.rpow_mul_nat`), the split
    `n^{−1−2η} = n^{−1−η} n^{−η}` (`R.rpow_split`), and `Σ_{n ≤ N} (n+1)^{−1−η} ≤ 1 + 1/η` (`R.rpow_sum_le'`).
  * **The Dirichlet product** `c_n = Σ_{(d+1)(e+1) = n+1} a_d b_e` (`C.dconv`). The square `Σ_{d,e ≤ N} a_d b_e`
    splits along the hyperbola `(d+1)(e+1) ≤ N+1`: below it is exactly `Σ_{n ≤ N} c_n` (`C.tri_collapse`), above it
    is at most `C (N+1)^{−η}` (`C.out_bound`). Hence the finite product estimate (`C.dmul_finite`) and
    **`(Σ a)(Σ b) = Σ c`** (`C.dmul_lim`). The Nat side conditions are proved from `(d+1)(e+1) = d+e+de+1` by `nring`,
    with no `omega`.

  Guards: `TDLean/Audit/PureRealWave86.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaMisc

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Real powers -/

theorem R.rpow_mono_n {σ : R} (hσ : R.Le (R.ofQ 0) σ) {n m : Nat} (h : n ≤ m) : R.Le (R.rpowNeg σ m) (R.rpowNeg σ n) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_left hσ (R.lnat_le h)))

/-- **`(d+1)^{−σ} (e+1)^{−σ} = ((d+1)(e+1))^{−σ}`.** -/
theorem R.rpow_mul_nat (σ : R) (d e : Nat) : R.Eqv (R.rpowNeg σ d * R.rpowNeg σ e) (R.rpowNeg σ (d + e + d * e)) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  refine R.eqv_trans ?_ (R.neg_respects (R.mul_respects (R.eqv_refl σ) (R.lnat_add d e)))
  exact RE.eqv [σ, R.lnat d, R.lnat e] (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.add (.var 1) (.var 2)))) fun v => by
      show Q.Eqv (-(v 0 * v 1) + -(v 0 * v 2)) (-(v 0 * (v 1 + v 2)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

/-- `(n+1)^{−1−1/(j+1)} = (n+1)^{−1−η} (n+1)^{−η}` with `η = 1/(2j+2)`. -/
theorem R.rpow_split (j n : Nat) :
    R.Eqv (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n * R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) n) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  exact RE.eqv [R.lnat n] (e1 := .neg (.mul (.add (.const 1) (.const (invSucc j))) (.var 0)))
    (e2 := .add (.neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0))) (.neg (.mul (.const (invSucc (2 * j + 1))) (.var 0))))
    fun v => by
      show Q.Eqv (-((1 + invSucc j) * v 0)) (-((1 + invSucc (2 * j + 1)) * v 0) + -(invSucc (2 * j + 1) * v 0))
      generalize v 0 = y; pring

theorem R.one_add_inv_nonneg (j : Nat) : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
  R.add_nonneg' (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg j))

theorem R.rpow_sum_le (j : Nat) : ∀ N,
    R.Le (R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) + R.ofQ (qn (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) N)
      (R.ofQ (qn (j + 2)))
  | 0 => R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.zero_add0 _) (C.rpow_le_one _ (R.one_add_inv_nonneg j) 0))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (C.rpow_le_one _ (R.ofQ_le (Q.invSucc_nonneg j)) 0)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (qn (j + 1))) (.const 1))) (e2 := .const (qn (j + 2))) fun _ =>
        show Q.Eqv (1 + qn (j + 1) * 1) (qn (j + 2)) by pring))
  | N + 1 => by
    have T := R.rpow_tele' j N
    have ih := R.rpow_sum_le j N
    show R.Le ((R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) + R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1)) +
      R.ofQ (qn (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) (N + 1)) _
    generalize R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1) = F at ih ⊢
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1) = X at T ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) N = a at T ih ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) (N + 1) = b at T ⊢
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl F) T) (R.le_refl _)) (R.le_of_eqv_of_le ?_ ih)
    exact RE.eqv [F, a, b] (e1 := .add (.add (.var 0) (.mul (.const (qn (j + 1))) (.add (.var 1) (.neg (.var 2))))) (.mul (.const (qn (j + 1))) (.var 2)))
      (e2 := .add (.var 0) (.mul (.const (qn (j + 1))) (.var 1))) fun v => by
        show Q.Eqv (v 0 + qn (j + 1) * (v 1 + -v 2) + qn (j + 1) * v 2) (v 0 + qn (j + 1) * v 1)
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring

/-- **`Σ_{n ≤ N} (n+1)^{−1−1/(j+1)} ≤ j + 2`.** -/
theorem R.rpow_sum_le' (j N : Nat) : R.Le (R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) (N + 1)) (R.ofQ (qn (j + 2))) :=
  R.le_trans (R.le_add_nonneg (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.rpow_nonneg _ N))) (R.rpow_sum_le j N)

theorem R.fsum_le {f g : Nat → R} (h : ∀ i, R.Le (f i) (g i)) : ∀ n, R.Le (R.fsum f n) (R.fsum g n)
  | 0 => R.le_refl _
  | n + 1 => R.add_le_add (R.fsum_le h n) (h n)

theorem R.fsum_prod (f g : Nat → R) (B : Nat) : ∀ A, R.Eqv (R.fsum f A * R.fsum g B) (R.fsum (fun a => R.fsum (fun b => f a * g b) B) A)
  | 0 => RE.eqv [R.fsum g B] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (0 * v 0) 0
      generalize v 0 = a; pring
  | A + 1 => R.eqv_trans (RE.eqv [R.fsum f A, f A, R.fsum g B] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv ((v 0 + v 1) * v 2) (v 0 * v 2 + v 1 * v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)
      (R.add_respects (R.fsum_prod f g B A) (R.fsum_smul (f A) g B))

/-! ### Nat facts about the hyperbola -/

theorem nat_hyp (d e : Nat) : (d + 1) * (e + 1) = d + e + d * e + 1 := by nring

theorem nat_hyp_big_e {n d e : Nat} (he : n + 1 ≤ e) : n + 1 < (d + 1) * (e + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le he) (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))

theorem nat_hyp_big_d {n d e : Nat} (hd : n + 1 ≤ d) : n + 1 < (d + 1) * (e + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hd) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos e)))

namespace C

def rd_algL : CE := (.mul (.add (.var 0) (.var 1)) (.var 2))
def rd_algR : CE := (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))

theorem rd_alg (A B G : C) : Eqv ((A + B) * G) ((A * G) + (B * G)) := by
  have e : Eqv (rd_algL.toC [A, B, G]) (rd_algR.toC [A, B, G]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def addsub_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def addsub_algR : CE := (.var 1)

theorem addsub_alg (T O : C) : Eqv ((T + O) + (-T)) O := by
  have e : Eqv (addsub_algL.toC [T, O]) (addsub_algR.toC [T, O]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lim3_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
def lim3_algR : CE := (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 3))) (.var 1)) (.mul (.var 3) (.add (.var 1) (.neg (.var 4))))) (.add (.mul (.var 3) (.var 4)) (.neg (.var 5)))) (.add (.var 5) (.neg (.var 2))))

theorem lim3_alg (A B Cc X Y CN : C) : Eqv ((A * B) + (-Cc)) (((((A + (-X)) * B) + (X * (B + (-Y)))) + ((X * Y) + (-CN))) + (CN + (-Cc))) := by
  have e : Eqv (lim3_algL.toC [A, B, Cc, X, Y, CN]) (lim3_algR.toC [A, B, Cc, X, Y, CN]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### Finite sums in `C` -/

theorem esum_plus (f g : Nat → C) : ∀ n, Eqv (esum (fun i => f i + g i) n) (esum f n + esum g n)
  | 0 => eqv_symm (zero_add' _)
  | n + 1 => eqv_trans (add_respects (esum_plus f g n) (eqv_refl _)) (r4_alg _ _ _ _)

theorem esum_zero {f : Nat → C} {n : Nat} (h : ∀ i, i < n → Eqv (f i) (ofR (R.ofQ 0))) : ∀ m, m ≤ n → Eqv (esum f m) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | m + 1, hm => eqv_trans (add_respects (esum_zero h m (Nat.le_of_succ_le hm)) (h m hm)) (zero_add' _)

theorem esum_tail {f : Nat → C} {A : Nat} (h : ∀ i, A ≤ i → Eqv (f i) (ofR (R.ofQ 0))) : ∀ t, Eqv (esum f (A + t)) (esum f A)
  | 0 => eqv_refl _
  | t + 1 => eqv_trans (add_respects (esum_tail h t) (h (A + t) (Nat.le_add_right _ _))) (eqv_symm (add_zero' _))

theorem esum_tail' {f : Nat → C} {A B : Nat} (h : ∀ i, A ≤ i → Eqv (f i) (ofR (R.ofQ 0))) (hAB : A ≤ B) : Eqv (esum f B) (esum f A) := by
  obtain ⟨t, rfl⟩ := le_split hAB
  exact esum_tail h t

theorem esum_single {f : Nat → C} {q : Nat} : ∀ n, q < n → (∀ i, i < n → i ≠ q → Eqv (f i) (ofR (R.ofQ 0))) → Eqv (esum f n) (f q)
  | 0, hq, _ => absurd hq (Nat.not_lt_zero _)
  | n + 1, hq, h => by
    show Eqv (esum f n + f n) (f q)
    cases Nat.decEq q n with
    | isTrue e =>
      subst e
      exact eqv_trans (add_respects (esum_zero (n := q) (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)) q (Nat.le_refl _))
        (eqv_refl _)) (zero_add' _)
    | isFalse e =>
      exact eqv_trans (add_respects (esum_single n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) e) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne))
        (h n (Nat.lt_succ_self n) (fun h' => e h'.symm))) (eqv_symm (add_zero' _))

theorem esum_swap (f : Nat → Nat → C) (B : Nat) : ∀ A, Eqv (esum (fun a => esum (fun b => f a b) B) A) (esum (fun b => esum (fun a => f a b) A) B)
  | 0 => eqv_symm (esum_zero (n := B) (fun _ _ => eqv_refl _) B (Nat.le_refl _))
  | A + 1 => eqv_trans (add_respects (esum_swap f B A) (eqv_refl _)) (eqv_symm (esum_plus (fun b => esum (fun a => f a b) A) (fun b => f A b) B))

theorem esum_prod (f g : Nat → C) (B : Nat) : ∀ A, Eqv (esum f A * esum g B) (esum (fun a => esum (fun b => f a * g b) B) A)
  | 0 => zero_mul_eqv _
  | A + 1 => eqv_trans (rd_alg _ _ _) (add_respects (esum_prod f g B A) (eqv_symm (esum_smul (f A) g B)))

theorem esum_n1_le (f : Nat → C) : ∀ n, R.Le (n1 (esum f n)) (R.fsum (fun i => n1 (f i)) n)
  | 0 => n1_zero_le'
  | n + 1 => R.le_trans (n1_add_le _ _) (R.add_le_add (esum_n1_le f n) (R.le_refl _))

/-! ### The square, the hyperbola and the product -/

theorem cond_dpos {P : Prop} {inst : Decidable P} (h : P) {α : Type} (x y : α) : cond (@decide P inst) x y = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem cond_dneg {P : Prop} {inst : Decidable P} (h : ¬P) {α : Type} (x y : α) : cond (@decide P inst) x y = y := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

/-- **The Dirichlet product** `c_n = Σ_{(d+1)(e+1) = n+1} a_d b_e`. -/
def dconv (a b : Nat → C) (n : Nat) : C :=
  esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (a d * b e) (ofR (R.ofQ 0))) (n + 1)) (n + 1)

theorem cond_split (P : Prop) [inst : Decidable P] (x : C) :
    Eqv x (cond (decide P) x (ofR (R.ofQ 0)) + cond (decide ¬P) x (ofR (R.ofQ 0))) := by
  cases inst with
  | isTrue h => exact add_zero' x
  | isFalse h => exact eqv_symm (zero_add' x)

/-- The square splits along the hyperbola `(d+1)(e+1) ≤ N+1`. -/
theorem rect_split (F : Nat → Nat → C) (N : Nat) :
    Eqv (esum (fun d => esum (fun e => F d e) (N + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) ≤ N + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1) +
        esum (fun d => esum (fun e => cond (decide ¬((d + 1) * (e + 1) ≤ N + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)) :=
  eqv_trans (esum_congr (fun _ _ => eqv_trans (esum_congr (fun _ _ => cond_split _ _) _ (Nat.le_refl _)) (esum_plus _ _ _)) _ (Nat.le_refl _))
    (esum_plus _ _ _)

theorem hyp_term_zero (F : Nat → Nat → C) {n d e : Nat} (h : n + 1 < (d + 1) * (e + 1)) :
    Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) := by
  rw [cond_dneg (fun h' => Nat.lt_irrefl _ (h' ▸ h))]; exact eqv_refl _

/-- The inner double sum of `c_n` may run over the whole square `d, e ≤ N` for `n ≤ N`. -/
theorem dconv_extend (F : Nat → Nat → C) {n N : Nat} (hn : n < N + 1) :
    Eqv (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (n + 1)) (n + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  have hle : n + 1 ≤ N + 1 := hn
  have hin : ∀ d, Eqv (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1))
      (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (n + 1)) := fun d =>
    esum_tail' (fun e he => hyp_term_zero F (nat_hyp_big_e he)) hle
  refine eqv_trans (esum_congr (fun d _ => eqv_symm (hin d)) _ (Nat.le_refl _))
    (eqv_symm (esum_tail' (fun d hd => esum_zero (fun e _ => hyp_term_zero F (nat_hyp_big_d hd)) _ (Nat.le_refl _)) hle))

theorem hyp_single (x : C) (d e N : Nat) :
    Eqv (esum (fun n => cond (decide ((d + 1) * (e + 1) = n + 1)) x (ofR (R.ofQ 0))) (N + 1))
      (cond (decide ((d + 1) * (e + 1) ≤ N + 1)) x (ofR (R.ofQ 0))) := by
  have hq := nat_hyp d e
  cases Nat.decLe ((d + 1) * (e + 1)) (N + 1) with
  | isTrue h =>
    rw [cond_dpos h]
    have hqN : d + e + d * e < N + 1 := by rw [hq] at h; exact h
    refine eqv_trans (esum_single (q := d + e + d * e) _ hqN (fun i _ hne => by
      rw [cond_dneg (fun h' => hne (Nat.succ.inj (h'.symm.trans hq)))]; exact eqv_refl _)) ?_
    rw [cond_dpos hq]; exact eqv_refl _
  | isFalse h =>
    rw [cond_dneg h]
    exact esum_zero (fun i hi => by
      rw [cond_dneg (fun h' => h (by rw [h']; exact hi))]; exact eqv_refl _) _ (Nat.le_refl _)

/-- **Below the hyperbola**: `Σ_{n ≤ N} c_n = Σ_{d, e ≤ N, (d+1)(e+1) ≤ N+1} a_d b_e`. -/
theorem tri_collapse (F : Nat → Nat → C) (N : Nat) :
    Eqv (esum (fun n => esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) (N + 1))
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) ≤ N + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)) := by
  refine eqv_trans (esum_congr (fun n hn => dconv_extend F hn) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_swap (fun n d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1)) (N + 1) (N + 1)) ?_
  refine esum_congr (fun d _ => ?_) _ (Nat.le_refl _)
  refine eqv_trans (esum_swap (fun n e => cond (decide ((d + 1) * (e + 1) = n + 1)) (F d e) (ofR (R.ofQ 0))) (N + 1) (N + 1)) ?_
  exact esum_congr (fun e _ => hyp_single (F d e) d e N) _ (Nat.le_refl _)

/-- One term above the hyperbola: `n1 (a_d b_e) ≤ (N+1)^{−η} · Ka (d+1)^{−1−η} · Kb (e+1)^{−1−η}`. -/
theorem out_term {a b : Nat → C} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j) (N d e : Nat) :
    R.Le (n1 (cond (decide ¬((d + 1) * (e + 1) ≤ N + 1)) (a d * b e) (ofR (R.ofQ 0))))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N *
        ((R.ofQ (qn Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d) * (R.ofQ (qn Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e))) := by
  have hη := R.ofQ_le (Q.invSucc_nonneg (2 * j + 1))
  have hA := R.ofQ_mul_nonneg (Q.ofNat_nonneg Ka) (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d)
  have hB := R.ofQ_mul_nonneg (Q.ofNat_nonneg Kb) (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e)
  have h0 := R.mul_nonneg (R.rpow_nonneg (R.ofQ (invSucc (2 * j + 1))) N) (R.mul_nonneg hA hB)
  cases Nat.decLe ((d + 1) * (e + 1)) (N + 1) with
  | isTrue hP => rw [cond_dneg (fun h => h hP)]; exact R.le_trans n1_zero_le' h0
  | isFalse hP =>
    rw [cond_dpos hP]
    have hlt : N + 1 < d + e + d * e + 1 := nat_hyp d e ▸ Nat.lt_of_not_le hP
    have hm := R.rpow_mono_n hη (Nat.le_trans (Nat.le_succ N) (Nat.le_of_lt_succ hlt))
    have hab : R.Le (n1 (a d * b e))
        ((R.ofQ (qn Ka) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) * (R.ofQ (qn Kb) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) e)) :=
      R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (ha d) (n1_nonneg _))
        (R.mul_le_mul_left (R.ofQ_mul_nonneg (Q.ofNat_nonneg Ka) (R.rpow_nonneg _ d)) (hb e)))
    refine R.le_trans hab (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.rpow_split j d))
      (R.mul_respects (R.eqv_refl _) (R.rpow_split j e))) ?_)
    have hde := R.rpow_mul_nat (R.ofQ (invSucc (2 * j + 1))) d e
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) d = pd at hA ⊢
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) e = pe at hB ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) d = qd at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) e = qe at hde ⊢
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) (d + e + d * e) = qde at hde hm
    generalize R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N = qN at hm h0 ⊢
    refine R.le_of_eqv_of_le (RE.eqv [pd, pe, qd, qe]
      (e1 := .mul (.mul (.const (qn Ka)) (.mul (.var 0) (.var 2))) (.mul (.const (qn Kb)) (.mul (.var 1) (.var 3))))
      (e2 := .mul (.mul (.var 2) (.var 3)) (.mul (.mul (.const (qn Ka)) (.var 0)) (.mul (.const (qn Kb)) (.var 1)))) fun v => by
        show Q.Eqv (qn Ka * (v 0 * v 2) * (qn Kb * (v 1 * v 3))) (v 2 * v 3 * (qn Ka * v 0 * (qn Kb * v 1)))
        generalize qn Ka = A; generalize qn Kb = B; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring)
      (R.le_of_eqv_of_le (R.mul_respects hde (R.eqv_refl _)) (R.mul_le_mul_right_r hm (R.mul_nonneg hA hB)))

/-- **Above the hyperbola**: the part of the square with `(d+1)(e+1) > N+1` is at most `(N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem out_bound {a b : Nat → C} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j) (N : Nat) :
    R.Le (n1 (esum (fun d => esum (fun e => cond (decide ¬((d + 1) * (e + 1) ≤ N + 1)) (a d * b e) (ofR (R.ofQ 0))) (N + 1)) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N * ((R.ofQ (qn Ka) * R.ofQ (qn (2 * j + 1 + 2))) * (R.ofQ (qn Kb) * R.ofQ (qn (2 * j + 1 + 2))))) := by
  have h1 := R.le_trans (esum_n1_le _ _) (R.fsum_le (fun d => R.le_trans (esum_n1_le _ _) (R.fsum_le (fun e => out_term ha hb N d e) (N + 1))) (N + 1))
  refine R.le_trans h1 (R.le_of_eqv_of_le (R.eqv_trans (R.fsum_congr (fun d _ => R.eqv_symm (R.fsum_smul _ _ _)) _ (Nat.le_refl _))
    (R.eqv_symm (R.fsum_smul _ _ _))) ?_)
  refine R.mul_le_mul_left (R.rpow_nonneg _ N) (R.le_of_eqv_of_le (R.eqv_symm (R.fsum_prod _ _ _ _)) ?_)
  have hS := R.rpow_sum_le' (2 * j + 1) N
  have hS0 := R.fsum_nonneg (fun n => R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) (N + 1)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.fsum_smul _ _ _)) (R.eqv_symm (R.fsum_smul _ _ _))) ?_
  generalize R.fsum (fun n => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) (N + 1) = S at hS hS0 ⊢
  exact R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hS) (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hS0))
    (R.mul_le_mul_left (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hS))

/-- **The finite Dirichlet product**: `n1 ((Σ_{≤N} a)(Σ_{≤N} b) − Σ_{≤N} c) ≤ (N+1)^{−η} · Ka (2j+3) · Kb (2j+3)`. -/
theorem dmul_finite {a b : Nat → C} {Ka Kb j : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j) (N : Nat) :
    R.Le (n1 (esum a (N + 1) * esum b (N + 1) + -esum (dconv a b) (N + 1)))
      (R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) N * ((R.ofQ (qn Ka) * R.ofQ (qn (2 * j + 1 + 2))) * (R.ofQ (qn Kb) * R.ofQ (qn (2 * j + 1 + 2))))) := by
  have hR := eqv_trans (esum_prod a b (N + 1) (N + 1)) (rect_split (fun d e => a d * b e) N)
  have hT := tri_collapse (fun d e => a d * b e) N
  exact R.le_trans (R.le_of_eqv (n1_respects (eqv_trans (add_respects hR (neg_respects hT)) (addsub_alg _ _)))) (out_bound ha hb N)

theorem dmul_bound {A B Cc X Y CN : C} {k Ba Bb D : Nat} {r : R}
    (eA : R.Le (n1 (X + -A)) (R.ofQ (invSucc k + invSucc k))) (eB : R.Le (n1 (Y + -B)) (R.ofQ (invSucc k + invSucc k)))
    (eC : R.Le (n1 (CN + -Cc)) (R.ofQ (invSucc k + invSucc k))) (hB : R.Le (n1 B) (R.ofQ (qn Bb))) (hX : R.Le (n1 X) (R.ofQ (qn Ba)))
    (eF : R.Le (n1 (X * Y + -CN)) r) (hr : R.Le r (R.ofQ (qn D) * R.ofQ (invSucc k))) :
    R.Le (n1 (A * B + -Cc)) (R.ofQ 0 + R.ofQ (qn (2 * Bb + 2 * Ba + D + 2) * invSucc k)) := by
  have eA' := R.le_of_eqv_of_le (n1_sub_comm A X) eA
  have eB' := R.le_of_eqv_of_le (n1_sub_comm B Y) eB
  refine R.le_of_eqv_of_le (n1_respects (lim3_alg A B Cc X Y CN)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans
      (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_mul_le_ofQ eA') (R.mul_le_mul_left (R.ofQ_le (Q.two_inv_nonneg k)) hB))
        (R.le_trans (n1_mul_le_ofQ hX) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) eB'))))
      (R.le_trans eF hr))) eC) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _)) (R.ofQ_mulE _ _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm R.ofQ_add)))
  show Q.Eqv ((invSucc k + invSucc k) * qn Bb + qn Ba * (invSucc k + invSucc k) + qn D * invSucc k + (invSucc k + invSucc k))
    (0 + qn (2 * Bb + 2 * Ba + D + 2) * invSucc k)
  generalize invSucc k = i; pring

/-- **`(Σ a)(Σ b) = Σ c`** for the Dirichlet product `c = a ∗ b`, when `c` has a bound too. -/
theorem dmul_lim {a b : Nat → C} {Ka Kb j Kc jc : Nat} (ha : DBound a Ka j) (hb : DBound b Kb j) (hc : DBound (dconv a b) Kc jc) :
    Eqv ((dSeq a Ka j ha).lim * (dSeq b Kb j hb).lim) (dSeq (dconv a b) Kc jc hc).lim := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 2 * (Kb + Kb * (j + 1) + 2) + 2 * (Ka + Ka * (j + 1)) + Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2)) + 2)
    fun k => ?_)
  generalize hN : dμ Ka j k + dμ Kb j k + dμ Kc jc k + (k + 1) ^ (2 * j + 1 + 1) = N
  have h1 : dμ Ka j k ≤ N := hN ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2 : dμ Kb j k ≤ N := hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h3 : dμ Kc jc k ≤ N := hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have h4 : (k + 1) ^ (2 * j + 1 + 1) ≤ N + 1 := hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
  have eA : R.Le (n1 (dsum a N + -(dSeq a Ka j ha).lim)) (R.ofQ (invSucc k + invSucc k)) := (dSeq a Ka j ha).lim_spec k N h1
  have eB : R.Le (n1 (dsum b N + -(dSeq b Kb j hb).lim)) (R.ofQ (invSucc k + invSucc k)) := (dSeq b Kb j hb).lim_spec k N h2
  have eC : R.Le (n1 (dsum (dconv a b) N + -(dSeq (dconv a b) Kc jc hc).lim)) (R.ofQ (invSucc k + invSucc k)) :=
    (dSeq (dconv a b) Kc jc hc).lim_spec k N h3
  have eF := R.le_of_eqv_of_le (n1_respects (add_respects (mul_respects (dsum_esum a N) (dsum_esum b N)) (neg_respects (dsum_esum (dconv a b) N))))
    (dmul_finite ha hb N)
  have hr := R.rpow_small (2 * j + 1) k N h4
  refine dmul_bound eA eB eC (dlim_n1_le hb) (dsum_n1_le ha N) eF (R.le_trans
    (R.mul_le_mul_right_r hr (R.mul_nonneg (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _)))
      (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.mul (.mul (.const (qn Ka)) (.const (qn (2 * j + 1 + 2)))) (.mul (.const (qn Kb)) (.const (qn (2 * j + 1 + 2))))))
    (e2 := .mul (.const (qn (Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2))))) (.const (invSucc k))) fun _ => by
      show Q.Eqv (invSucc k * (qn Ka * qn (2 * j + 1 + 2) * (qn Kb * qn (2 * j + 1 + 2)))) (qn (Ka * (2 * j + 1 + 2) * (Kb * (2 * j + 1 + 2))) * invSucc k)
      generalize invSucc k = i; generalize 2 * j + 1 + 2 = c; pring

end C

end TDLean.PureReal
