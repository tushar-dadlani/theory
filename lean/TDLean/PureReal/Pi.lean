/-
  TDLean.PureReal.Pi -- **D2b: the zero of `cos` in `[1, 2]`, with no axioms at all.**

  A trisection that keeps genuine signs, as in `TDLean.Constructive.Pi`: intervals `[aₙ, aₙ + wₙ]`,
  `wₙ = (2/3)ⁿ`, with `1 ≤ aₙ`, `aₙ + wₙ ≤ 2`, `cos aₙ ≥ 0 ≥ cos (aₙ + wₙ)` (`PiT.Inv`). At `p = a + w/3`
  ONE rational test decides: the Taylor sum `T = S_K(p)` against its error `e = 2^K/K! ≤ w/36`
  (`PiT.e_le`, `K = deg 2 (18·3ⁿ)`). If `e ≤ T`, `cos p ≥ T − e ≥ 0`: keep `[p, a + w]`; otherwise
  `cos p ≤ T + e < 2e` and the slope (D2a) gives `cos (a + 2w/3) ≤ cos p − w/18 ≤ 0`: keep
  `[a, a + 2w/3]`. No cotransitivity is needed.
  * the left ends form a real `z` (`PiT.z`), and **`cos z = 0`** (`PiT.cos_z`: `cos` is Lipschitz on
    `[−2, 2]` and the signs hold at both ends of every interval);
  * **the brackets**: a rational `r ∈ [1, 2]` with a positive lower enclosure of `cos r` is `≤ z`
    (`PiT.le_z`), with a negative upper enclosure `≥ z` (`PiT.z_le`) — two kernel checks bracket `π/2`.

  Guards: `TDLean/Audit/PureRealWave20.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.TrigPar

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.le_of_ofQ_le {a b : Q} (h : R.Le (R.ofQ a) (R.ofQ b)) : Q.Le a b :=
  Q.le_of_forall_le_add_frac fun j => Q.le_trans (h j) (Q.add_le_add (Q.le_refl b)
    (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (by decide : Q.Le 0 (qn 4)) (Q.invSucc_nonneg j)))
      (show Q.Eqv (invSucc j + invSucc j + qn 4 * invSucc j) (Q.frac 6 j) by pring)))

/-- `A ≤ B − C` gives `C ≤ B − A`. -/
theorem R.swap_sub {A B C : R} (h : R.Le A (B + -C)) : R.Le C (B + -A) :=
  R.le_of_eqv_of_le (RE.eqv [A, B, C] (e1 := .var 2) (e2 := .add (.var 0) (.add (.var 2) (.neg (.var 0)))) fun _ => by pring)
    (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (C + -A)))
      (RE.eqv [A, B, C] (e1 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 0))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun _ => by pring))

theorem Q.neg_le_neg' {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) :=
  Q.le_of_sub_nonneg (Q.le_of_le_of_eqv (Q.sub_nonneg_of_le h) (by generalize a = A; generalize b = B; pring))

theorem R.neg_le_neg {x y : R} (h : R.Le x y) : R.Le (-y) (-x) := fun n => by
  show Q.Le (-y.seq n) (-x.seq n + (invSucc n + invSucc n))
  have t := Q.add_le_add (Q.neg_le_neg' (h n)) (Q.le_refl (invSucc n + invSucc n))
  refine Q.le_of_eqv_of_le ?_ t
  generalize x.seq n = X; generalize y.seq n = Y; generalize invSucc n = i; pring

theorem Q.neg_nonpos {a : Q} (h : Q.Le 0 a) : Q.Le (-a) 0 :=
  Q.le_of_le_of_eqv (Q.neg_le_neg' h) (show Q.Eqv (-0) 0 by decide)

namespace PiT

/-! ### Widths and the test's error -/

def w : Nat → Q
  | 0 => 1
  | n + 1 => w n * Q.frac 2 2

theorem w_pos : ∀ n, Q.Lt 0 (w n)
  | 0 => by decide
  | n + 1 => Q.mul_pos (w_pos n) LogT.frac22_pos

theorem w_nonneg (n : Nat) : Q.Le 0 (w n) := Q.le_of_lt (w_pos n)

theorem w_le_one : ∀ n, Q.Le (w n) 1
  | 0 => Q.le_refl _
  | n + 1 => Q.le_trans (Q.mul_le_mul (w_nonneg n) (w_le_one n) (by decide) (Q.le_refl _))
      (show Q.Le (1 * Q.frac 2 2) 1 by decide)

/-- `1/(36·3ⁿ + 2) ≤ wₙ/36`. -/
theorem w_lower : ∀ n, Q.Le (invSucc (36 * 3 ^ n + 1)) (w n * Q.frac 1 35)
  | 0 => by decide
  | n + 1 => by
    have ih := w_lower n
    -- `1/(108·3ⁿ + 2) ≤ (2/3)·1/(36·3ⁿ + 2)`
    have hX : 1 ≤ 3 ^ n := TDLean.Factor.Pure.pow_pos' (by decide) n
    have step : Q.Le (invSucc (36 * 3 ^ (n + 1) + 1)) (Q.frac 2 2 * invSucc (36 * 3 ^ n + 1)) := by
      show Z.Le (1 * (3 * Z.ofNat (36 * 3 ^ n + 1 + 1))) (2 * 1 * Z.ofNat (36 * 3 ^ (n + 1) + 1 + 1))
      rw [Nat.pow_succ]
      have h2 : Z.Le (Z.ofNat 2) (Z.ofNat (108 * 3 ^ n)) := Z.ofNat_le (Nat.le_trans (by decide : 2 ≤ 108 * 1)
        (Nat.mul_le_mul_left 108 hX))
      exact Z.le_of_sum (A := Z.ofNat 2) (B := Z.ofNat (108 * 3 ^ n)) h2 (by pring)
    refine Q.le_trans step (Q.le_trans (Q.mul_le_mul (by decide) (Q.le_refl _) (Q.invSucc_nonneg _) ih) ?_)
    exact Q.le_of_eqv (show Q.Eqv (Q.frac 2 2 * (w n * Q.frac 1 35)) (w n * Q.frac 2 2 * Q.frac 1 35) by
      generalize w n = W; pring)

def K (n : Nat) : Nat := deg 2 (18 * 3 ^ n)
def e (n : Nat) : Q := tm (qn 2) (K n)

theorem e_nonneg (n : Nat) : Q.Le 0 (e n) := tm_nonneg 2 _

theorem K_ge (n : Nat) : 2 * 2 ≤ K n := le_deg _ _

/-- **`2e ≤ w/18`.** -/
theorem e_le (n : Nat) : Q.Le (e n + e n) (w n * Q.frac 1 17) := by
  have h := Q.le_trans (tm_deg_le 2 (18 * 3 ^ n)) (Q.le_of_eqv (show Q.Eqv (invSucc (2 * (18 * 3 ^ n) + 1))
    (invSucc (36 * 3 ^ n + 1)) by rw [show 2 * (18 * 3 ^ n) = 36 * 3 ^ n by nring]; exact Q.eqv_refl' _))
  have h' := Q.le_trans h (w_lower n)
  exact Q.le_of_le_of_eqv (Q.add_le_add h' h') (show Q.Eqv (w n * Q.frac 1 35 + w n * Q.frac 1 35) (w n * Q.frac 1 17) by
    generalize w n = W; pring)

/-! ### The trisection -/

/-- **The left endpoints**: one rational test per step. -/
def a : Nat → Q
  | 0 => 1
  | n + 1 => if Q.Le (e n) (tys cosC (a n + w n * Q.frac 1 2) (K n)) then a n + w n * Q.frac 1 2 else a n

theorem w_succ (n : Nat) : w (n + 1) = w n * Q.frac 2 2 := rfl

/-- The invariant: `1 ≤ a`, `a + w ≤ 2`, `cos a ≥ 0 ≥ cos (a + w)`. -/
def Inv (n : Nat) : Prop :=
  Q.Le 1 (a n) ∧ Q.Le (a n + w n) 2 ∧ R.Le (R.ofQ 0) (R.cos (R.ofQ (a n))) ∧ R.Le (R.cos (R.ofQ (a n + w n))) (R.ofQ 0)

theorem abs2 {x : Q} (h1 : Q.Le 1 x) (h2 : Q.Le x 2) : Q.Le (Q.abs x) (qn 2) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg (Q.le_trans (by decide) h1))) h2

/-- The two initial signs: `cos 1 ≥ 0`, `cos 2 ≤ 0`, by enclosures of degree `20`. -/
theorem cos_one_nonneg : R.Le (R.ofQ 0) (R.cos (R.ofQ 1)) :=
  R.le_trans (R.ofQ_le (by decide : Q.Le 0 (tys cosC 1 20 - tm (qn 2) 20)))
    (R.ge_of_encl (R.cos_encl (abs2 (Q.le_refl 1) (by decide)) (by decide)))

theorem cos_two_nonpos : R.Le (R.cos (R.ofQ 2)) (R.ofQ 0) :=
  R.le_trans (R.le_of_encl (R.cos_encl (abs2 (by decide) (Q.le_refl 2)) (by decide)))
    (R.ofQ_le (by decide : Q.Le (tys cosC 2 20 + tm (qn 2) 20) 0))

theorem inv_zero : Inv 0 :=
  ⟨Q.le_refl _, by decide, cos_one_nonneg, R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv (by decide))) cos_two_nonpos⟩

theorem inv_succ {n : Nat} (h : Inv n) : Inv (n + 1) := by
  obtain ⟨h1, h2, hc1, hc2⟩ := h
  have hw0 := w_nonneg n
  have hw1 := w_le_one n
  have hd0 : Q.Le 0 (w n * Q.frac 1 2) := Q.mul_nonneg hw0 (by decide)
  have hp1 : Q.Le 1 (a n + w n * Q.frac 1 2) := Q.le_trans h1 (Q.le_add_of_nonneg_right hd0)
  have q1 : Q.Le (w n * Q.frac 2 2) (w n) :=
    Q.le_of_le_of_eqv (Q.mul_le_mul hw0 (Q.le_refl (w n)) (by decide) (by decide : Q.Le (Q.frac 2 2) 1))
      (show Q.Eqv (w n * 1) (w n) by generalize w n = W; pring)
  have hpw : Q.Le (a n + w n * Q.frac 1 2 + w n * Q.frac 1 2) (a n + w n) :=
    Q.le_trans (Q.le_of_eqv (show Q.Eqv (a n + w n * Q.frac 1 2 + w n * Q.frac 1 2) (a n + w n * Q.frac 2 2) by
      generalize a n = A; generalize w n = W; pring)) (Q.add_le_add (Q.le_refl (a n)) q1)
  have hp2 : Q.Le (a n + w n * Q.frac 1 2) 2 :=
    Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right hd0) hpw) h2
  rw [Inv, a, w_succ]
  cases Q.decLe (e n) (tys cosC (a n + w n * Q.frac 1 2) (K n)) with
  | isTrue ht =>
    rw [if_pos ht]
    have hT := R.ge_of_encl (R.cos_encl (abs2 hp1 hp2) (K_ge n))
    have e1 : Q.Eqv (a n + w n * Q.frac 1 2 + w n * Q.frac 2 2) (a n + w n) := by
      generalize a n = A; generalize w n = W; pring
    exact ⟨hp1, Q.le_of_eqv_of_le (Q.eqv_symm' e1) h2, R.le_trans (R.ofQ_le (Q.sub_nonneg_of_le ht)) hT,
      R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv e1)) hc2⟩
  | isFalse ht =>
    rw [if_neg ht]
    -- `cos (a + 2w/3) ≤ cos p − w/18 ≤ (T + e) − w/18 ≤ 0`
    have hTu := R.le_of_encl (R.cos_encl (abs2 hp1 hp2) (K_ge n))
    have hlt : Q.Le (tys cosC (a n + w n * Q.frac 1 2) (K n)) (e n) := Q.le_of_lt (Q.lt_of_not_le ht)
    have sl := R.cos_slope hp1 hd0 (Q.le_trans (Q.mul_le_mul hw0 hw1 (by decide) (Q.le_refl (Q.frac 1 2)))
      (show Q.Le (1 * Q.frac 1 2) 1 by decide)) (Q.le_trans hpw h2)
    have e2 : Q.Eqv (a n + w n * Q.frac 1 2 + w n * Q.frac 1 2) (a n + w n * Q.frac 2 2) := by
      generalize a n = A; generalize w n = W; pring
    have hb : Q.Le (tys cosC (a n + w n * Q.frac 1 2) (K n) + tm (qn 2) (K n)) (w n * Q.frac 1 2 * Q.frac 1 5) :=
      Q.le_trans (Q.add_le_add hlt (Q.le_refl _)) (Q.le_of_le_of_eqv (e_le n) (by generalize w n = W; pring))
    have s1 := R.le_trans sl (R.add_le_add hTu (R.le_refl _))
    have s3 := R.le_trans (R.swap_sub s1) (R.add_le_add (R.ofQ_le hb) (R.le_refl _))
    have key : R.Le (R.cos (R.ofQ (a n + w n * Q.frac 2 2))) (R.ofQ 0) :=
      R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv (Q.eqv_symm' e2))) (R.le_of_le_of_eqv s3 (R.add_neg _))
    exact ⟨h1, Q.le_trans (Q.le_of_eqv (Q.eqv_symm' e2)) (Q.le_trans hpw h2), hc1, key⟩

theorem inv_all : ∀ n, Inv n
  | 0 => inv_zero
  | n + 1 => inv_succ (inv_all n)

-- From here on, never compute the trisection: its tests are Taylor sums of degree `deg 2 (18·3ⁿ)`.
attribute [irreducible] a K e

theorem q23 (n : Nat) : Q.Le (w n * Q.frac 2 2) (w n) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (w_nonneg n) (Q.le_refl (w n)) (by decide) (by decide : Q.Le (Q.frac 2 2) 1))
    (show Q.Eqv (w n * 1) (w n) by generalize w n = W; pring)

theorem step (n : Nat) : Q.Le (a n) (a (n + 1)) ∧ Q.Le (a (n + 1) + w (n + 1)) (a n + w n) := by
  rw [a, w_succ]
  cases Q.decLe (e n) (tys cosC (a n + w n * Q.frac 1 2) (K n)) with
  | isTrue ht =>
    rw [if_pos ht]
    exact ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg (w_nonneg n) (by decide)),
      Q.le_of_eqv (show Q.Eqv (a n + w n * Q.frac 1 2 + w n * Q.frac 2 2) (a n + w n) by
        generalize a n = A; generalize w n = W; pring)⟩
  | isFalse ht =>
    rw [if_neg ht]
    exact ⟨Q.le_refl _, Q.add_le_add (Q.le_refl _) (q23 n)⟩

theorem nest (m : Nat) : ∀ k, Q.Le (a m) (a (m + k)) ∧ Q.Le (a (m + k) + w (m + k)) (a m + w m)
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | k + 1 => ⟨Q.le_trans (nest m k).1 (step (m + k)).1, Q.le_trans (step (m + k)).2 (nest m k).2⟩

theorem nest_hi (m k : Nat) : Q.Le (a (m + k)) (a m + w m) :=
  Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg _)) (nest m k).2

theorem close (m k : Nat) : Q.Le (Q.abs (a (m + k) - a m)) (w m) :=
  Q.abs_sub_le_of (nest_hi m k) (Q.le_add_of_le (nest m k).1 (w_nonneg m))

theorem w_two (n : Nat) : Q.Le (w (n + 2) + w (n + 2)) (w n) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (show Q.Eqv (w n * Q.frac 2 2 * Q.frac 2 2 + w n * Q.frac 2 2 * Q.frac 2 2) (w n * Q.frac 8 8) by
      generalize w n = W; pring))
    (Q.le_of_le_of_eqv (Q.mul_le_mul (w_nonneg n) (Q.le_refl _) (by decide) (by decide : Q.Le (Q.frac 8 8) 1))
      (show Q.Eqv (w n * 1) (w n) by generalize w n = W; pring))

theorem w_pow : ∀ j, Q.Le (qn (2 ^ j) * w (2 * j)) (qn 1)
  | 0 => by decide
  | j + 1 => by
    have h := w_two (2 * j)
    have e : Q.Eqv (qn (2 ^ (j + 1)) * w (2 * (j + 1))) (qn (2 ^ j) * (w (2 * j + 2) + w (2 * j + 2))) := by
      rw [Nat.pow_succ]; show Q.Eqv (qn (2 ^ j * 2) * w (2 * j + 2)) _
      generalize w (2 * j + 2) = W; generalize 2 ^ j = P; pring
    exact Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.add_nonneg (w_nonneg _) (w_nonneg _)) h) (w_pow j))

def kk (m : Nat) : Nat := 2 * (m + 1)

theorem w_kk (m : Nat) : Q.Le (w (kk m)) (invSucc m) :=
  le_invSucc_of (w_nonneg _) (A := 1) (S := 2 ^ (m + 1)) (Nat.le_refl 1) (w_pow _)
    (by rw [Nat.one_mul]; exact Nat.le_of_lt Nat.lt_two_pow_self)

theorem kk_mono {m n : Nat} (h : ∃ k, n = m + k) : ∃ k, kk n = kk m + k := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k, by unfold kk; nring⟩

theorem reg (m n : Nat) : Q.Le (Q.abs (a (kk m) - a (kk n))) (invSucc m + invSucc n) :=
  match LogT.le_split m n with
  | Or.inl h => by
    obtain ⟨k, hk⟩ := kk_mono h
    rw [hk]
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (Q.le_trans (close _ k) (w_kk m)))
      (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))
  | Or.inr h => by
    obtain ⟨k, hk⟩ := kk_mono h
    rw [hk]
    exact Q.le_trans (Q.le_trans (close _ k) (w_kk n)) (Q.le_add_of_nonneg_left (Q.invSucc_nonneg m))

/-- **The zero of `cos` in `[1, 2]`**: the limit of the left endpoints. -/
def z : R := ⟨fun m => a (kk m), reg⟩

theorem le_kk (m : Nat) : m + 1 ≤ kk m := Nat.le_mul_of_pos_left _ (by decide)

theorem near {n : Nat} {q ε : Q} (hq : ∀ k, Q.Le (Q.abs (a (n + k) - q)) ε) :
    R.Le (R.abs (z + -(R.ofQ q))) (R.ofQ ε) :=
  R.le_of_eventually _ _ (fun _ => n) fun j m hm => by
    show Q.Le (Q.abs (a (kk (2 * m + 1)) + -q)) (ε + invSucc j)
    have h1 : n ≤ kk (2 * m + 1) :=
      Nat.le_trans hm (Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (Nat.le_trans (Nat.le_succ _) (le_kk _)))
    have w := TDLean.Factor.Pure.add_sub_of_le' h1
    generalize kk (2 * m + 1) - n = k at w
    rw [← w]
    exact Q.le_trans (hq k) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg j))

theorem a_in (n : Nat) : Q.Le (Q.abs (a n)) (qn 2) ∧ Q.Le (Q.abs (a n + w n)) (qn 2) :=
  have I := inv_all n
  ⟨abs2 I.1 (Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg n)) I.2.1),
   abs2 (Q.le_trans I.1 (Q.le_add_of_nonneg_right (w_nonneg n))) I.2.1⟩

theorem z_in : R.Le (R.abs z) (R.ofQ (qn 2)) := fun m =>
  Q.le_trans (a_in _).1 (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))

/-- `cos` is Lipschitz on `[−2, 2]`. -/
theorem cos_lip {u v : R} (hu : R.Le (R.abs u) (R.ofQ (qn 2))) (hv : R.Le (R.abs v) (R.ofQ (qn 2))) :
    R.Le (R.abs (R.cos v + -R.cos u)) (R.ofQ (qn (Cbd (2 + 2))) * R.abs (v + -u)) :=
  R.mean_value_le (R.cos_hasDerivR 2) R.cos_respects (fun x hx => R.abs_neg_mq (R.sin_bounded 2 x hx))
    (Q.ofNat_nonneg _) (by decide) hu hv

/-- **`cos z = 0`.** -/
theorem cos_z : R.Eqv (R.cos z) (R.ofQ 0) := by
  have bnd : ∀ m, Q.Le (qn (Cbd (2 + 2)) * w (kk m)) (qn (Cbd (2 + 2)) * invSucc m) := fun m =>
    Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (w_nonneg _) (w_kk m)
  apply R.le_antisymm
  · refine R.le_of_le_add_small (c := Cbd (2 + 2)) fun m => ?_
    have I := inv_all (kk m)
    have nr := near (n := kk m) (q := a (kk m) + w (kk m)) (ε := w (kk m)) fun k =>
      Q.abs_sub_le_of (Q.le_add_of_le (nest_hi _ k) (w_nonneg _)) (Q.add_le_add (nest _ k).1 (Q.le_refl _))
    have mv := cos_lip (R.abs_ofQ_le (a_in (kk m)).2) z_in
    refine R.le_trans (LogT.le_add_abs (R.cos z) (R.cos (R.ofQ (a (kk m) + w (kk m))))) (R.add_le_add I.2.2.2 ?_)
    exact R.le_trans mv (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) nr)
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (bnd m))))
  · refine R.le_of_le_add_small (c := Cbd (2 + 2)) fun m => ?_
    have I := inv_all (kk m)
    have nr := near (n := kk m) (q := a (kk m)) (ε := w (kk m)) fun k => close _ k
    have mv := cos_lip z_in (R.abs_ofQ_le (a_in (kk m)).1)
    refine R.le_trans I.2.2.1 (R.le_trans (LogT.le_add_abs _ (R.cos z)) (R.add_le_add (R.le_refl _) ?_))
    exact R.le_trans mv (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_of_eqv_of_le (LogT.abs_swap _ _) nr))
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (bnd m))))

/-! ### Brackets from two rational checks -/

/-- **A rational `r ∈ [1, 2]` with `cos r > 0` (a positive lower enclosure) is `≤ z`.** -/
theorem le_z {r : Q} (h1 : Q.Le 1 r) (h2 : Q.Le r 2) {Kc : Nat} (hK : 2 * 2 ≤ Kc)
    (hc : Q.Lt 0 (tys cosC r Kc - tm (qn 2) Kc)) : R.Le (R.ofQ r) z := R.le_of_not_lt fun hlt => by
  obtain ⟨I1, _, _, I4⟩ := inv_all (kk hlt.n)
  have hb : Q.Lt (a (kk hlt.n) + w (kk hlt.n)) r :=
    Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (Q.le_trans (w_kk hlt.n) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _))))
      hlt.witness
  have hb1 : Q.Le 1 (a (kk hlt.n) + w (kk hlt.n)) := Q.le_trans I1 (Q.le_add_of_nonneg_right (w_nonneg _))
  generalize a (kk hlt.n) + w (kk hlt.n) = b at hb I4 hb1
  have hd0 : Q.Le 0 (r - b) := Q.sub_nonneg_of_le (Q.le_of_lt hb)
  have hd1 : Q.Le (r - b) 1 := Q.le_of_le_of_eqv (Q.add_le_add h2 (Q.neg_le_neg' hb1)) (by decide)
  have sl := R.cos_slope hb1 hd0 hd1 (Q.le_of_eqv_of_le (show Q.Eqv r (b + (r - b)) by generalize r = R'; generalize b = B; pring) h2)
  have up := R.le_trans (R.swap_sub sl) (R.add_le_add I4 (R.le_refl _))
  have lo := R.le_trans (R.ge_of_encl (R.cos_encl (abs2 h1 h2) hK))
    (R.le_of_eqv (R.cos_respects (R.ofQ_eqv (show Q.Eqv r (b + (r - b)) by generalize r = R'; generalize b = B; pring))))
  have q := R.le_of_ofQ_le (R.le_trans lo (R.le_of_le_of_eqv up (RE.eqv [] (e1 := .add (.const 0) (.neg (.const ((r - b) * Q.frac 1 5))))
    (e2 := .const (-((r - b) * Q.frac 1 5))) fun _ => show Q.Eqv (0 + -((r - b) * Q.frac 1 5)) (-((r - b) * Q.frac 1 5)) by
      generalize (r - b) * Q.frac 1 5 = D; pring)))
  exact Q.not_lt_of_le (Q.le_trans q (Q.neg_nonpos (Q.mul_nonneg hd0 (by decide)))) hc

/-- **A rational `r ∈ [1, 2]` with `cos r < 0` (a negative upper enclosure) is `≥ z`.** -/
theorem z_le {r : Q} (h1 : Q.Le 1 r) (h2 : Q.Le r 2) {Kc : Nat} (hK : 2 * 2 ≤ Kc)
    (hc : Q.Lt (tys cosC r Kc + tm (qn 2) Kc) 0) : R.Le z (R.ofQ r) := R.le_of_not_lt fun hlt => by
  obtain ⟨_, I2, I3, _⟩ := inv_all (kk hlt.n)
  have ha : Q.Lt r (a (kk hlt.n)) :=
    Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) hlt.witness
  have ha2 : Q.Le (a (kk hlt.n)) 2 := Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg _)) I2
  have hc0 := I3
  generalize a (kk hlt.n) = b at ha ha2 hc0
  have hd0 : Q.Le 0 (b - r) := Q.sub_nonneg_of_le (Q.le_of_lt ha)
  have hd1 : Q.Le (b - r) 1 := Q.le_of_le_of_eqv (Q.add_le_add ha2 (Q.neg_le_neg' h1)) (by decide)
  have e1 : Q.Eqv b (r + (b - r)) := by generalize r = R'; generalize b = B; pring
  have sl := R.cos_slope h1 hd0 hd1 (Q.le_of_eqv_of_le e1 ha2)
  have up := R.le_of_encl (R.cos_encl (abs2 h1 h2) hK)
  have nc : R.Le (-R.cos (R.ofQ (r + (b - r)))) (R.ofQ 0) :=
    R.le_of_eqv_of_le (R.neg_respects (R.cos_respects (R.ofQ_eqv (Q.eqv_symm' e1))))
      (R.le_of_le_of_eqv (R.neg_le_neg hc0) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by pring))
  have s := R.le_trans sl (R.add_le_add up nc)
  have q := R.le_of_ofQ_le (R.le_of_le_of_eqv s (RE.eqv [] (e1 := .add (.const (tys cosC r Kc + tm (qn 2) Kc)) (.const 0))
    (e2 := .const (tys cosC r Kc + tm (qn 2) Kc)) fun _ => show Q.Eqv (tys cosC r Kc + tm (qn 2) Kc + 0) (tys cosC r Kc + tm (qn 2) Kc) by
      generalize tys cosC r Kc + tm (qn 2) Kc = T; pring))
  exact Q.not_lt_of_le (Q.le_trans (Q.mul_nonneg hd0 (by decide)) q) hc

end PiT

end TDLean.PureReal
