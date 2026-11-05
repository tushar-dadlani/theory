/-
  TDLean.PureReal.Log -- **C6: the logarithm, by trisection, with no axioms at all.**

  `log y` for a real `y` with a positive lower bound (`R.PosBound y`, as data), and `exp (log y) = y`.
  No series: nested rational intervals `[aₙ, aₙ + wₙ]` with `exp aₙ ≤ y ≤ exp (aₙ + wₙ)`.
  * **The step**: `exp (a + w/3) < exp (a + 2w/3)` with its witness (C5, `R.exp_lt`), and
    cotransitivity COMPUTES `exp (a + w/3) < y` or `y < exp (a + 2w/3)`; keep `[a + w/3, a + w]` or
    `[a, a + 2w/3]` (`stepA`, `stepA_inv`, `stepA_nest`). Widths `wₙ = 2A(2/3)ⁿ`;
  * **the limit** `logOf y A`: the left endpoints read at `2·2A(m+1)`, where the width is `≤ 1/(m+1)`
    (`2^j · w_{2j} ≤ 2A`, `w_two`);
  * **`exp (logOf y A) = y`** from any bracket `exp(−A) ≤ y ≤ exp A` (`exp_logOf`): by the mean value
    inequality for `exp` on `[−A, A]`, `exp L ≤ y + Cwₙ` and `y ≤ exp L + 2Cwₙ` for every `n`;
  * **the bracket** from `y ≥ 1/(c+1)`: `A = bound y + c + 1`, `exp A ≥ 1 + A ≥ y` and
    `exp(−A) ≤ 1/(1+A) ≤ 1/(c+1)` (`bracket`); **`R.log`**, **`R.exp_log`**.

  Guards: `TDLean/Audit/PureRealWave14.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ExpMono

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace LogT

/-! ### Widths -/

/-- `wₙ = 2A (2/3)ⁿ`. -/
def w (A : Nat) : Nat → Q
  | 0 => qn (2 * A)
  | n + 1 => w A n * Q.frac 2 2

theorem frac22_pos : Q.Lt 0 (Q.frac 2 2) := by decide
theorem frac12_pos : Q.Lt 0 (Q.frac 1 2) := by decide

theorem w_pos {A : Nat} (hA : 1 ≤ A) : ∀ n, Q.Lt 0 (w A n)
  | 0 => Q.lt_of_lt_of_le (by decide : Q.Lt 0 (qn 1)) (Q.ofZ_le (Z.ofNat_le (Nat.le_trans hA (Nat.le_mul_of_pos_left A (by decide)))))
  | n + 1 => Q.mul_pos (w_pos hA n) frac22_pos

theorem w_nonneg {A : Nat} (hA : 1 ≤ A) (n : Nat) : Q.Le 0 (w A n) := Q.le_of_lt (w_pos hA n)

theorem w_succ_le {A : Nat} (hA : 1 ≤ A) (n : Nat) : Q.Le (w A (n + 1)) (w A n) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (w_nonneg hA n) (Q.le_refl _) (Q.le_of_lt frac22_pos) (by decide : Q.Le (Q.frac 2 2) 1))
    (show Q.Eqv (w A n * 1) (w A n) by pring)

theorem w_anti {A : Nat} (hA : 1 ≤ A) (n : Nat) : ∀ k, Q.Le (w A (n + k)) (w A n)
  | 0 => Q.le_refl _
  | k + 1 => Q.le_trans (w_succ_le hA (n + k)) (w_anti hA n k)

/-- Two steps at least halve: `w_{n+2} + w_{n+2} ≤ wₙ` (`8/9 ≤ 1`). -/
theorem w_two {A : Nat} (hA : 1 ≤ A) (n : Nat) : Q.Le (w A (n + 2) + w A (n + 2)) (w A n) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (show Q.Eqv (w A n * Q.frac 2 2 * Q.frac 2 2 + w A n * Q.frac 2 2 * Q.frac 2 2) (w A n * Q.frac 8 8) by pring))
    (Q.le_of_le_of_eqv (Q.mul_le_mul (w_nonneg hA n) (Q.le_refl _) (by decide) (by decide : Q.Le (Q.frac 8 8) 1))
      (show Q.Eqv (w A n * 1) (w A n) by pring))

theorem w_pow {A : Nat} (hA : 1 ≤ A) : ∀ j, Q.Le (qn (2 ^ j) * w A (2 * j)) (qn (2 * A))
  | 0 => Q.le_of_eqv (show Q.Eqv (qn (2 ^ 0) * qn (2 * A)) (qn (2 * A)) by rw [Nat.pow_zero]; pring)
  | j + 1 => by
    have h := w_two hA (2 * j)
    have e : Q.Eqv (qn (2 ^ (j + 1)) * w A (2 * (j + 1))) (qn (2 ^ j) * (w A (2 * j + 2) + w A (2 * j + 2))) := by
      rw [Nat.pow_succ]; show Q.Eqv (qn (2 ^ j * 2) * w A (2 * j + 2)) _; pring
    exact Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.add_nonneg (w_nonneg hA _) (w_nonneg hA _)) h) (w_pow hA j))

/-- The read index of the limit, where the width is at most `1/(m+1)`. -/
def kk (A m : Nat) : Nat := 2 * (2 * A * (m + 1))

theorem w_kk {A : Nat} (hA : 1 ≤ A) (m : Nat) : Q.Le (w A (kk A m)) (invSucc m) :=
  le_invSucc_of (w_nonneg hA _) (A := 2 * A) (S := 2 ^ (2 * A * (m + 1)))
    (Nat.le_trans hA (Nat.le_mul_of_pos_left A (by decide))) (w_pow hA _) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem le_kk (A m : Nat) (hA : 1 ≤ A) : m + 1 ≤ kk A m := by
  have h1 : m + 1 ≤ 2 * A * (m + 1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_trans hA (Nat.le_mul_of_pos_left A (by decide))))
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))

/-! ### The trisection step -/

theorem third_lt (a w : Q) (hw : Q.Lt 0 w) : Q.Lt (a + w * Q.frac 1 2) (a + w * Q.frac 2 2) := by
  have h := Q.mul_pos hw frac12_pos
  have t := Q.add_lt_add_of_lt_of_le h (Q.le_refl (a + w * Q.frac 1 2))
  exact Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv (a + w * Q.frac 1 2) (0 + (a + w * Q.frac 1 2)) by pring))
    (Q.lt_of_lt_of_le t (Q.le_of_eqv (show Q.Eqv (w * Q.frac 1 2 + (a + w * Q.frac 1 2)) (a + w * Q.frac 2 2) by pring)))

/-- The invariant `exp a ≤ y ≤ exp (a + w)`. -/
def Inv (y : R) (a w : Q) : Prop := R.Le (R.exp (R.ofQ a)) y ∧ R.Le y (R.exp (R.ofQ (a + w)))

/-- One step: keep `[a + w/3, a + w]` or `[a, a + 2w/3]`, as cotransitivity says. -/
def stepA {y : R} (a w : Q) :
    (R.Lt (R.exp (R.ofQ (a + w * Q.frac 1 2))) y ⊕ R.Lt y (R.exp (R.ofQ (a + w * Q.frac 2 2)))) → Q
  | .inl _ => a + w * Q.frac 1 2
  | .inr _ => a

theorem stepA_inv {y : R} {a w : Q} (h : Inv y a w)
    (s : R.Lt (R.exp (R.ofQ (a + w * Q.frac 1 2))) y ⊕ R.Lt y (R.exp (R.ofQ (a + w * Q.frac 2 2)))) :
    Inv y (stepA a w s) (w * Q.frac 2 2) :=
  match s with
  | .inl hl => ⟨R.le_of_lt hl, R.le_of_le_of_eqv h.2 (R.exp_respects (R.ofQ_eqv (by pring)))⟩
  | .inr hr => ⟨h.1, R.le_of_lt hr⟩

theorem stepA_nest {y : R} {a w : Q} (hw : Q.Le 0 w)
    (s : R.Lt (R.exp (R.ofQ (a + w * Q.frac 1 2))) y ⊕ R.Lt y (R.exp (R.ofQ (a + w * Q.frac 2 2)))) :
    Q.Le a (stepA a w s) ∧ Q.Le (stepA a w s + w * Q.frac 2 2) (a + w) :=
  match s with
  | .inl _ => ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg hw (Q.le_of_lt frac12_pos)), Q.le_of_eqv (by pring)⟩
  | .inr _ => ⟨Q.le_refl _, Q.add_le_add (Q.le_refl a) (Q.le_of_le_of_eqv
      (Q.mul_le_mul hw (Q.le_refl _) (Q.le_of_lt frac22_pos) (by decide : Q.Le (Q.frac 2 2) 1)) (by pring))⟩

/-- **The left endpoints**, from `a₀ = −A`. -/
def a (y : R) (A : Nat) (hA : 1 ≤ A) : Nat → Q
  | 0 => -qn A
  | n + 1 => stepA (y := y) (a y A hA n) (w A n)
      ((R.exp_lt (third_lt (a y A hA n) (w A n) (w_pos hA n))).cotrans y)

theorem inv_all (y : R) {A : Nat} (hA : 1 ≤ A) (h0 : Inv y (-qn A) (w A 0)) : ∀ n, Inv y (a y A hA n) (w A n)
  | 0 => h0
  | n + 1 => stepA_inv (inv_all y hA h0 n) _

theorem step (y : R) {A : Nat} (hA : 1 ≤ A) (n : Nat) :
    Q.Le (a y A hA n) (a y A hA (n + 1)) ∧ Q.Le (a y A hA (n + 1) + w A (n + 1)) (a y A hA n + w A n) :=
  stepA_nest (w_nonneg hA n) _

/-- **The intervals are nested.** -/
theorem nest (y : R) {A : Nat} (hA : 1 ≤ A) (m : Nat) :
    ∀ k, Q.Le (a y A hA m) (a y A hA (m + k)) ∧ Q.Le (a y A hA (m + k) + w A (m + k)) (a y A hA m + w A m)
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | k + 1 => ⟨Q.le_trans (nest y hA m k).1 (step y hA (m + k)).1, Q.le_trans (step y hA (m + k)).2 (nest y hA m k).2⟩

theorem nest_hi (y : R) {A : Nat} (hA : 1 ≤ A) (m k : Nat) : Q.Le (a y A hA (m + k)) (a y A hA m + w A m) :=
  Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg hA _)) (nest y hA m k).2

/-- `|a_{m+k} − aₘ| ≤ wₘ`. -/
theorem close (y : R) {A : Nat} (hA : 1 ≤ A) (m k : Nat) : Q.Le (Q.abs (a y A hA (m + k) - a y A hA m)) (w A m) :=
  Q.abs_sub_le_of (nest_hi y hA m k) (Q.le_add_of_le (nest y hA m k).1 (w_nonneg hA m))

theorem le_split : ∀ m n : Nat, (∃ k, n = m + k) ∨ (∃ k, m = n + k)
  | 0, n => Or.inl ⟨n, (Nat.zero_add n).symm⟩
  | m + 1, 0 => Or.inr ⟨m + 1, (Nat.zero_add _).symm⟩
  | m + 1, n + 1 => match le_split m n with
    | Or.inl ⟨k, h⟩ => Or.inl ⟨k, by rw [h, Nat.succ_add]⟩
    | Or.inr ⟨k, h⟩ => Or.inr ⟨k, by rw [h, Nat.succ_add]⟩

theorem kk_mono (A : Nat) {m n : Nat} (h : ∃ k, n = m + k) : ∃ k, kk A n = kk A m + k := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * (2 * A * k), by unfold kk; nring⟩

theorem reg (y : R) {A : Nat} (hA : 1 ≤ A) (m n : Nat) :
    Q.Le (Q.abs (a y A hA (kk A m) - a y A hA (kk A n))) (invSucc m + invSucc n) :=
  match le_split m n with
  | Or.inl h => by
    obtain ⟨k, hk⟩ := kk_mono A h
    rw [hk]
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (Q.le_trans (close y hA _ k) (w_kk hA m)))
      (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))
  | Or.inr h => by
    obtain ⟨k, hk⟩ := kk_mono A h
    rw [hk]
    exact Q.le_trans (Q.le_trans (close y hA _ k) (w_kk hA n)) (Q.le_add_of_nonneg_left (Q.invSucc_nonneg m))

end LogT

open LogT in
/-- **The logarithm from a bracket**: the limit of the left endpoints. -/
def R.logOf (y : R) (A : Nat) (hA : 1 ≤ A) : R := ⟨fun m => LogT.a y A hA (LogT.kk A m), LogT.reg y hA⟩

namespace LogT

/-- The limit is within `ε` of `q` when every later left endpoint is. -/
theorem near (y : R) {A : Nat} (hA : 1 ≤ A) {n : Nat} {q ε : Q}
    (hq : ∀ k, Q.Le (Q.abs (a y A hA (n + k) - q)) ε) :
    R.Le (R.abs (R.logOf y A hA + -(R.ofQ q))) (R.ofQ ε) :=
  R.le_of_eventually _ _ (fun _ => n) fun j m hm => by
    show Q.Le (Q.abs (a y A hA (kk A (2 * m + 1)) + -q)) (ε + invSucc j)
    have h1 : n ≤ kk A (2 * m + 1) :=
      Nat.le_trans hm (Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (Nat.le_trans (Nat.le_succ _) (le_kk A _ hA)))
    have w := TDLean.Factor.Pure.add_sub_of_le' h1
    generalize kk A (2 * m + 1) - n = k at w
    rw [← w]
    exact Q.le_trans (hq k) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg j))

theorem abs_le_A {x : Q} {A : Nat} (h1 : Q.Le (-qn A) x) (h2 : Q.Le x (qn A)) : Q.Le (Q.abs x) (qn A) :=
  Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (x - 0) x by pring))
    (Q.abs_sub_le_of (a := x) (b := 0) (c := qn A) (Q.le_of_le_of_eqv h2 (show Q.Eqv (qn A) (0 + qn A) by pring))
      (Q.le_of_eqv_of_le (show Q.Eqv (-qn A + qn A) 0 by pring) (Q.add_le_add h1 (Q.le_refl (qn A)))))

/-- The endpoints stay in `[−A, A]`. -/
theorem ends_in (y : R) {A : Nat} (hA : 1 ≤ A) (n : Nat) :
    Q.Le (Q.abs (a y A hA n)) (qn A) ∧ Q.Le (Q.abs (a y A hA n + w A n)) (qn A) := by
  have h := nest y hA 0 n
  rw [Nat.zero_add] at h
  have top : Q.Le (a y A hA n + w A n) (qn A) := Q.le_of_le_of_eqv h.2 (show Q.Eqv (-qn A + qn (2 * A)) (qn A) by pring)
  have bot : Q.Le (-qn A) (a y A hA n) := h.1
  exact ⟨abs_le_A bot (Q.le_trans (Q.le_add_of_nonneg_right (w_nonneg hA n)) top),
    abs_le_A (Q.le_trans bot (Q.le_add_of_nonneg_right (w_nonneg hA n))) top⟩

theorem lim_in (y : R) {A : Nat} (hA : 1 ≤ A) : R.Le (R.abs (R.logOf y A hA)) (R.ofQ (qn A)) := fun m =>
  Q.le_trans (ends_in y hA _).1 (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))

/-- `u ≤ v + |u − v|`. -/
theorem le_add_abs (u v : R) : R.Le u (v + R.abs (u + -v)) :=
  RE.le [u, v] (e1 := .var 0) (e2 := .add (.var 1) (.abs (.add (.var 0) (.neg (.var 1)))))
    fun _ => Q.le_add_of_abs_sub_le (Q.le_refl _)

theorem abs_swap (u v : R) : R.Eqv (R.abs (u + -v)) (R.abs (v + -u)) :=
  RE.eqv [u, v] (e1 := .abs (.add (.var 0) (.neg (.var 1)))) (e2 := .abs (.add (.var 1) (.neg (.var 0))))
    fun _ => Q.abs_sub_comm' _ _

end LogT

open LogT in
/-- **`exp (logOf y A) = y`** from a bracket `exp(−A) ≤ y ≤ exp A`. -/
theorem R.exp_logOf (y : R) {A : Nat} (hA : 1 ≤ A) (h0 : LogT.Inv y (-qn A) (LogT.w A 0)) :
    R.Eqv (R.exp (R.logOf y A hA)) y := by
  have hL := lim_in y hA
  have hMV : ∀ {u v : R}, R.Le (R.abs u) (R.ofQ (qn A)) → R.Le (R.abs v) (R.ofQ (qn A)) →
      R.Le (R.abs (R.exp v + -R.exp u)) (R.ofQ (qn (Cbd (A + 2))) * R.abs (v + -u)) :=
    fun hu hv => R.mean_value_le (R.exp_hasDerivR A) R.exp_respects (fun z hz => R.exp_bounded A z hz)
      (Q.ofNat_nonneg _) hA hu hv
  have bnd : ∀ m, Q.Le (qn (Cbd (A + 2)) * w A (kk A m)) (qn (Cbd (A + 2)) * invSucc m) := fun m =>
    Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (w_nonneg hA _) (w_kk hA m)
  apply R.le_antisymm
  · -- `exp L ≤ exp aₙ + C|L − aₙ| ≤ y + C wₙ`
    refine R.le_of_le_add_small (c := Cbd (A + 2)) fun m => ?_
    have I := inv_all y hA h0 (kk A m)
    have E := ends_in y hA (kk A m)
    have nr := near y hA (n := kk A m) (q := a y A hA (kk A m)) (ε := w A (kk A m)) fun k => close y hA _ k
    have mv := hMV (R.abs_ofQ_le E.1) hL
    refine R.le_trans (le_add_abs _ (R.exp (R.ofQ (a y A hA (kk A m))))) (R.add_le_add I.1 ?_)
    exact R.le_trans mv (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) nr)
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (bnd m))))
  · -- `y ≤ exp (aₙ + wₙ) ≤ exp L + C|aₙ + wₙ − L| ≤ exp L + C wₙ`
    refine R.le_of_le_add_small (c := Cbd (A + 2)) fun m => ?_
    have I := inv_all y hA h0 (kk A m)
    have E := ends_in y hA (kk A m)
    have nr := near y hA (n := kk A m) (q := a y A hA (kk A m) + w A (kk A m)) (ε := w A (kk A m)) fun k =>
      Q.abs_sub_le_of (Q.le_add_of_le (nest_hi y hA _ k) (w_nonneg hA _))
        (Q.add_le_add (nest y hA _ k).1 (Q.le_refl _))
    have mv := hMV hL (R.abs_ofQ_le E.2)
    refine R.le_trans I.2 (R.le_trans (le_add_abs _ (R.exp (R.logOf y A hA))) (R.add_le_add (R.le_refl _) ?_))
    exact R.le_trans mv (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_of_eqv_of_le (abs_swap _ _) nr))
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (bnd m))))

/-- The bracket's size for `y ≥ 1/(c+1)`. -/
def R.logA (y : R) (hy : R.PosBound y) : Nat := R.bound y + hy.c + 1

theorem R.one_le_logA (y : R) (hy : R.PosBound y) : 1 ≤ R.logA y hy := Nat.le_add_left 1 _

open LogT in
/-- **The bracket** `exp(−A) ≤ y ≤ exp A` for `y ≥ 1/(c+1)`, `A = bound y + c + 1`. -/
theorem R.log_bracket (y : R) (hy : R.PosBound y) : LogT.Inv y (-qn (R.logA y hy)) (LogT.w (R.logA y hy) 0) := by
  have hc := R.le_of_posBound hy
  have hbA : R.bound y ≤ R.logA y hy := Nat.le_trans (Nat.le_add_right _ hy.c) (Nat.le_succ _)
  have hcA : hy.c ≤ R.logA y hy := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
  generalize R.logA y hy = A at hbA hcA ⊢
  generalize hy.c = c at hc hcA
  constructor
  · -- `exp(−A)(1 + A) ≤ exp(−A) exp A = 1`, so `exp(−A) ≤ 1/(A+1) ≤ 1/(c+1) ≤ y`
    have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (-qn A))) :=
      R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.le_of_posBound (R.expPosBound _))
    have hEF : R.Eqv (R.exp (R.ofQ (-qn A)) * R.exp (R.ofQ (qn A))) (R.ofQ 1) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
        (RE.eqv [] (e1 := .add (.const (-qn A)) (.const (qn A))) (e2 := .const 0) fun _ =>
          show Q.Eqv (-qn A + qn A) 0 by pring)) R.exp_zero)
    have m1 := R.le_of_le_of_eqv (R.mul_le_mul_left hE0 (R.exp_ge_one_add (Q.ofNat_nonneg A))) hEF
    have m2 := R.mul_le_mul_ofQ (Q.invSucc_nonneg A) m1
    have e1 : R.Eqv (R.ofQ (invSucc A) * (R.exp (R.ofQ (-qn A)) * R.ofQ (1 + qn A))) (R.exp (R.ofQ (-qn A))) :=
      RE.eqv [R.exp (R.ofQ (-qn A))] (e1 := .mul (.const (invSucc A)) (.mul (.var 0) (.const (1 + qn A))))
        (e2 := .var 0) fun v => show Q.Eqv (invSucc A * (v 0 * (1 + qn A))) (v 0) by pring
    refine R.le_trans (R.le_of_eqv_of_le (R.eqv_symm e1) (R.le_of_le_of_eqv m2 (R.ofQ_mulE _ _))) ?_
    exact R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc A * 1) (invSucc A) by pring))
      (Q.invSucc_anti hcA))) hc
  · -- `y ≤ |y| ≤ bound y ≤ 1 + A ≤ exp A`
    have h1 : R.Le y (R.abs y) := RE.le [y] (e1 := .var 0) (e2 := .abs (.var 0)) fun _ => Q.le_abs_self _
    have h2 : Q.Le (qn (R.bound y)) (1 + qn A) :=
      Q.le_trans (Q.ofZ_le (Z.ofNat_le hbA)) (Q.le_add_of_nonneg_left Q.one_nonneg)
    refine R.le_trans h1 (R.le_trans (R.abs_le_bound y) (R.le_trans (R.ofQ_le h2) ?_))
    exact R.le_of_le_of_eqv (R.exp_ge_one_add (Q.ofNat_nonneg A))
      (R.exp_respects (R.ofQ_eqv (show Q.Eqv (qn A) (-qn A + qn (2 * A)) by pring)))

/-- **The logarithm** of a real with a positive lower bound. -/
def R.log (y : R) (hy : R.PosBound y) : R := R.logOf y (R.logA y hy) (R.one_le_logA y hy)

/-- **`exp (log y) = y`.** -/
theorem R.exp_log (y : R) (hy : R.PosBound y) : R.Eqv (R.exp (R.log y hy)) y :=
  R.exp_logOf y (R.one_le_logA y hy) (R.log_bracket y hy)

end TDLean.PureReal
