/-
  TDLean.Constructive.CxJgAlg -- **W1071: algebra for Jensen polynomials** (move 15, P2).

  Pure algebra used by `jensen_rh` (no analysis):

  * `Cx.jg_bin_rec`: `C(d,j+1)(j+1) + C(d,j)j = C(d,j)d` (the subtraction-free form of `C(d,j+1)(j+1) = C(d,j)(d−j)`);
  * `Cx.jt D j = C(d,j)·j!/dʲ` (`d = D + 1`), the factor by which the Jensen polynomial `J^{d,0}(x/d)` differs from the
    Taylor polynomial of `Θ`; **`Cx.jt_bd`**: `jt ≤ 1` and `1 − jt ≤ j²/d` (from `jt(j+1) = jt(j)(1 − j/d)`, `Cx.jt_rec`);
  * **`Cx.jg_mono_fac`**: for real `κ, s ≥ 0` and `h = a + ib`, `h' = a' + ib` with `a'² ≤ a²`,
    `|κh'² + s|² ≤ |κh² + s|²` (`|κh² + s|² = (κ(a² + b²) + s)² − 4κsb²`), and its product form **`Cx.jg_prod_mono`**;
  * `Cx.jgL`: coefficient lists from functions, with `Cx.jgL_eval` (`peval` is the partial sum) and `Cx.jgL_lead`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgDef
import TDLean.Constructive.CxFactor

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Binomial coefficients -/

/-- **`C(d,j+1)(j+1) + C(d,j)j = C(d,j)d`.** -/
theorem jg_bin_rec : ∀ d j, bin d (j + 1) * (j + 1) + bin d j * j = bin d j * d
  | 0, 0 => rfl
  | 0, j + 1 => by show 0 * (j + 1 + 1) + 0 * (j + 1) = 0 * 0; omega
  | d + 1, 0 => by
    have h : bin d 1 * 1 + bin d 0 * 0 = bin d 0 * d := jg_bin_rec d 0
    rw [bin_zero_right] at h
    show (bin d 0 + bin d 1) * 1 + 1 * 0 = 1 * (d + 1)
    rw [bin_zero_right]; omega
  | d + 1, j + 1 => by
    have h0 := jg_bin_rec d j
    have h1 := jg_bin_rec d (j + 1)
    show (bin d (j + 1) + bin d (j + 1 + 1)) * (j + 1 + 1) + (bin d j + bin d (j + 1)) * (j + 1) =
      (bin d j + bin d (j + 1)) * (d + 1)
    generalize bin d j = A at h0 h1 ⊢
    generalize bin d (j + 1) = B at h0 h1 ⊢
    generalize bin d (j + 1 + 1) = C at h0 h1 ⊢
    have e0 : B * (j + 1) + A * j = B * j + B + A * j := by iring
    have e1 : C * (j + 1 + 1) + B * (j + 1) = C * j + 2 * C + B * j + B := by iring
    have e2 : (B + C) * (j + 1 + 1) + (A + B) * (j + 1) = 2 * (B * j) + C * j + A * j + 3 * B + 2 * C + A := by iring
    have e3 : (A + B) * (d + 1) = A * d + B * d + A + B := by iring
    omega

/-! ## The factors `C(d,j) j!/dʲ` -/

/-- `C(d,j)·j!/dʲ` for `d = D + 1`. -/
def jt (D j : Nat) : Q := mq (bin (D + 1) j * fact j) * liPq (invSucc D) j

theorem jt_nonneg (D j : Nat) : Q.Le 0 (jt D j) :=
  Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg D) j)

/-- **`jt(j+1) + jt(j)·j/d = jt(j)`.** -/
theorem jt_rec (D j : Nat) : Q.Eqv (jt D (j + 1) + jt D j * (mq j * invSucc D)) (jt D j) := by
  have e1 : Q.Eqv (jt D (j + 1) + jt D j * (mq j * invSucc D))
      (mq (bin (D + 1) (j + 1) * (j + 1) + bin (D + 1) j * j) * (mq (fact j) * liPq (invSucc D) j * invSucc D)) := by
    show Q.Eqv (mq (bin (D + 1) (j + 1) * ((j + 1) * fact j)) * (liPq (invSucc D) j * invSucc D) +
      mq (bin (D + 1) j * fact j) * liPq (invSucc D) j * (mq j * invSucc D)) _
    generalize liPq (invSucc D) j = L; generalize bin (D + 1) (j + 1) = B1; generalize bin (D + 1) j = B0
    generalize fact j = F
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
    push_cast; iring
  rw [jg_bin_rec] at e1
  refine Q.eqv_trans e1 ?_
  show Q.Eqv _ (mq (bin (D + 1) j * fact j) * liPq (invSucc D) j)
  generalize liPq (invSucc D) j = L; generalize bin (D + 1) j = B0; generalize fact j = F
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

theorem jt_step (D j : Nat) :
    R.Eqv (R.ofQ (jt D (j + 1))) (R.ofQ (jt D j) + -(R.ofQ (jt D j) * R.ofQ (mq j * invSucc D))) := by
  have e : Q.Eqv (jt D (j + 1)) (jt D j + -(jt D j * (mq j * invSucc D))) := by
    refine Q.eqv_trans ?_ (Q.add_respects (jt_rec D j) (Q.eqv_refl _))
    generalize jt D (j + 1) = a; generalize jt D j * (mq j * invSucc D) = b
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  refine R.eqv_trans (R.ofQ_eqv e) ?_
  generalize jt D j = a; generalize mq j * invSucc D = c
  exact RE.eqv [] (e1 := .const (a + -(a * c))) (e2 := .add (.const a) (.neg (.mul (.const a) (.const c))))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _

theorem jg_nsq (j : Nat) : j * j + j ≤ (j + 1) * (j + 1) := by
  have e : (j + 1) * (j + 1) = j * j + j + (j + 1) := by iring
  omega

theorem jt_le_alg {t c : R} (h1 : R.Le t (R.ofQ 1)) (h0 : R.Le (R.ofQ 0) t) (hc : R.Le (R.ofQ 0) c) :
    R.Le (t + -(t * c)) (R.ofQ 1) :=
  R.le_trans (R.add_le_add h1 (R.neg_le_neg (R.mul_nonneg h0 hc)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))

/-- **`jt ≤ 1` and `1 − jt ≤ j²/d`.** -/
theorem jt_bd (D : Nat) : ∀ j, R.Le (R.ofQ (jt D j)) (R.ofQ 1) ∧
    R.Le (R.ofQ 1 + -R.ofQ (jt D j)) (R.ofQ (mq (j * j) * invSucc D))
  | 0 => by
    have e : Q.Eqv (jt D 0) 1 := by
      show Q.Eqv (mq (bin (D + 1) 0 * 1) * 1) 1
      rw [bin_zero_right]; decide
    refine ⟨R.le_of_eqv (R.ofQ_eqv e), R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.ofQ_eqv e)))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
        (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg D))))⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := jt_bd D j
    have h0 := R.ofQ_le (jt_nonneg D j)
    have hc : R.Le (R.ofQ 0) (R.ofQ (mq j * invSucc D)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg D))
    have e := jt_step D j
    refine ⟨R.le_of_eqv_of_le e (jt_le_alg h1 h0 hc), ?_⟩
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.neg_respects e))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (jt D j), R.ofQ (mq j * invSucc D)]
      (e1 := .add (.const 1) (.neg (.add (.var 0) (.neg (.mul (.var 0) (.var 1))))))
      (e2 := .add (.add (.const 1) (.neg (.var 0))) (.mul (.var 0) (.var 1))) fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add h2 (R.mul_le_mul_nonneg h1 hc)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (j * j) * invSucc D)) (.mul (.const 1) (.const (mq j * invSucc D))))
      (e2 := .const (mq (j * j + j) * invSucc D)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    exact jg_mq_le (jg_nsq j) (invSucc_nonneg D)

/-! ## Monotonicity of `|κh² + s|²` in `(Re h)²` -/

theorem jg_nsq_id (κ s : R) (h : Cx) :
    R.Eqv (normSq (ofR κ * (h * h) + ofR s))
      ((κ * (h.re * h.re + h.im * h.im) + s) * (κ * (h.re * h.re + h.im * h.im) + s) +
        -(R.ofQ (mq 4) * κ * s * (h.im * h.im))) :=
  RE.eqv [κ, s, h.re, h.im]
    (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 1)) (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 1))) (.mul (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.const 0)) (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.const 0)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) (.var 1)) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) (.var 1))) (.neg (.mul (.mul (.mul (.const (mq 4)) (.var 0)) (.var 1)) (.mul (.var 3) (.var 3))))))
    fun v => by qrc

/-- **`|κh'² + s|² ≤ |κh² + s|²`** for `κ, s ≥ 0`, `Im h' = Im h` and `(Re h')² ≤ (Re h)²`. -/
theorem jg_mono_fac {κ s : R} (hκ : R.Le (R.ofQ 0) κ) (hs : R.Le (R.ofQ 0) s) {h h' : Cx}
    (him : R.Eqv h'.im h.im) (hre : R.Le (h'.re * h'.re) (h.re * h.re)) :
    R.Le (normSq (ofR κ * (h' * h') + ofR s)) (normSq (ofR κ * (h * h) + ofR s)) := by
  have hB : R.Eqv (h'.im * h'.im) (h.im * h.im) := R.mul_respects him him
  have hX' : R.Le (R.ofQ 0) (κ * (h'.re * h'.re + h.im * h.im) + s) :=
    R.add_nonneg' (R.mul_nonneg hκ (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _))) hs
  have hXX : R.Le (κ * (h'.re * h'.re + h.im * h.im) + s) (κ * (h.re * h.re + h.im * h.im) + s) :=
    R.add_le_add (R.mul_le_mul_left' hκ (R.add_le_add hre (R.le_refl _))) (R.le_refl _)
  refine R.le_of_eqv_of_le (jg_nsq_id κ s h') (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (jg_nsq_id κ s h))))
  refine R.le_of_eqv_of_le (R.add_respects (R.mul_respects (R.add_respects (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) hB)) (R.eqv_refl _)) (R.add_respects (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) hB)) (R.eqv_refl _))) (R.neg_respects (R.mul_respects (R.eqv_refl _) hB))) ?_
  exact R.add_le_add (rmul_le2 hXX hXX (R.le_trans hX' hXX) hX') (R.le_refl _)

/-- `Π_{s ∈ ss} (κx + s)`. -/
def jgPL (κ : R) : List R → Cx → Cx
  | [], _ => ofR (R.ofQ 1)
  | s :: ss, x => (ofR κ * x + ofR s) * jgPL κ ss x

/-- **The product form**: `|Π(κh'² + s)|² ≤ |Π(κh² + s)|²` when every `s ≥ 0`. -/
theorem jg_prod_mono {κ : R} (hκ : R.Le (R.ofQ 0) κ) {h h' : Cx}
    (him : R.Eqv h'.im h.im) (hre : R.Le (h'.re * h'.re) (h.re * h.re)) :
    ∀ ss : List R, (∀ s, s ∈ ss → R.Le (R.ofQ 0) s) →
      R.Le (normSq (jgPL κ ss (h' * h'))) (normSq (jgPL κ ss (h * h)))
  | [], _ => R.le_refl _
  | s :: ss, hs => by
    have h1 := jg_mono_fac hκ (hs s (List.Mem.head _)) him hre
    have h2 := jg_prod_mono hκ him hre ss (fun t ht => hs t (List.Mem.tail _ ht))
    refine R.le_of_eqv_of_le (normSq_mul _ _) (R.le_trans (rmul_le2 h1 h2 (R.le_trans (normSq_nonneg _) h1)
      (normSq_nonneg _)) (R.le_of_eqv (R.eqv_symm (normSq_mul _ _))))

/-! ## Coefficient lists -/

/-- `[f i, f (i+1), …, f (i+k)]`. -/
def jgL (f : Nat → Cx) : Nat → Nat → List Cx
  | i, 0 => [f i]
  | i, k + 1 => f i :: jgL f (i + 1) k

theorem jgL_length (f : Nat → Cx) : ∀ i k, (jgL f i k).length = k + 1
  | _, 0 => rfl
  | i, k + 1 => by show (jgL f (i + 1) k).length + 1 = k + 1 + 1; rw [jgL_length f (i + 1) k]

theorem jgL_lead (f : Nat → Cx) : ∀ i k, pcoef (jgL f i k) k = f (i + k)
  | _, 0 => rfl
  | i, k + 1 => by
    show pcoef (jgL f (i + 1) k) k = f (i + (k + 1))
    rw [jgL_lead f (i + 1) k, show i + 1 + k = i + (k + 1) from by omega]

theorem jg_dsum_shift (g : Nat → Cx) : ∀ k, Eqv (dsum g (k + 1)) (g 0 + dsum (fun j => g (j + 1)) k)
  | 0 => eqv_refl _
  | k + 1 => by
    have ih := jg_dsum_shift g k
    show Eqv (dsum g (k + 1) + g (k + 1 + 1)) (g 0 + (dsum (fun j => g (j + 1)) k + g (k + 1 + 1)))
    refine eqv_trans (add_respects ih (eqv_refl _)) ?_
    exact CE.eqv [g 0, dsum (fun j => g (j + 1)) k, g (k + 1 + 1)]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering)

/-- **`peval` of a coefficient list is the partial sum.** -/
theorem jgL_eval (f : Nat → Cx) (x : Cx) : ∀ k i, Eqv (peval (jgL f i k) x) (dsum (fun j => f (i + j) * pow x j) k)
  | 0, i => by
    show Eqv (f i + x * ofR (R.ofQ 0)) (f (i + 0) * ofR (R.ofQ 1))
    exact CE.eqv [f i, x] (e1 := .add (.var 0) (.mul (.var 1) (.const 0))) (e2 := .mul (.var 0) (.const 1))
      (fun v => by cering) (fun v => by cering)
  | k + 1, i => by
    have ih := jgL_eval f x k (i + 1)
    show Eqv (f i + x * peval (jgL f (i + 1) k) x) _
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) ih)) ?_
    refine eqv_trans ?_ (eqv_symm (jg_dsum_shift _ k))
    refine add_respects (CE.eqv [f i] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (eqv_symm (dsum_cmul x _ k)) (dsum_respects (fun j => ?_) k)
    rw [show i + (j + 1) = i + 1 + j from by omega]
    show Eqv (x * (f (i + 1 + j) * pow x j)) (f (i + 1 + j) * (pow x j * x))
    exact CE.eqv [x, f (i + 1 + j), pow x j] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive
