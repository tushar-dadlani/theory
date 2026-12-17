/-
  TDLean.Constructive.CxDBNMono -- **W1227: de Bruijn's theorem in monotonicity form: `H_t` is monotone off the
  real axis for every `t ≥ ½`** (de Bruijn plan, Part E; de Bruijn 1950, `Λ ≤ ½`).

  **`Cx.dbn_mono`**: for `t ≥ ½`, `Re z' = Re z` and `(Im z')² ≤ (Im z)²`: `|H_t(z')|² ≤ |H_t(z)|²` (`Cx.HMono t`).

  Proof (no zeros of `ξ` as data; only roots of the polynomial models from `dbn_model`):
  * shift `t' = t + 1/(j+1) > ½` (`Cx.dbe_shift`: `‖H_{t'} − H_t‖ ≤ (1/(j+1))·2hdK(2(⌈t⌉+1), ·)`, from `hdF_close` and
    `‖t'ᵏ − tᵏ‖/k! ≤ (1/(j+1))(2T)ᵏ/k!`, `Cx.dbe_w_close`);
  * `N` cosine steps with `λ² = 2t'/N` approximate `H_{t'}` (`dbn_cos_conv`); a model `κ·V` with zeros in
    `(Im z)² ≤ (1 + 1/(2j+2))² ≤ 2t'` (`dbn_model`) is carried along by `dbZk_close`; by Part A
    (`dbn_iter_mono` with `E' = 0`) the flowed model `κ·cos(λD)ᴺV` is monotone for **all** `y'² ≤ y²`
    (`Cx.dbe_approx`);
  * `|a|² ≤ |b|² + ‖a − b‖·‖a + b‖` (`Cx.dbe_nsq`) and the closed limit `j → ∞` (`R.le_of_le_add_small`).

  **`Cx.dbn_zero_seg`** (corollary): a zero of `H_t` (`t ≥ ½`) forces zeros on the whole vertical segment to the
  real axis.

  This is an unconditional statement about the deformations `H_t`, `t ≥ ½` (`H_0 = Ξ(z/2)/8`). RH is `Λ ≤ 0`
  and stays OPEN; de Bruijn's bound is `Λ ≤ ½`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNPar
import TDLean.Constructive.CxZetaSeg
import TDLean.Constructive.CxLipQ
import TDLean.Constructive.ArcSin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Perturbing `|·|²` -/

/-- **`|a|² ≤ |b|² + ‖a − b‖·‖a + b‖`.** -/
theorem dbe_nsq (a b : Cx) : R.Le (normSq a) (normSq b + norm (a + -b) * norm (a + b)) := by
  have e : R.Eqv (normSq a) (normSq b + ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im))) :=
    RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .add (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
        (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
          (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3))))) fun v => by dbq
  refine R.le_of_eqv_of_le e (R.add_le_add (R.le_refl _) ?_)
  have h1 : ∀ p r : R, R.Le (p * r) (R.abs p * R.abs r) := fun p r =>
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_mul_eqv p r))
  refine R.le_trans (R.add_le_add (h1 _ _) (h1 _ _)) ?_
  show R.Le (R.abs (a.re + -b.re) * R.abs (a.re + b.re) + R.abs (a.im + -b.im) * R.abs (a.im + b.im))
    ((R.abs (a.re + -b.re) + R.abs (a.im + -b.im)) * (R.abs (a.re + b.re) + R.abs (a.im + b.im)))
  have hc := R.add_nonneg' (R.mul_nonneg (R.abs_nonneg (a.re + -b.re)) (R.abs_nonneg (a.im + b.im)))
    (R.mul_nonneg (R.abs_nonneg (a.im + -b.im)) (R.abs_nonneg (a.re + b.re)))
  refine R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.abs (a.re + -b.re) * R.abs (a.re + b.re) +
      R.abs (a.im + -b.im) * R.abs (a.im + b.im)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by dbq)
    (R.add_le_add (R.le_refl _) hc)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs (a.re + -b.re), R.abs (a.re + b.re), R.abs (a.im + -b.im), R.abs (a.im + b.im)]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by dbq

/-- **The final algebra**: approximants `P, P'` within `η` of `H, H'` with `|P'|² ≤ |P|²` and `‖H‖, ‖H'‖ ≤ B`
  give `|H'|² ≤ |H|² + η·2(2B + η)`. -/
theorem dbe_final {H H' P P' : Cx} {η B : R} (hη : R.Le (R.ofQ 0) η)
    (hz : R.Le (norm (P + -H)) η) (hz' : R.Le (norm (P' + -H')) η) (hP : R.Le (normSq P') (normSq P))
    (hB : R.Le (norm H) B) (hB' : R.Le (norm H') B) :
    R.Le (normSq H') (normSq H + η * (R.ofQ (mq 2) * (R.ofQ (mq 2) * B + η))) := by
  have s1 := dbe_nsq H' P'
  have d1 : R.Le (norm (H' + -P')) η := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects ?_) (norm_neg _)) hz'
    exact CE.eqv [H', P'] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
      (fun v => by dbc) (fun v => by dbc)
  have d2 : R.Le (norm (H' + P')) (R.ofQ (mq 2) * B + η) := by
    have e : Eqv (H' + P') ((H' + H') + (P' + -H')) :=
      CE.eqv [H', P'] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.add (.var 0) (.var 0)) (.add (.var 1) (.neg (.var 0))))
        (fun v => by dbc) (fun v => by dbc)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hB' hB') (R.le_of_eqv ?_))) hz'))
    exact RE.eqv [B] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by dbq
  have s2 := dbe_nsq P H
  have d4 : R.Le (norm (P + H)) (R.ofQ (mq 2) * B + η) := by
    have e : Eqv (P + H) ((H + H) + (P + -H)) :=
      CE.eqv [H, P] (e1 := .add (.var 1) (.var 0)) (e2 := .add (.add (.var 0) (.var 0)) (.add (.var 1) (.neg (.var 0))))
        (fun v => by dbc) (fun v => by dbc)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hB hB) (R.le_of_eqv ?_))) hz))
    exact RE.eqv [B] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by dbq
  have hB0 : R.Le (R.ofQ 0) B := R.le_trans (norm_nonneg _) hB
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * B + η) := R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hB0) hη
  have t1 := rmul_le2 d1 d2 hη (norm_nonneg _)
  have t2 := rmul_le2 hz d4 hη (norm_nonneg _)
  refine R.le_trans s1 (R.le_trans (R.add_le_add (R.le_trans hP s2) t1) ?_)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) t2) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [normSq H, η, R.ofQ (mq 2) * B + η] (e1 := .add (.add (.var 0) (.mul (.var 1) (.var 2)))
    (.mul (.var 1) (.var 2))) (e2 := .add (.var 0) (.mul (.var 1) (.mul (.const (mq 2)) (.var 2)))) fun v => by dbq

/-! ## Continuity in `t` -/

theorem dbe_wbd {t : R} {T : Nat} (h1 : R.Le (norm (ofR t)) (R.ofQ (mq T))) : WBd (dbHw t) T := fun k => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (prod_hi (R.le_of_eqv (norm_ofRq (tm_nonneg 1 k)))
    (dbd_pow_bd h1 k) (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv (R.ofQ_eqv ?_)))
  generalize tm (mq 1) k = a
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring

theorem dbe_qpw (T m : Nat) : Q.Eqv (Cx.qpw (mq T) m) (mq (T ^ m)) := by
  rw [qpw_cx, dbd_qpw]; exact jg_pq_nat T m

theorem dbe_nat_pow {T : Nat} (hT : 1 ≤ T) (m : Nat) : (m + 1) * T ^ m ≤ (2 * T) ^ (m + 1) := by
  rw [Nat.mul_pow, Nat.pow_succ T m]
  have h1 : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : T ^ m ≤ T ^ m * T := Nat.le_mul_of_pos_right _ hT
  exact Nat.mul_le_mul h1 h2

/-- **The heat weights move continuously with `t`**: `|t|, |t'| ≤ T`, `T ≥ 1`, `|t' − t| ≤ 1/(e+1)` give
  `‖w_k(t') − w_k(t)‖ ≤ (1/(e+1))·(2T)ᵏ/k!`. -/
theorem dbe_w_close {t t' : R} {T e : Nat} (hT : 1 ≤ T) (ht : R.Le (norm (ofR t)) (R.ofQ (mq T)))
    (ht' : R.Le (norm (ofR t')) (R.ofQ (mq T))) (hd : R.Le (norm (ofR t' + -ofR t)) (R.ofQ (invSucc e))) (k : Nat) :
    R.Le (norm (dbHw t' k + -dbHw t k)) (R.ofQ (invSucc e * (mq ((2 * T) ^ k) * tm (mq 1) k))) := by
  have eD : Eqv (dbHw t' k + -dbHw t k) (ofR (R.ofQ (tm (mq 1) k)) * (pow (ofR t') k + -pow (ofR t) k)) :=
    CE.eqv [ofR (R.ofQ (tm (mq 1) k)), pow (ofR t') k, pow (ofR t) k]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by dbc) (fun v => by dbc)
  have htm := tm_nonneg 1 k
  have hR0 : Q.Le 0 (invSucc e * (mq ((2 * T) ^ k) * tm (mq 1) k)) :=
    Q.mul_nonneg (invSucc_nonneg e) (Q.mul_nonneg (ofInt_nonneg _) htm)
  refine R.le_of_eqv_of_le (norm_respects eD) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (norm_ofRq htm)) (norm_nonneg _)) ?_
  cases k with
  | zero =>
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le htm) (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (tm (mq 1) 0)) (.const 0)) (e2 := .const 0)
      fun v => by dbq)) (R.ofQ_le hR0)
  | succ m =>
    have hp := norm_pow_sub ht' ht hd m
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le htm) hp) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
      (R.ofQ_le ?_))
    have hn := dbe_nat_pow hT m
    have hq := Q.le_trans (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (dbe_qpw T m))) (Q.le_refl (mq (m + 1) * mq (T ^ m)))
    generalize tm (mq 1) (m + 1) = a at htm hR0 ⊢
    have e1 : Q.Eqv (a * (mq (m + 1) * invSucc e * Cx.qpw (mq T) m)) ((invSucc e * a) * (mq (m + 1) * Cx.qpw (mq T) m)) := by
      generalize Cx.qpw (mq T) m = P; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    have e2 : Q.Eqv (mq (m + 1) * mq (T ^ m)) (mq ((m + 1) * T ^ m)) := by
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
    have e3 : Q.Eqv ((invSucc e * a) * mq ((2 * T) ^ (m + 1))) (invSucc e * (mq ((2 * T) ^ (m + 1)) * a)) := by
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    have h0 : Q.Le 0 (invSucc e * a) := Q.mul_nonneg (invSucc_nonneg e) htm
    refine Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul_left' h0 (Q.le_trans hq (Q.le_trans (Q.le_of_eqv e2)
      (jg_mq_nat_le hn)))) (Q.le_of_eqv e3))

/-- **`‖H_{t + 1/(j+1)}(x) − H_t(x)‖ ≤ (1/(j+1))·2·hdK (2(⌈t⌉+1)) (cxM (ix))`.** -/
theorem dbe_shift (t : R) (j : Nat) (x : Cx) :
    R.Le (norm (Hdb (t + R.ofQ (invSucc j)) x + -Hdb t x))
      (R.ofQ (invSucc j * mq (2 * hdK (2 * (R.bound t + 1)) (cxM (cI * x))))) := by
  have hT : R.Le (norm (ofR t)) (R.ofQ (mq (R.bound t + 1))) :=
    R.le_of_eqv_of_le (norm_ofR t) (R.le_trans (R.abs_le_bound t) (R.ofQ_le (jg_mq_nat_le (Nat.le_succ _))))
  have hT' : R.Le (norm (ofR (t + R.ofQ (invSucc j)))) (R.ofQ (mq (R.bound t + 1))) := by
    refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_le_bound t)
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg j))) (R.ofQ_le (invSucc_le_one j)))) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq (R.bound t))) (.const 1)) (e2 := .const (mq (R.bound t + 1))) fun v => by dbq
  have hd : R.Le (norm (ofR (t + R.ofQ (invSucc j)) + -ofR t)) (R.ofQ (invSucc j)) := by
    have e : Eqv (ofR (t + R.ofQ (invSucc j)) + -ofR t) (ofR (R.ofQ (invSucc j))) :=
      ⟨RE.eqv [t] (e1 := .add (.add (.var 0) (.const (invSucc j))) (.neg (.var 0))) (e2 := .const (invSucc j))
        fun v => by dbq,
       RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by dbq⟩
    exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofRq (invSucc_nonneg j))) (R.le_refl _)
  have hw := dbe_wbd hT
  have hw' := dbe_wbd hT'
  have hy := norm_le_cxM (cI * x)
  have hc := hdF_close (T' := 2 * (R.bound t + 1)) (e := j) hw hw'
    (dbe_w_close (Nat.le_add_left 1 _) hT hT' hd) (cI * x) hy
  have e1 : Eqv (Hdb t x) (hdF (dbHw t) (R.bound t + 1) (cxM (cI * x)) hw (cI * x) hy) :=
    hdF_congr _ _ _ _ (eqv_refl _)
  have e2 : Eqv (Hdb (t + R.ofQ (invSucc j)) x)
      (hdF (dbHw (t + R.ofQ (invSucc j))) (R.bound t + 1) (cxM (cI * x)) hw' (cI * x) hy) :=
    hdF_congr _ _ _ _ (eqv_refl _)
  exact R.le_of_eqv_of_le (norm_respects (add_respects e2 (neg_respects e1))) hc

/-! ## The flowed models -/

theorem dbe_q3 (j S : Nat) : Q.Eqv (invSucc j + (invSucc j + invSucc j * mq S)) (invSucc j * mq (S + 2)) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- One point: model error, cosine-flow error and the `t`-shift add up. -/
theorem dbe_point {t t' l : R} {n j ρ S : Nat} {κ : Cx} {V : List Cx} (hl0 : R.Le (R.ofQ 0) l)
    (hl2 : R.Eqv (l * l) (R.ofQ (mq 2 * invSucc n) * t'))
    (hV : ∀ w, R.Le (norm w) (R.ofQ (mq ρ)) → R.Le (norm (κ * peval V w + -Hdb (R.ofQ 0) w)) (R.ofQ (invSucc j)))
    {x : Cx} (hx : R.Le (norm x + R.ofQ (mq (n + 1)) * l) (R.ofQ (mq ρ)))
    (hcos : Q.Le (invSucc n * mq (2 * hdK (4 * R.bound t') (cxM (cI * x)))) (invSucc j))
    (hsh : R.Le (norm (Hdb t' x + -Hdb t x)) (R.ofQ (invSucc j * mq S))) :
    R.Le (norm (κ * peval (dbIter l (n + 1) V) x + -Hdb t x)) (R.ofQ (invSucc j * mq (S + 2))) := by
  have h1 : R.Le (norm (dbZk l (n + 1) (fun w => κ * peval V w) x + -dbZk l (n + 1) (Hdb (R.ofQ 0)) x))
      (R.ofQ (invSucc j)) :=
    dbZk_close hl0 (G := fun w => κ * peval V w) (G' := Hdb (R.ofQ 0)) hV (n + 1) x hx
  have e1 : Eqv (κ * peval (dbIter l (n + 1) V) x) (dbZk l (n + 1) (fun w => κ * peval V w) x) :=
    eqv_trans (mul_respects (eqv_refl _) (dbZk_peval l V (n + 1) x)) (eqv_symm (dbZk_cmul l κ (peval V) (n + 1) x))
  have h2 := R.le_trans (dbn_cos_conv t' n hl0 hl2 x) (R.ofQ_le hcos)
  generalize dbZk l (n + 1) (fun w => κ * peval V w) x = A at h1 e1
  generalize dbZk l (n + 1) (Hdb (R.ofQ 0)) x = B at h1 h2
  have e : Eqv (κ * peval (dbIter l (n + 1) V) x + -Hdb t x) ((A + -B) + ((B + -Hdb t' x) + (Hdb t' x + -Hdb t x))) :=
    eqv_trans (add_respects e1 (eqv_refl _)) (CE.eqv [A, B, Hdb t' x, Hdb t x] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 3)))))
      (fun v => by dbc) (fun v => by dbc))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1
    (R.le_trans (norm_add_le _ _) (R.add_le_add h2 hsh))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (RE.eqv [] (e1 := .add (.const (invSucc j)) (.add (.const (invSucc j)) (.const (invSucc j * mq S))))
    (e2 := .const (invSucc j + (invSucc j + invSucc j * mq S))) fun v => Q.eqv_refl _) (R.ofQ_eqv (dbe_q3 j S))

theorem dbe_strip_q (j : Nat) :
    Q.Le ((1 + invSucc (2 * j + 1)) * (1 + invSucc (2 * j + 1))) (mq 2 * (invSucc 1 + invSucc j)) := by
  unfold Q.Le
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  push_cast
  have hj : (0 : Int) ≤ j := Int.natCast_nonneg j
  have hjj : (0 : Int) ≤ j * j := Int.mul_nonneg hj hj
  calc _ = 8 * ((j : Int) * j * j) + 32 * (j * j) + 42 * j + 18 := by iring
    _ ≤ 8 * ((j : Int) * j * j) + 40 * (j * j) + 56 * j + 24 := by omega
    _ = _ := by iring

/-- **The flowed models are monotone and approximate `H_t` at `z` and `z'`.** -/
theorem dbe_approx {t : R} (ht : R.Le (R.ofQ (invSucc 1)) t) {z z' : Cx} (hre : R.Eqv z'.re z.re)
    (him : R.Le (z'.im * z'.im) (z.im * z.im)) (j : Nat) :
    ∃ P P' : Cx,
      R.Le (norm (P + -Hdb t z)) (R.ofQ (invSucc j * mq (2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z)) +
        2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z')) + 2))) ∧
      R.Le (norm (P' + -Hdb t z')) (R.ofQ (invSucc j * mq (2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z)) +
        2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z')) + 2))) ∧
      R.Le (normSq P') (normSq P) := by
  -- the shifted time `t' = t + 1/(j+1)`
  have ht' : R.Le (R.ofQ (invSucc 1 + invSucc j)) (t + R.ofQ (invSucc j)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc j))
      (e2 := .add (.const (invSucc 1)) (.const (invSucc j))) fun v => by dbq)) (R.add_le_add ht (R.le_refl _))
  generalize ht'def : t + R.ofQ (invSucc j) = t' at ht'
  -- the number of steps
  obtain ⟨n, hn⟩ : ∃ n, n = (2 * hdK (4 * R.bound t') (cxM (cI * z)) + 2 * hdK (4 * R.bound t') (cxM (cI * z')) + 1) *
      (j + 1) := ⟨_, rfl⟩
  have hcos : ∀ {K : Nat}, K ≤ 2 * hdK (4 * R.bound t') (cxM (cI * z)) + 2 * hdK (4 * R.bound t') (cxM (cI * z')) + 1 →
      Q.Le (invSucc n * mq K) (invSucc j) := fun {K} hK => by
    refine Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (ofInt_mul_invSucc_le ?_)
    rw [hn]; exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ hK)
  -- `λ = √(2t'/(n+1))`
  have hpos : R.Le (R.ofQ (invSucc n)) (R.ofQ (mq 2 * invSucc n) * t') := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n))
      (e2 := .mul (.const (mq 2 * invSucc n)) (.const (invSucc 1))) fun v => by dbq)) (R.mul_le_mul_left'
        (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg n))) (R.le_trans (R.ofQ_le ?_) ht'))
    exact Q.le_add_of_nonneg_right (invSucc_nonneg j)
  obtain ⟨l, b, hl2, hlb⟩ : ∃ l : R, ∃ b : Nat, R.Eqv (l * l) (R.ofQ (mq 2 * invSucc n) * t') ∧
      R.Le (R.ofQ (invSucc b)) l :=
    ⟨R.sqrtP _ (R.posBound_of_ge n hpos), (R.sqrtP_pos _ (R.posBound_of_ge n hpos)).c,
      R.sqrtP_sq _ (R.posBound_of_ge n hpos), (R.sqrtP_pos _ (R.posBound_of_ge n hpos)).ge⟩
  have hl0 : R.Le (R.ofQ 0) l := R.le_trans (R.ofQ_le (invSucc_nonneg b)) hlb
  -- the model
  obtain ⟨V, m, κ, hlen, hlead, hreal, hstrip, hV⟩ :=
    dbn_model (2 * j + 1) (cxM z + cxM z' + (n + 1) * R.bound l) j
  have hx : ∀ x, cxM x ≤ cxM z + cxM z' →
      R.Le (norm x + R.ofQ (mq (n + 1)) * l) (R.ofQ (mq (cxM z + cxM z' + (n + 1) * R.bound l))) := fun x hxz =>
    R.le_trans (dbz_rad (l := x) (x := x) hl0 (n + 1)) (R.ofQ_le (jg_mq_nat_le (by omega)))
  have hEE : R.Le (R.ofQ ((1 + invSucc (2 * j + 1)) * (1 + invSucc (2 * j + 1))))
      (R.ofQ 0 + R.ofQ (mq (n + 1)) * (l * l)) := by
    refine R.le_trans (R.ofQ_le (dbe_strip_q j)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg 2)) ht') (R.le_of_eqv ?_)))
    · exact RE.eqv [] (e1 := .const (mq 2 * (invSucc 1 + invSucc j))) (e2 := .mul (.const (mq 2))
        (.const (invSucc 1 + invSucc j))) fun v => by dbq
    · refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hl2)))
      exact RE.eqv [t'] (e1 := .mul (.const (mq 2)) (.var 0))
        (e2 := .add (.const 0) (.mul (.const (mq (n + 1))) (.mul (.const (mq 2 * invSucc n)) (.var 0)))) fun v => by dbq
  have hmono := dbn_iter_mono hlen hlead hreal hstrip hlb (n + 1) (R.le_refl _) hEE hre
    (R.mul_self_nonneg _) him
  have hsz := dbe_shift t j z
  have hsz' := dbe_shift t j z'
  rw [ht'def] at hsz hsz'
  refine ⟨κ * peval (dbIter l (n + 1) V) z, κ * peval (dbIter l (n + 1) V) z', ?_, ?_, ?_⟩
  · have hp := dbe_point (t := t) hl0 hl2 hV (hx z (Nat.le_add_right _ _)) (hcos (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _))) hsz
    exact R.le_trans hp (R.ofQ_le (Q.mul_le_mul_left' (invSucc_nonneg j) (jg_mq_nat_le (by omega))))
  · have hp := dbe_point (t := t) hl0 hl2 hV (hx z' (Nat.le_add_left _ _)) (hcos (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_add_right _ _))) hsz'
    exact R.le_trans hp (R.ofQ_le (Q.mul_le_mul_left' (invSucc_nonneg j) (jg_mq_nat_le (by omega))))
  · exact R.le_of_eqv_of_le (normSq_mul _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left' (normSq_nn κ) hmono)
      (R.eqv_symm (normSq_mul _ _)))

/-! ## de Bruijn's theorem -/

/-- **Monotonicity form**: `|H_t(x + iy')|² ≤ |H_t(x + iy)|²` whenever `y'² ≤ y²`. -/
def HMono (t : R) : Prop :=
  ∀ z z' : Cx, R.Eqv z'.re z.re → R.Le (z'.im * z'.im) (z.im * z.im) → R.Le (normSq (Hdb t z')) (normSq (Hdb t z))

/-- **de Bruijn (1950), `Λ ≤ ½`, monotonicity form**: for every `t ≥ ½`, `|H_t|²` is nondecreasing in `(Im z)²`
  on vertical lines. Unconditional; about `H_t` with `t ≥ ½` only. RH (`Λ ≤ 0`) is OPEN. -/
theorem dbn_mono {t : R} (ht : R.Le (R.ofQ (invSucc 1)) t) : HMono t := by
  intro z z' hre him
  generalize hA : 2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z)) + 2 * hdK (2 * (R.bound t + 1)) (cxM (cI * z')) + 2 = A
  generalize hB : R.bound (norm (Hdb t z)) + R.bound (norm (Hdb t z')) = B
  have hBz : R.Le (norm (Hdb t z)) (R.ofQ (mq B)) := by
    rw [← hB]; exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _) (R.ofQ_le (jg_mq_nat_le
      (Nat.le_add_right _ _))))
  have hBz' : R.Le (norm (Hdb t z')) (R.ofQ (mq B)) := by
    rw [← hB]; exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _) (R.ofQ_le (jg_mq_nat_le
      (Nat.le_add_left _ _))))
  refine R.le_of_le_add_small (c := 2 * A * (2 * B + A)) fun j => ?_
  obtain ⟨P, P', h1, h2, h3⟩ := dbe_approx ht hre him j
  rw [hA] at h1 h2
  have hη : Q.Le 0 (invSucc j * mq A) := Q.mul_nonneg (invSucc_nonneg j) (ofInt_nonneg A)
  have hf := dbe_final (R.ofQ_le hη) h1 h2 h3 hBz hBz'
  refine R.le_trans hf (R.add_le_add (R.le_refl _) ?_)
  have hηA : R.Le (R.ofQ (invSucc j * mq A)) (R.ofQ (mq A)) := by
    refine R.ofQ_le (Q.le_trans (Q.mul_le_mul (invSucc_nonneg j) (invSucc_le_one j) (ofInt_nonneg A) (Q.le_refl _)) (Q.le_of_eqv ?_))
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hη) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.add_le_add (R.le_refl _) hηA))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc j * mq A)) (.mul (.const (mq 2)) (.add (.mul (.const (mq 2)) (.const (mq B)))
      (.const (mq A))))) (e2 := .const (ofInt ((2 * A * (2 * B + A) : Nat) : Int) * invSucc j)) fun v => by dbq

/-- **Corollary**: for `t ≥ ½`, a zero `z` of `H_t` forces `H_t = 0` on the whole vertical segment
  `{Re z + iy' : y'² ≤ (Im z)²}`, in particular at `Re z`. (The zero form `Im z = 0` needs, in addition, that `H_t`
  does not vanish on a segment — an identity-theorem step that is not formalised here.) -/
theorem dbn_zero_seg {t : R} (ht : R.Le (R.ofQ (invSucc 1)) t) {z z' : Cx} (hz : Eqv (Hdb t z) (ofR (R.ofQ 0)))
    (hre : R.Eqv z'.re z.re) (him : R.Le (z'.im * z'.im) (z.im * z.im)) : Eqv (Hdb t z') (ofR (R.ofQ 0)) := by
  have h := dbn_mono ht z z' hre him
  exact eqv_zero_of_normSq (R.le_antisymm (R.le_trans h (R.le_of_eqv (R.eqv_trans (normSq_respectsL hz) dbp_nsq0)))
    (normSq_nn _))

end Cx

end TDLean.Constructive
