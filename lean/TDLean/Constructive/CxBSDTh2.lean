/-
  TDLean.Constructive.CxBSDTh2 -- **BSD-5: sums over `ℤ`** (theta transformation of the CM form of
  `y² = x³ − x`, step 2).

  UNCONDITIONAL, generic. A two-sided sum `Σ_{n∈ℤ} g(n)` is the dominated series of the pairs
  `g(m) + g(−m−1)` (`Cx.bzs`), under the translation-invariant domination
  `‖g n‖ ≤ K (zi n + 1)^{−1−δ}` with `zi m = zi (−m−1) = m` (`Cx.BZD`):
  * **`Cx.bzs_shift`**: `Σ_n g(n + c) = Σ_n g(n)` for every `c ∈ ℤ` (only `g` needs a domination:
    the partial sums differ by `2|c|` boundary terms);
  * `Cx.bzs_refl`: `Σ_n g(−n−1) = Σ_n g(n)`; `Cx.bzs_parity`: `Σ_n g(n) = Σ_n g(2n) + Σ_n g(2n+1)`;
  * `Cx.bzs_odd`: `Σ_n g(n) = 0` for odd `g`; `Cx.bzs_even1`, `Cx.bzs_even0`: the one-sided forms of
    `g(−n−1) = g(n)` and `g(−n) = g(n)`;
  * **`Cx.bzs_fubini`**: `Σ_a Σ_b t(a,b) = Σ_b Σ_a t(a,b)` under a product domination.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The folded index: `zi m = zi (−m−1) = m`. -/
def zi : Int → Nat
  | Int.ofNat m => m
  | Int.negSucc m => m

/-- The paired terms `g(m) + g(−m−1)`. -/
abbrev bzt (g : Int → Cx) (m : Nat) : Cx := g ((m : Int)) + g (Int.negSucc m)

/-- Two-sided domination `‖g n‖ ≤ K (zi n + 1)^{−1−δ}`. -/
abbrev BZD (g : Int → Cx) (K j : Nat) : Prop := ∀ n, R.Le (norm (g n)) (R.ofQ (mq K) * bRp j (zi n))

theorem zd_bzt {g : Int → Cx} {K j : Nat} (h : BZD g K j) : DBound (bzt g) (K + K) j :=
  DBound_add (fun m => h ((m : Int))) (fun m => h (Int.negSucc m))

/-- **`Σ_{n∈ℤ} g(n)`**. -/
def bzs (g : Int → Cx) {K j : Nat} (h : BZD g K j) : Cx := dLim (bzt g) (zd_bzt h)

theorem geq (g : Int → Cx) {a b : Int} (h : a = b) : Eqv (g a) (g b) := by rw [h]; exact eqv_refl _

theorem dbound_of_eqv {f g : Nat → Cx} {K j : Nat} (h : DBound f K j) (e : ∀ n, Eqv (g n) (f n)) :
    DBound g K j := fun n => R.le_of_eqv_of_le (norm_respects (e n)) (h n)

theorem zd_of_eqv {f g : Int → Cx} {K j : Nat} (h : BZD f K j) (e : ∀ n, Eqv (g n) (f n)) :
    BZD g K j := fun n => R.le_of_eqv_of_le (norm_respects (e n)) (h n)

theorem bzs_congr {g g' : Int → Cx} {K j K' j' : Nat} (h : BZD g K j) (h' : BZD g' K' j')
    (e : ∀ n, Eqv (g n) (g' n)) : Eqv (bzs g h) (bzs g' h') :=
  dLim_congr _ _ fun m => add_respects (e _) (e _)

/-! ## Translation -/

theorem bz1_alg (D a b c e : Cx) : Eqv ((D + (a + -b)) + (c + b)) ((D + (a + e)) + (c + -e)) :=
  CE.eqv [D, a, b, c, e] (e1 := .add (.add (.var 0) (.add (.var 1) (.neg (.var 2)))) (.add (.var 3) (.var 2)))
    (e2 := .add (.add (.var 0) (.add (.var 1) (.var 4))) (.add (.var 3) (.neg (.var 4))))
    (fun v => by cering) (fun v => by cering)

theorem bz0_alg (a b c : Cx) : Eqv (c + a) ((a + b) + (c + -b)) :=
  CE.eqv [a, b, c] (e1 := .add (.var 2) (.var 0))
    (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 1))))
    (fun v => by cering) (fun v => by cering)

/-- The finite shift by one. -/
theorem bz_fin1 (g : Int → Cx) : ∀ M, Eqv (dsum (bzt (fun n => g (n + 1))) M)
    (dsum (bzt g) M + (g ((M : Int) + 1) + -g (Int.negSucc M)))
  | 0 => by
    show Eqv (g (((0 : Nat) : Int) + 1) + g (Int.negSucc 0 + 1)) _
    exact eqv_trans (add_respects (eqv_refl _) (geq g (by omega))) (bz0_alg _ _ _)
  | M + 1 => by
    show Eqv (dsum (bzt (fun n => g (n + 1))) M + (g (((M + 1 : Nat) : Int) + 1) + g (Int.negSucc (M + 1) + 1))) _
    refine eqv_trans (add_respects (bz_fin1 g M) (add_respects (eqv_refl _)
      (geq g (show Int.negSucc (M + 1) + 1 = Int.negSucc M by omega)))) ?_
    refine eqv_trans (bz1_alg _ _ _ _ (g (Int.negSucc (M + 1)))) ?_
    exact add_respects (add_respects (eqv_refl _) (add_respects (geq g (by omega)) (eqv_refl _))) (eqv_refl _)

/-- The boundary terms of a shift by `c`. -/
abbrev bzB (g : Int → Cx) (M c : Nat) : Cx :=
  esum (fun i => g ((M : Int) + 1 + (i : Int)) + -g (Int.negSucc M + (i : Int))) c

theorem bzc_alg (D B x : Cx) : Eqv ((D + B) + x) (D + (B + x)) :=
  CE.eqv [D, B, x] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- The finite shift by `c`. -/
theorem bz_finc (g : Int → Cx) (M : Nat) : ∀ c : Nat,
    Eqv (dsum (bzt (fun n => g (n + (c : Int)))) M) (dsum (bzt g) M + bzB g M c)
  | 0 => eqv_trans (dsum_respects (fun m => add_respects (geq g (by omega)) (geq g (by omega))) M)
      (add_zero' _)
  | c + 1 => by
    have e1 : Eqv (dsum (bzt (fun n => g (n + ((c + 1 : Nat) : Int)))) M)
        (dsum (bzt (fun n => (fun n => g (n + (c : Int))) (n + 1))) M) :=
      dsum_respects (fun m => add_respects (geq g (by omega)) (geq g (by omega))) M
    refine eqv_trans e1 (eqv_trans (bz_fin1 (fun n => g (n + (c : Int))) M) ?_)
    exact eqv_trans (add_respects (bz_finc g M c) (eqv_refl _)) (bzc_alg _ _ _)

/-- A finite sum of `n` terms bounded by `B`. -/
theorem bth_esum_le {f : Nat → Cx} {B : R} : ∀ n, (∀ i, i < n → R.Le (norm (f i)) B) →
    R.Le (norm (esum f n)) (R.ofQ (mq n) * B)
  | 0, _ => R.le_trans norm_zero_le' (R.le_of_eqv (RE.eqv [B] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc))
  | n + 1, h => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (bth_esum_le n fun i hi => h i (by omega))
      (h n (by omega))) (R.le_of_eqv (RE.eqv [B] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring)))

theorem bRp_mono (j : Nat) {n m : Nat} (h : n ≤ m) : R.Le (bRp j m) (bRp j n) :=
  R.rpow_mono_n (rpowj_nonneg' j) h

theorem bRp_le (j n : Nat) : R.Le (bRp j n) (R.rpowNeg (R.ofQ (invSucc j)) n) := by
  have hσ : R.Le (R.ofQ (invSucc j)) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.const 0) (.const (invSucc j)))
      fun v => by qr2) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))
  unfold bRp R.rpowNeg
  exact R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg hσ (R.lnat_nonneg n)))

/-- The boundary is small: `‖B‖ ≤ c (2K) (M+1−c)^{−1−δ}` for `c ≤ M`. -/
theorem bzB_le {g : Int → Cx} {K j : Nat} (h : BZD g K j) {M c : Nat} (hc : c ≤ M) :
    R.Le (norm (bzB g M c)) (R.ofQ (mq c) * (R.ofQ (mq (K + K)) * bRp j (M + 1 - c))) := by
  refine bth_esum_le c fun i hi => ?_
  have z1 : zi ((M : Int) + 1 + (i : Int)) = M + 1 + i := by
    rw [show (M : Int) + 1 + (i : Int) = ((M + 1 + i : Nat) : Int) by omega]; rfl
  have z2 : zi (Int.negSucc M + (i : Int)) = M - i := by
    rw [show Int.negSucc M + (i : Int) = Int.negSucc (M - i) by omega]; rfl
  have b1 := h ((M : Int) + 1 + (i : Int))
  have b2 := h (Int.negSucc M + (i : Int))
  rw [z1] at b1; rw [z2] at b2
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans b1
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (bRp_mono j (show M + 1 - c ≤ M + 1 + i by omega))))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans b2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (bRp_mono j (show M + 1 - c ≤ M - i by omega)))))) (R.le_of_eqv ?_))
  exact RE.eqv [bRp j (M + 1 - c)] (e1 := .add (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K)) (.var 0)))
    (e2 := .mul (.const (mq (K + K))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring

theorem bth_q3 (k : Nat) :
    Q.Le (invSucc (2 * k + 1) + invSucc (2 * k + 1) + invSucc (2 * k + 1)) (invSucc k + invSucc k) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have h1 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have h2 := Int.mul_nonneg h1 h1
  have h3 := Int.mul_nonneg h2 h1
  have h4 := Int.mul_nonneg h3 h1
  iring_nf at h2 h3 h4 ⊢; omega

theorem bzsh_alg (A X B : Cx) : Eqv (A + B + -X) ((A + -X) + B) :=
  CE.eqv [A, X, B] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering)

/-- **Translation by `c ∈ ℕ`**: `Σ_n g(n + c) = Σ_n g(n)`. -/
theorem bzs_shiftN {g : Int → Cx} {K j : Nat} (h : BZD g K j) (c : Nat) {K' j' : Nat}
    (h' : BZD (fun n => g (n + (c : Int))) K' j') : Eqv (bzs _ h') (bzs g h) := by
  refine dLim_eqv_of' (zd_bzt h') fun k => ?_
  refine ⟨dμ (K' + K') j' k + dμ (K + K) j (2 * k + 1) + dμ (c * (K + K)) j (2 * k + 1) + c, by omega, ?_⟩
  generalize hN : dμ (K' + K') j' k + dμ (K + K) j (2 * k + 1) + dμ (c * (K + K)) j (2 * k + 1) + c = N
  have e1 := dLim_spec (zd_bzt h) (2 * k + 1) N (by omega)
  have hb := R.le_trans (bzB_le h (M := N) (c := c) (by omega)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (bRp_le j (N + 1 - c))))
  have hr := R.rpow_nonneg (R.ofQ (invSucc j)) (N + 1 - c)
  have d := derr (K := c * (K + K)) (j := j) (k := 2 * k + 1) (N := N + 1 - c) (by omega)
  have hb2 : R.Le (norm (bzB g N c)) (R.ofQ (invSucc (2 * k + 1))) := by
    refine R.le_trans hb (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le
      (show Q.Le (mq (c * (K + K))) (mq (c * (K + K) * (j + 1))) from ofInt_le (Int.ofNat_le.2
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))))) hr) d))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) (N + 1 - c)]
      (e1 := .mul (.const (mq c)) (.mul (.const (mq (K + K))) (.var 0)))
      (e2 := .mul (.const (mq (c * (K + K)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  unfold bzs
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (bz_finc g N c) (eqv_refl _))
    (bzsh_alg _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add e1 hb2) ?_))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1) + invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1))))
    (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1) + invSucc (2 * k + 1)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]) (R.ofQ_le (bth_q3 k))

/-! ## Reflection and integer translation -/

theorem zi_refl (n : Int) : zi (-n - 1) = zi n := by
  cases n with
  | ofNat m =>
    show zi (-((m : Nat) : Int) - 1) = m
    rw [show -((m : Nat) : Int) - 1 = Int.negSucc m by omega]; rfl
  | negSucc m =>
    show zi (-(Int.negSucc m) - 1) = m
    rw [show -(Int.negSucc m) - 1 = ((m : Nat) : Int) by omega]; rfl

theorem zd_refl {g : Int → Cx} {K j : Nat} (h : BZD g K j) : BZD (fun n => g (-n - 1)) K j := fun n => by
  have b := h (-n - 1); rw [zi_refl] at b; exact b

theorem bzs_refl {g : Int → Cx} {K j K' j' : Nat} (h : BZD g K j) (h' : BZD (fun n => g (-n - 1)) K' j') :
    Eqv (bzs _ h') (bzs g h) :=
  dLim_congr _ _ fun m => eqv_trans (add_respects (geq g (by omega)) (geq g (by omega))) (add_comm' _ _)

/-- **Translation by `c ∈ ℤ`**: `Σ_n g(n + c) = Σ_n g(n)`. -/
theorem bzs_shift {g : Int → Cx} {K j : Nat} (h : BZD g K j) (c : Int) {K' j' : Nat}
    (h' : BZD (fun n => g (n + c)) K' j') : Eqv (bzs _ h') (bzs g h) := by
  cases c with
  | ofNat e =>
    have h'' : BZD (fun n => g (n + ((e : Nat) : Int))) K' j' := h'
    exact bzs_shiftN h e h''
  | negSucc e =>
    have hr : BZD (fun n => g (-n - 1)) K j := zd_refl h
    have h1 : BZD (fun n => g (-n - 1 + Int.negSucc e)) K' j' := zd_refl (g := fun n => g (n + Int.negSucc e)) h'
    have hr' : BZD (fun n => g (-(n + ((e + 1 : Nat) : Int)) - 1)) K' j' :=
      zd_of_eqv h1 fun n => geq g (by omega)
    have s1 : Eqv (bzs _ h1) (bzs _ h') := bzs_refl (g := fun n => g (n + Int.negSucc e)) h' h1
    have s2 : Eqv (bzs _ h1) (bzs _ hr') := bzs_congr h1 hr' fun n => geq g (by omega)
    have s3 : Eqv (bzs _ hr') (bzs _ hr) := bzs_shiftN (g := fun n => g (-n - 1)) hr (e + 1) hr'
    have s4 : Eqv (bzs _ hr) (bzs g h) := bzs_refl h hr
    exact eqv_trans (eqv_symm s1) (eqv_trans s2 (eqv_trans s3 s4))


/-! ## Parity, odd and even sums -/

theorem bzpar_alg (a b c d : Cx) : Eqv ((a + d) + (c + b)) ((a + b) + (c + d)) :=
  CE.eqv [a, b, c, d] (e1 := .add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1)))
    (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **Splitting by parity**: `Σ_n g(n) = Σ_n g(2n) + Σ_n g(2n+1)`. -/
theorem bzs_parity {g : Int → Cx} {K j K1 j1 K2 j2 : Nat} (h : BZD g K j)
    (hE : BZD (fun n => g (2 * n)) K1 j1) (hO : BZD (fun n => g (2 * n + 1)) K2 j2) :
    Eqv (bzs g h) (bzs _ hE + bzs _ hO) := by
  have r := dLim_regroup (zd_bzt h) 1
  have hD := DBound_add (dbound_res (zd_bzt h) 1 0) (dbound_res (zd_bzt h) 1 1)
  have tE : ∀ k, Eqv (bzt (fun n => g (2 * n)) k + bzt (fun n => g (2 * n + 1)) k)
      (bzt g ((1 + 1) * k + 0) + bzt g ((1 + 1) * k + 1)) := fun k => by
    refine eqv_trans ?_ (bzpar_alg (g (((1 + 1) * k + 0 : Nat) : Int)) (g (Int.negSucc ((1 + 1) * k + 0)))
      (g (((1 + 1) * k + 1 : Nat) : Int)) (g (Int.negSucc ((1 + 1) * k + 1))))
    exact add_respects (add_respects (geq g (by omega)) (geq g (by omega)))
      (add_respects (geq g (by omega)) (geq g (by omega)))
  have hS := dbound_of_eqv hD tE
  have a1 := dLim_add (zd_bzt hE) (zd_bzt hO) hS
  have a2 := dLim_add (dbound_res (zd_bzt h) 1 0) (dbound_res (zd_bzt h) 1 1) hD
  have c := dLim_congr hS hD tE
  unfold bzs
  refine eqv_trans r (eqv_trans ?_ (eqv_trans (eqv_symm a2) (eqv_trans (eqv_symm c) a1)))
  exact add_respects (zero_add' _) (eqv_refl _)

theorem bz_zero_of_neg {z : Cx} (h : Eqv z (-z)) : Eqv z (ofR (R.ofQ 0)) := by
  refine eqv_trans (CE.eqv [z] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) h)) ?_)
  exact CE.eqv [z] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

theorem bzodd_alg (z a b : Cx) : Eqv ((z + -a) + (a + -b)) (z + -b) :=
  CE.eqv [z, a, b] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 2))) (fun v => by cering) (fun v => by cering)

theorem bzs_odd_fin {g : Int → Cx} (hodd : ∀ n, Eqv (g (-n)) (-g n)) : ∀ M,
    Eqv (dsum (bzt g) M) (g ((0 : Nat) : Int) + -g ((M + 1 : Nat) : Int))
  | 0 => add_respects (eqv_refl _) (eqv_trans (geq g (by omega)) (hodd ((0 + 1 : Nat) : Int)))
  | M + 1 => eqv_trans (add_respects (bzs_odd_fin hodd M) (add_respects (eqv_refl _)
      (eqv_trans (geq g (by omega)) (hodd ((M + 1 + 1 : Nat) : Int))))) (bzodd_alg _ _ _)

/-- **Odd sums vanish**: `g(−n) = −g(n)` gives `Σ_n g(n) = 0`. -/
theorem bzs_odd {g : Int → Cx} {K j : Nat} (h : BZD g K j) (hodd : ∀ n, Eqv (g (-n)) (-g n)) :
    Eqv (bzs g h) (ofR (R.ofQ 0)) := by
  have g0 : Eqv (g ((0 : Nat) : Int)) (ofR (R.ofQ 0)) :=
    bz_zero_of_neg (eqv_trans (geq g (by omega)) (hodd ((0 : Nat) : Int)))
  refine dLim_eqv_of' (zd_bzt h) fun k => ⟨dμ (K + K) j k + dμ K j k, by omega, ?_⟩
  generalize hN : dμ (K + K) j k + dμ K j k = N
  have b := R.le_trans (h ((N + 1 : Nat) : Int)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (bRp_le j (N + 1)))
  have d := derr (K := K) (j := j) (k := k) (N := N + 1) (by omega)
  have hr := R.rpow_nonneg (R.ofQ (invSucc j)) (N + 1)
  have e : Eqv (dsum (bzt g) N + -ofR (R.ofQ 0)) (-g ((N + 1 : Nat) : Int)) := by
    refine eqv_trans (add_respects (eqv_trans (bzs_odd_fin hodd N) (add_respects g0 (eqv_refl _))) (eqv_refl _)) ?_
    exact CE.eqv [g ((N + 1 : Nat) : Int)] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans b (R.le_trans
    (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq K) (mq (K * (j + 1))) from ofInt_le (Int.ofNat_le.2
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))))) hr) (R.le_trans d (R.ofQ_le ?_)))))
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have h1 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have h2 := Int.mul_nonneg h1 h1
  iring_nf at h2 ⊢; omega

theorem bztwo_alg (a : Cx) : Eqv (a + a) (ofR (R.ofQ 2) * a) :=
  CE.eqv [a] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **`g(−n−1) = g(n)`**: `Σ_{n∈ℤ} g(n) = 2 Σ_{m≥0} g(m)`. -/
theorem bzs_even1 {g : Int → Cx} {K j : Nat} (h : BZD g K j)
    (he : ∀ m : Nat, Eqv (g (Int.negSucc m)) (g (m : Int))) :
    Eqv (bzs g h) (ofR (R.ofQ 2) * dLim (fun m : Nat => g (m : Int)) (fun m => h (m : Int))) :=
  eqv_trans (dLim_congr _ (DBound_cmul (ofR (R.ofQ 2)) (fun m => h (m : Int)))
    fun m => eqv_trans (add_respects (eqv_refl _) (he m)) (bztwo_alg _)) (dLim_cmul _ _ _)

theorem bzeven0_alg (g0 X : Cx) : Eqv ((g0 + X) + X) (g0 + ofR (R.ofQ 2) * X) :=
  CE.eqv [g0, X] (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.mul (.const 2) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **`g(−n) = g(n)`**: `Σ_{n∈ℤ} g(n) = g(0) + 2 Σ_{m≥0} g(m+1)`. -/
theorem bzs_even0 {g : Int → Cx} {K j K1 j1 : Nat} (h : BZD g K j)
    (he : ∀ m : Nat, Eqv (g (Int.negSucc m)) (g ((m + 1 : Nat) : Int)))
    (h1 : DBound (fun m : Nat => g ((m + 1 : Nat) : Int)) K1 j1) :
    Eqv (bzs g h) (g ((0 : Nat) : Int) + ofR (R.ofQ 2) * dLim _ h1) := by
  have hp : DBound (fun m : Nat => g (m : Int)) K j := fun m => h (m : Int)
  have t : ∀ m, Eqv (bzt g m) (g (m : Int) + g ((m + 1 : Nat) : Int)) := fun m => add_respects (eqv_refl _) (he m)
  have hs := dbound_of_eqv (zd_bzt h) fun m => eqv_symm (t m)
  have a := dLim_add hp h1 hs
  have s := dLim_succ hp h1
  unfold bzs
  exact eqv_trans (dLim_congr _ hs t) (eqv_trans a (eqv_trans (add_respects s (eqv_refl _)) (bzeven0_alg _ _)))

/-! ## Linearity -/

theorem bzadd4_alg (a b c d : Cx) : Eqv ((a + b) + (c + d)) ((a + c) + (b + d)) :=
  CE.eqv [a, b, c, d] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem bzs_add {f g : Int → Cx} {K j K' j' K'' j'' : Nat} (hf : BZD f K j) (hg : BZD g K' j')
    (hfg : BZD (fun n => f n + g n) K'' j'') : Eqv (bzs _ hfg) (bzs f hf + bzs g hg) := by
  have t : ∀ m, Eqv (bzt (fun n => f n + g n) m) (bzt f m + bzt g m) := fun m => bzadd4_alg _ _ _ _
  exact eqv_trans (dLim_congr _ (dbound_of_eqv (zd_bzt hfg) fun m => eqv_symm (t m)) t)
    (dLim_add (zd_bzt hf) (zd_bzt hg) _)

theorem bzcmul2_alg (c a b : Cx) : Eqv (c * a + c * b) (c * (a + b)) :=
  CE.eqv [c, a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem bzs_cmul (c : Cx) {f : Int → Cx} {K j K' j' : Nat} (hf : BZD f K j)
    (hcf : BZD (fun n => c * f n) K' j') : Eqv (bzs _ hcf) (c * bzs f hf) :=
  eqv_trans (dLim_congr _ (DBound_cmul c (zd_bzt hf)) fun m => bzcmul2_alg _ _ _) (dLim_cmul _ _ _)

theorem bzneg2_alg (a b : Cx) : Eqv (-a + -b) (-(a + b)) :=
  CE.eqv [a, b] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem bzs_neg {f : Int → Cx} {K j K' j' : Nat} (hf : BZD f K j)
    (hnf : BZD (fun n => -f n) K' j') : Eqv (bzs _ hnf) (-bzs f hf) :=
  eqv_trans (dLim_congr _ (DBound_neg (zd_bzt hf)) fun m => bzneg2_alg _ _) (dLim_neg _ _)

/-! ## Fubini over `ℤ²` -/

theorem bzdom4_alg (X : R) (KA : Nat) (r s : R) (KB : Nat)
    (hX : R.Eqv X ((R.ofQ (mq KA) * r) * (R.ofQ (mq KB) * s))) :
    R.Eqv (X + X + (X + X)) ((R.ofQ (mq (4 * KA)) * r) * (R.ofQ (mq KB) * s)) := by
  refine R.eqv_trans (R.add_respects (R.add_respects hX hX) (R.add_respects hX hX)) ?_
  exact RE.eqv [r, s] (e1 := .add (.add (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
      (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1))))
      (.add (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
      (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))))
    (e2 := .mul (.mul (.const (mq (4 * KA))) (.var 0)) (.mul (.const (mq KB)) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **Fubini over `ℤ²`**: `Σ_a Σ_b t(a,b) = Σ_b Σ_a t(a,b)` under a product domination. -/
theorem bzs_fubini {t : Int → Int → Cx} {KA jA KB jB Kr Kc K1 j1 K2 j2 : Nat}
    (ht : ∀ a b, R.Le (norm (t a b)) ((R.ofQ (mq KA) * bRp jA (zi a)) * (R.ofQ (mq KB) * bRp jB (zi b))))
    (hrow : ∀ a, BZD (t a) Kr jB) (hcol : ∀ b, BZD (fun a => t a b) Kc jA)
    (hR : BZD (fun a => bzs (t a) (hrow a)) K1 j1) (hC : BZD (fun b => bzs (fun a => t a b) (hcol b)) K2 j2) :
    Eqv (bzs _ hR) (bzs _ hC) := by
  let T : Nat → Nat → Cx := fun m m' => bzt (t (m : Int)) m' + bzt (t (Int.negSucc m)) m'
  have hT : ∀ m m', R.Le (norm (T m m'))
      ((R.ofQ (mq (4 * KA)) * bRp jA m) * (R.ofQ (mq KB) * bRp jB m')) := fun m m' =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add (ht _ _) (ht _ _))) (R.le_trans (norm_add_le _ _) (R.add_le_add (ht _ _) (ht _ _))))
      (R.le_of_eqv (bzdom4_alg _ KA _ _ KB (R.eqv_refl _))))
  have hrowT : ∀ m, DBound (T m) (Kr + Kr + (Kr + Kr)) jB := fun m =>
    DBound_add (zd_bzt (hrow (m : Int))) (zd_bzt (hrow (Int.negSucc m)))
  have tc : ∀ m' m, Eqv (T m m') (bzt (fun a => t a (m' : Int)) m + bzt (fun a => t a (Int.negSucc m')) m) :=
    fun m' m => bzadd4_alg _ _ _ _
  have hcolT : ∀ m', DBound (fun m => T m m') (Kc + Kc + (Kc + Kc)) jA := fun m' =>
    dbound_of_eqv (DBound_add (zd_bzt (hcol (m' : Int))) (zd_bzt (hcol (Int.negSucc m')))) (tc m')
  have rs : ∀ m, Eqv (dLim (T m) (hrowT m)) (bzt (fun a => bzs (t a) (hrow a)) m) := fun m =>
    dLim_add (zd_bzt (hrow (m : Int))) (zd_bzt (hrow (Int.negSucc m))) (hrowT m)
  have cs : ∀ m', Eqv (dLim (fun m => T m m') (hcolT m')) (bzt (fun b => bzs (fun a => t a b) (hcol b)) m') :=
    fun m' => eqv_trans (dLim_congr _ (DBound_add (zd_bzt (hcol (m' : Int))) (zd_bzt (hcol (Int.negSucc m'))))
      (tc m')) (dLim_add (zd_bzt (hcol (m' : Int))) (zd_bzt (hcol (Int.negSucc m'))) _)
  have hR' := dbound_of_eqv (zd_bzt hR) rs
  have hC' := dbound_of_eqv (zd_bzt hC) cs
  have F := fubiniD hT hrowT hcolT hR' hC'
  unfold bzs
  exact eqv_trans (dLim_congr _ hR' fun m => eqv_symm (rs m)) (eqv_trans F (dLim_congr hC' _ cs))

end Cx

end TDLean.Constructive
