/-
  TDLean.Constructive.CxFTA -- **the fundamental theorem of algebra**: the estimates of the iteration.

  Kneser's lemma (`Cx.kneser`) applied to the Taylor shift `pshift p zᵢ` gives `zᵢ₊₁ = zᵢ + w`
  with `|p(zᵢ₊₁)|² ≤ q |p(zᵢ)|²` and `|w|²ⁿ ≤ |p(zᵢ)|²`; when `|p(zᵢ)|²` is already tiny (decided
  on a rational approximation) the point is kept. With `rⁿ ≥ q` and `s² ≥ r` (Bernoulli), the
  steps are `≤ 2M sⁱ`, so the points form a Cauchy sequence, and its limit is a root.

  This file: reflection of powers (`R.le_of_pw_le`), the rational constants `q ≤ rⁿ`, `r ≤ s²`
  (`Cx.fq_le_fr`, `Cx.fr_le_fs2`), the step bound `‖w‖ ≤ 2M sⁱ` (`Cx.step_bound`) and geometric
  sums (`Cx.gsum_le`, `Cx.pw_mul_lin_le`). The iteration and the root are `TDLean.Constructive.CxFTA2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **Reflection of powers**: `x ≥ 0`, `y > 0` and `x^{k+1} ≤ y^{k+1}` give `x ≤ y`. -/
theorem R.le_of_pw_le {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.PosBound y) (k : Nat)
    (h : R.Le (R.pw x (k + 1)) (R.pw y (k + 1))) : R.Le x y :=
  R.le_of_not_lt fun hlt =>
    match hlt.cotrans (R.ofQ 0) with
    | .inl h' => R.not_lt_of_le (R.le_trans hy.nonneg (R.le_refl _)) h'
    | .inr h0 =>
      have hxp : R.PosBound x := (R.Lt.toPos h0).toPosBound
      have hle : R.Le x y := by
        refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_log x hxp))) (R.le_trans (R.exp_pw_le k ?_)
          (R.le_of_eqv (R.exp_log y hy)))
        exact R.le_trans (R.le_of_eqv (R.pw_respects (R.exp_log x hxp) _)) (R.le_trans h
          (R.le_of_eqv (R.pw_respects (R.eqv_symm (R.exp_log y hy)) _)))
      R.not_lt_of_le hle hlt

namespace Cx

/-! ## The constants -/

/-- The contraction `q = 1 − ℓ/2`, `ℓ = 1/(E+1)`, `E = kEll n`. -/
abbrev fq (n : Nat) : Q := 1 + -(invSucc (kEll n) * invSucc 1)
/-- `x = 1/(4n(E+1)+1)`. -/
abbrev fx (n : Nat) : Q := invSucc (4 * (n * (kEll n + 1)) + 1)
/-- `r = 1 − 2x` with `rⁿ ≥ q`. -/
abbrev fr (n : Nat) : Q := 1 + -(fx n + fx n)
/-- `s = 1 − x` with `s² ≥ r`. -/
abbrev fs (n : Nat) : Q := 1 + -fx n

theorem fx_le (n : Nat) : Q.Le (fx n + fx n) 1 :=
  Q.le_trans (Q.add_le_add (invSucc_anti (Nat.le_add_left 1 _)) (invSucc_anti (Nat.le_add_left 1 _)))
    (by unfold Q.Le invSucc; decide)

theorem fx2_nonneg (n : Nat) : Q.Le 0 (fx n + fx n) :=
  Q.le_of_eqv_of_le (Q.zero_add_eqv 0) (Q.add_le_add (invSucc_nonneg _) (invSucc_nonneg _))

/-- **`q ≤ rⁿ`** (Bernoulli). -/
theorem fq_le_fr (n : Nat) : R.Le (R.ofQ (fq n)) (R.pw (R.ofQ (fr n)) n) := by
  have hb := R.bernoulli (R.ofQ_le (fx2_nonneg n)) (R.ofQ_le (fx_le n)) n
  have hA : Q.Eqv (mq n * (fx n + fx n)) ((invSucc (kEll n) * invSucc 1) * (mq (4 * (n * (kEll n + 1))) * fx n)) := by
    unfold fx Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  have hB : Q.Le (mq (4 * (n * (kEll n + 1))) * fx n) 1 := by
    unfold fx Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    generalize n * (kEll n + 1) = M; push_cast; omega
  have hQ : Q.Le (mq n * (fx n + fx n)) (invSucc (kEll n) * invSucc 1) :=
    Q.le_trans (Q.le_of_eqv hA) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Q.mul_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _)) hB) (qmul_one _))
  have hfr : R.Eqv (R.ofQ 1 + -R.ofQ (fx n + fx n)) (R.ofQ (fr n)) :=
    RE.eqv [] (e1 := .add (.const 1) (.neg (.const (fx n + fx n)))) (e2 := .const (fr n)) fun v => Q.eqv_refl _
  have hfq : R.Eqv (R.ofQ (fq n)) (R.ofQ 1 + -R.ofQ (invSucc (kEll n) * invSucc 1)) :=
    RE.eqv [] (e1 := .const (fq n)) (e2 := .add (.const 1) (.neg (.const (invSucc (kEll n) * invSucc 1)))) fun v => Q.eqv_refl _
  refine R.le_trans (R.le_of_eqv hfq) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hQ)))) (R.le_trans hb (R.le_of_eqv (R.pw_respects hfr n))))

/-- **`r ≤ s²`.** -/
theorem fr_le_fs2 (n : Nat) : R.Le (R.ofQ (fr n)) (R.ofQ (fs n) * R.ofQ (fs n)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (fr n))
    (e2 := .add (.mul (.const (fs n)) (.const (fs n))) (.neg (.mul (.const (fx n)) (.const (fx n))))) fun v => by
      simp only [RE.ev]; unfold fr fs; generalize fx n = x; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_self_nonneg (R.ofQ (fx n)) |> fun h =>
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .const 0) fun v => Q.eqv_refl _)) (R.le_trans h
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (fx n)) (.const (fx n))) (e2 := .mul (.const (fx n)) (.const (fx n)))
        fun v => Q.eqv_refl _)))))) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (fs n)) (.const (fs n))) (.neg (.const 0)))
    (e2 := .mul (.const (fs n)) (.const (fs n))) fun v => by qr2)

/-! ## The step bound -/

theorem qposB {q : Q} (hq : Q.Lt 0 q) : R.Le (R.ofQ (invSucc q.den)) (R.ofQ q) := by
  have h1 : (1 : Int) ≤ q.num := qpos_num hq
  refine R.ofQ_le ?_
  unfold Q.Le invSucc
  push_cast
  have hP : (1 : Int) * ((q.den : Int) + 1) ≤ q.num * ((q.den : Int) + 1) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  generalize q.num * ((q.den : Int) + 1) = P at hP ⊢
  omega

theorem fs_pos (n : Nat) : Q.Lt 0 (fs n) := by
  unfold fs fx; apply qpos_of_num
  generalize n * (kEll n + 1) = K
  simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem fr_pos {n : Nat} (hn : 1 ≤ n) : Q.Lt 0 (fr n) := by
  unfold fr fx; apply qpos_of_num
  have hk : 1 ≤ n * (kEll n + 1) := Nat.mul_pos hn (Nat.succ_pos _)
  generalize n * (kEll n + 1) = K at hk
  simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have hk' : (1 : Int) ≤ (K : Int) := Int.ofNat_le.2 hk
  generalize (K : Int) = k at hk' ⊢
  have e : (1 : Int) * ((4 * k + 1 + 1) * (4 * k + 1 + 1)) + -(1 * (4 * k + 1 + 1) + 1 * (4 * k + 1 + 1)) * 1 =
      (4 * k + 2) * (4 * k) := by iring
  rw [e]; exact Int.mul_pos (by omega) (by omega)

theorem fq_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fq n)) := by
  refine R.ofQ_le ?_
  unfold fq Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]
  generalize kEll n = E; push_cast; omega

theorem norm_sq_le_two (z : Cx) : R.Le (norm z * norm z) (R.ofQ (mq 2) * normSq z) := by
  change R.Le ((R.abs z.re + R.abs z.im) * (R.abs z.re + R.abs z.im)) (R.ofQ (mq 2) * (z.re * z.re + z.im * z.im))
  have hY := R.mul_self_nonneg (R.abs z.re + -R.abs z.im)
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.re, R.abs z.im]
    (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) hY)) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [R.abs z.re, R.abs z.im]
    (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
    (e2 := .mul (.const (mq 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by qrh2)
    (R.mul_respects (R.eqv_refl _) (R.add_respects (st_abs_sq _) (st_abs_sq _)))

def ofQ_qpw_pos {q : Q} (hq : Q.Lt 0 q) (M i : Nat) (hM : 1 ≤ M) :
    R.PosBound (R.ofQ (mq M) * R.pw (R.ofQ q) i) :=
  R.posBound_of_ge _ (R.le_trans (qposB (qpos_mul (qpos_of_num (Int.natCast_pos.2 hM)) (qpw_pos hq i)))
    (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _))))))

theorem M_le_pw {M : Nat} (hM : 1 ≤ M) {n : Nat} (hn : 1 ≤ n) : R.Le (R.ofQ (mq M)) (R.pw (R.ofQ (mq M)) n) := by
  have hM1 : R.Le (R.ofQ 1) (R.ofQ (mq M)) := R.ofQ_le (ofInt_le (Int.ofNat_le.2 hM))
  have := R.pw_mono_exp hM1 1 (n - 1)
  rw [Nat.add_sub_cancel' hn] at this
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (pw_one_eqv _))) this

theorem pw_swap (a : R) (n i : Nat) : R.Eqv (R.pw (R.pw a n) i) (R.pw (R.pw a i) n) :=
  R.eqv_trans (R.pw_pw _ n i) (R.eqv_trans (by rw [Nat.mul_comm]; exact R.eqv_refl _) (R.eqv_symm (R.pw_pw _ i n)))

/-- `|w|²ⁿ ≤ M qⁱ` gives `|w|² ≤ M rⁱ`. -/
theorem sb_normSq {w : Cx} {c0 : R} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hw : R.Le (R.pw (normSq w) n) c0) (hc : R.Le c0 (R.ofQ (mq M) * R.pw (R.ofQ (fq n)) i)) :
    R.Le (normSq w) (R.ofQ (mq M) * R.pw (R.ofQ (fr n)) i) := by
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq M)) := R.ofQ_le (ofInt_nonneg _)
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have a1 : R.Le (R.pw (R.ofQ (fq n)) i) (R.pw (R.pw (R.ofQ (fr n)) i) n) :=
    R.le_trans (R.pw_mono (fq_nonneg n) (fq_le_fr n) i) (R.le_of_eqv (pw_swap _ n i))
  have a2 : R.Le (R.ofQ (mq M) * R.pw (R.pw (R.ofQ (fr n)) i) n) (R.pw (R.ofQ (mq M) * R.pw (R.ofQ (fr n)) i) n) :=
    R.le_trans (R.mul_le_mul_nonneg (M_le_pw hM hn) (R.pw_nonneg (R.pw_nonneg hr0 i) n)) (R.le_of_eqv (R.eqv_symm (R.pw_mul _ _ n)))
  have h1 := R.le_trans hw (R.le_trans hc (R.le_trans (R.mul_le_mul_left' hM0 a1) a2))
  have h1' : R.Le (R.pw (normSq w) (n - 1 + 1)) (R.pw (R.ofQ (mq M) * R.pw (R.ofQ (fr n)) i) (n - 1 + 1)) := by
    rw [Nat.sub_add_cancel hn]; exact h1
  exact R.le_of_pw_le (normSq_nonneg w) (ofQ_qpw_pos (fr_pos hn) M i hM) (n - 1) h1'

theorem twoM_le {M : Nat} (hM : 1 ≤ M) : R.Le (R.ofQ (mq 2) * R.ofQ (mq M)) (R.ofQ (mq (2 * M)) * R.ofQ (mq (2 * M))) := by
  refine R.le_trans (R.le_of_eqv (mq_mul _ _)) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 ?_))) (R.le_of_eqv (R.eqv_symm (mq_mul _ _))))
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_refl _)

/-- `|w|² ≤ M rⁱ` gives `‖w‖ ≤ 2M sⁱ`. -/
theorem norm_le_of_fr {w : Cx} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (h2 : R.Le (normSq w) (R.ofQ (mq M) * R.pw (R.ofQ (fr n)) i)) :
    R.Le (norm w) (R.ofQ (mq (2 * M)) * R.pw (R.ofQ (fs n)) i) := by
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq M)) := R.ofQ_le (ofInt_nonneg _)
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (fs n)) := R.ofQ_le (Q.le_of_lt (fs_pos n))
  have a2 : R.Le (R.pw (R.ofQ (fr n)) i) (R.pw (R.ofQ (fs n)) i * R.pw (R.ofQ (fs n)) i) :=
    R.le_trans (R.pw_mono hr0 (fr_le_fs2 n) i) (R.le_of_eqv (R.pw_mul _ _ i))
  have hpp := R.mul_self_nonneg (R.pw (R.ofQ (fs n)) i)
  have h3 : R.Le (R.pw (norm w) 2) (R.pw (R.ofQ (mq (2 * M)) * R.pw (R.ofQ (fs n)) i) 2) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm w] (e1 := .mul (.mul (.const 1) (.var 0)) (.var 0))
      (e2 := .mul (.var 0) (.var 0)) fun v => by qringc)) (R.le_trans (norm_sq_le_two w) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans h2 (R.mul_le_mul_left' hM0 a2))) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq M), R.pw (R.ofQ (fs n)) i]
      (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 1))))
      (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring))
      (R.le_trans (R.mul_le_mul_nonneg (twoM_le hM) hpp) (R.le_of_eqv ?_))
    exact RE.eqv [R.pw (R.ofQ (fs n)) i]
      (e1 := .mul (.mul (.const (mq (2 * M))) (.const (mq (2 * M)))) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.mul (.const 1) (.mul (.const (mq (2 * M))) (.var 0))) (.mul (.const (mq (2 * M))) (.var 0)))
      fun v => by qringc
  exact R.le_of_pw_le (norm_nonneg w) (ofQ_qpw_pos (fs_pos n) (2 * M) i (by omega)) 1 h3

/-- **The step bound**: `|w|²ⁿ ≤ M qⁱ` gives `‖w‖ ≤ 2M sⁱ`. -/
theorem step_bound {w : Cx} {c0 : R} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hw : R.Le (R.pw (normSq w) n) c0) (hc : R.Le c0 (R.ofQ (mq M) * R.pw (R.ofQ (fq n)) i)) :
    R.Le (norm w) (R.ofQ (mq (2 * M)) * R.pw (R.ofQ (fs n)) i) :=
  norm_le_of_fr hn hM (sb_normSq hn hM hw hc)

/-! ## Geometric sums -/

/-- `g_i = Σ_{l < i} sˡ`. -/
def gsum (s : R) : Nat → R
  | 0 => R.ofQ 0
  | i + 1 => gsum s i + R.pw s i

theorem gsum_nonneg {s : R} (hs : R.Le (R.ofQ 0) s) : ∀ i, R.Le (R.ofQ 0) (gsum s i)
  | 0 => R.le_refl _
  | i + 1 => R.add_nn (gsum_nonneg hs i) (R.pw_nonneg hs i)

/-- `g_i · (1 − s) = 1 − sⁱ`. -/
theorem gsum_eq (s : R) : ∀ i, R.Eqv (gsum s i * (R.ofQ 1 + -s)) (R.ofQ 1 + -R.pw s i)
  | 0 => RE.eqv [s] (e1 := .mul (.const 0) (.add (.const 1) (.neg (.var 0)))) (e2 := .add (.const 1) (.neg (.const 1)))
      fun v => by qringc
  | i + 1 => by
    refine R.eqv_trans (R.add_mul _ _ _) (R.eqv_trans (R.add_respects (gsum_eq s i) (R.eqv_refl _)) ?_)
    show R.Eqv _ (R.ofQ 1 + -(R.pw s i * s))
    exact RE.eqv [R.pw s i, s] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.mul (.var 0) (.add (.const 1) (.neg (.var 1)))))
      (e2 := .add (.const 1) (.neg (.mul (.var 0) (.var 1)))) fun v => by qringc

/-- **`g_i ≤ 1/x`** for `s = 1 − x`, `0 ≤ s`. -/
theorem gsum_le {x : Q} {N : Nat} (hx : Q.Eqv (x * mq N) 1) (hs : R.Le (R.ofQ 0) (R.ofQ 1 + -R.ofQ x)) (i : Nat) :
    R.Le (gsum (R.ofQ 1 + -R.ofQ x) i) (R.ofQ (mq N)) := by
  have e := gsum_eq (R.ofQ 1 + -R.ofQ x) i
  have h1 : R.Le (gsum (R.ofQ 1 + -R.ofQ x) i * R.ofQ x) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (RE.eqv [] (e1 := .const x)
      (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.const x))))) fun v => by qr2))) (R.le_trans (R.le_of_eqv e) ?_)
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.pw_nonneg hs i))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2))
  refine R.le_trans (R.le_of_eqv (RE.eqv [gsum (R.ofQ 1 + -R.ofQ x) i] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const x)) (.const (mq N))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; exact Q.eqv_trans (Q.eqv_symm (qmul_one a)) (Q.eqv_trans
        (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm hx)) (Q.eqv_symm (Q.mul_assoc _ _ _)))))
    (R.le_trans (R.mul_le_mul_nonneg h1 (R.ofQ_le (ofInt_nonneg N))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 1) (.const (mq N))) (e2 := .const (mq N)) fun v => by qrh2)))

/-- **`sⁱ (1 + i x) ≤ 1`** for `s = 1 − x`, `0 ≤ x ≤ 1`. -/
theorem pw_mul_lin_le {x : R} (hx0 : R.Le (R.ofQ 0) x) (hx1 : R.Le x (R.ofQ 1)) :
    ∀ i, R.Le (R.pw (R.ofQ 1 + -x) i * (R.ofQ 1 + R.ofQ (mq i) * x)) (R.ofQ 1)
  | 0 => R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const 1) (.add (.const 1) (.mul (.const (mq 0)) (.var 0))))
      (e2 := .const 1) fun v => by qrh2)
  | i + 1 => by
    have ih := pw_mul_lin_le hx0 hx1 i
    have hs0 := R.sub_nonneg hx1
    have hp := R.pw_nonneg hs0 i
    -- `(1−x)(1 + (i+1)x) ≤ 1 + i x`
    have k1 : R.Le ((R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (mq (i + 1)) * x)) (R.ofQ 1 + R.ofQ (mq i) * x) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.mul (.const (mq (i + 1))) (.var 0))))
        (e2 := .add (.add (.const 1) (.mul (.const (mq i)) (.var 0))) (.neg (.mul (.const (mq (i + 1))) (.mul (.var 0) (.var 0)))))
        fun v => by qrh2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
          (R.mul_self_nonneg x)))) (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.ofQ (mq i) * x] (e1 := .add (.var 0) (.neg (.const 0)))
            (e2 := .var 0) fun v => by qringc)))
    show R.Le (R.pw (R.ofQ 1 + -x) i * (R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (mq (i + 1)) * x)) (R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _)) (R.le_trans (R.mul_le_mul_left' hp k1) ih)

end Cx

end TDLean.Constructive
