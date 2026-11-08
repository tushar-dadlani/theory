/-
  TDLean.PureReal.CFTA308 -- **H168: the estimates of the iteration in the fundamental theorem of algebra, with no
  axioms at all** (the parts of `TDLean.Constructive.CxFTA` the height-308 chain uses): reflection of powers
  (`R.le_of_pw_le`), Bernoulli's inequality `1 − n y ≤ (1 − y)ⁿ` for `0 ≤ y ≤ 1` (`R.bernoulli`), the rational
  constants `q ≤ rⁿ`, `r ≤ s²` of Kneser's iteration (`C.fq_le_fr`, `C.fr_le_fs2`, from identities proved by `pring`
  over free variables instead of `Int` `omega`/`ring`), the step bound `‖w‖ ≤ 2M sⁱ` (`C.step_bound`) and geometric
  sums (`C.gsum_le`, `C.pw_mul_lin_le`). Positive rationals are bounded below by `1/(|den| + 1)` (`C.qposB`, with
  `Q.den : Z`).

  Guards: `TDLean/Audit/PureRealWave208.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPolyBd308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- **Reflection of powers**: `x ≥ 0`, `y > 0` and `x^{k+1} ≤ y^{k+1}` give `x ≤ y`. -/
theorem R.le_of_pw_le {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.PosBound y) (k : Nat)
    (h : R.Le (R.pw x (k + 1)) (R.pw y (k + 1))) : R.Le x y :=
  R.le_of_not_lt fun hlt =>
    match hlt.cotrans (R.ofQ 0) with
    | .inl h' => R.not_lt_of_le hy.nonneg h'
    | .inr h0 =>
      have hxp : R.PosBound x := (R.Lt.toPos h0).toPosBound
      have hle : R.Le x y := by
        refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_log x hxp))) (R.le_trans (R.exp_pw_leK k ?_)
          (R.le_of_eqv (R.exp_log y hy)))
        exact R.le_trans (R.le_of_eqv (R.pw_respects (R.exp_log x hxp) _)) (R.le_trans h
          (R.le_of_eqv (R.pw_respects (R.eqv_symm (R.exp_log y hy)) _)))
      R.not_lt_of_le hle hlt

theorem fta_bern_re (y : Q) (k : Nat) :
    Q.Eqv ((1 + -(qn k * y)) * (1 + -y)) ((1 + -(qn (k + 1) * y)) + qn k * (y * y)) := by pring

/-- **Bernoulli**: `1 − n y ≤ (1 − y)ⁿ` for `0 ≤ y ≤ 1`. -/
theorem R.bernoulli {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ 1)) :
    ∀ n, R.Le (R.ofQ 1 + -(R.ofQ (qn n) * y)) (R.pw (R.ofQ 1 + -y) n)
  | 0 => R.le_of_eqv (RE.eqvQ [y] (e1 := .add (.const 1) (.neg (.mul (.const 0) (.var 0)))) (e2 := .const 1)
      (by decide +kernel))
  | k + 1 => by
    have ih := R.bernoulli hy0 hy1 k
    have hs : R.Le (R.ofQ 0) (R.ofQ 1 + -y) := R.sub_nonneg hy1
    have e : R.Eqv ((R.ofQ 1 + -(R.ofQ (qn k) * y)) * (R.ofQ 1 + -y))
        ((R.ofQ 1 + -(R.ofQ (qn (k + 1)) * y)) + R.ofQ (qn k) * (y * y)) :=
      RE.eqv [y] (e1 := .mul (.add (.const 1) (.neg (.mul (.const (qn k)) (.var 0)))) (.add (.const 1) (.neg (.var 0))))
        (e2 := .add (.add (.const 1) (.neg (.mul (.const (qn (k + 1))) (.var 0)))) (.mul (.const (qn k)) (.mul (.var 0) (.var 0))))
        fun v => fta_bern_re (v 0) k
    have hk : R.Le (R.ofQ 0) (R.ofQ (qn k) * (y * y)) :=
      R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg k)) (R.mul_self_nonneg y)
    have a1 : R.Le (R.ofQ 1 + -(R.ofQ (qn (k + 1)) * y)) ((R.ofQ 1 + -(R.ofQ (qn (k + 1)) * y)) + R.ofQ (qn k) * (y * y)) :=
      R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ 1 + -(R.ofQ (qn (k + 1)) * y)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        (by decide +kernel))) (R.add_le_add (R.le_refl _) hk)
    exact R.le_trans a1 (R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.mul_le_mul_right_r ih hs))

namespace C

/-! ## The constants -/

/-- The contraction `q = 1 − ℓ/2`, `ℓ = 1/(E+1)`, `E = kEll n`. -/
abbrev fq (n : Nat) : Q := 1 + -(invSucc (kEll n) * invSucc 1)
/-- `x = 1/(4n(E+1)+2)`. -/
abbrev fx (n : Nat) : Q := invSucc (4 * (n * (kEll n + 1)) + 1)
/-- `r = 1 − 2x` with `rⁿ ≥ q`. -/
abbrev fr (n : Nat) : Q := 1 + -(fx n + fx n)
/-- `s = 1 − x` with `s² ≥ r`. -/
abbrev fs (n : Nat) : Q := 1 + -fx n

theorem fta_le1 (K : Nat) : Q.Le (invSucc (4 * K + 1) + invSucc (4 * K + 1)) 1 :=
  Q.le_trans (Q.add_le_add (Q.invSucc_anti (Nat.le_add_left 1 (4 * K))) (Q.invSucc_anti (Nat.le_add_left 1 (4 * K))))
    (by decide)

theorem fx_le (n : Nat) : Q.Le (fx n + fx n) 1 := fta_le1 _

theorem fx2_nonneg (n : Nat) : Q.Le 0 (fx n + fx n) := Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)

theorem fta_q_re (n E : Nat) :
    Q.Eqv (1 + -(qn n * (invSucc (4 * (n * (E + 1)) + 1) + invSucc (4 * (n * (E + 1)) + 1))))
      ((1 + -(invSucc E * invSucc 1)) + (invSucc E * invSucc 1) * (qn 2 * invSucc (4 * (n * (E + 1)) + 1))) := by
  pring

theorem qmul_nn {a b : Q} (ha : Q.Le 0 a) (hb : Q.Le 0 b) : Q.Le 0 (a * b) :=
  Q.le_of_eqv_of_le (by decide : Q.Eqv (0 * 0) 0) (Q.mul_le_mul (Q.le_refl 0) ha (Q.le_refl 0) hb)

theorem fta_q_le (n E : Nat) :
    Q.Le (1 + -(invSucc E * invSucc 1)) (1 + -(qn n * (invSucc (4 * (n * (E + 1)) + 1) + invSucc (4 * (n * (E + 1)) + 1)))) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (qmul_nn (qmul_nn (Q.invSucc_nonneg E) (Q.invSucc_nonneg 1))
      (qmul_nn (Q.ofNat_nonneg 2) (Q.invSucc_nonneg _))))
    (Q.eqv_symm' (fta_q_re n E))

/-- **`q ≤ rⁿ`** (Bernoulli). -/
theorem fq_le_fr (n : Nat) : R.Le (R.ofQ (fq n)) (R.pw (R.ofQ (fr n)) n) := by
  have hb := R.bernoulli (R.ofQ_le (fx2_nonneg n)) (R.ofQ_le (fx_le n)) n
  have hfr : R.Eqv (R.ofQ 1 + -R.ofQ (fx n + fx n)) (R.ofQ (fr n)) :=
    RE.eqv [] (e1 := .add (.const 1) (.neg (.const (fx n + fx n)))) (e2 := .const (fr n)) fun _ => Q.eqv_refl' _
  have hq : R.Eqv (R.ofQ (1 + -(qn n * (fx n + fx n)))) (R.ofQ 1 + -(R.ofQ (qn n) * R.ofQ (fx n + fx n))) :=
    RE.eqv [] (e1 := .const (1 + -(qn n * (fx n + fx n))))
      (e2 := .add (.const 1) (.neg (.mul (.const (qn n)) (.const (fx n + fx n))))) fun _ => Q.eqv_refl' _
  exact R.le_trans (R.ofQ_le (fta_q_le n (kEll n))) (R.le_trans (R.le_of_eqv hq)
    (R.le_trans hb (R.le_of_eqv (R.pw_respects hfr n))))

theorem fta_r_re (x : Q) : Q.Eqv ((1 + -x) * (1 + -x)) ((1 + -(x + x)) + x * x) := by pring

theorem fr_le_fs2Q (n : Nat) : Q.Le (fr n) (fs n * fs n) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (qmul_nn (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))
    (Q.eqv_symm' (fta_r_re (fx n)))

/-- **`r ≤ s²`.** -/
theorem fr_le_fs2 (n : Nat) : R.Le (R.ofQ (fr n)) (R.ofQ (fs n) * R.ofQ (fs n)) :=
  R.le_trans (R.ofQ_le (fr_le_fs2Q n)) (R.le_of_eqv (ofQ_mul2 _ _))

/-! ## The step bound -/

theorem qposB {q : Q} (hq : Q.Lt 0 q) : R.Le (R.ofQ (invSucc (Z.natAbs q.den))) (R.ofQ q) :=
  R.ofQ_le (Q.invSucc_le_of_pos hq)

theorem fta_s_re (x : Q) : Q.Eqv (1 + -x) (x + (1 + -(x + x))) := by pring

theorem fs_pos (n : Nat) : Q.Lt 0 (fs n) :=
  Q.lt_of_lt_of_le (Q.invSucc_pos _) (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.sub_nonneg' (fx_le n)))
    (Q.eqv_symm' (fta_s_re (fx n))))

theorem fta_K_pos {n : Nat} (hn : 1 ≤ n) (E : Nat) : 1 ≤ n * (E + 1) :=
  (Nat.le_trans hn (Nat.le_add_left n (n * E)) : 1 ≤ n * E + n)

theorem fta_two_le : ∀ {K : Nat}, 1 ≤ K → 2 ≤ 4 * K + 1
  | _ + 1, _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem fr_pos {n : Nat} (hn : 1 ≤ n) : Q.Lt 0 (fr n) := by
  have hx : Q.Le (fx n) (invSucc 2) := Q.invSucc_anti (fta_two_le (fta_K_pos hn _))
  have h2 : Q.Le (1 + -(invSucc 2 + invSucc 2)) (fr n) :=
    Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' (Q.add_le_add hx hx))
  exact Q.lt_of_lt_of_le (by decide) h2

theorem fq_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fq n)) := by
  have h1 : Q.Le (invSucc (kEll n) * invSucc 1) 1 :=
    Q.le_trans (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_le_one _) (Q.invSucc_nonneg _) (Q.le_refl _)) (by decide)
  exact R.ofQ_le (Q.sub_nonneg' h1)

def ofQ_qpw_pos {q : Q} (hq : Q.Lt 0 q) (M i : Nat) (hM : 1 ≤ M) :
    R.PosBound (R.ofQ (qn M) * R.pw (R.ofQ q) i) :=
  R.posBound_of_ge _ (R.le_trans (qposB (q := qn M * Q.qpw q i) (Q.lt_of_lt_of_le (qpw_pos hq i)
      (Q.le_of_eqv_of_le (Q.one_mul _) (Q.mul_le_mul (by decide) (Q.ofZ_le (Z.ofNat_le hM)) (Q.le_of_lt (qpw_pos hq i))
        (Q.le_refl _)))))
    (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _))))))

theorem M_le_pw {M : Nat} (hM : 1 ≤ M) {n : Nat} (hn : 1 ≤ n) : R.Le (R.ofQ (qn M)) (R.pw (R.ofQ (qn M)) n) := by
  have hM1 : R.Le (R.ofQ 1) (R.ofQ (qn M)) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le hM))
  have h := R.pw_mono_exp hM1 1 (n - 1)
  have e : 1 + (n - 1) = n := fta_add_sub hn
  rw [e] at h
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (pw_one_eqv _))) h
where
  fta_add_sub : ∀ {n : Nat}, 1 ≤ n → 1 + (n - 1) = n
    | _ + 1, _ => Nat.add_comm 1 _

theorem pw_swap (a : R) (n i : Nat) : R.Eqv (R.pw (R.pw a n) i) (R.pw (R.pw a i) n) :=
  R.eqv_trans (R.pw_pw _ n i) (R.eqv_trans (by rw [Nat.mul_comm]; exact R.eqv_refl _) (R.eqv_symm (R.pw_pw _ i n)))

theorem nsub_add1 : ∀ {n : Nat}, 1 ≤ n → n - 1 + 1 = n
  | _ + 1, _ => rfl

/-- `|w|²ⁿ ≤ M qⁱ` gives `|w|² ≤ M rⁱ`. -/
theorem sb_normSq {w : C} {c0 : R} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hw : R.Le (R.pw (normSq w) n) c0) (hc : R.Le c0 (R.ofQ (qn M) * R.pw (R.ofQ (fq n)) i)) :
    R.Le (normSq w) (R.ofQ (qn M) * R.pw (R.ofQ (fr n)) i) := by
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (qn M)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have a1 : R.Le (R.pw (R.ofQ (fq n)) i) (R.pw (R.pw (R.ofQ (fr n)) i) n) :=
    R.le_trans (R.pw_mono (fq_nonneg n) (fq_le_fr n) i) (R.le_of_eqv (pw_swap _ n i))
  have a2 : R.Le (R.ofQ (qn M) * R.pw (R.pw (R.ofQ (fr n)) i) n) (R.pw (R.ofQ (qn M) * R.pw (R.ofQ (fr n)) i) n) :=
    R.le_trans (R.mul_le_mul_right_r (M_le_pw hM hn) (R.pw_nonneg (R.pw_nonneg hr0 i) n))
      (R.le_of_eqv (R.eqv_symm (R.pw_mul _ _ n)))
  have h1 := R.le_trans hw (R.le_trans hc (R.le_trans (R.mul_le_mul_left' hM0 a1) a2))
  have h1' : R.Le (R.pw (normSq w) (n - 1 + 1)) (R.pw (R.ofQ (qn M) * R.pw (R.ofQ (fr n)) i) (n - 1 + 1)) := by
    rw [nsub_add1 hn]; exact h1
  exact R.le_of_pw_le (normSq_nonneg w) (ofQ_qpw_pos (fr_pos hn) M i hM) (n - 1) h1'

theorem one_le_two_mul : ∀ {M : Nat}, 1 ≤ M → 1 ≤ 2 * M
  | _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)

theorem fta_2M (M : Nat) : Q.Eqv (qn M + qn M) (qn (2 * M)) := by pring
theorem fta_2M' (M : Nat) : Q.Eqv (qn 2 * qn M * qn (2 * M)) (qn (2 * M) * qn (2 * M)) := by pring

theorem twoM_leQ {M : Nat} (hM : 1 ≤ M) : Q.Le (qn 2 * qn M) (qn (2 * M) * qn (2 * M)) := by
  have h1 : Q.Le 1 (qn M) := Q.ofZ_le (Z.ofNat_le hM)
  have h2 : Q.Le 1 (qn (2 * M)) :=
    Q.le_of_le_of_eqv (Q.le_trans h1 (Q.le_add_of_nonneg_right (Q.ofNat_nonneg M))) (fta_2M M)
  exact Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (Q.mul_one _) (Q.mul_le_mul (qmul_nn (Q.ofNat_nonneg 2) (Q.ofNat_nonneg M))
    (Q.le_refl _) (by decide) h2)) (fta_2M' M)

theorem twoM_le {M : Nat} (hM : 1 ≤ M) : R.Le (R.ofQ (qn 2) * R.ofQ (qn M)) (R.ofQ (qn (2 * M)) * R.ofQ (qn (2 * M))) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_trans (R.ofQ_le (twoM_leQ hM)) (R.le_of_eqv (ofQ_mul2 _ _)))

/-- `|w|² ≤ M rⁱ` gives `‖w‖ ≤ 2M sⁱ`. -/
theorem norm_le_of_fr {w : C} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (h2 : R.Le (normSq w) (R.ofQ (qn M) * R.pw (R.ofQ (fr n)) i)) :
    R.Le (n1 w) (R.ofQ (qn (2 * M)) * R.pw (R.ofQ (fs n)) i) := by
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (qn M)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have a2 : R.Le (R.pw (R.ofQ (fr n)) i) (R.pw (R.ofQ (fs n)) i * R.pw (R.ofQ (fs n)) i) :=
    R.le_trans (R.pw_mono hr0 (fr_le_fs2 n) i) (R.le_of_eqv (R.pw_mul _ _ i))
  have hpp := R.mul_self_nonneg (R.pw (R.ofQ (fs n)) i)
  have h3 : R.Le (R.pw (n1 w) 2) (R.pw (R.ofQ (qn (2 * M)) * R.pw (R.ofQ (fs n)) i) 2) := by
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [n1 w] (e1 := .mul (.mul (.const 1) (.var 0)) (.var 0))
      (e2 := .mul (.var 0) (.var 0)) (by decide +kernel))) (R.le_trans (norm_sq_le_two w) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg 2)) (R.le_trans h2 (R.mul_le_mul_left' hM0 a2))) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qn 2), R.ofQ (qn M), R.pw (R.ofQ (fs n)) i]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (by decide +kernel)))
      (R.le_trans (R.mul_le_mul_right_r (twoM_le hM) hpp) (R.le_of_eqv ?_))
    exact RE.eqvQ [R.ofQ (qn (2 * M)), R.pw (R.ofQ (fs n)) i]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.const 1) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))) (by decide +kernel)
  exact R.le_of_pw_le (n1_nonneg w) (ofQ_qpw_pos (fs_pos n) (2 * M) i (one_le_two_mul hM)) 1 h3

/-- **The step bound**: `|w|²ⁿ ≤ M qⁱ` gives `‖w‖ ≤ 2M sⁱ`. -/
theorem step_bound {w : C} {c0 : R} {n M i : Nat} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hw : R.Le (R.pw (normSq w) n) c0) (hc : R.Le c0 (R.ofQ (qn M) * R.pw (R.ofQ (fq n)) i)) :
    R.Le (n1 w) (R.ofQ (qn (2 * M)) * R.pw (R.ofQ (fs n)) i) :=
  norm_le_of_fr hn hM (sb_normSq hn hM hw hc)

/-! ## Geometric sums -/

/-- `g_i = Σ_{l < i} sˡ`. -/
def gsumR (s : R) : Nat → R
  | 0 => R.ofQ 0
  | i + 1 => gsumR s i + R.pw s i

theorem gsumR_nonneg {s : R} (hs : R.Le (R.ofQ 0) s) : ∀ i, R.Le (R.ofQ 0) (gsumR s i)
  | 0 => R.le_refl _
  | i + 1 => R.add_nn (gsumR_nonneg hs i) (R.pw_nonneg hs i)

/-- `g_i · (1 − s) = 1 − sⁱ`. -/
theorem gsumR_eq (s : R) : ∀ i, R.Eqv (gsumR s i * (R.ofQ 1 + -s)) (R.ofQ 1 + -R.pw s i)
  | 0 => RE.eqvQ [s] (e1 := .mul (.const 0) (.add (.const 1) (.neg (.var 0)))) (e2 := .add (.const 1) (.neg (.const 1)))
      (by decide +kernel)
  | i + 1 => by
    refine R.eqv_trans (R.add_mul _ _ _) (R.eqv_trans (R.add_respects (gsumR_eq s i) (R.eqv_refl _)) ?_)
    show R.Eqv _ (R.ofQ 1 + -(R.pw s i * s))
    exact RE.eqvQ [R.pw s i, s] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.mul (.var 0) (.add (.const 1) (.neg (.var 1)))))
      (e2 := .add (.const 1) (.neg (.mul (.var 0) (.var 1)))) (by decide +kernel)

/-- **`g_i ≤ N`** for `s = 1 − x`, `x N = 1`, `0 ≤ s`. -/
theorem gsum_le {x : Q} {N : Nat} (hx : Q.Eqv (x * qn N) 1) (hs : R.Le (R.ofQ 0) (R.ofQ 1 + -R.ofQ x)) (i : Nat) :
    R.Le (gsumR (R.ofQ 1 + -R.ofQ x) i) (R.ofQ (qn N)) := by
  have e := gsumR_eq (R.ofQ 1 + -R.ofQ x) i
  have h1 : R.Le (gsumR (R.ofQ 1 + -R.ofQ x) i * R.ofQ x) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (RE.eqvQ [R.ofQ x] (e1 := .var 0)
      (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) (by decide +kernel)))) (R.le_trans (R.le_of_eqv e) ?_)
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.pw_nonneg hs i))) (R.le_of_eqv (RE.eqvQ []
      (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) (by decide +kernel)))
  have e2 : R.Eqv (gsumR (R.ofQ 1 + -R.ofQ x) i) (gsumR (R.ofQ 1 + -R.ofQ x) i * R.ofQ x * R.ofQ (qn N)) :=
    R.eqv_trans (R.eqv_trans (RE.eqvQ [gsumR (R.ofQ 1 + -R.ofQ x) i] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      (by decide +kernel)) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' hx)) (ofQ_mul2 _ _))))
      (R.eqv_symm (R.mul_assoc _ _ _))
  refine R.le_trans (R.le_of_eqv e2) (R.le_trans (R.mul_le_mul_right_r h1 (R.ofQ_le (Q.ofNat_nonneg N)))
    (R.le_of_eqv (RE.eqvQ [R.ofQ (qn N)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))))

/-- **`sⁱ (1 + i x) ≤ 1`** for `s = 1 − x`, `0 ≤ x ≤ 1`. -/
theorem fta_lin_re (x : Q) (i : Nat) :
    Q.Eqv ((1 + -x) * (1 + qn (i + 1) * x)) ((1 + qn i * x) + -(qn (i + 1) * (x * x))) := by pring

theorem pw_mul_lin_le {x : R} (hx0 : R.Le (R.ofQ 0) x) (hx1 : R.Le x (R.ofQ 1)) :
    ∀ i, R.Le (R.pw (R.ofQ 1 + -x) i * (R.ofQ 1 + R.ofQ (qn i) * x)) (R.ofQ 1)
  | 0 => R.le_of_eqv (RE.eqvQ [x] (e1 := .mul (.const 1) (.add (.const 1) (.mul (.const 0) (.var 0))))
      (e2 := .const 1) (by decide +kernel))
  | i + 1 => by
    have ih := pw_mul_lin_le hx0 hx1 i
    have hs0 := R.sub_nonneg hx1
    have hp := R.pw_nonneg hs0 i
    have k1 : R.Le ((R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (qn (i + 1)) * x)) (R.ofQ 1 + R.ofQ (qn i) * x) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.mul (.const (qn (i + 1))) (.var 0))))
        (e2 := .add (.add (.const 1) (.mul (.const (qn i)) (.var 0))) (.neg (.mul (.const (qn (i + 1))) (.mul (.var 0) (.var 0)))))
        fun v => fta_lin_re (v 0) i)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
          (R.mul_self_nonneg x)))) (R.le_of_eqv (RE.eqvQ [R.ofQ 1 + R.ofQ (qn i) * x] (e1 := .add (.var 0) (.neg (.const 0)))
            (e2 := .var 0) (by decide +kernel))))
    show R.Le (R.pw (R.ofQ 1 + -x) i * (R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (qn (i + 1)) * x)) (R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _)) (R.le_trans (R.mul_le_mul_left' hp k1) ih)

end C

end TDLean.PureReal
