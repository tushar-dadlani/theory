/-
  TDLean.Constructive.CxIdentThm -- **the identity theorem on a disc** (W586, Riemann–Siegel RS3b, part 1):
  a holomorphic function vanishing on a diameter vanishes on the disc.

  Setting of `Cx.taylor_rep`: `F` with a derivative on `DB z0 m` (`‖w − z0‖ ≤ 4/(m+1)`), bounded by `BS`
  on `DS z0 m`, so that `F(z) = Σₙ aₙ (z − z0)ⁿ` on `‖z − z0‖ ≤ 1/(4m+4)` up to `2 c_R(m, BS, N)`, with the
  Cauchy coefficients `aₙ = tcoef`. If `F(z0 + d h) = 0` for the real points `h = 1/(j+1)`, `d ∈ {1, i}`
  (`‖dⁿ a‖ = ‖a‖`), then every `aₙ = 0`: by strong induction, with `a_i = 0` for `i < n`,
  `‖aₙ‖ hⁿ = ‖F(z0 + dh) − Σ_{i<N}‖ + ‖tail‖ ≤ 2 c_R(N) + 8 BS ((m+1)h)^{n+1}` (`‖aₙ‖ ≤ 4 BS (m+1)ⁿ`,
  `Cx.tcoef_bd`; the geometric tail `Cx.geom_tail`), so `‖aₙ‖ ≤ 8 BS (m+1)^{n+1} h` for every `h`
  (`Cx.rs_coef_small`), hence `aₙ = 0` (`Cx.rs_coef_zero`) and **`F = 0` on the disc** (`Cx.ident_disc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTaylorRep
import TDLean.Constructive.CxFdPoint
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxHardyNum
import TDLean.Constructive.CxThetaModel
import TDLean.Constructive.CxThetaSeries
import TDLean.Constructive.CxLambdaSeries
import TDLean.Constructive.CxLipQ
import TDLean.Constructive.CxHardyGap
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational powers -/

theorem rsQpw_nonneg {q : Q} (h : Q.Le 0 q) : ∀ k, Q.Le 0 (Constructive.qpw q k)
  | 0 => (by decide : Q.Le 0 1)
  | k + 1 => Q.mul_nonneg (rsQpw_nonneg h k) h

theorem rsQpw_mul (a b : Q) : ∀ k, Q.Eqv (Constructive.qpw (a * b) k) (Constructive.qpw a k * Constructive.qpw b k)
  | 0 => (by decide : Q.Eqv (1 : Q) (1 * 1))
  | k + 1 => by
    show Q.Eqv (Constructive.qpw (a * b) k * (a * b)) (Constructive.qpw a k * a * (Constructive.qpw b k * b))
    refine Q.eqv_trans (Q.mul_respects (rsQpw_mul a b k) (Q.eqv_refl _)) ?_
    unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

/-- `Constructive.qpw (mq a) k = mq (a^k)`. -/
theorem rsQpw_mq (a : Nat) : ∀ k, Q.Eqv (Constructive.qpw (mq a) k) (mq (a ^ k))
  | 0 => (by simp [Q.Eqv, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] : Q.Eqv (1 : Q) (mq (a ^ 0)))
  | k + 1 => by
    show Q.Eqv (Constructive.qpw (mq a) k * mq a) (mq (a ^ (k + 1)))
    refine Q.eqv_trans (Q.mul_respects (rsQpw_mq a k) (Q.eqv_refl _)) ?_
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ, Int.natCast_mul]; push_cast; iring

/-- `(j+1)^k · (1/(j+1))^k = 1`. -/
theorem rsQpw_inv_cancel (j : Nat) : ∀ k, Q.Eqv (mq ((j + 1) ^ k) * Constructive.qpw (invSucc j) k) 1
  | 0 => (by simp [Q.Eqv, mq, ofInt, mul_num, mul_den] : Q.Eqv (mq ((j + 1) ^ 0) * 1) 1)
  | k + 1 => by
    show Q.Eqv (mq ((j + 1) ^ (k + 1)) * (Constructive.qpw (invSucc j) k * invSucc j)) 1
    have e : Q.Eqv (mq ((j + 1) ^ (k + 1)) * (Constructive.qpw (invSucc j) k * invSucc j))
        ((mq ((j + 1) ^ k) * Constructive.qpw (invSucc j) k) * (mq (j + 1) * invSucc j)) := by
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Nat.pow_succ]; push_cast; iring
    refine Q.eqv_trans e (Q.eqv_trans (Q.mul_respects (rsQpw_inv_cancel j k) (Q.eqv_refl _)) ?_)
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- `2^{−N} ≤ 1/(N+1)`. -/
theorem rsQpw_half_leN (N : Nat) : Q.Le (Constructive.qpw (invSucc 1) N) (invSucc N) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (qpw_half N)) (invSucc_anti ?_)
  have := Nat.lt_two_pow_self (n := N); omega

/-! ## Algebra -/

theorem one_mulR' (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

theorem mul_assocR (p q : Q) (x : R) : R.Eqv (R.ofQ p * (R.ofQ q * x)) ((R.ofQ p * R.ofQ q) * x) :=
  RE.eqv [x] (e1 := .mul (.const p) (.mul (.const q) (.var 0))) (e2 := .mul (.mul (.const p) (.const q)) (.var 0))
    fun v => by simp only [RE.ev]; qeq

theorem mul_assoc3 (x y z : Cx) : Eqv (x * y * z) (x * (y * z)) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
        (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))
      (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) fun v => by qring,
   RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) fun v => by qring⟩

theorem norm_abs_cI_mul (a : Cx) : R.Eqv (norm (cI * a)) (norm a) := by
  show R.Eqv (R.abs (R.ofQ 0 * a.re + -(R.ofQ 1 * a.im)) + R.abs (R.ofQ 0 * a.im + R.ofQ 1 * a.re)) (R.abs a.re + R.abs a.im)
  refine R.eqv_trans (R.add_respects (R.abs_respects (RE.eqv [a.re, a.im] (e1 := .add (.mul (.const 0) (.var 0))
    (.neg (.mul (.const 1) (.var 1)))) (e2 := .neg (.var 1)) fun v => by simp only [RE.ev]; qeq))
    (R.abs_respects (RE.eqv [a.re, a.im] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
    (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))) ?_
  exact R.eqv_trans (R.add_respects (R.abs_neg_eqv _) (R.eqv_refl _))
    (RE.eqv [R.abs a.im, R.abs a.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring)

/-- `‖iⁿ a‖ = ‖a‖`. -/
theorem norm_cI_pow_mul (a : Cx) : ∀ n, R.Eqv (norm (pow cI n * a)) (norm a)
  | 0 => norm_respects (one_mul_eqv' a)
  | n + 1 => R.eqv_trans (norm_respects (mul_assoc3 _ _ _))
      (R.eqv_trans (norm_cI_pow_mul (cI * a) n) (norm_abs_cI_mul a))

/-- `‖1ⁿ a‖ = ‖a‖`. -/
theorem norm_one_pow_mul (a : Cx) : ∀ n, R.Eqv (norm (pow (ofR (R.ofQ 1)) n * a)) (norm a)
  | 0 => norm_respects (one_mul_eqv' a)
  | n + 1 => R.eqv_trans (norm_respects (mul_assoc3 _ _ _))
      (R.eqv_trans (norm_one_pow_mul (ofR (R.ofQ 1) * a) n) (norm_respects (one_mul_eqv' a)))

/-! ## The segment points and the terms -/

/-- The point `z0 + d h` of the segment, `h = 1/(j+1)`. -/
abbrev segPt (z0 d : Cx) (j : Nat) : Cx := z0 + d * ofR (R.ofQ (invSucc j))

theorem segPt_sub (z0 d : Cx) (j : Nat) : Eqv (segPt z0 d j + -z0) (d * ofR (R.ofQ (invSucc j))) :=
  ⟨RE.eqv [z0.re, (d * ofR (R.ofQ (invSucc j))).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring,
   RE.eqv [z0.im, (d * ofR (R.ofQ (invSucc j))).im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      fun v => by qring⟩

theorem segPt_norm {d : Cx} (hd1 : R.Le (norm d) (R.ofQ 1)) (z0 : Cx) (j : Nat) :
    R.Le (norm (segPt z0 d j + -z0)) (R.ofQ (invSucc j)) := by
  refine R.le_of_eqv_of_le (norm_respects (segPt_sub z0 d j)) (R.le_trans (norm_mul_le _ _) ?_)
  have e : R.Eqv (norm (ofR (R.ofQ (invSucc j)))) (R.ofQ (invSucc j)) :=
    R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg (invSucc_nonneg _))))
  refine R.le_trans (rmul_le2 hd1 (R.le_of_eqv e) (R.ofQ_le (by decide)) (norm_nonneg _)) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc j))) (e2 := .const (invSucc j))
    fun v => by simp only [RE.ev]; qeq)

/-- The `n`-th term at the segment point has norm `(1/(j+1))ⁿ ‖aₙ‖`. -/
theorem term_norm {d : Cx} (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (z0 : Cx) (j n : Nat)
    (a : Cx) : R.Eqv (norm (pow (segPt z0 d j + -z0) n * a)) (R.ofQ (Constructive.qpw (invSucc j) n) * norm a) := by
  have e1 : Eqv (pow (segPt z0 d j + -z0) n * a) (pow d n * (ofR (R.ofQ (Cx.qpw (invSucc j) n)) * a)) :=
    eqv_trans (mul_respects (eqv_trans (pow_respects (segPt_sub z0 d j) n) (pow_ofRT d _ n)) (eqv_refl _)) (mul_assoc3 _ _ _)
  have ec : Q.Eqv (Cx.qpw (invSucc j) n) (Constructive.qpw (invSucc j) n) := by rw [qpw_cx]; exact Q.eqv_refl _
  refine R.eqv_trans (norm_respects e1) (R.eqv_trans (hd _ n) (R.eqv_trans (norm_ofR_mul _ _) ?_))
  exact R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg
    (Q.le_of_le_of_eqv (rsQpw_nonneg (invSucc_nonneg _) n) (Q.eqv_symm ec))) ec))) (R.eqv_refl _)

/-! ## Taylor coefficients -/

section Ident
variable {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hFuc hFB in
/-- **`‖aₙ‖ ≤ 4 BS (m+1)ⁿ`.** -/
theorem tcoef_bd (n : Nat) :
    R.Le (norm (tcoef hFuc hFB n)) (R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1)) n)) := by
  have hq0 : Q.Le 0 (Constructive.qpw (mq (m + 1)) n) := rsQpw_nonneg (ofInt_nonneg _) n
  have h1 : R.Le (norm (ofR (R.ofQ (Constructive.qpw (mq (m + 1)) n)))) (R.ofQ (Constructive.qpw (mq (m + 1)) n)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg hq0))))
  have h2 := int01_bound (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
    (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => norm_ee_le _)) (B := BS * 2) fun y _ =>
      R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hFB _ (circ_mem z0 m y)) (norm_ee_le _)
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq)))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le hq0) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (Constructive.qpw (mq (m + 1)) n)) (.const (mq (2 * (BS * 2)))))
    (e2 := .mul (.const (mq (4 * BS))) (.const (Constructive.qpw (mq (m + 1)) n))) fun v => by
      simp only [RE.ev]; generalize Constructive.qpw (mq (m + 1)) n = A; qeq

include hFuc hFB in
/-- The tail `Σ_{t<M} a_{n+1+t} (dh)^{n+1+t}` is `≤ 8 BS q^{n+1}`, `q = (m+1)/(j+1) ≤ 1/2`. -/
theorem rs_tail_bd {d : Cx} (hd1 : R.Le (norm d) (R.ofQ 1)) {j : Nat} (hj : 2 * m + 1 ≤ j) (n M : Nat) :
    R.Le (norm (esum (fun t => pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)) M))
      (R.ofQ (mq (4 * BS) * (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1)))) := by
  have hq0 : Q.Le 0 (mq (m + 1) * invSucc j) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hqh : Q.Le (mq (m + 1) * invSucc j) (invSucc 1) := by
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega
  have hterm : ∀ t, R.Le (norm (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)))
      (R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) := fun t => by
    have hp := norm_pow_le (segPt_norm hd1 z0 j) (n + 1 + t)
    rw [qpw_cx] at hp
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hp
      (tcoef_bd hFuc hFB (n + 1 + t)) (R.ofQ_le (rsQpw_nonneg (invSucc_nonneg _) _)) (norm_nonneg _)) ?_)
    have hq : Q.Eqv (Constructive.qpw (invSucc j) (n + 1 + t) * (mq (4 * BS) * Constructive.qpw (mq (m + 1)) (n + 1 + t)))
        (mq (4 * BS) * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t)) := by
      refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (rsQpw_mul _ _ _)))
      generalize Constructive.qpw (invSucc j) (n + 1 + t) = A; generalize Constructive.qpw (mq (m + 1)) (n + 1 + t) = B
      unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
    have e2 : R.Eqv (R.ofQ (Constructive.qpw (invSucc j) (n + 1 + t)) *
        (R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1)) (n + 1 + t))))
        (R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) :=
      R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mul2 _ _))) (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
        (R.eqv_trans (R.ofQ_eqv hq) (ofQ_mul2 _ _)))
    exact R.le_of_eqv e2
  have h1 : R.Le (norm (esum (fun t => pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t)) M))
      (R.fsum (fun t => norm (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t))) M) := esum_norm_le _ M
  have h2 : R.Le (R.fsum (fun t => norm (pow (segPt z0 d j + -z0) (n + 1 + t) * tcoef hFuc hFB (n + 1 + t))) M)
      (R.fsum (fun t => R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) M) :=
    R.fsum_le (fun t => hterm t) M
  have h3 : R.Eqv (R.fsum (fun t => R.ofQ (mq (4 * BS)) * R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (mq (4 * BS)) * R.fsum (fun t => R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) M) :=
    R.eqv_symm (R.fsum_smul _ _ M)
  have h4 : R.Le (R.fsum (fun t => R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1))) := by
    have g := geom_tail hq0 hqh (n + 1) M
    have hz : R.Le (R.ofQ 0) (R.ofQ (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + M))) :=
      R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (rsQpw_nonneg hq0 _))
    exact R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) hz)) g
  have h5 : R.Le (R.ofQ (mq (4 * BS)) * R.fsum (fun t => R.ofQ (Constructive.qpw (mq (m + 1) * invSucc j) (n + 1 + t))) M)
      (R.ofQ (mq (4 * BS)) * R.ofQ (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1))) :=
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h4
  exact R.le_trans h1 (R.le_trans h2 (R.le_of_eqv_of_le h3 (R.le_of_le_of_eqv h5 (R.eqv_symm (ofQ_mul2 _ _)))))

end Ident

/-! ## The coefficients vanish -/

/-- `2 c_R(m, BS, N) ≤ 128 BS (m+1)/(N+1)`. -/
theorem cR2_le (m BS N : Nat) :
    Q.Le (cR m BS N + cR m BS N) (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc N) := by
  have h := rsQpw_half_leN N
  have h0 : Q.Le 0 (mq BS * (mq (2 * (2 * m + 1 + 1)) * mq (16 * 1)) * mq 2) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (ofInt_nonneg _)
  have e : Q.Eqv (cR m BS N + cR m BS N)
      ((mq BS * (mq (2 * (2 * m + 1 + 1)) * mq (16 * 1)) * mq 2) * Constructive.qpw (invSucc 1) N) := by
    unfold cR; generalize Constructive.qpw (invSucc 1) N = A; qeq
  refine Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.le_trans (Q.mul_le_mul h0 (Q.le_refl _) (rsQpw_nonneg (by decide) N) h) ?_)
  refine Q.le_of_eqv ?_
  generalize invSucc N = I
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul, Int.natCast_add]; push_cast; iring

section Coef
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- The Taylor sum at a point where `F = 0` is small: `‖Σ_{i<N} aᵢ (z−z0)ⁱ‖ ≤ 2 c_R(N)`. -/
theorem esum_small {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (hz0 : Eqv (F z) (ofR (R.ofQ 0)))
    (N : Nat) : R.Le (norm (esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N)) (R.ofQ (cR m BS N + cR m BS N)) := by
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  refine R.le_of_eqv_of_le ?_ t
  refine R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects ?_)
  refine eqv_trans ?_ (add_respects (eqv_symm hz0) (eqv_refl _))
  exact ⟨RE.eqv [(esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N).re] (e1 := .neg (.var 0))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) N).im] (e1 := .neg (.var 0))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by simp only [RE.ev]; qeq⟩

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **For fixed `j`: `‖aₙ‖ ≤ 8 BS (m+1)^{n+1}/(j+1)`**, given `a_i = 0` for `i < n`. -/
theorem rs_coef_small {d : Cx} (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (hd1 : R.Le (norm d) (R.ofQ 1))
    (n : Nat) (ih : ∀ i, i < n → Eqv (tcoef hFuc hFB i) (ofR (R.ofQ 0))) {j : Nat} (hj : 4 * m + 3 ≤ j)
    (h0 : Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0))) :
    R.Le (norm (tcoef hFuc hFB n)) (R.ofQ (mq (8 * BS) * Constructive.qpw (mq (m + 1)) (n + 1) * invSucc j)) := by
  have hz4 : R.Le (norm (segPt z0 d j + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (segPt_norm hd1 z0 j) (R.ofQ_le (invSucc_anti hj))
  have hj2 : 2 * m + 1 ≤ j := by omega
  iset f : Nat → Cx := fun i => pow (segPt z0 d j + -z0) i * tcoef hFuc hFB i with hf
  -- `esum f (n+1+M) = f n + tail`
  have hsplit : ∀ M, Eqv (f n) (esum f (n + 1 + M) + -esum (fun t => f (n + 1 + t)) M) := fun M => by
    have e1 := esum_add f (n + 1) M
    have e2 : Eqv (esum f (n + 1)) (f n) := eqv_trans (add_respects (esum_zero (n := n)
      (fun i hi => eqv_trans (mul_respects (eqv_refl _) (ih i hi)) (mul_zero_eqv _)) n (Nat.le_refl _)) (eqv_refl _))
      (zero_add' _)
    refine eqv_symm (eqv_trans (add_respects e1 (eqv_refl _)) ?_)
    refine eqv_trans (add_respects (add_respects e2 (eqv_refl _)) (eqv_refl _)) ?_
    exact ⟨RE.eqv [(f n).re, (esum (fun t => f (n + 1 + t)) M).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) fun v => by qring,
      RE.eqv [(f n).im, (esum (fun t => f (n + 1 + t)) M).im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) fun v => by qring⟩
  -- `(1/(j+1))ⁿ ‖aₙ‖ ≤ 8 BS q^{n+1}`
  have hmain : R.Le (R.ofQ (Constructive.qpw (invSucc j) n) * norm (tcoef hFuc hFB n))
      (R.ofQ (mq (4 * BS) * (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1)))) := by
    refine R.le_of_le_add_small (c := 128 * (BS * (m + 1))) fun k => ?_
    have hs : R.Le (norm (esum f (n + 1 + k))) (R.ofQ (cR m BS (n + 1 + k) + cR m BS (n + 1 + k))) :=
      esum_small hF hFe hF'e hBF hBF' hFuc hFB hz4 h0 (n + 1 + k)
    have ht : R.Le (norm (esum (fun t => f (n + 1 + t)) k))
        (R.ofQ (mq (4 * BS) * (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1)))) := rs_tail_bd hFuc hFB hd1 hj2 n k
    have hT : R.Eqv (norm (f n)) (R.ofQ (Constructive.qpw (invSucc j) n) * norm (tcoef hFuc hFB n)) := term_norm hd z0 j n _
    have hb : R.Le (norm (f n)) (norm (esum f (n + 1 + k)) + norm (esum (fun t => f (n + 1 + t)) k)) :=
      R.le_of_eqv_of_le (norm_respects (hsplit k)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    have hc1 : R.Le (R.ofQ (cR m BS (n + 1 + k) + cR m BS (n + 1 + k))) (R.ofQ (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc k)) :=
      R.ofQ_le (Q.le_trans (cR2_le m BS (n + 1 + k)) (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg _)
        (invSucc_anti (by omega : k ≤ n + 1 + k))))
    refine R.le_of_eqv_of_le (R.eqv_symm hT) (R.le_trans hb (R.le_trans (R.add_le_add (R.le_trans hs hc1) ht) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc k))
      (.const (mq (4 * BS) * (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1)))))
      (e2 := .add (.const (mq (4 * BS) * (mq 2 * Constructive.qpw (mq (m + 1) * invSucc j) (n + 1))))
      (.const (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; generalize Constructive.qpw (mq (m + 1) * invSucc j) (n + 1) = A; qeq
  -- multiply by `(j+1)ⁿ`
  have hc := rsQpw_inv_cancel j n
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (mul_assocR _ _ _) (R.eqv_trans
    (R.mul_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hc)) (R.eqv_refl _)) (one_mulR' _)))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hmain) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_)))
  -- `(j+1)ⁿ · 4BS · 2 · ((m+1)/(j+1))^{n+1} = 8BS (m+1)^{n+1}/(j+1)`
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _)
    (rsQpw_mul (mq (m + 1)) (invSucc j) (n + 1))))) ?_
  have hc' := rsQpw_inv_cancel j n
  show Q.Eqv (mq ((j + 1) ^ n) * (mq (4 * BS) * (mq 2 * (Constructive.qpw (mq (m + 1)) (n + 1) * (Constructive.qpw (invSucc j) n * invSucc j)))))
    (mq (8 * BS) * Constructive.qpw (mq (m + 1)) (n + 1) * invSucc j)
  generalize Constructive.qpw (mq (m + 1)) (n + 1) = A at *
  generalize hB : Constructive.qpw (invSucc j) n = B at *
  have e : Q.Eqv (mq ((j + 1) ^ n) * (mq (4 * BS) * (mq 2 * (A * (B * invSucc j)))))
      ((mq ((j + 1) ^ n) * B) * (mq (4 * BS) * (mq 2 * (A * invSucc j)))) := by
    unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  refine Q.eqv_trans e (Q.eqv_trans (Q.mul_respects hc' (Q.eqv_refl _)) ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    Int.natCast_mul]; push_cast; iring

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **All Taylor coefficients vanish** when `F` vanishes on the segment. -/
theorem rs_coef_zero {d : Cx} (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (hd1 : R.Le (norm d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0))) :
    ∀ n i, i < n → Eqv (tcoef hFuc hFB i) (ofR (R.ofQ 0)) := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ihn =>
    intro i hi
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact ihn i hlt
    have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
    subst hin
    have ih : ∀ i', i' < i → Eqv (tcoef hFuc hFB i') (ofR (R.ofQ 0)) := ihn
    refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8 * BS * (m + 1) ^ (i + 1)) fun k => ?_)
    have hs := rs_coef_small hF hFe hF'e hBF hBF' hFuc hFB hd hd1 i ih (j := k + (4 * m + 3)) (Nat.le_add_left _ _)
      (h0 _ (Nat.le_add_left _ _))
    have e0 : Eqv (tcoef hFuc hFB i + -(ofR (R.ofQ 0))) (tcoef hFuc hFB i) :=
      ⟨RE.eqv [(tcoef hFuc hFB i).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq,
       RE.eqv [(tcoef hFuc hFB i).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq⟩
    have hq : Q.Le (mq (8 * BS) * Constructive.qpw (mq (m + 1)) (i + 1) * invSucc (k + (4 * m + 3)))
        (0 + ofInt ((8 * BS * (m + 1) ^ (i + 1) : Nat) : Int) * invSucc k) := by
      refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (rsQpw_nonneg (ofInt_nonneg _) _)) (Q.le_refl _)
        (invSucc_nonneg _) (invSucc_anti (Nat.le_add_right k _))) (Q.le_of_eqv ?_)
      refine Q.eqv_trans (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (rsQpw_mq (m + 1) (i + 1))) (Q.eqv_refl _)) ?_
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_pow]; push_cast; iring
    exact R.le_of_eqv_of_le (norm_respects e0) (R.le_trans hs (R.ofQ_le hq))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The identity theorem on a disc**: if `F` vanishes at the points `z0 + d/(j+1)`, `j ≥ 4m+3`, with
  `d ∈ {1, i}`, then `F = 0` on `‖z − z0‖ ≤ 1/(4m+4)`. -/
theorem ident_disc {d : Cx} (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (hd1 : R.Le (norm d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (F (segPt z0 d j)) (ofR (R.ofQ 0)))
    {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (F z) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 128 * (BS * (m + 1))) fun k => ?_)
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB k
  have hz : Eqv (esum (fun i => pow (z + -z0) i * tcoef hFuc hFB i) k) (ofR (R.ofQ 0)) :=
    esum_zero (fun i hi => eqv_trans (mul_respects (eqv_refl _) (rs_coef_zero hF hFe hF'e hBF hBF' hFuc hFB hd hd1 h0 k i hi))
      (mul_zero_eqv _)) k (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hz)))) ?_
  refine R.le_trans t (R.le_trans (R.ofQ_le (cR2_le m BS k)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((128 * (BS * (m + 1)) : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; qeq

end Coef

/-- The two admissible directions. -/
theorem dir_one : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow (ofR (R.ofQ 1)) n * a)) (norm a) := fun a n => norm_one_pow_mul a n
theorem dir_cI : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow cI n * a)) (norm a) := fun a n => norm_cI_pow_mul a n

theorem rs_norm_one_le : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))

end Cx

end TDLean.Constructive
