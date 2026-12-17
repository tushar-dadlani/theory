/-
  TDLean.Constructive.CxPNT -- **`θ(N) ~ N`**: the prime number theorem (Chebyshev's form).

  From the Cauchy property of `∫₃^{n+3} (θ(u) − u)/u² du` (`Cx.tsum_cauchy`): if `θ(N)` were
  `≥ N + 2L` (`L = ⌊N/D⌋`), the integral over `[N, N+L]` would be `≥ L²/(N+L)²`; if it were
  `≤ N − 2L`, the integral over `[N−L, N]` would be `≤ −L²/N²`. Both contradict the Cauchy
  bound for large `N`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanConv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real parts of integrals over `[0, 1]` -/

/-- **`∫₀¹ g ≥ lo`** for `lo ≤ Re g ≤ hi` on `[−1, 1]`. -/
theorem re_int_ge {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {lo hi : R}
    (hlo : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le lo (g τ).re)
    (hhi : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le (g τ).re hi) :
    R.Le lo (intI g hg q_abs0 q_abs1).re := by
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hC : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * (hi + -lo)) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.sub_nonneg (R.le_trans (hlo _ h0) (hhi _ h0)))
  have uc : UCI (fun _ => ofR (R.ofQ (invSucc 1) * (lo + hi))) 1 (fun _ => 0) :=
    uc_const _
  have un := uci_neg uc
  have uh := uci_add hg un
  have e1 := intI_add hg un uh q_abs0 q_abs1
  have e2 := intI_neg uc un q_abs0 q_abs1
  have e3 : Eqv (intI (fun _ => ofR (R.ofQ (invSucc 1) * (lo + hi))) uc q_abs0 q_abs1)
      (ofR (R.ofQ (invSucc 1) * (lo + hi))) := int01_const _ uc
  have b := R.integral_abs_le_R (reUCI uh) hC (fun y hy => by
    change R.Le (R.abs ((g y).re + -(R.ofQ (invSucc 1) * (lo + hi)))) _
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_trans (R.add_le_add (hhi y hy) (R.le_refl _)) (R.le_of_eqv (RE.eqv [lo, hi]
        (e1 := .add (.var 1) (.neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))))
        (e2 := .mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = c; unfold Q.Eqv; simp only
            [add_num, add_den, mul_num, mul_den, neg_num, neg_den, invSucc, Int.natCast_mul]
          first | iring | (push_cast; iring)))
    · exact R.le_trans (R.le_of_eqv (RE.eqv [(g y).re, lo, hi]
        (e1 := .neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2))))))
        (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2))) (.neg (.var 0)))
        fun v => by qring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (hlo y hy)))
          (R.le_of_eqv (RE.eqv [lo, hi]
            (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.neg (.var 0)))
            (e2 := .mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = c; unfold Q.Eqv; simp only
            [add_num, add_den, mul_num, mul_den, neg_num, neg_den, invSucc, Int.natCast_mul]
          first | iring | (push_cast; iring))))) q_abs0 q_abs1
  -- `Re ∫ h = Re ∫ g − c`
  have eh : R.Eqv (intI _ uh q_abs0 q_abs1).re
      ((intI g hg q_abs0 q_abs1).re + -(R.ofQ (invSucc 1) * (lo + hi))) :=
    R.eqv_trans e1.1 (R.add_respects (R.eqv_refl _) (R.eqv_trans e2.1 (R.neg_respects e3.1)))
  have hI : ∀ I : R, R.Le (-(R.abs I)) I := fun I =>
    R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-I)) (R.le_of_eqv (R.abs_neg_eqv I))))
      (R.le_of_eqv (RE.eqv [I] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring))
  have b' : R.Le (R.abs (intI _ uh q_abs0 q_abs1).re)
      (R.ofQ (invSucc 1) * (hi + -lo) * R.ofQ (Q.abs (1 - 0))) := b
  have hx : R.Le (-(R.ofQ (invSucc 1) * (hi + -lo) * R.ofQ (Q.abs (1 - 0))))
      ((intI g hg q_abs0 q_abs1).re + -(R.ofQ (invSucc 1) * (lo + hi))) :=
    R.le_trans (R.le_trans (R.neg_le_neg b') (hI _)) (R.le_of_eqv eh)
  refine R.le_trans (R.le_of_eqv (RE.eqv [lo, hi] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
      (.neg (.mul (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 0))))
        (.const (Q.abs (1 - 0)))))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = c; unfold Q.Eqv; simp only
        [add_num, add_den, mul_num, mul_den, neg_num, neg_den, invSucc,
        show (Q.abs (1 - 0)).num = 1 from rfl, show (Q.abs (1 - 0)).den = 1 from rfl,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.le_trans (R.add_le_add (R.le_refl _) hx) (R.le_of_eqv (RE.eqv
      [(intI g hg q_abs0 q_abs1).re, R.ofQ (invSucc 1) * (lo + hi)]
      (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by qring)))

/-- **`∫₀¹ g ≤ hi`** for `lo ≤ Re g ≤ hi` on `[−1, 1]`. -/
theorem re_int_le {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 1 ω) {lo hi : R}
    (hlo : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le lo (g τ).re)
    (hhi : ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → R.Le (g τ).re hi) :
    R.Le (intI g hg q_abs0 q_abs1).re hi := by
  have un := uci_neg hg
  have h : R.Le (-hi) (intI (fun t => -g t) un q_abs0 q_abs1).re :=
    re_int_ge un (lo := -hi) (hi := -lo)
      (fun τ hτ => (R.neg_le_neg (hhi τ hτ) : R.Le (-hi) (-(g τ).re)))
      (fun τ hτ => (R.neg_le_neg (hlo τ hτ) : R.Le (-(g τ).re) (-lo)))
  have e := (intI_neg hg un q_abs0 q_abs1).1
  have h2 : R.Le (-hi) (-(intI g hg q_abs0 q_abs1).re) := R.le_trans h (R.le_of_eqv e)
  exact R.le_trans (R.le_of_eqv (RE.eqv [(intI g hg q_abs0 q_abs1).re] (e1 := .var 0)
    (e2 := .neg (.neg (.var 0))) fun v => by qring)) (R.le_trans (R.neg_le_neg h2)
      (R.le_of_eqv (RE.eqv [hi] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring)))

/-! ## The integrand at `s = 1` -/

/-- `s = 1`. -/
abbrev s1 : Cx := ctr 1 0

theorem gam_s1 (k : Nat) (τ : R) :
    Eqv (gam (s1 + ofR (R.ofQ 1)) k τ) (ofR (-(R.ofQ (mq 2) * lg k τ))) :=
  ⟨RE.eqv [lg k τ] (e1 := .neg (.add (.mul (.add (.const 1) (.const 1)) (.var 0))
      (.neg (.mul (.add (.const 0) (.const 0)) (.const 0)))))
    (e2 := .neg (.mul (.const (mq 2)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, neg_num, neg_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring,
   RE.eqv [lg k τ] (e1 := .neg (.add (.mul (.add (.const 1) (.const 1)) (.const 0))
      (.mul (.add (.const 0) (.const 0)) (.var 0))))
    (e2 := .const 0) fun v => by qringc⟩

/-- **`(θ(n) − u) u^{−2}` at `s = 1` is real.** -/
theorem tint_s1 (k : Nat) (τ : R) :
    Eqv (tint s1 k τ) (ofR ((R.theta (k + 1) + -uarg k τ) * R.exp (-(R.ofQ (mq 2) * lg k τ)))) := by
  have e1 : Eqv (upow (s1 + ofR (R.ofQ 1)) k τ) (ofR (R.exp (-(R.ofQ (mq 2) * lg k τ)))) :=
    eqv_trans (exp_respects (gam_s1 k τ)) (exp_ofR _)
  refine eqv_trans (mul_respects (eqv_refl _) e1) ⟨?_, ?_⟩
  · exact RE.eqv [R.theta (k + 1), uarg k τ, R.exp (-(R.ofQ (mq 2) * lg k τ))]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))
        (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.const 0))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qringc
  · exact RE.eqv [R.theta (k + 1), uarg k τ, R.exp (-(R.ofQ (mq 2) * lg k τ))]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.const 0))
        (.mul (.add (.const 0) (.neg (.const 0))) (.var 2)))
      (e2 := .const 0) fun v => by qringc

/-- `E u² = 1` for `E = e^{−2 log u}`. -/
theorem E_u2 {k : Nat} (hk : 2 ≤ k) (τ : R) :
    R.Eqv (R.exp (-(R.ofQ (mq 2) * lg k τ)) * (uarg k τ * uarg k τ)) (R.ofQ 1) := by
  have eu := exp_lg hk τ
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm eu)
    (R.eqv_symm eu))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) ?_
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lg k τ]
    (e1 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.add (.var 0) (.var 0))) (e2 := .const 0)
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, neg_num, neg_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring))) R.exp_zero)

/-! ## Pointwise bounds of `(θ(n) − u)/u²` on a step -/

section
variable {k : Nat} (hk : 2 ≤ k) {τ : R} (h0 : R.Le (R.ofQ 0) τ) (h1 : R.Le τ (R.ofQ 1))
  (h2 : R.Le (R.abs τ) (R.ofQ (mq 2)))

/-- `E = u^{−2}`. -/
abbrev Eu (k : Nat) (τ : R) : R := R.exp (-(R.ofQ (mq 2) * lg k τ))

include hk h0 h2 in
theorem u_ge1 : R.Le (R.ofQ 1) (uarg k τ) :=
  R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega)) (uarg_lo h0 h2)

include hk h0 h2 in
theorem Eu_le1 : R.Le (Eu k τ) (R.ofQ 1) := by
  have hu := u_ge1 hk h0 h2
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have huu : R.Le (R.ofQ 1) (uarg k τ * uarg k τ) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by qr2)) (rmul_le2 hu hu
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hu) (R.ofQ_le (by unfold Q.Le; decide)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [Eu k τ] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.le_trans (R.mul_le_mul_left' hE huu) (R.le_of_eqv (E_u2 hk τ)))

include hk h0 h2 in
theorem uEu_le1 : R.Le (uarg k τ * Eu k τ) (R.ofQ 1) := by
  have hu := u_ge1 hk h0 h2
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have hu0 : R.Le (R.ofQ 0) (uarg k τ) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [uarg k τ * Eu k τ] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg hu0 hE) hu) (R.le_of_eqv (R.eqv_trans (RE.eqv [uarg k τ, Eu k τ]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 0)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 0)))
        fun v => by qring) (E_u2 hk τ))))

include hk h0 h1 h2 in
/-- `E ≥ 1/(M+1)²` when `u ≤ M + 1`. -/
theorem Eu_ge {M : Nat} (hM : k + 1 + 1 ≤ M + 1) : R.Le (R.ofQ (nq M)) (Eu k τ) := by
  have hu := u_ge1 hk h0 h2
  have hu0 : R.Le (R.ofQ 0) (uarg k τ) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hu
  have huM : R.Le (uarg k τ) (R.ofQ (mq (M + 1))) := R.le_trans (uarg_hi h1 h2)
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hM)))
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have hsq : R.Le (uarg k τ * uarg k τ) (R.ofQ (mq ((M + 1) * (M + 1)))) :=
    R.le_trans (rmul_le2 huM huM (R.ofQ_le (ofInt_nonneg _)) hu0) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (M + 1))) (.const (mq (M + 1))))
      (e2 := .const (mq ((M + 1) * (M + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (nq M))
    (e2 := .mul (.const (nq M)) (.const 1)) fun v => by qr2)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_of_eqv (R.eqv_symm (E_u2 hk τ))))
      ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.mul_le_mul_left' hE
    hsq)) (R.le_of_eqv ?_)
  exact R.eqv_trans (RE.eqv [Eu k τ]
    (e1 := .mul (.const (nq M)) (.mul (.var 0) (.const (mq ((M + 1) * (M + 1))))))
    (e2 := .mul (.var 0) (.const (mq ((M + 1) * (M + 1)) * nq M))) fun v => by qr2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (nq_R2 M))) (RE.eqv [Eu k τ]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2))

include hk h0 h2 in
theorem f_hi : R.Le ((R.theta (k + 1) + -uarg k τ) * Eu k τ) (R.theta (k + 1)) := by
  have hu := u_ge1 hk h0 h2
  have hu0 : R.Le (R.ofQ 0) (uarg k τ) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hu
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have ht := R.theta_nonneg (k + 1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.theta (k + 1), uarg k τ, Eu k τ]
    (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qring))
    (R.le_trans (R.add_le_add (R.mul_le_mul_left' ht (Eu_le1 hk h0 h2))
      (R.neg_le_neg (R.mul_nonneg hu0 hE))) (R.le_of_eqv (RE.eqv [R.theta (k + 1)]
        (e1 := .add (.mul (.var 0) (.const 1)) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qr2)))

include hk h0 h2 in
theorem f_lo : R.Le (-R.ofQ 1) ((R.theta (k + 1) + -uarg k τ) * Eu k τ) := by
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have ht := R.theta_nonneg (k + 1)
  refine R.le_trans (R.le_trans (R.neg_le_neg (uEu_le1 hk h0 h2)) (R.le_trans (R.le_of_eqv
    (RE.eqv [uarg k τ * Eu k τ] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0)))
      fun v => by qr2)) (R.add_le_add (R.mul_nonneg ht hE) (R.le_refl _)))) (R.le_of_eqv ?_)
  exact RE.eqv [R.theta (k + 1), uarg k τ, Eu k τ]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qring

include hk h0 h1 h2 in
/-- **`θ` large on the step**: `(θ − u)/u² ≥ L/(M+1)²`. -/
theorem f_big {L M : Nat} (hM : k + 1 + 1 ≤ M + 1)
    (hL : R.Le (R.ofQ (mq (M + 1)) + R.ofQ (mq L)) (R.theta (k + 1))) :
    R.Le (R.ofQ (mq L * nq M)) ((R.theta (k + 1) + -uarg k τ) * Eu k τ) := by
  have huM : R.Le (uarg k τ) (R.ofQ (mq (M + 1))) := R.le_trans (uarg_hi h1 h2)
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hM)))
  have hd : R.Le (R.ofQ (mq L)) (R.theta (k + 1) + -uarg k τ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq L))
      (e2 := .add (.add (.const (mq (M + 1))) (.const (mq L))) (.neg (.const (mq (M + 1)))))
      fun v => by qr2)) (R.add_le_add hL (R.neg_le_neg huM))
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq L * nq M))
    (e2 := .mul (.const (mq L)) (.const (nq M))) fun v => by qr2)) (rmul_le2 hd
      (Eu_ge hk h0 h1 h2 hM) (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hd) (R.ofQ_le
        (invSucc_nonneg _)))

include hk h0 h1 h2 in
/-- **`θ` small on the step**: `(θ − u)/u² ≤ −L/(N+1)²`. -/
theorem f_small {L N : Nat} (hN : k + 1 + 1 ≤ N + 1)
    (hB : R.Le (R.theta (k + 1) + R.ofQ (mq L)) (R.ofQ (mq (k + 1)))) :
    R.Le ((R.theta (k + 1) + -uarg k τ) * Eu k τ) (-R.ofQ (mq L * nq N)) := by
  have hu := uarg_lo (m := k) h0 h2
  have hE := R.exp_nonneg (-(R.ofQ (mq 2) * lg k τ))
  have hd : R.Le (R.theta (k + 1) + -uarg k τ) (-R.ofQ (mq L)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hu)) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.theta (k + 1)] (e1 := .add (.var 0) (.neg (.const (mq (k + 1)))))
      (e2 := .add (.add (.add (.var 0) (.const (mq L))) (.neg (.const (mq (k + 1)))))
        (.neg (.const (mq L)))) fun v => by qring)) (R.le_trans (R.add_le_add (R.add_le_add hB
          (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
            (e1 := .add (.add (.const (mq (k + 1))) (.neg (.const (mq (k + 1)))))
              (.neg (.const (mq L)))) (e2 := .neg (.const (mq L))) fun v => by qr2))))
  have hq := Eu_ge hk h0 h1 h2 hN
  refine R.le_trans (R.mul_le_mul_nonneg hd hE) (R.le_trans (R.le_of_eqv (RE.eqv [Eu k τ]
    (e1 := .mul (.neg (.const (mq L))) (.var 0)) (e2 := .neg (.mul (.const (mq L)) (.var 0)))
    fun v => by qring)) (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le
      (ofInt_nonneg _)) hq)) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.mul (.const (mq L)) (.const (nq N))))
        (e2 := .neg (.const (mq L * nq N))) fun v => by qr2))))

end

/-! ## One step at `s = 1` -/

theorem clamp01_facts (τ : R) : R.Le (R.ofQ 0) (R.clampQ 0 1 τ) ∧ R.Le (R.clampQ 0 1 τ) (R.ofQ 1) ∧
    R.Le (R.abs (R.clampQ 0 1 τ)) (R.ofQ (mq 2)) :=
  ⟨R.clampQ_lo 0 1 τ, R.clampQ_hi (show Q.Le 0 1 by unfold Q.Le; decide) τ,
    R.le_trans (clamp01_abs τ) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))⟩

theorem tI_re_eq (m : Nat) :
    ∃ (hu01 : UCI (tint01 s1 (m + 2)) 1 (tω s1 (m + 2))),
      R.Eqv (tI s1 m).re (intI (tint01 s1 (m + 2)) hu01 q_abs0 q_abs1).re := by
  have hm : 2 ≤ m + 2 := by omega
  have hu := tint_ucω s1 hm
  have hu01 : UCI (tint01 s1 (m + 2)) 1 (tω s1 (m + 2)) := fun k x y _ _ h =>
    hu k _ _ (clamp01_abs x) (clamp01_abs y) (R.le_trans (R.abs_clampQ_sub _ _ x y) h)
  have e2 := intI_congr_on hu hu01 q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide)
    fun q h0 h1 => tint_respects s1 (m + 2) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h0)
      (R.ofQ_le h1)))
  exact ⟨hu01, e2.1⟩

/-- **A step where `θ` is large.** -/
theorem tI_big (m L M : Nat) (hM : m + 2 + 1 + 1 ≤ M + 1)
    (hL : R.Le (R.ofQ (mq (M + 1)) + R.ofQ (mq L)) (R.theta (m + 2 + 1))) :
    R.Le (R.ofQ (mq L * nq M)) (tI s1 m).re := by
  have hm : 2 ≤ m + 2 := by omega
  obtain ⟨hu01, e⟩ := tI_re_eq m
  refine R.le_trans (re_int_ge hu01 (lo := R.ofQ (mq L * nq M)) (hi := R.theta (m + 2 + 1))
    (fun τ _ => ?_) (fun τ _ => ?_)) (R.le_of_eqv (R.eqv_symm e))
  · obtain ⟨c0, c1, c2⟩ := clamp01_facts τ
    exact R.le_trans (f_big hm c0 c1 c2 hM hL) (R.le_of_eqv (R.eqv_symm
      (tint_s1 (m + 2) (R.clampQ 0 1 τ)).1))
  · obtain ⟨c0, _, c2⟩ := clamp01_facts τ
    exact R.le_trans (R.le_of_eqv (tint_s1 (m + 2) (R.clampQ 0 1 τ)).1) (f_hi hm c0 c2)

/-- **A step where `θ` is small.** -/
theorem tI_small (m L N : Nat) (hN : m + 2 + 1 + 1 ≤ N + 1)
    (hB : R.Le (R.theta (m + 2 + 1) + R.ofQ (mq L)) (R.ofQ (mq (m + 2 + 1)))) :
    R.Le (tI s1 m).re (-R.ofQ (mq L * nq N)) := by
  have hm : 2 ≤ m + 2 := by omega
  obtain ⟨hu01, e⟩ := tI_re_eq m
  refine R.le_trans (R.le_of_eqv e) (re_int_le hu01 (lo := -R.ofQ 1)
    (hi := -R.ofQ (mq L * nq N)) (fun τ _ => ?_) (fun τ _ => ?_))
  · obtain ⟨c0, _, c2⟩ := clamp01_facts τ
    exact R.le_trans (f_lo hm c0 c2) (R.le_of_eqv (R.eqv_symm
      (tint_s1 (m + 2) (R.clampQ 0 1 τ)).1))
  · obtain ⟨c0, c1, c2⟩ := clamp01_facts τ
    exact R.le_trans (R.le_of_eqv (tint_s1 (m + 2) (R.clampQ 0 1 τ)).1) (f_small hm c0 c1 c2 hN hB)

/-! ## Sums of steps -/

theorem re_step (X Y Z : Cx) : R.Eqv (X + Y + -Z).re ((X + -Z).re + Y.re) :=
  RE.eqv [X.re, Y.re, Z.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qring

theorem re_self (X : Cx) : R.Eqv (X + -X).re (R.ofQ 0) := (sub_self_zero X).1

/-- **`d` steps each at least `c`.** -/
theorem sum_ge (a : Nat) (c : R) : ∀ d, (∀ i, i < d → R.Le c (tI s1 (a + i)).re) →
    R.Le (R.ofQ (mq d) * c) (tsum s1 (a + d) + -tsum s1 a).re
  | 0, _ => R.le_of_eqv (R.eqv_trans (RE.eqv [c] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun v => by qr2) (R.eqv_symm (re_self _)))
  | d + 1, h => by
    have ih := sum_ge a c d fun i hi => h i (by omega)
    have hd := h d (by omega)
    refine R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .mul (.const (mq (d + 1))) (.var 0))
      (e2 := .add (.mul (.const (mq d)) (.var 0)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den,
          mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.le_trans (R.add_le_add ih hd) (R.le_of_eqv (R.eqv_symm (re_step _ _ _))))

/-- **`d` steps each at most `c`.** -/
theorem sum_le (a : Nat) (c : R) : ∀ d, (∀ i, i < d → R.Le (tI s1 (a + i)).re c) →
    R.Le (tsum s1 (a + d) + -tsum s1 a).re (R.ofQ (mq d) * c)
  | 0, _ => R.le_of_eqv (R.eqv_trans (re_self _) (RE.eqv [c] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qr2))
  | d + 1, h => by
    have ih := sum_le a c d fun i hi => h i (by omega)
    have hd := h d (by omega)
    refine R.le_trans (R.le_of_eqv (re_step _ _ _)) (R.le_trans (R.add_le_add ih hd)
      (R.le_of_eqv (RE.eqv [c] (e1 := .add (.mul (.const (mq d)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (d + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den,
            mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

/-! ## Integer arithmetic -/

theorem contra_int {X K Y W : Int} (hK : 0 < K) (h : X * (K * K) ≤ (K + K) * Y)
    (hXK : X * K = 64 * W + X) (hY : Y ≤ 16 * W) (hX : 1 ≤ X) (hW : 0 ≤ W) : False := by
  have h1 : K * (X * K) ≤ K * (2 * Y) := by
    have e1 : K * (X * K) = X * (K * K) := by iring
    have e2 : K * (2 * Y) = (K + K) * Y := by iring
    rw [e1, e2]; exact h
  have h2 := Int.le_of_mul_le_mul_left h1 hK
  omega

/-- The floor facts for `L = ⌊N/D⌋`, `N ≥ 2D`. -/
theorem floor_facts {N D L : Nat} (hD : 1 ≤ D) (hN : 2 * D ≤ N) (hL : L = N / D) :
    1 ≤ L ∧ L ≤ N ∧ N ≤ 2 * (D * L) ∧ D * L ≤ N := by
  have h1 : D * L ≤ N := hL ▸ Nat.mul_div_le N D
  have h2 : N < D * (L + 1) := hL ▸ Nat.lt_mul_div_succ N (by omega)
  have h3 : 0 < L := hL ▸ Nat.div_pos (by omega) (by omega)
  have h4 : D * 1 ≤ D * L := Nat.mul_le_mul_left D h3
  have h5 : L ≤ N := hL ▸ Nat.div_le_self N D
  rw [Nat.mul_succ] at h2
  refine ⟨h3, h5, by omega, h1⟩

theorem sq_bound {M D L : Nat} (h : M ≤ 4 * (D * L)) :
    (M : Int) * M ≤ 16 * (((D : Int) * D) * ((L : Int) * L)) := by
  have hi : (M : Int) ≤ 4 * ((D : Int) * L) := by
    have := Int.ofNat_le.2 h; simp only [Int.natCast_mul] at this; exact this
  have h0 : (0 : Int) ≤ M := Int.natCast_nonneg M
  have h' := Int.mul_le_mul hi hi h0 (Int.le_trans h0 hi)
  have e : 4 * ((D : Int) * L) * (4 * ((D : Int) * L)) = 16 * (((D : Int) * D) * ((L : Int) * L)) := by
    iring
  rw [e] at h'
  exact h'

/-! ## `θ(N) ~ N` -/

theorem re_le_norm (X : Cx) : R.Le X.re (norm X) :=
  R.le_trans (R.le_abs_self' _) (abs_re_le _)

theorem K_pos (c : Nat) : (0 : Int) < 64 * ((c : Int)) * ((c : Int)) + 1 := by
  have h := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 64)
    (Int.natCast_nonneg c)) (Int.natCast_nonneg c)
  omega

theorem sq_ge1 {L : Nat} (hL1 : 1 ≤ L) : (1 : Int) ≤ (L : Int) * L := by
  have h := Int.ofNat_le.2 (Nat.mul_le_mul hL1 hL1)
  rw [Int.natCast_mul, Int.natCast_mul] at h
  exact h

/-- The threshold of the upper bound. -/
def NU (D : Nat) : Nat := nC (64 * (D + 1) * (D + 1)) + 3 + 2 * (D + 1)

/-- **The upper bound**: `θ(N) ≤ N + 2⌊N/(D+1)⌋` for `N ≥ NU D`. -/
theorem theta_upper (D : Nat) : ∀ N, NU D ≤ N →
    R.Le (R.theta N) (R.ofQ (mq (N + 2 * (N / (D + 1))))) := by
  have hc := tsum_cauchy (64 * (D + 1) * (D + 1))
  intro N hN
  unfold NU at hN
  generalize nC (64 * (D + 1) * (D + 1)) = n0 at hc hN
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = N / (D + 1) := ⟨_, rfl⟩
  rw [← hL] at hlt
  obtain ⟨hL1, hLN, hNL, _⟩ := floor_facts (by omega) (by omega) hL
  have hθ := R.le_of_lt hlt
  obtain ⟨M', hM'⟩ : ∃ M', M' + 1 = N + L := ⟨N + L - 1, by omega⟩
  have step : ∀ i, i < L → R.Le (R.ofQ (mq L * nq M')) (tI s1 (N - 3 + i)).re := by
    intro i hi
    have e1 : N - 3 + i + 2 + 1 = N + i := by omega
    have hmono : R.Le (R.theta N) (R.theta (N - 3 + i + 2 + 1)) := by
      rw [e1]; exact R.theta_mono N i
    refine tI_big (N - 3 + i) L M' (by omega) (R.le_trans (R.le_of_eqv ?_) (R.le_trans hθ hmono))
    rw [hM']
    exact RE.eqv [] (e1 := .add (.const (mq (N + L))) (.const (mq L)))
      (e2 := .const (mq (N + 2 * L))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring)
  have sg := sum_ge (N - 3) _ L step
  have hcc := hc (N - 3 + L) (N - 3) (by omega) (by omega)
  have hR : R.Le (R.ofQ (mq L * (mq L * nq M')))
      (R.ofQ (invSucc (64 * (D + 1) * (D + 1)) + invSucc (64 * (D + 1) * (D + 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq L * (mq L * nq M')))
      (e2 := .mul (.const (mq L)) (.const (mq L * nq M'))) fun v => by qr2)) (R.le_trans sg
        (R.le_trans (re_le_norm _) (R.le_trans hcc (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc (64 * (D + 1) * (D + 1))))
            (.const (invSucc (64 * (D + 1) * (D + 1)))))
          (e2 := .const (invSucc (64 * (D + 1) * (D + 1)) + invSucc (64 * (D + 1) * (D + 1))))
          fun _ => Q.eqv_refl _)))))
  have hQ := R.ofQ_le_reflect hR
  unfold Q.Le nq invSucc at hQ
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul] at hQ
  push_cast at hQ
  have hM'i : ((M' : Int) + 1) = ((N + L : Nat) : Int) := by rw [← hM']; rfl
  have hb : N + L ≤ 4 * ((D + 1) * L) := by omega
  have hY := sq_bound hb
  have hW : (0 : Int) ≤ (((D + 1 : Nat) : Int) * ((D + 1 : Nat) : Int)) * ((L : Int) * L) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  refine contra_int (X := (L : Int) * L) (K := 64 * ((D + 1 : Nat) : Int) * ((D + 1 : Nat) : Int) + 1)
    (Y := ((M' : Int) + 1) * ((M' : Int) + 1))
    (W := (((D + 1 : Nat) : Int) * ((D + 1 : Nat) : Int)) * ((L : Int) * L))
    (K_pos _) ?_ (by iring) (by rw [hM'i]; exact hY) (sq_ge1 hL1) hW
  push_cast
  iring_nf at hQ ⊢
  exact hQ

/-- The threshold of the lower bound. -/
def NL (D : Nat) : Nat := 2 * (nC (64 * (D + 2) * (D + 2)) + 3) + 2 * (D + 2)

/-- **The lower bound**: `θ(N) ≥ N − 2⌊N/(D+2)⌋` for `N ≥ NL D`. -/
theorem theta_lower (D : Nat) : ∀ N, NL D ≤ N →
    R.Le (R.ofQ (mq (N - 2 * (N / (D + 2))))) (R.theta N) := by
  have hc := tsum_cauchy (64 * (D + 2) * (D + 2))
  intro N hN
  unfold NL at hN
  generalize nC (64 * (D + 2) * (D + 2)) = n0 at hc hN
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = N / (D + 2) := ⟨_, rfl⟩
  rw [← hL] at hlt
  obtain ⟨hL1, hLN, hNL, hDL⟩ := floor_facts (by omega) (by omega) hL
  have h2L : 2 * L ≤ (D + 2) * L := Nat.mul_le_mul_right L (by omega)
  have hθ := R.le_of_lt hlt
  obtain ⟨M', hM'⟩ : ∃ M', M' + 1 = N := ⟨N - 1, by omega⟩
  have step : ∀ i, i < L → R.Le (tI s1 (N - L - 3 + i)).re (-R.ofQ (mq L * nq M')) := by
    intro i hi
    have e1 : N - L - 3 + i + 2 + 1 + (N - (N - L - 3 + i + 2 + 1)) = N := by omega
    have hmono : R.Le (R.theta (N - L - 3 + i + 2 + 1)) (R.theta N) := by
      have := R.theta_mono (N - L - 3 + i + 2 + 1) (N - (N - L - 3 + i + 2 + 1))
      rw [e1] at this; exact this
    refine tI_small (N - L - 3 + i) L M' (by omega) (R.le_trans (R.add_le_add
      (R.le_trans hmono hθ) (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (N - 2 * L))) (.const (mq L)))
        (e2 := .const (mq (N - 2 * L + L))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2
              (by omega))))))
  have sl := sum_le (N - L - 3) _ L step
  have hcc := hc (N - L - 3 + L) (N - L - 3) (by omega) (by omega)
  have hlo : R.Le (-(R.ofQ (invSucc (64 * (D + 2) * (D + 2))) +
      R.ofQ (invSucc (64 * (D + 2) * (D + 2)))))
      (tsum s1 (N - L - 3 + L) + -tsum s1 (N - L - 3)).re :=
    R.le_trans (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv
      (R.abs_neg_eqv _))) (R.le_trans (abs_re_le _) hcc))) (R.le_of_eqv (RE.eqv
        [(tsum s1 (N - L - 3 + L) + -tsum s1 (N - L - 3)).re]
        (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring))
  have hR : R.Le (R.ofQ (mq L * (mq L * nq M')))
      (R.ofQ (invSucc (64 * (D + 2) * (D + 2)) + invSucc (64 * (D + 2) * (D + 2)))) := by
    have h := R.neg_le_neg (R.le_trans hlo sl)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq L * (mq L * nq M')))
      (e2 := .neg (.mul (.const (mq L)) (.neg (.const (mq L * nq M'))))) fun v => by qr2))
      (R.le_trans h (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.neg (.add (.const (invSucc (64 * (D + 2) * (D + 2))))
          (.const (invSucc (64 * (D + 2) * (D + 2)))))))
        (e2 := .const (invSucc (64 * (D + 2) * (D + 2)) + invSucc (64 * (D + 2) * (D + 2))))
        fun v => by qr2)))
  have hQ := R.ofQ_le_reflect hR
  unfold Q.Le nq invSucc at hQ
  simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul] at hQ
  push_cast at hQ
  have hM'i : ((M' : Int) + 1) = (N : Int) := by rw [← hM']; rfl
  have hb : N ≤ 4 * ((D + 2) * L) := by omega
  have hY := sq_bound hb
  have hW : (0 : Int) ≤ (((D + 2 : Nat) : Int) * ((D + 2 : Nat) : Int)) * ((L : Int) * L) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  refine contra_int (X := (L : Int) * L) (K := 64 * ((D + 2 : Nat) : Int) * ((D + 2 : Nat) : Int) + 1)
    (Y := ((M' : Int) + 1) * ((M' : Int) + 1))
    (W := (((D + 2 : Nat) : Int) * ((D + 2 : Nat) : Int)) * ((L : Int) * L))
    (K_pos _) ?_ (by iring) (by rw [hM'i]; exact hY) (sq_ge1 hL1) hW
  push_cast
  iring_nf at hQ ⊢
  exact hQ

/-- **The prime number theorem** (Chebyshev's form, with the modulus `D`):
  `|θ(N) − N| ≤ 2⌊N/(D+2)⌋` for `N ≥ NU (D+1) + NL D` (explicit), i.e. `θ(N) ~ N`. -/
theorem pnt_theta (D : Nat) : ∀ N, NU (D + 1) + NL D ≤ N →
    R.Le (R.abs (R.theta N + -R.ofQ (mq N))) (R.ofQ (mq (2 * (N / (D + 2))))) := by
  intro N hN
  have hu := theta_upper (D + 1) N (by omega)
  have hl := theta_lower D N (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = N / (D + 2) := ⟨_, rfl⟩
  have hA' : N / (D + 1 + 1) = A := hA.symm
  rw [hA'] at hu
  rw [← hA] at hl ⊢
  have hdiv : 2 * A ≤ N := by
    have := Nat.mul_div_le N (D + 2)
    have h' : 2 * A ≤ (D + 2) * A := Nat.mul_le_mul_right _ (by omega)
    rw [← hA] at this; omega
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add hu (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (N + 2 * A))) (.neg (.const (mq N))))
      (e2 := .const (mq (2 * A))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))
  · obtain ⟨B, hB⟩ : ∃ B, B + 2 * A = N := ⟨N - 2 * A, by omega⟩
    have hBe : N - 2 * A = B := by omega
    rw [hBe] at hl
    have hq : Q.Eqv (mq N + -mq B) (mq (2 * A)) := by
      rw [← hB]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; first | iring | (push_cast; iring)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.theta N]
      (e1 := .neg (.add (.var 0) (.neg (.const (mq N)))))
      (e2 := .add (.const (mq N)) (.neg (.var 0))) fun v => by qring)) (R.le_trans
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hl)) (R.le_of_eqv (R.eqv_trans (RE.eqv []
          (e1 := .add (.const (mq N)) (.neg (.const (mq B))))
          (e2 := .const (mq N + -mq B)) fun _ => Q.eqv_refl _) (R.ofQ_eqv hq))))

end Cx

end TDLean.Constructive
