/-
  TDLean.Constructive.CxLipQ -- **sharp Lipschitz constants for polynomials and power series**.

  * `‖p(x) − p(y)‖ ≤ L_r(p) ‖x − y‖` on `‖x‖, ‖y‖ ≤ r`, with the rational Horner constant
    `L_r(c :: p) = r L_r(p) + B_r(p)` (`Cx.evalP_lip`);
  * `Mⁿ ‖xⁿ − yⁿ‖ ≤ tₙ ‖x − y‖` with `tₙ = Mⁿ n rⁿ⁻¹` defined recursively (`Cx.pow_lipM`);
  * for `‖aₙ‖ ≤ C Mⁿ`, the partial sums are `C Σ tₙ`-Lipschitz (`Cx.psumN_lip`), and
    `Σ_{n ≤ N} tₙ ≤ β` for every `N` as soon as `(1+α)q ≤ α` and `(1+α)M ≤ β(1 − q)`, `q = Mr`
    (`Cx.tS_le`) -- the optimal choice is `β = M/(1 − q)²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiPoly
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Polynomials -/

/-- `L_r(p)`: `‖p(x) − p(y)‖ ≤ L_r(p) ‖x − y‖` on `‖x‖, ‖y‖ ≤ r`. -/
def lipP (r : Q) : List CQ → Q
  | [] => 0
  | _ :: cs => r * lipP r cs + bndP r cs

theorem lipq_alg (C x y P P' : Cx) : Eqv ((C + x * P) + -(C + y * P')) (x * (P + -P') + (x + -y) * P') :=
  ⟨RE.eqv [(C).re, (C).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9)))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 9))))))
      fun v => by qrc,
    RE.eqv [(C).re, (C).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 8)))))
      fun v => by qrc⟩

/-- **Polynomials are `L_r(p)`-Lipschitz.** -/
theorem evalP_lip {r : Q} (hr : Q.Le 0 r) {x y : Cx} (hx : R.Le (norm x) (R.ofQ r)) (hy : R.Le (norm y) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (norm (evalP p x + -evalP p y)) (R.ofQ (lipP r p) * norm (x + -y))
  | [] => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.mul_nonneg (R.le_refl _) (norm_nonneg _))
  | c :: cs => by
    have ih := evalP_lip hr hx hy cs
    have hb := evalP_bound hy cs
    refine R.le_of_eqv_of_le (norm_respects (lipq_alg _ _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hx ih (R.ofQ_le hr) (norm_nonneg _)))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hb))) (R.le_of_eqv ?_)))
    exact RE.eqv [norm (x + -y)] (e1 := .add (.mul (.const r) (.mul (.const (lipP r cs)) (.var 0)))
      (.mul (.var 0) (.const (bndP r cs)))) (e2 := .mul (.const (r * lipP r cs + bndP r cs)) (.var 0)) fun v => by qrc

/-! ## Powers, weighted -/

/-- The two copies of `qⁿ` agree. -/
theorem qpw_cx (q : Q) : ∀ n, Cx.qpw q n = Constructive.qpw q n
  | 0 => rfl
  | n + 1 => congrArg (· * q) (qpw_cx q n)

/-- `tₙ = Mⁿ n rⁿ⁻¹`: `t₀ = 0`, `tₙ₊₁ = M (Mr)ⁿ + (Mr) tₙ`. -/
def tM (M r : Q) : Nat → Q
  | 0 => 0
  | n + 1 => M * Constructive.qpw (M * r) n + (M * r) * tM M r n

theorem tM_nonneg {M r : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) : ∀ n, Q.Le 0 (tM M r n)
  | 0 => Q.le_refl _
  | n + 1 => Q.add_nonneg (Q.mul_nonneg hM (qpw_nonneg' (Q.mul_nonneg hM hr) n))
      (Q.mul_nonneg (Q.mul_nonneg hM hr) (tM_nonneg hM hr n))

theorem powd_alg (X Y x y : Cx) : Eqv (X * x + -(Y * y)) (X * (x + -y) + (X + -Y) * y) :=
  ⟨RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 5) (.neg (.var 7)))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 4) (.neg (.var 6))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6)))))
      fun v => by qrc⟩

/-- **`Mⁿ ‖xⁿ − yⁿ‖ ≤ tₙ ‖x − y‖`** on `‖x‖, ‖y‖ ≤ r`. -/
theorem pow_lipM {M r : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) {x y : Cx} (hx : R.Le (norm x) (R.ofQ r))
    (hy : R.Le (norm y) (R.ofQ r)) :
    ∀ n, R.Le (R.ofQ (Constructive.qpw M n) * norm (pow x n + -pow y n)) (R.ofQ (tM M r n) * norm (x + -y))
  | 0 => R.le_trans (R.mul_le_mul_left' (R.ofQ_le (qpw_nonneg' hM 0)) (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))))
      (R.le_of_eqv (RE.eqv [norm (x + -y)] (e1 := .mul (.const (Constructive.qpw M 0)) (.const 0)) (e2 := .mul (.const 0) (.var 0))
        fun v => by qrc))
  | n + 1 => by
    have ih := pow_lipM hM hr hx hy n
    have hA : R.Le (norm (pow x n)) (R.ofQ (Constructive.qpw r n)) := by
      rw [← qpw_cx]; exact norm_pow_le hx n
    have hPn := qpw_nonneg' hM n
    have s1 : R.Le (norm (pow x (n + 1) + -pow y (n + 1)))
        (norm (pow x n) * norm (x + -y) + norm (pow x n + -pow y n) * norm y) :=
      R.le_of_eqv_of_le (norm_respects (powd_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
        (R.add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
    have s2 : R.Le (R.ofQ (Constructive.qpw M n) * norm (pow x n)) (R.ofQ (Constructive.qpw (M * r) n)) :=
      R.le_trans (R.mul_le_mul_left' (R.ofQ_le hPn) hA) (R.le_of_eqv (R.eqv_trans (RE.eqv []
        (e1 := .mul (.const (Constructive.qpw M n)) (.const (Constructive.qpw r n))) (e2 := .const (Constructive.qpw M n * Constructive.qpw r n)) fun _ => Q.eqv_refl _)
        (R.ofQ_eqv (Q.eqv_symm (qpw_mul M r n)))))
    have s3 : R.Le ((R.ofQ (Constructive.qpw M n) * norm (pow x n + -pow y n)) * norm y) ((R.ofQ (tM M r n) * norm (x + -y)) * R.ofQ r) :=
      rmul_le2 ih hy (R.mul_nonneg (R.ofQ_le (tM_nonneg hM hr n)) (norm_nonneg _)) (norm_nonneg _)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hPn hM)) s1) (R.le_trans (R.le_of_eqv ?_)
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le hM) (R.mul_le_mul_nonneg s2 (norm_nonneg (x + -y))))
        (R.mul_le_mul_left' (R.ofQ_le hM) s3)) (R.le_of_eqv ?_)))
    · exact RE.eqv [R.ofQ (Constructive.qpw M n) * norm (pow x n), norm (x + -y), R.ofQ (Constructive.qpw M n) * norm (pow x n + -pow y n), norm y,
          norm (pow x n), norm (pow x n + -pow y n)]
        (e1 := .mul (.const (Constructive.qpw M n * M)) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 3))))
        (e2 := .add (.mul (.const M) (.mul (.mul (.const (Constructive.qpw M n)) (.var 4)) (.var 1)))
          (.mul (.const M) (.mul (.mul (.const (Constructive.qpw M n)) (.var 5)) (.var 3)))) fun v => by qrc
    · exact RE.eqv [norm (x + -y)]
        (e1 := .add (.mul (.const M) (.mul (.const (Constructive.qpw (M * r) n)) (.var 0)))
          (.mul (.const M) (.mul (.mul (.const (tM M r n)) (.var 0)) (.const r))))
        (e2 := .mul (.const (M * Constructive.qpw (M * r) n + (M * r) * tM M r n)) (.var 0)) fun v => by qrc

/-! ## Power series -/

/-- `Σ_{n ≤ N} tₙ`. -/
def tS (M r : Q) : Nat → Q
  | 0 => tM M r 0
  | N + 1 => tS M r N + tM M r (N + 1)

theorem psd_alg (S T a X Y : Cx) : Eqv ((S + a * X) + -(T + a * Y)) ((S + -T) + (a * X + -(a * Y))) :=
  ⟨RE.eqv [(S).re, (S).im, (T).re, (T).im, (a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.add (.var 2) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.neg (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      fun v => by qrc,
    RE.eqv [(S).re, (S).im, (T).re, (T).im, (a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.neg (.add (.var 3) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.neg (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      fun v => by qrc⟩

theorem muld_alg (a X Y : Cx) : Eqv (a * X + -(a * Y)) (a * (X + -Y)) :=
  ⟨RE.eqv [(a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
      fun v => by qrc,
    RE.eqv [(a).re, (a).im, (X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      fun v => by qrc⟩

theorem term_lipM {a : Nat → Cx} {M C r : Q} (hM : Q.Le 0 M) (hC : Q.Le 0 C) (hr : Q.Le 0 r)
    (hA : ∀ n, R.Le (norm (a n)) (R.ofQ (Constructive.qpw M n * C))) {x y : Cx} (hx : R.Le (norm x) (R.ofQ r))
    (hy : R.Le (norm y) (R.ofQ r)) (n : Nat) :
    R.Le (norm (a n * pow x n + -(a n * pow y n))) (R.ofQ (C * tM M r n) * norm (x + -y)) := by
  have p := pow_lipM hM hr hx hy n
  refine R.le_of_eqv_of_le (norm_respects (muld_alg _ _ _)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (hA n) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hC) p) (R.le_of_eqv ?_)))))
  · exact RE.eqv [norm (pow x n + -pow y n)] (e1 := .mul (.const (Constructive.qpw M n * C)) (.var 0))
      (e2 := .mul (.const C) (.mul (.const (Constructive.qpw M n)) (.var 0))) fun v => by qrc
  · exact RE.eqv [norm (x + -y)] (e1 := .mul (.const C) (.mul (.const (tM M r n)) (.var 0)))
      (e2 := .mul (.const (C * tM M r n)) (.var 0)) fun v => by qrc

/-- **The partial sums are `C Σ tₙ`-Lipschitz** for `‖aₙ‖ ≤ C Mⁿ`. -/
theorem psumN_lip {a : Nat → Cx} {M C r : Q} (hM : Q.Le 0 M) (hC : Q.Le 0 C) (hr : Q.Le 0 r)
    (hA : ∀ n, R.Le (norm (a n)) (R.ofQ (Constructive.qpw M n * C))) {x y : Cx} (hx : R.Le (norm x) (R.ofQ r))
    (hy : R.Le (norm y) (R.ofQ r)) :
    ∀ N, R.Le (norm (psumN a x N + -psumN a y N)) (R.ofQ (C * tS M r N) * norm (x + -y))
  | 0 => term_lipM hM hC hr hA hx hy 0
  | N + 1 => by
    have ih := psumN_lip hM hC hr hA hx hy N
    have t := term_lipM hM hC hr hA hx hy (N + 1)
    refine R.le_of_eqv_of_le (norm_respects (psd_alg _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih t) (R.le_of_eqv ?_)))
    exact RE.eqv [norm (x + -y)] (e1 := .add (.mul (.const (C * tS M r N)) (.var 0)) (.mul (.const (C * tM M r (N + 1))) (.var 0)))
      (e2 := .mul (.const (C * (tS M r N + tM M r (N + 1)))) (.var 0)) fun v => by qrc

/-- **`Σ_{n ≤ N} tₙ ≤ β` for every `N`**, from the invariant `Σ + α tₙ + β qⁿ ≤ β`. -/
theorem tS_inv {M r α β : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r)
    (hc1 : Q.Le ((1 + α) * (M * r) + -α) 0) (hc2 : Q.Le ((1 + α) * M + (β * (M * r) + -β)) 0) :
    ∀ N, Q.Le (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N) β
  | 0 => Q.le_of_eqv (show Q.Eqv (0 + α * 0 + β * 1) β by
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
  | N + 1 => by
    have ih := tS_inv hM hr hc1 hc2 N
    have hT := tM_nonneg hM hr N
    have hP := qpw_nonneg' (Q.mul_nonneg hM hr) N
    refine Q.le_trans (R.ofQ_le_reflect ?_) ih
    have k1 : R.Le (R.ofQ ((1 + α) * (M * r) + -α) * R.ofQ (tM M r N)) (R.ofQ 0) :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hc1) (R.ofQ_le hT)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 0) (.const (tM M r N))) (e2 := .const 0) fun v => by qrc))
    have k2 : R.Le (R.ofQ ((1 + α) * M + (β * (M * r) + -β)) * R.ofQ (Constructive.qpw (M * r) N)) (R.ofQ 0) :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hc2) (R.ofQ_le hP)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 0) (.const (Constructive.qpw (M * r) N))) (e2 := .const 0) fun v => by qrc))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N))) (R.add_le_add k1 k2))
      (R.le_of_eqv ?_))
    · show R.Eqv (R.ofQ ((tS M r N + (M * Constructive.qpw (M * r) N + (M * r) * tM M r N)) +
          α * (M * Constructive.qpw (M * r) N + (M * r) * tM M r N) + β * (Constructive.qpw (M * r) N * (M * r)))) _
      exact RE.eqv [] (e1 := .const ((tS M r N + (M * Constructive.qpw (M * r) N + (M * r) * tM M r N)) +
          α * (M * Constructive.qpw (M * r) N + (M * r) * tM M r N) + β * (Constructive.qpw (M * r) N * (M * r))))
        (e2 := .add (.const (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N))
          (.add (.mul (.const ((1 + α) * (M * r) + -α)) (.const (tM M r N)))
            (.mul (.const ((1 + α) * M + (β * (M * r) + -β))) (.const (Constructive.qpw (M * r) N))))) fun v => by qrc
    · exact RE.eqv [] (e1 := .add (.const (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N)) (.add (.const 0) (.const 0)))
        (e2 := .const (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N)) fun v => by qrc

theorem tS_le {M r α β : Q} (hM : Q.Le 0 M) (hr : Q.Le 0 r) (hα : Q.Le 0 α) (hβ : Q.Le 0 β)
    (hc1 : Q.Le ((1 + α) * (M * r) + -α) 0) (hc2 : Q.Le ((1 + α) * M + (β * (M * r) + -β)) 0) (N : Nat) :
    Q.Le (tS M r N) β := by
  refine Q.le_trans ?_ (tS_inv hM hr hc1 hc2 N)
  refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (tS M r N))
    (e2 := .add (.add (.const (tS M r N)) (.const 0)) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg hα (tM_nonneg hM hr N))))
      (R.ofQ_le (Q.mul_nonneg hβ (qpw_nonneg' (Q.mul_nonneg hM hr) N)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (tS M r N)) (.const (α * tM M r N))) (.const (β * Constructive.qpw (M * r) N)))
        (e2 := .const (tS M r N + α * tM M r N + β * Constructive.qpw (M * r) N)) fun v => by qrc))))

end Cx

end TDLean.Constructive
