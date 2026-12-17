/-
  TDLean.Constructive.CxLiRH -- **W1049: Li's criterion, one direction: `(∀ n ≥ 1, λ_n ≥ 0) ⇒ RH`** (move 14, L3).

  Suppose `λ_n ≥ 0` for every `n ≥ 1` and `ξ(2w) = 0` with `Re w ≥ 1/4 + 1/(2d+2)`. Put `s = 2w`, `u = s − 1`,
  `z = u/s` (so `u(1 − z) = z`, `|z|² ≤ 1 − η`, `‖zⁿ‖ ≤ 2ρⁿ`, `Cx.lr_pow`). Then:

  * `Φ_K(z) = Σ_{k ≤ K} c_k z^k` is small: `ξ(1+u) = 0` and `Σ a_j u^j − Φ_K(z)` is the exact remainder of
    `Cx.lp_comp`, so `‖Φ_K(z)‖ ≤ C qᴷ` with `q = ρ(1+β) ≤ 1 − θ`;
  * the reciprocal coefficients satisfy `|d_l| ≤ 4c_l` (`Cx.ld_bd`, this is where `λ ≥ 0` enters), and
    `Σ_{l ≤ K} d_l z^l Φ_{K−l}(z) = 1` (`Cx.lz_one`), so `1 ≤ C′(K+1)qᴷ` for every `K`;
  * Bernoulli (`Cx.lz_bern`) makes this false for `K = 4(C′+1)(t+1)² + 1`.

  Hence no zero of `ξ` has `Re w > 1/4`; by the symmetry `ξ(1/2 − w) = ξ(w)` none has `Re w < 1/4`, so
  **`Cx.li_xi_online : (∀ n ≥ 1, 0 ≤ λ_n) → XiOnLine`** and **`Cx.li_rh : (∀ n ≥ 1, 0 ≤ λ_n) → RiemannHypothesis`**
  (via `Cx.xi_online_rh`, W808). No zero of `ζ`, no Hadamard product and no Pringsheim theorem is used: the
  majorant `|d_n| ≤ 4c_n` replaces the radius-of-convergence argument.

  This is a **reformulation** (one direction of Li's criterion). RH is open: `λ_n ≥ 0` is known for `n ≤ 100`
  in the tower (`Cx.li_pos_100`), not for all `n`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiZero
import TDLean.Constructive.CxRHXi
import TDLean.Constructive.CxLowPt
import TDLean.Constructive.CxFTA
import TDLean.Constructive.CxRoot
import TDLean.Constructive.CxStirSharp
import TDLean.Constructive.CxGauss
import TDLean.Constructive.CxKnData
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxZeta341
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Arithmetic of the final contradiction -/

theorem lr_lzT2 : ∀ K, 2 * lzT K + K = K * K
  | 0 => rfl
  | K + 1 => by
    have ih := lr_lzT2 K
    show 2 * (lzT K + K) + (K + 1) = (K + 1) * (K + 1)
    have e : (K + 1) * (K + 1) = K * K + 2 * K + 1 := by iring
    rw [e]; generalize K * K = Q at ih ⊢; omega

theorem lr_nat (Cn t m : Nat) (hm : m = 4 * ((Cn + 1) * ((t + 1) * (t + 1))) + 1)
    (h : lzT m ≤ Cn * (m + 1) * ((t + 1) * (t + 1))) : False := by
  have hT := lr_lzT2 m
  generalize hY : (t + 1) * (t + 1) = Y at hm h
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos t)
  have hm1 : 1 ≤ m := by omega
  have e1 : m * m = 4 * ((Cn + 1) * Y * m) + m := by
    calc m * m = (4 * ((Cn + 1) * Y) + 1) * m := by rw [← hm]
      _ = 4 * ((Cn + 1) * Y * m) + m := by iring
  have e2 : (Cn + 1) * Y * m = Cn * Y * m + Y * m := by iring
  have e3 : Cn * (m + 1) * Y = Cn * Y * m + Cn * Y := by iring
  have hab : Cn * Y ≤ Cn * Y * m := Nat.le_mul_of_pos_right _ hm1
  have hc : 1 ≤ Y * m := Nat.mul_pos hY1 hm1
  rw [e1, e2] at hT
  rw [e3] at h
  generalize Cn * Y * m = a at hT h hab
  generalize Y * m = c at hT hc
  generalize Cn * Y = b at h hab
  omega

theorem lr_q_le_num {c : Q} (hc : Q.Le 0 c) : Q.Le c (mq c.num.toNat) := by
  have hn : 0 ≤ c.num := by
    have := hc; unfold Q.Le at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this
    omega
  unfold Q.Le mq ofInt; simp only
  rw [Int.toNat_of_nonneg hn]
  have hd : (1 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have := Int.mul_le_mul_of_nonneg_left hd hn
  simpa using this

/-! ## The zero -/

/-- `s = 2w` and `u = s − 1`. -/
abbrev lrS (w : Cx) : Cx := ofR (R.ofQ 2) * w
abbrev lrU (w : Cx) : Cx := lrS w + -ofR (R.ofQ 1)

theorem lr_res (w : Cx) : R.Eqv (lrS w).re (R.ofQ 2 * w.re) :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const 2) (.var 0)) fun v => by qrc

section
variable {w : Cx} {d : Nat} (hl : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re)

include hl in
theorem lr_re_lo : R.Le (R.ofQ (invSucc 1)) (lrS w).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (lr_res w)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .mul (.const 2) (.add (.const (invSucc 3)) (.const 0)))
    fun v => by simp only [RE.ev]; decide)) (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg (2 * d + 1)))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 3)) (.const (invSucc (2 * d + 1)))) (e2 := .const (invSucc 3 + invSucc (2 * d + 1)))
        fun v => Q.eqv_refl _)) hl)))

/-- `s` is apart from `0`. -/
def lrA : Apart0 (lrS w) :=
  ⟨1, R.le_trans (lr_re_lo hl) (R.le_trans (R.le_abs_self' _) (lc_re_le _))⟩

/-- `z = u/s`. -/
abbrev lrZ : Cx := lrU w * inv (lrS w) (lrA hl)

include hl in
/-- **`u(1 − z) = z`.** -/
theorem lr_hzu : Eqv (lrU w * (ofR (R.ofQ 1) + -lrZ hl)) (lrZ hl) := by
  have hI := mul_inv (lrS w) (lrA hl)
  refine eqv_trans (CE.eqv [lrS w, inv (lrS w) (lrA hl)]
    (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.add (.const 1) (.neg (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.mul (.add (.var 0) (.neg (.const 1)))
      (.add (.const 1) (.neg (.mul (.var 0) (.var 1))))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hI)))) ?_
  exact CE.eqv [lrS w, inv (lrS w) (lrA hl)]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.mul (.add (.var 0) (.neg (.const 1)))
      (.add (.const 1) (.neg (.const 1)))))
    (e2 := .mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (fun v => by cering) (fun v => by cering)

/-- The bound `N = 4S²` for `|s|²`, `S = cxM w`. -/
abbrev lrN (w : Cx) : Nat := 4 * cxM w * cxM w

theorem lr_s_norm (w : Cx) : R.Le (norm (lrS w)) (R.ofQ (mq (2 * cxM w))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (t := 2)
    (c := 2) (by decide))) (norm_le_cxM w) (R.ofQ_le (by decide)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 2) (.const (mq (cxM w)))) (e2 := .const (mq (2 * cxM w))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)))

theorem lr_u_norm (w : Cx) : R.Le (norm (lrU w)) (R.ofQ (mq (2 * cxM w + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (lr_s_norm w) (R.le_of_eqv (R.eqv_trans (norm_neg _)
    (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (2 * cxM w))) (.const 1)) (e2 := .const (mq (2 * cxM w + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Int.natCast_add,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))

theorem lr_s_nsq (w : Cx) : R.Le (normSq (lrS w)) (R.ofQ (mq (lrN w))) :=
  R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 (lr_s_norm w) (lr_s_norm w) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * cxM w))) (.const (mq (2 * cxM w))))
      (e2 := .const (mq (lrN w))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

/-- `η = 1/((d+1)(N+1))`. -/
abbrev lrE (d N : Nat) : Q := invSucc d * invSucc N

include hl in
/-- **`|z|² ≤ 1 − η`.** -/
theorem lr_nsq : R.Le (normSq (lrZ hl)) (R.ofQ 1 + -R.ofQ (lrE d (lrN w))) := by
  have hsI := normSq_inv_mul (lrS w) (lrA hl)
  have hI0 := normSq_nonneg (inv (lrS w) (lrA hl))
  -- |I|² ≥ 1/(N+1)
  have hI : R.Le (R.ofQ (invSucc (lrN w))) (normSq (inv (lrS w) (lrA hl))) := by
    have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (lrN w + 1)) * normSq (inv (lrS w) (lrA hl))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm hsI)) (R.mul_le_mul_nonneg (R.le_trans (lr_s_nsq w) (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only; push_cast; omega))) hI0)
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (lrN w)))
      (e2 := .mul (.const (invSucc (lrN w))) (.const 1)) fun v => by qrc)) (R.mul_le_mul_left' (R.ofQ_le
        (invSucc_nonneg _)) h1)) (R.le_of_eqv ?_)
    refine RE.eqv [normSq (inv (lrS w) (lrA hl))] (e1 := .mul (.const (invSucc (lrN w))) (.mul (.const (mq (lrN w + 1)))
      (.var 0))) (e2 := .var 0) fun v => ?_
    simp only [RE.ev]; generalize v 0 = x; generalize lrN w = N
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  -- D = 2 Re s − 1 ≥ 1/(d+1)
  have h1 : R.Le (R.ofQ 2 * R.ofQ (invSucc 3 + invSucc (2 * d + 1))) (lrS w).re :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hl) (R.le_of_eqv (R.eqv_symm (lr_res w)))
  have hD : R.Le (R.ofQ (invSucc d)) (R.ofQ (mq 2) * (lrS w).re + -R.ofQ 1) := by
    refine R.le_trans ?_ (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h1) (R.le_refl _))
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc d))
        (e2 := .add (.const (invSucc d)) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _)
          (R.ofQ_le (invSucc_nonneg d)))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc d)) (.const (invSucc d)))
            (e2 := .add (.mul (.const (mq 2)) (.mul (.const 2) (.const (invSucc 3 + invSucc (2 * d + 1)))))
              (.neg (.const 1))) fun v => ?_))
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
      neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have hD0 : R.Le (R.ofQ 0) (R.ofQ (invSucc d)) := R.ofQ_le (invSucc_nonneg d)
  -- |z|² = |u|²|I|² = (|s|² − D)|I|² = 1 − D|I|²
  have eu : R.Eqv (normSq (lrU w)) (normSq (lrS w) + -(R.ofQ (mq 2) * (lrS w).re + -R.ofQ 1)) :=
    RE.eqv [(lrS w).re, (lrS w).im]
      (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
        (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.const 1))))) fun v => by qrc
  refine R.le_of_eqv_of_le (R.eqv_trans (normSq_mul _ _) (R.mul_respects eu (R.eqv_refl _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (lrS w), R.ofQ (mq 2) * (lrS w).re + -R.ofQ 1, normSq (inv (lrS w) (lrA hl))]
    (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qring)) ?_
  refine R.add_le_add (R.le_of_eqv hsI) (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (lrE d (lrN w))) (e2 := .mul (.const (invSucc d)) (.const (invSucc (lrN w)))) fun v => by qrc))
    (rmul_le2 hD hI (R.le_trans hD0 hD) (R.ofQ_le (invSucc_nonneg _)))))

/-- `θ = 1/(t+1)`, `t + 1 = 4(d+1)(N+1)`, so `4θ = η`. -/
abbrev lrT (d N : Nat) : Nat := 4 * (d * N + d + N) + 3

/-- `ρ = 1 − 2θ`. -/
abbrev lrR (d N : Nat) : Q := 1 + -(mq 2 * invSucc (lrT d N))

theorem lr_rho_nonneg (d N : Nat) : R.Le (R.ofQ 0) (R.ofQ (lrR d N)) := by
  have h : Q.Le (invSucc (lrT d N)) (invSucc 3) := invSucc_anti (Nat.le_add_left 3 _)
  refine R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (1 + -(mq 2 * invSucc 3)))) (R.le_of_eqv (RE.eqv []
    (e1 := .const (1 + -(mq 2 * invSucc 3))) (e2 := .add (.const 1) (.neg (.mul (.const (mq 2))
    (.const (invSucc 3))))) fun v => by qrc))) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le h)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 1) (.neg (.mul (.const (mq 2)) (.const (invSucc (lrT d N))))))
        (e2 := .const (lrR d N)) fun v => by qrc)))

theorem lr_rho_le1 (d N : Nat) : R.Le (R.ofQ (lrR d N)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lrR d N)) (e2 := .add (.const 1)
    (.neg (.mul (.const (mq 2)) (.const (invSucc (lrT d N)))))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2))
      (R.ofQ_le (invSucc_nonneg _))))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0)))
        (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))

include hl in
/-- **`‖zⁿ‖ ≤ 2ρⁿ`** (`ℓ¹` norm, from the Euclidean bound `|z|² ≤ 1 − η ≤ ρ²`). -/
theorem lr_pow (n : Nat) : R.Le (norm (pow (lrZ hl) n)) (R.ofQ (mq 2) * R.pw (R.ofQ (lrR d (lrN w))) n) := by
  have hρ0 := lr_rho_nonneg d (lrN w)
  have hz := lr_nsq hl
  -- 1 − η ≤ ρ²
  have hρ2 : R.Le (R.ofQ 1 + -R.ofQ (lrE d (lrN w))) (R.ofQ (lrR d (lrN w)) * R.ofQ (lrR d (lrN w))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (lrE d (lrN w)))))
      (e2 := .add (.mul (.const (lrR d (lrN w))) (.const (lrR d (lrN w)))) (.neg (.mul (.mul (.const (mq 2))
        (.const (invSucc (lrT d (lrN w))))) (.mul (.const (mq 2)) (.const (invSucc (lrT d (lrN w)))))))) fun v => ?_))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_self_nonneg _))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.mul (.const (lrR d (lrN w))) (.const (lrR d (lrN w)))) (.neg (.const 0)))
        (e2 := .mul (.const (lrR d (lrN w))) (.const (lrR d (lrN w)))) fun v => by qrc)))
    simp only [RE.ev]; generalize lrN w = N
    unfold Q.Eqv lrR lrE lrT mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hsq : R.Le (normSq (pow (lrZ hl) n)) (R.pw (R.ofQ (lrR d (lrN w))) n * R.pw (R.ofQ (lrR d (lrN w))) n) :=
    R.le_trans (R.le_of_eqv (normSq_pow _ n)) (R.le_trans (R.pw_mono (normSq_nonneg _) (R.le_trans hz hρ2) n)
      (R.le_of_eqv (R.pw_mul _ _ n)))
  have hp0 := R.pw_nonneg hρ0 n
  refine le_of_sq_le_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hp0) (norm_nonneg _) (R.le_trans (norm_sq_le_two _)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hsq) ?_))
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (lrR d (lrN w))) n]
    (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.var 0))) (e2 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.var 0)))
      (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2))
        hp0) hp0))) (R.le_of_eqv ?_)
  exact RE.eqv [R.pw (R.ofQ (lrR d (lrN w))) n] (e1 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.var 0)))
    (.mul (.mul (.const (mq 2)) (.var 0)) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))) fun v => by qrc

end

/-! ## Constants -/

theorem lr_bU {p U : Nat} (h : U ≤ p) : R.Le (R.ofQ (lcB p) * R.ofQ (mq U)) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (lcB p)) (.const (mq U))) (e2 := .const (lcB p * mq U))
    fun v => Q.eqv_refl _)) (R.ofQ_le (by
      unfold Q.Le lcB invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))

theorem lr_bt {p t : Nat} (h : t ≤ p) : R.Le (R.ofQ (lcB p)) (R.ofQ (invSucc t)) :=
  R.ofQ_le (by unfold Q.Le lcB invSucc; simp only [mul_num, mul_den]; push_cast; omega)

/-- `q = ρ(1+β)`. -/
abbrev lrQ (d N p : Nat) : R := R.ofQ (lrR d N) * (R.ofQ 1 + R.ofQ (lcB p))

theorem lr_q1 {d N p : Nat} (hb : R.Le (R.ofQ (lcB p)) (R.ofQ (invSucc (lrT d N)))) :
    R.Le (lrQ d N p) (R.ofQ (1 + -invSucc (lrT d N))) := by
  have hρ0 := lr_rho_nonneg d N
  have hb0 := R.ofQ_le (lc_B_nonneg p)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (lrR d N), R.ofQ (lcB p)] (e1 := .mul (.var 0) (.add (.const 1) (.var 1)))
    (e2 := .add (.var 0) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_nonneg (lr_rho_le1 d N) hb0)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (lcB p)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) hb)))
    (R.le_of_eqv ?_)
  refine RE.eqv [] (e1 := .add (.const (lrR d N)) (.const (invSucc (lrT d N)))) (e2 := .const (1 + -invSucc (lrT d N)))
    fun v => ?_
  simp only [RE.ev]; unfold lrR; generalize lrT d N = T
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lr_qh (d N p : Nat) : R.Le (R.ofQ (invSucc 1)) (lrQ d N p) := by
  have h : Q.Le (invSucc (lrT d N)) (invSucc 3) := invSucc_anti (Nat.le_add_left 3 _)
  have hρ : R.Le (R.ofQ (invSucc 1)) (R.ofQ (lrR d N)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.mul (.const (mq 2))
      (.const (invSucc 3))))) fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le h)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const 1) (.neg (.mul (.const (mq 2)) (.const (invSucc (lrT d N))))))
          (e2 := .const (lrR d N)) fun v => by qrc)))
  refine R.le_trans hρ (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (lrR d N)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qrc)) (R.mul_le_mul_left' (lr_rho_nonneg d N) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.ofQ_le (lc_B_nonneg p)))

theorem lr_half_pw {q : R} (hq : R.Le (R.ofQ (invSucc 1)) q) (n : Nat) :
    R.Le (R.ofQ (liPq (invSucc 1) n)) (R.ofQ (mq 2) * R.pw q (n + 1)) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (li_pw_ofQ _ n)) (RE.eqv [R.pw (R.ofQ (invSucc 1)) n]
    (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc 1)))) fun v => by qrc)))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.pw_mono (R.ofQ_le (invSucc_nonneg 1)) hq (n + 1)))

theorem liSum_constE (c : R) : ∀ n, R.Eqv (liSum (fun _ => c) n) (R.ofQ (mq n) * c)
  | 0 => RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrc
  | n + 1 => R.eqv_trans (R.add_respects (liSum_constE c n) (R.eqv_refl _)) (RE.eqv [c]
      (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring)

/-! ## No zero to the right of the line -/

/-- **No zero of `ξ` with `Re w ≥ 1/4 + 1/(2d+2)` when every `λ_n ≥ 0`.** -/
theorem li_nozero (hL : ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n)) (d : Nat) {w : Cx}
    (hl : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  -- parameters
  have hU := lr_u_norm w
  have hzu := lr_hzu hl
  have hpow := lr_pow hl
  have hUp : 2 * cxM w + 1 ≤ (lrT d (lrN w) + 1) * (2 * cxM w + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have htp : lrT d (lrN w) ≤ (lrT d (lrN w) + 1) * (2 * cxM w + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  generalize hpd : (lrT d (lrN w) + 1) * (2 * cxM w + 1) = p at hUp htp
  have hbU := lr_bU hUp
  have hq1 := lr_q1 (lr_bt (t := lrT d (lrN w)) htp)
  have hqh := lr_qh d (lrN w) p
  have hq0 : R.Le (R.ofQ 0) (lrQ d (lrN w) p) := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hqh
  have hρ0 := lr_rho_nonneg d (lrN w)
  have hρ1 := lr_rho_le1 d (lrN w)
  have hb0 := R.ofQ_le (lc_B_nonneg p)
  have h1b : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (lcB p)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide)) hb0)
  have hAB : Q.Le 0 (lcA p * lcB p) := Q.mul_nonneg (lc_A_nonneg p) (lc_B_nonneg p)
  have hqpw : ∀ n, R.Eqv (R.pw (R.ofQ (lrR d (lrN w))) n * R.pw (R.ofQ 1 + R.ofQ (lcB p)) n) (R.pw (lrQ d (lrN w) p) n) :=
    fun n => R.eqv_symm (R.pw_mul _ _ n)
  -- the zero: ξ(1 + u) = 0
  have e1 : Eqv (Xi (hf + lxP (lrU w))) (ofR (R.ofQ 0)) := by
    refine eqv_trans (Xi_respects ?_) h0
    exact CE.eqv [w] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.add (.mul (.const 2) (.var 0))
      (.neg (.const 1))))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  -- constants
  have hB0 : Q.Le 0 (1 + mq 2 * (lcA p * lcB p)) := Q.add_nonneg (by decide) (Q.mul_nonneg (ofInt_nonneg 2) hAB)
  have hC2 : Q.Le 0 (mq 2 * lxC (2 * cxM w + 1) + mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p)) :=
    Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (ofInt_nonneg _)) (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 4)
      (ofInt_nonneg _)) hAB)
  generalize hC2d : mq 2 * lxC (2 * cxM w + 1) + mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p) = C2 at hC2
  generalize hB0d : 1 + mq 2 * (lcA p * lcB p) = B0 at hB0
  -- Φ_m for m ≥ 2
  have hPhi2 : ∀ K, R.Le (norm (lzPhi (lrZ hl) (K + 2))) (R.ofQ C2 * R.pw (lrQ d (lrN w) p) (K + 2)) := by
    intro K
    have hX := li_xi_ser (lrU w) hU K
    have hC := lp_comp p hzu hU hbU (K + 2)
    have hN : R.Eqv (norm (Xi (hf + lxP (lrU w)))) (R.ofQ 0) :=
      R.eqv_trans (norm_respects e1) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
    refine R.le_of_eqv_of_le (norm_respects (CE.eqv [Xi (hf + lxP (lrU w)), dsum (fun j => ofR (xiA j) * pow (lrU w) j) (K + 2),
      lzPhi (lrZ hl) (K + 2)] (e1 := .var 2) (e2 := .add (.neg (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))))
        (.var 0)) (fun v => by cering) (fun v => by cering)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (norm_add_le _ _))
        (R.le_of_eqv hN)) ?_))
    -- the two pieces
    have b1 : R.Le (R.ofQ (lxC (2 * cxM w + 1) * liPq (invSucc 1) (K + 1)))
        (R.ofQ (mq 2 * lxC (2 * cxM w + 1)) * R.pw (lrQ d (lrN w) p) (K + 2)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lxC (2 * cxM w + 1) * liPq (invSucc 1) (K + 1)))
        (e2 := .mul (.const (lxC (2 * cxM w + 1))) (.const (liPq (invSucc 1) (K + 1)))) fun v => Q.eqv_refl _))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (lr_half_pw hqh (K + 1))) (R.le_of_eqv (RE.eqv
          [R.pw (lrQ d (lrN w) p) (K + 2)] (e1 := .mul (.const (lxC (2 * cxM w + 1))) (.mul (.const (mq 2)) (.var 0)))
          (e2 := .mul (.const (mq 2 * lxC (2 * cxM w + 1))) (.var 0)) fun v => by qrc)))
    have b2 : R.Le (norm (pow (lrZ hl) (K + 2 + 1)) * (R.ofQ (mq (1 + (2 * cxM w + 1))) * (R.ofQ (mq 2 * lcA p * lcB p) *
        R.pw (R.ofQ 1 + R.ofQ (lcB p)) (K + 2))))
        (R.ofQ (mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p)) * R.pw (lrQ d (lrN w) p) (K + 2)) := by
      have hp3 : R.Le (norm (pow (lrZ hl) (K + 2 + 1))) (R.ofQ (mq 2) * R.pw (R.ofQ (lrR d (lrN w))) (K + 2)) :=
        R.le_trans (hpow (K + 2 + 1)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans
          (R.mul_le_mul_left' (R.pw_nonneg hρ0 _) hρ1) (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (lrR d (lrN w))) (K + 2)]
            (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))))
      refine R.le_trans (R.mul_le_mul_nonneg hp3 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg
        (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (lc_A_nonneg p)) (lc_B_nonneg p))) (R.pw_nonneg h1b _))))
        (R.le_of_eqv ?_)
      refine R.eqv_trans (RE.eqv [R.pw (R.ofQ (lrR d (lrN w))) (K + 2), R.pw (R.ofQ 1 + R.ofQ (lcB p)) (K + 2)]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq (1 + (2 * cxM w + 1))))
          (.mul (.const (mq 2 * lcA p * lcB p)) (.var 1))))
        (e2 := .mul (.const (mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p))) (.mul (.var 0) (.var 1))) fun v => ?_)
        (R.mul_respects (R.eqv_refl _) (hqpw (K + 2)))
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize lcA p = A; generalize lcB p = B
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_trans hX b1) (R.le_trans hC b2)) (R.le_refl _)) (R.le_of_eqv ?_)
    rw [← hC2d]
    exact RE.eqv [R.pw (lrQ d (lrN w) p) (K + 2)] (e1 := .add (.add (.mul (.const (mq 2 * lxC (2 * cxM w + 1))) (.var 0))
      (.mul (.const (mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p))) (.var 0))) (.const 0))
      (e2 := .mul (.const (mq 2 * lxC (2 * cxM w + 1) + mq 4 * mq (1 + (2 * cxM w + 1)) * (lcA p * lcB p))) (.var 0))
      fun v => by qrc
  -- Φ₀, Φ₁
  have hPhi01 : ∀ m, m ≤ 1 → R.Le (norm (lzPhi (lrZ hl) m)) (R.ofQ B0) := by
    have h0' : R.Le (norm (lzPhi (lrZ hl) 0)) (R.ofQ 1) := by
      show R.Le (norm (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1))) _
      exact R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (fe4_rr_alg _ _)) (R.eqv_trans (norm_ofR _)
        (R.abs_of_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le (by decide))))))) (R.le_of_eqv_of_le
          (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) fun v => by
            simp only [RE.ev]; decide) (R.ofQ_le (by decide)))
    intro m hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
    · rw [h]; refine R.le_trans h0' (R.ofQ_le ?_); rw [← hB0d]
      exact Q.le_trans (by decide : Q.Le 1 (1 + 0)) (Q.add_le_add (Q.le_refl 1) (Q.mul_nonneg (ofInt_nonneg 2) hAB))
    · rw [h]
      show R.Le (norm (lzPhi (lrZ hl) 0 + ofR (cPhi 1) * pow (lrZ hl) 1)) _
      have hc1 : R.Le (R.abs (cPhi (0 + 1))) (R.ofQ (lcA p * lcB p)) :=
        R.le_trans (lc_cPhi_bd p 0) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (lcA p * lcB p)) (.const 1))
          (e2 := .const (lcA p * lcB p)) fun v => by qrc))
      have hz1 : R.Le (norm (pow (lrZ hl) 1)) (R.ofQ (mq 2)) :=
        R.le_trans (hpow 1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans
          (R.le_of_eqv (RE.eqv [R.ofQ (lrR d (lrN w))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))
          hρ1)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by
            simp only [RE.ev]; decide)))
      refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0' (R.le_trans (norm_mul_le _ _)
        (rmul_le2 (R.le_of_eqv_of_le (norm_ofR _) hc1) hz1 (R.ofQ_le hAB) (norm_nonneg _)))) (R.le_of_eqv ?_))
      rw [← hB0d]
      exact RE.eqv [] (e1 := .add (.const 1) (.mul (.const (lcA p * lcB p)) (.const (mq 2))))
        (e2 := .const (1 + mq 2 * (lcA p * lcB p))) fun v => by
          simp only [RE.ev]; generalize lcA p * lcB p = X; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring
  -- all m
  have hC20 : R.Le (R.ofQ 0) (R.ofQ C2) := R.ofQ_le hC2
  have hB00 : R.Le (R.ofQ 0) (R.ofQ B0) := R.ofQ_le hB0
  have hle_add : ∀ a b : R, R.Le (R.ofQ 0) b → R.Le a (a + b) := fun a b hb =>
    R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) hb)
  have h2B0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ B0) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hB00
  have hC40 : R.Le (R.ofQ 0) (R.ofQ C2 + R.ofQ (mq 2) * R.ofQ B0) := R.le_trans hC20 (hle_add _ _ h2B0)
  have hB2 : R.Le (R.ofQ B0) (R.ofQ C2 + R.ofQ (mq 2) * R.ofQ B0) :=
    R.le_trans (R.le_trans (hle_add _ _ hB00) (R.le_of_eqv (RE.eqv [R.ofQ B0] (e1 := .add (.var 0) (.var 0))
      (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc))) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq 2) * R.ofQ B0]
        (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc)) (R.add_le_add hC20 (R.le_refl _)))
  have hPhi : ∀ m, R.Le (norm (lzPhi (lrZ hl) m)) ((R.ofQ C2 + R.ofQ (mq 2) * R.ofQ B0) * R.pw (lrQ d (lrN w) p) m) := by
    intro m
    match m with
    | K + 2 => exact R.le_trans (hPhi2 K) (R.mul_le_mul_nonneg (hle_add _ _ h2B0) (R.pw_nonneg hq0 _))
    | 0 => exact R.le_trans (hPhi01 0 (Nat.zero_le _)) (R.le_trans hB2 (R.le_of_eqv (RE.eqv
        [R.ofQ C2 + R.ofQ (mq 2) * R.ofQ B0] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc)))
    | 0 + 1 =>
      refine R.le_trans (hPhi01 1 (Nat.le_refl _)) (R.le_trans ?_ (R.mul_le_mul_left' hC40 (R.le_trans hqh
        (R.le_of_eqv (RE.eqv [lrQ d (lrN w) p] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)))))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ B0] (e1 := .var 0) (e2 := .mul (.mul (.const (mq 2)) (.var 0))
        (.const (invSucc 1))) fun v => by qrc)) (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv
          [R.ofQ (mq 2) * R.ofQ B0] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
            (R.add_le_add hC20 (R.le_refl _))) (R.ofQ_le (invSucc_nonneg 1)))
  generalize hC4d : R.ofQ C2 + R.ofQ (mq 2) * R.ofQ B0 = C4 at hPhi hC40
  -- the coefficients of φ and of 1/φ
  have hAB0 : R.Le (R.ofQ 0) (R.ofQ (lcA p * lcB p)) := R.ofQ_le hAB
  have hA10 : R.Le (R.ofQ 0) (R.ofQ (lcA p * lcB p) + R.ofQ 1) := R.le_trans hAB0 (hle_add _ _ (R.ofQ_le (by decide)))
  have hpw1 : ∀ k, R.Le (R.pw (R.ofQ 1 + R.ofQ (lcB p)) k) (R.pw (R.ofQ 1 + R.ofQ (lcB p)) (k + 1)) := fun k =>
    R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ 1 + R.ofQ (lcB p)) k] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qrc)) (R.mul_le_mul_left' (R.pw_nonneg h1b k) (hle_add _ _ hb0))
  have hc : ∀ l, R.Le (R.abs (cPhi l)) ((R.ofQ (lcA p * lcB p) + R.ofQ 1) * R.pw (R.ofQ 1 + R.ofQ (lcB p)) l) := by
    intro l
    match l with
    | 0 =>
      show R.Le (R.abs (R.ofQ (invSucc 1))) _
      refine R.le_trans (R.abs_ofQ_le (c := 1) (by decide)) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by simp only [RE.ev]; decide))
          (R.add_le_add hAB0 (R.le_refl _))) (R.le_of_eqv (RE.eqv [R.ofQ (lcA p * lcB p) + R.ofQ 1] (e1 := .var 0)
            (e2 := .mul (.var 0) (.const 1)) fun v => by qrc)))
    | k + 1 =>
      exact R.le_trans (lc_cPhi_bd p k) (R.le_trans (R.mul_le_mul_left' hAB0 (hpw1 k)) (R.mul_le_mul_nonneg
        (hle_add _ _ (R.ofQ_le (by decide))) (R.pw_nonneg h1b _)))
  have hd : ∀ l, R.Le (R.abs (ldD l)) (R.ofQ (mq 4) * ((R.ofQ (lcA p * lcB p) + R.ofQ 1) *
      R.pw (R.ofQ 1 + R.ofQ (lcB p)) l)) := fun l =>
    R.le_trans (ld_bd hL l) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) (R.le_trans (R.le_abs_self' _) (hc l)))
  generalize hA1d : R.ofQ (lcA p * lcB p) + R.ofQ 1 = A1 at hd hA10
  -- each term of the Cauchy identity
  have hterm : ∀ m l, l ≤ m → R.Le (norm ((ofR (ldD l) * pow (lrZ hl) l) * lzPhi (lrZ hl) (m - l)))
      ((R.ofQ (mq 8) * A1 * C4) * R.pw (lrQ d (lrN w) p) m) := by
    intro m l hl'
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2
      (R.le_of_eqv_of_le (norm_ofR _) (hd l)) (hpow l) (R.le_trans (R.abs_nonneg _) (hd l)) (norm_nonneg _)))
      (hPhi (m - l)) (R.mul_nonneg (R.le_trans (R.abs_nonneg _) (hd l)) (R.le_trans (norm_nonneg _) (hpow l)))
      (norm_nonneg _)) (R.le_of_eqv ?_))
    have hpa := R.pw_add (lrQ d (lrN w) p) l (m - l)
    rw [show l + (m - l) = m by omega] at hpa
    refine R.eqv_trans (RE.eqv [A1, C4, R.pw (R.ofQ 1 + R.ofQ (lcB p)) l, R.pw (R.ofQ (lrR d (lrN w))) l,
      R.pw (lrQ d (lrN w) p) (m - l)]
      (e1 := .mul (.mul (.mul (.const (mq 4)) (.mul (.var 0) (.var 2))) (.mul (.const (mq 2)) (.var 3)))
        (.mul (.var 1) (.var 4)))
      (e2 := .mul (.mul (.mul (.const (mq 8)) (.var 0)) (.var 1)) (.mul (.mul (.var 3) (.var 2)) (.var 4))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = e
        generalize v 4 = f; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) ?_
    exact R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (hqpw l) (R.eqv_refl _)) (R.eqv_symm hpa))
  -- 1 ≤ (m+1)·K₈·qᵐ
  have hsum : ∀ m, R.Le (R.ofQ 1) (R.ofQ (mq (m + 1)) * ((R.ofQ (mq 8) * A1 * C4) * R.pw (lrQ d (lrN w) p) m)) := by
    intro m
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (lz_one (lrZ hl) m)) (R.eqv_trans
      (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))))) (R.le_trans (lp_esum_norm (m + 1)
        (g := fun _ => (R.ofQ (mq 8) * A1 * C4) * R.pw (lrQ d (lrN w) p) m) fun l hl' => hterm m l (by omega))
        (R.le_of_eqv (liSum_constE _ _)))
  -- Bernoulli
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (lrT d (lrN w)))) := R.ofQ_le (invSucc_nonneg _)
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * A1 * C4) := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hA10) hC40
  have hfin : ∀ m, R.Le (R.ofQ (mq (lzT m)) * (R.ofQ (invSucc (lrT d (lrN w))) * R.ofQ (invSucc (lrT d (lrN w)))))
      (R.ofQ (mq (m + 1)) * (R.ofQ (mq 8) * A1 * C4)) := by
    intro m
    have hb := lz_bern hx0 m
    have hpl0 := R.pw_nonneg (R.le_trans hx0 (hle_add _ _ hx0) |> fun h => R.le_trans (R.ofQ_le (by decide :
      Q.Le 0 1)) (hle_add _ _ hx0)) m
    -- (1−θ)(1+θ) ≤ 1
    have hθ1 : R.Le (R.ofQ 0) (R.ofQ (1 + -invSucc (lrT d (lrN w)))) := R.le_trans hq0 hq1
    have hprod : R.Le (R.pw (R.ofQ (1 + -invSucc (lrT d (lrN w)))) m * R.pw (R.ofQ 1 + R.ofQ (invSucc (lrT d (lrN w)))) m)
        (R.ofQ 1) := by
      refine R.le_of_eqv_of_le (R.eqv_symm (R.pw_mul _ _ m)) (R.le_trans (R.pw_mono (R.mul_nonneg hθ1
        (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) (hle_add _ _ hx0))) ?_ m) (R.le_of_eqv (R.pw_one m)))
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (1 + -invSucc (lrT d (lrN w))))
        (.add (.const 1) (.const (invSucc (lrT d (lrN w))))))
        (e2 := .add (.const 1) (.neg (.mul (.const (invSucc (lrT d (lrN w)))) (.const (invSucc (lrT d (lrN w))))))) fun v => by
          simp only [RE.ev]; generalize invSucc (lrT d (lrN w)) = y; unfold Q.Eqv
          simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring)) ?_
      exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_self_nonneg _))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
    have hs := hsum m
    -- T θ² ≤ 1 + mθ + Tθ² ≤ (1+θ)^m ≤ (m+1)K₈ qᵐ (1+θ)^m ≤ (m+1)K₈
    have hT : R.Le (R.ofQ (mq (lzT m)) * (R.ofQ (invSucc (lrT d (lrN w))) * R.ofQ (invSucc (lrT d (lrN w)))))
        (R.pw (R.ofQ 1 + R.ofQ (invSucc (lrT d (lrN w)))) m) := by
      refine R.le_trans ?_ hb
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (lzT m)) * (R.ofQ (invSucc (lrT d (lrN w))) *
        R.ofQ (invSucc (lrT d (lrN w))))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
        (R.add_le_add (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) (hle_add _ _ (R.mul_nonneg (R.ofQ_le
          (ofInt_nonneg _)) hx0))) (R.le_refl _))
    refine R.le_trans hT (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ 1 + R.ofQ (invSucc (lrT d (lrN w)))) m]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)) (R.mul_le_mul_nonneg hs hpl0)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq 8) * A1 * C4, R.pw (lrQ d (lrN w) p) m,
      R.pw (R.ofQ 1 + R.ofQ (invSucc (lrT d (lrN w)))) m]
      (e1 := .mul (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) (.var 2))
      (e2 := .mul (.mul (.const (mq (m + 1))) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qring)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hK0) (R.le_trans
      (R.mul_le_mul_nonneg (R.pw_mono hq0 hq1 m) hpl0) hprod)) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (mq 8) * A1 * C4] (e1 := .mul (.mul (.const (mq (m + 1))) (.var 0)) (.const 1))
      (e2 := .mul (.const (mq (m + 1))) (.var 0)) fun v => by qrc
  -- the constant as a natural number
  have hKq : R.Eqv (R.ofQ (mq 8) * A1 * C4)
      (R.ofQ (mq 8 * (lcA p * lcB p + 1) * (C2 + mq 2 * B0))) := by
    rw [← hA1d, ← hC4d]
    exact RE.eqv [] (e1 := .mul (.mul (.const (mq 8)) (.add (.const (lcA p * lcB p)) (.const 1)))
      (.add (.const C2) (.mul (.const (mq 2)) (.const B0))))
      (e2 := .const (mq 8 * (lcA p * lcB p + 1) * (C2 + mq 2 * B0))) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _
  have hKn := lr_q_le_num (c := mq 8 * (lcA p * lcB p + 1) * (C2 + mq 2 * B0))
    (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 8) (Q.add_nonneg hAB (by decide))) (Q.add_nonneg hC2
      (Q.mul_nonneg (ofInt_nonneg 2) hB0)))
  generalize (mq 8 * (lcA p * lcB p + 1) * (C2 + mq 2 * B0)).num.toNat = Cn at hKn
  generalize hm : 4 * ((Cn + 1) * ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1))) + 1 = m
  have hf := R.le_trans (hfin m) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le hKq
    (R.ofQ_le hKn)))
  -- clear the denominators θ² = 1/(t+1)²
  have hf2 : R.Le (R.ofQ (mq (lzT m))) (R.ofQ (mq (Cn * (m + 1) * ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1))))) := by
    have := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1)))) hf
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv this ?_)
    · refine RE.eqv [] (e1 := .const (mq (lzT m))) (e2 := .mul (.const (mq ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1))))
        (.mul (.const (mq (lzT m))) (.mul (.const (invSucc (lrT d (lrN w)))) (.const (invSucc (lrT d (lrN w))))))) fun v => ?_
      simp only [RE.ev]; generalize lrT d (lrN w) = T; generalize lzT m = L
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
    · refine RE.eqv [] (e1 := .mul (.const (mq ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1)))) (.mul (.const (mq (m + 1)))
        (.const (mq Cn)))) (e2 := .const (mq (Cn * (m + 1) * ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1))))) fun v => ?_
      simp only [RE.ev]; generalize lrT d (lrN w) = T
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring
  have hq := R.ofQ_le_reflect hf2
  have hle : lzT m ≤ Cn * (m + 1) * ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1)) := by
    generalize Cn * (m + 1) * ((lrT d (lrN w) + 1) * (lrT d (lrN w) + 1)) = B at hq ⊢
    generalize lzT m = L at hq ⊢
    unfold Q.Le mq ofInt at hq; simp only at hq; omega
  exact lr_nat Cn (lrT d (lrN w)) m hm.symm hle

/-- **`(∀ n ≥ 1, λ_n ≥ 0)` ⇒ every zero of `ξ` lies on the critical line.** -/
theorem li_xi_online (hL : ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n)) : XiOnLine := by
  intro w h0
  refine R.le_antisymm (R.le_of_not_lt fun h => ?_) (R.le_of_not_lt fun h => ?_)
  · have hg := gd_gap h
    have hq : Q.Le (invSucc 3 + invSucc (2 * (2 * h.n + 1) + 1)) (invSucc 3 + invSucc (4 * h.n + 3)) :=
      qadd_l _ (invSucc_anti (by omega))
    exact li_nozero hL (2 * h.n + 1) (R.le_trans (R.ofQ_le hq) hg) h0
  · have h2 := gd_gap2 h
    have hre : R.Le (R.ofQ (invSucc 3 + invSucc h.n)) (R.ofQ (invSucc 1) + -w.re) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc h.n))
        (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc h.n)))) fun v => by
          simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
    have hq : Q.Le (invSucc 3 + invSucc (2 * h.n + 1)) (invSucc 3 + invSucc h.n) :=
      qadd_l _ (invSucc_anti (by omega))
    exact li_nozero hL h.n (w := ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩) (R.le_trans (R.ofQ_le hq) hre) (sw_refl h0)

/-- **Li's criterion, one direction**: if `λ_n ≥ 0` for every `n ≥ 1`, the Riemann hypothesis holds.
A reformulation; RH stays open (`λ_n > 0` is certified only for `n ≤ 100`, `Cx.li_pos_100`). -/
theorem li_rh (hL : ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n)) : RiemannHypothesis :=
  xi_online_rh (li_xi_online hL)

end Cx


end TDLean.Constructive
