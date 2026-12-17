/-
  TDLean.Constructive.CxThreeCircles -- **W405: a two-radius Borel–Carathéodory inequality (Hadamard's three circles,
  via Taylor coefficients)**.

  For `F` holomorphic on `DB z₀ m` with `F(z₀) = 0`, `Re F ≤ A` on `‖w − z₀‖ ≤ 2R₁` and `Re F ≤ B` on
  `‖w − z₀‖ ≤ 2R₃`, `R₃ = 32R₁`: the coefficients satisfy `‖a_l‖R₁^l ≤ 4(A+ε)` and `‖a_l‖R₃^l ≤ 4(B+ε)`
  (`Cx.bc_coef` twice), so at `‖x − z₀‖ ≤ 4R₁` each term is at most `min(4(A+ε)4^l, 4(B+ε)8^{−l})` and, for any `n₀`,

    **`‖F(x)‖ ≤ 4(A+ε)·4^{n₀} + 8(B+ε)·8^{−n₀} + ε`** (`Cx.holo_bc2`).

  With `32^{n₀} ≈ B/A` this is `≪ A^{3/5}B^{2/5}`: the three-circles convexity, with constant losses.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBorelHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **One term** `‖a xˡ‖ ≤ C θˡ` from `‖a Rˡ‖ ≤ C` and `‖x‖ ≤ θR`. -/
theorem term_bdR {a x : Cx} {θ R0 C : R} (l : Nat) (hθ : R.Le (R.ofQ 0) θ) (hR0 : R.Le (R.ofQ 0) R0)
    (hx : R.Le (norm x) (θ * R0)) (hc : R.Le (norm (a * pow (ofR R0) l)) C) :
    R.Le (norm (a * pow x l)) (C * R.pw θ l) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (norm_pow_le_pw _ _) (R.pw_mono (norm_nonneg _) hx _))) ?_)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.pw_mul _ _ _)) ?_
  refine R.le_of_eqv_of_le (RE.eqv [norm a, R.pw θ l, R.pw R0 l]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
    fun v => by qringc) ?_
  exact R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_symm (norm_mul_pow_ofR _ hR0 _)) hc) (R.pw_nonneg hθ _)

theorem pw4_step (n : Nat) : R.Eqv (R.pw (R.ofQ 4) (n + 1)) (R.pw (R.ofQ 4) n * R.ofQ 4) := R.eqv_refl _

/-- **The low part**: `‖Σ_{k<n} a_k xᵏ‖ ≤ C·4ⁿ` when every term is `≤ C·4ᵏ`. -/
theorem low_sum {f : Nat → Cx} {C : R} (hC : R.Le (R.ofQ 0) C) (hf : ∀ k, R.Le (norm (f k)) (C * R.pw (R.ofQ 4) k)) :
    ∀ n, R.Le (norm (esum f n)) (C * R.pw (R.ofQ 4) n)
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)) (R.mul_nonneg hC (R.pw_nonneg
      (R.ofQ_le (by decide)) 0))
  | n + 1 => by
    have ih := low_sum hC hf n
    have hp := R.pw_nonneg (R.ofQ_le (show Q.Le 0 4 by decide)) n
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (hf n)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [C, R.pw (R.ofQ 4) n] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.const 2)) fun v => by qr2)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hC hp) (R.ofQ_le (show Q.Le 2 4 by decide))) (R.le_of_eqv ?_)
    exact RE.eqv [C, R.pw (R.ofQ 4) n] (e1 := .mul (.mul (.var 0) (.var 1)) (.const 4))
      (e2 := .mul (.var 0) (.mul (.var 1) (.const 4))) fun v => by qr2

/-- **The high part**: `‖Σ_{t<b} a_{n₀+t} x^{n₀+t}‖ ≤ 2C·8^{−n₀} − 2C·8^{−(n₀+b)}` when every term is `≤ C·8^{−k}`. -/
theorem high_sum {f : Nat → Cx} {C : R} (hC : R.Le (R.ofQ 0) C) (n0 : Nat)
    (hf : ∀ k, R.Le (norm (f k)) (C * R.pw (R.ofQ (invSucc 7)) k)) :
    ∀ b, R.Le (norm (esum (fun t => f (n0 + t)) b))
      (R.ofQ 2 * (C * R.pw (R.ofQ (invSucc 7)) n0) + -(R.ofQ 2 * (C * R.pw (R.ofQ (invSucc 7)) (n0 + b))))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)) (R.le_of_eqv (RE.eqv [C * R.pw (R.ofQ (invSucc 7)) n0]
      (e1 := .const 0) (e2 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 2) (.var 0)))) fun v => by qr2))
  | b + 1 => by
    have ih := high_sum hC n0 hf b
    have hp := R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) (n0 + b)
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (hf (n0 + b))) ?_)
    have e : R.Eqv (R.pw (R.ofQ (invSucc 7)) (n0 + (b + 1))) (R.pw (R.ofQ (invSucc 7)) (n0 + b) * R.ofQ (invSucc 7)) :=
      R.eqv_refl _
    refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))))))
    have hCp := R.mul_nonneg hC hp
    refine R.le_trans (R.le_of_eqv (RE.eqv [C * R.pw (R.ofQ (invSucc 7)) n0, C * R.pw (R.ofQ (invSucc 7)) (n0 + b)]
      (e1 := .add (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 2) (.var 1)))) (.var 1))
      (e2 := .add (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 2) (.var 1)))) (.var 1)) fun v => by qr2)) ?_
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [C * R.pw (R.ofQ (invSucc 7)) n0, C, R.pw (R.ofQ (invSucc 7)) (n0 + b)]
      (e1 := .add (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 2) (.mul (.var 1) (.var 2)))))
        (.add (.mul (.const 2) (.mul (.var 1) (.var 2))) (.neg (.mul (.const 2) (.mul (.var 1) (.mul (.var 2) (.const (invSucc 7))))))))
      (e2 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 2) (.mul (.var 1) (.mul (.var 2) (.const (invSucc 7)))))))
      fun v => by qr2))
    refine R.add_le_add (R.le_refl _) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [C * R.pw (R.ofQ (invSucc 7)) (n0 + b)] (e1 := .var 0)
      (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)) (R.le_trans (R.mul_le_mul_left' hCp
        (R.ofQ_le (show Q.Le 1 (2 + -(2 * invSucc 7)) by unfold Q.Le invSucc; decide))) (R.le_of_eqv ?_))
    exact RE.eqv [C, R.pw (R.ofQ (invSucc 7)) (n0 + b)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.const (2 + -(2 * invSucc 7))))
      (e2 := .add (.mul (.const 2) (.mul (.var 0) (.var 1))) (.neg (.mul (.const 2) (.mul (.var 0) (.mul (.var 1) (.const (invSucc 7)))))))
      fun v => by qr2

/-- **Two radii**: from `‖a_l R₁^l‖ ≤ C₁`, `‖a_l (32R₁)^l‖ ≤ C₃` (`1 ≤ l ≤ K`, `a₀ = 0`) and `‖x‖ ≤ 4R₁`:
`‖Σ_{k≤K} a_k xᵏ‖ ≤ C₁·4^{n₀} + 2C₃·8^{−n₀}` for every `n₀`. -/
theorem two_rad {a : Nat → Cx} {K : Nat} (n0 : Nat) {x : Cx} {R1 C1 C3 : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0)))
    (hR1 : R.Le (R.ofQ 0) R1) (hC1 : R.Le (R.ofQ 0) C1) (hC3 : R.Le (R.ofQ 0) C3)
    (hx : R.Le (norm x) (R.ofQ 4 * R1))
    (h1 : ∀ l, 1 ≤ l → l ≤ K → R.Le (norm (a l * pow (ofR R1) l)) C1)
    (h3 : ∀ l, 1 ≤ l → l ≤ K → R.Le (norm (a l * pow (ofR (R.ofQ 32 * R1)) l)) C3) :
    R.Le (norm (esum (fun k => a k * pow x k) (K + 1)))
      (C1 * R.pw (R.ofQ 4) n0 + R.ofQ 2 * (C3 * R.pw (R.ofQ (invSucc 7)) n0)) := by
  let f : Nat → Cx := fun k => if k ≤ K then a k * pow x k else ofR (R.ofQ 0)
  have ef : Eqv (esum (fun k => a k * pow x k) (K + 1)) (esum f (K + 1)) :=
    esum_respects' fun k hk => by show Eqv _ (if k ≤ K then _ else _); rw [if_pos (by omega)]; exact eqv_refl _
  have hz : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ 0) := R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)
  have h0 : R.Le (norm (a 0 * pow x 0)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (mul_respects ha0 (eqv_refl _)) (zero_mul_eqv _)))) hz
  have hx3 : R.Le (norm x) (R.ofQ (invSucc 7) * (R.ofQ 32 * R1)) :=
    R.le_trans hx (R.le_of_eqv (RE.eqv [R1] (e1 := .mul (.const 4) (.var 0))
      (e2 := .mul (.const (invSucc 7)) (.mul (.const 32) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (32 : Q).num = 32 from rfl,
          show (32 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring)))
  have hR3 : R.Le (R.ofQ 0) (R.ofQ 32 * R1) := R.mul_nonneg (R.ofQ_le (by decide)) hR1
  have fl : ∀ k, R.Le (norm (f k)) (C1 * R.pw (R.ofQ 4) k) := fun k => by
    show R.Le (norm (if k ≤ K then _ else _)) _
    have hp := R.mul_nonneg hC1 (R.pw_nonneg (R.ofQ_le (show Q.Le 0 4 by decide)) k)
    by_cases hk : k ≤ K
    · rw [if_pos hk]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact R.le_trans h0 hp
      · exact term_bdR k (R.ofQ_le (by decide)) hR1 hx (h1 k h hk)
    · rw [if_neg hk]; exact R.le_trans hz hp
  have fh : ∀ k, R.Le (norm (f k)) (C3 * R.pw (R.ofQ (invSucc 7)) k) := fun k => by
    show R.Le (norm (if k ≤ K then _ else _)) _
    have hp := R.mul_nonneg hC3 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) k)
    by_cases hk : k ≤ K
    · rw [if_pos hk]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact R.le_trans h0 hp
      · exact term_bdR k (R.ofQ_le (invSucc_nonneg 7)) hR3 hx3 (h3 k h hk)
    · rw [if_neg hk]; exact R.le_trans hz hp
  have hhi0 : R.Le (R.ofQ 0) (R.ofQ 2 * (C3 * R.pw (R.ofQ (invSucc 7)) n0)) :=
    R.mul_nonneg (R.ofQ_le (by decide)) (R.mul_nonneg hC3 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) n0))
  refine R.le_of_eqv_of_le (norm_respects ef) ?_
  rcases Nat.lt_or_ge (K + 1) n0 with hlt | hge
  · obtain ⟨d, hd⟩ : ∃ d, n0 = (K + 1) + d := ⟨n0 - (K + 1), by omega⟩
    refine R.le_trans (low_sum hC1 fl (K + 1)) (R.le_trans (R.mul_le_mul_left' hC1 ?_)
      (R.le_trans (R.le_of_eqv (RE.eqv [C1 * R.pw (R.ofQ 4) n0] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (R.le_refl _) hhi0)))
    rw [hd]; exact R.pw_mono_exp (R.ofQ_le (by decide)) _ _
  · obtain ⟨b, hb⟩ : ∃ b, K + 1 = n0 + b := ⟨K + 1 - n0, by omega⟩
    rw [hb]
    refine R.le_of_eqv_of_le (norm_respects (esum_add f n0 b)) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (low_sum hC1 fl n0) (R.le_trans (high_sum hC3 n0 fh b) ?_)))
    have := R.mul_nonneg (R.ofQ_le (show Q.Le 0 2 by decide)) (R.mul_nonneg hC3
      (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) (n0 + b)))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg this)) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ 2 * (C3 * R.pw (R.ofQ (invSucc 7)) n0)] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun v => by qr2

theorem q_le_32 {R1 : Q} (h : Q.Le 0 R1) : Q.Le R1 (32 * R1) := by
  unfold Q.Le at h ⊢; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (32 : Q).num = 32 from rfl, show (32 : Q).den = 1 from rfl] at h ⊢
  have hp : (0 : Int) ≤ R1.num * R1.den := Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  push_cast; iring_nf; iring_nf at hp; omega

/-- **Hadamard's three circles, as a two-radius Borel–Carathéodory inequality.** For `F` holomorphic on `DB z₀ m`
with `F(z₀) = 0`, `Re F ≤ A` on `‖w − z₀‖ ≤ 2R₁` and `Re F ≤ B` on `‖w − z₀‖ ≤ 64R₁ ≤ 1/(4m+4)`: at
`‖x − z₀‖ ≤ 4R₁`, `‖F(x)‖ ≤ 4(A+ε)·4^{n₀} + 2·4(B+ε)·8^{−n₀} + ε` for every `n₀`, `ε = 4c_R(m, B_S, K+1)`. -/
theorem holo_bc2 {m mB K : Nat} {z0 : Cx} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))
    (h0 : Eqv (F z0) (ofR (R.ofQ 0)))
    {R1 : Q} (hR10 : Q.Le 0 R1) (hR3 : Q.Le (mq 2 * (32 * R1)) (invSucc (4 * m + 3)))
    {A B : R} (hA0 : R.Le (R.ofQ 0) A) (hB0 : R.Le (R.ofQ 0) B)
    (hreA : ∀ w, R.Le (norm (w + -z0)) (R.ofQ (mq 2 * R1)) → R.Le (F w).re A)
    (hreB : ∀ w, R.Le (norm (w + -z0)) (R.ofQ (mq 2 * (32 * R1))) → R.Le (F w).re B)
    (hK : 2 * K < 2 ^ mB) (n0 : Nat) {x : Cx} (hx : R.Le (norm (x + -z0)) (R.ofQ 4 * R.ofQ R1)) :
    R.Le (norm (F x))
      (R.ofQ (mq 4) * (A + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) *
          R.pw (R.ofQ 4) n0 +
        R.ofQ 2 * (R.ofQ (mq 4) * (B + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) *
          R.pw (R.ofQ (invSucc 7)) n0) +
        R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := by
  have hR3' : Q.Le 0 (32 * R1) := Q.mul_nonneg (by decide) hR10
  have tr : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) →
      R.Le (norm (F z + -esum (fun k => pow (z + -z0) k * tcoef hFuc hFB k) (K + 1)))
        (R.ofQ (cR m BS (K + 1) + cR m BS (K + 1))) :=
    fun z hz => taylor_rep hz hF hFe hF'e hBF hBF' hFuc hFB (K + 1)
  have hz00 : R.Le (norm (z0 + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))
  have hc0 : R.Le (norm (tcoef hFuc hFB 0)) (R.ofQ (cR m BS (K + 1) + cR m BS (K + 1))) := by
    have t0 := tr z0 hz00
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects (add_respects h0 (neg_respects
      (tsum_zero _ (sub_self_zero z0) K)))) (R.eqv_trans (norm_respects (bl_0add _)) (norm_neg _)))) t0
  have approx : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) →
      R.Le (norm (F z + -esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (z + -z0) k) (K + 1)))
        (R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := fun z hz => by
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
      (bcA_esum _ (K + 1) _ (K + 1) (by omega) (Nat.le_refl _)))) (atc_alg _ _ _))) (R.le_trans (norm_add_le _ _)
        (R.le_trans (R.add_le_add (tr z hz) hc0) (R.le_of_eqv R.ofQ_add)))
  -- samples on a circle of radius `R` with `2R ≤ 1/(4m+4)`
  have samp : ∀ (Rq : Q), Q.Le 0 Rq → Q.Le (mq 2 * Rq) (invSucc (4 * m + 3)) → ∀ (lam : R),
      (∀ w, R.Le (norm (w + -z0)) (R.ofQ (mq 2 * Rq)) → R.Le (F w).re lam) →
      ∀ j, j < 2 ^ mB → R.Le (bcG (bcA (tcoef hFuc hFB) (K + 1)) K mB (R.ofQ Rq) j).re
        (lam + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := by
    intro Rq hRq hRq2 lam hlam j _
    have hu : R.Le (norm (ofR (R.ofQ Rq) * pow (ωm mB) j)) (R.ofQ (mq 2 * Rq)) :=
      R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (norm_ωpow mB j))
        (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hRq)) (R.eqv_refl _)) (RE.eqv []
          (e1 := .mul (.const Rq) (.const (mq 2))) (e2 := .const (mq 2 * Rq)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
    have hzj : R.Le (norm (z0 + ofR (R.ofQ Rq) * pow (ωm mB) j + -z0)) (R.ofQ (mq 2 * Rq)) :=
      R.le_of_eqv_of_le (norm_respects (zh_alg _ _)) hu
    have eP : Eqv (esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (z0 + ofR (R.ofQ Rq) * pow (ωm mB) j + -z0) k) (K + 1))
        (bcG (bcA (tcoef hFuc hFB) (K + 1)) K mB (R.ofQ Rq) j) :=
      esum_respects' (fun k _ => mul_respects (eqv_refl _) (pow_respects (zh_alg _ _) k))
    exact sample_re eP (approx _ (R.le_trans hzj (R.ofQ_le hRq2))) (hlam _ hzj)
  have hR1' : Q.Le (mq 2 * R1) (invSucc (4 * m + 3)) :=
    Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg 2) (q_le_32 hR10)) hR3
  have hε0 : R.Le (R.ofQ 0) (R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) :=
    R.ofQ_le (Q.add_nonneg (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)))
  have hC1 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.add_nn hA0 hε0)
  have hC3 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.add_nn hB0 hε0)
  have cA := fun l (h1 : 1 ≤ l) (h2 : l ≤ K) => bc_coef (bcA_zero (tcoef hFuc hFB) (K + 1)) h1 h2 hK
    (samp R1 hR10 hR1' A hreA)
  have cB := fun l (h1 : 1 ≤ l) (h2 : l ≤ K) => bc_coef (bcA_zero (tcoef hFuc hFB) (K + 1)) h1 h2 hK
    (samp (32 * R1) hR3' hR3 B hreB)
  have e32 : Eqv (ofR (R.ofQ (32 * R1))) (ofR (R.ofQ 32 * R.ofQ R1)) :=
    ofR_respects' (RE.eqv [] (e1 := .const (32 * R1)) (e2 := .mul (.const 32) (.const R1)) fun _ => Q.eqv_refl _)
  have cB' : ∀ l, 1 ≤ l → l ≤ K → R.Le (norm (bcA (tcoef hFuc hFB) (K + 1) l * pow (ofR (R.ofQ 32 * R.ofQ R1)) l))
      (R.ofQ (mq 4) * (B + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))))) :=
    fun l h1 h2 => R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (pow_respects (eqv_symm e32) l)))
      (cB l h1 h2)
  have hP := two_rad (a := bcA (tcoef hFuc hFB) (K + 1)) (K := K) n0 (bcA_zero _ _) (R.ofQ_le hR10) hC1 hC3 hx cA cB'
  have hxd : R.Le (norm (x + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans hx (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.const R1)) (e2 := .const (4 * R1))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (show Q.Le (4 * R1) (mq 2 * (32 * R1)) by
        have h := hR10; unfold Q.Le at h ⊢; simp only [mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (32 : Q).num = 32 from rfl, show (32 : Q).den = 1 from rfl,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl] at h ⊢
        have hp : (0 : Int) ≤ R1.num * R1.den := Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
        push_cast; iring_nf; iring_nf at hp; omega) hR3)))
  refine R.le_of_eqv_of_le (norm_respects (ap_alg (F x) (esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (x + -z0) k) (K + 1))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (approx x hxd) hP) (R.le_of_eqv ?_)))
  generalize R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))) = E
  generalize R.ofQ (mq 4) * (A + E) * R.pw (R.ofQ 4) n0 = X
  generalize R.ofQ 2 * (R.ofQ (mq 4) * (B + E) * R.pw (R.ofQ (invSucc 7)) n0) = Y
  exact RE.eqv [E, X, Y] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.var 1) (.var 2)) (.var 0)) fun v => by qr2


end Cx

end TDLean.Constructive
