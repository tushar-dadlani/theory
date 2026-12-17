/-
  TDLean.Constructive.CxNewmanApart -- **a zero-free rectangle with explicit data**.

  For every height `T` there is an explicit half-width `δ(T) = ρ(m, T)/(2 poleR + 2)` and rate
  `K(T)` with **`‖1 + (s−1)η(s)‖ ≥ 1/(K+1)` on `|σ − 1| ≤ δ(T)`, `|t| ≤ T`** (`Cx.nden_apart`).
  Since `1 + (s−1)η = (s−1)ζ(s)`, this is `ζ ≠ 0` on the rectangle, with the pole at `s = 1`
  removed. The proof splits on `|t|` by cotransitivity (`1/(4B+4) < 1/(B+1)`):
  * `|t| ≥ 1/(4B+4)`: the near-line bound `|ζ| ≥ c(m, T)/2` (`Cx.zeta_near_lower`) and
    `1 + (s−1)η = (s−1)ζ` with `‖1/(s−1)‖ ≤ 2(m+1)`;
  * `|t| ≤ 1/(B+1)`: then `‖s − 1‖ ≤ 1/(poleR+1)`, so `‖(s−1)η‖ ≤ 1/2` (`Cx.pole_small`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloCalc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `1/(4B+4) + 2/(8B+8) < 1/(B+1)`. -/
theorem Q.gap_lt (B : Nat) : Q.Lt (invSucc (4 * B + 3) + (invSucc (2 * (4 * B + 3) + 1) +
    invSucc (2 * (4 * B + 3) + 1))) (invSucc B) := by
  unfold Q.Lt; simp only [add_num, add_den, invSucc, Int.natCast_mul]; push_cast; iring_nf
  have h1 : (0 : Int) ≤ (B : Int) ^ 2 := by
    have := Int.natCast_nonneg (B ^ 2); push_cast at this; exact this
  have h2 : (0 : Int) ≤ (B : Int) ^ 3 := by
    have := Int.natCast_nonneg (B ^ 3); push_cast at this; exact this
  omega

/-- `1/(4B+4) < 1/(B+1)` as reals, as data. -/
def R.gapLt (B : Nat) : R.Lt (R.ofQ (invSucc (4 * B + 3))) (R.ofQ (invSucc B)) :=
  ⟨2 * (4 * B + 3) + 1, Q.gap_lt B⟩

theorem Q.mul_one_eqv (a : Q) : Q.Eqv (a * 1) a := by
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

namespace Cx

theorem nsplit_alg (d e u : Cx) :
    Eqv ((ofR (R.ofQ 1) + d * e) * u) (u + d * u * e) :=
  ⟨RE.eqv [d.re, d.im, e.re, e.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3))))) (.var 4)) (.neg (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1)
      (.var 2)))) (.var 5)))))
    (e2 := (.add (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var
      5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var
      3))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [d.re, d.im, e.re, e.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3))))) (.var 5)) (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
      2)))) (.var 4))))
    (e2 := (.add (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var
      5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- The gap index `B = 2 poleR + 1`. -/
abbrev nB : Nat := 2 * poleR + 1

/-- The near-line index `m = 4B + 3`. -/
abbrev nm : Nat := 4 * nB + 3

/-- **The half-width** `δ(T) = ρ(m, T)/(2 poleR + 2)` of the rectangle. -/
def nδ (T : Nat) : Q := invSucc nB * nearRho nm T

/-- **The rate**: `‖1 + (s−1)η(s)‖ ≥ 1/(K+1)` on the rectangle. -/
def nK (T : Nat) : Nat := 4 * (nm + 1) * (lineX nm T + 1)

/-- **The rectangle** `|σ − 1| ≤ δ(T)`, `|t| ≤ T`. -/
abbrev NRect (T : Nat) (s : Cx) : Prop :=
  R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nδ T)) ∧ R.Le (R.abs s.im) (R.ofQ (mq T))

theorem nearRho_nonneg (m T : Nat) : Q.Le 0 (nearRho m T) :=
  Q.mul_nonneg (lineC_nonneg m T) (invSucc_nonneg _)

theorem nδ_le_rho (T : Nat) : Q.Le (nδ T) (nearRho nm T) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) (invSucc_le_one _) (nearRho_nonneg _ _)
    (Q.le_refl _)) (one_mul' _)

theorem nδ_le_B (T : Nat) : Q.Le (nδ T) (invSucc nB) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (nearRho_nonneg _ _)
    (Q.le_trans (nearRho_le _ _) (invSucc_le_one _))) (Q.mul_one_eqv _)

theorem nrect_x7 {T : Nat} {s : Cx} (hs : NRect T s) :
    R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.le_trans hs.1 (R.ofQ_le (Q.le_trans (nδ_le_rho T) (nearRho_le _ _)))

theorem nrect_edom {T : Nat} {s : Cx} (hs : NRect T s) : EDom 1 (lineS T) s :=
  ⟨near_lower_re (nrect_x7 hs), R.le_mq_up (norm_mk_le (near_abs_le (nrect_x7 hs)) hs.2)
    (by unfold lineS; omega)⟩

theorem nrect_rhalf {T : Nat} {s : Cx} (hs : NRect T s) : RHalf 3 s :=
  rhalf_near (t := s.im) (nrect_x7 hs)

/-- `η` on the rectangle. -/
abbrev nEta (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  eta 1 (lineS T) s (nrect_edom hs).1 (nrect_edom hs).2

/-- `1 + (s−1)η(s)` on the rectangle. -/
abbrev nDen (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * nEta T s hs

/-- The rate inequality `2(m+1)/(4(m+1)(X+1)+1) ≤ c(m, T)/2`. -/
theorem rate_q (m T : Nat) :
    Q.Le (invSucc (4 * (m + 1) * (lineX m T + 1)) * mq (2 * (m + 1))) (invSucc 1 * lineC m T) := by
  unfold lineC
  obtain ⟨L, hL⟩ : ∃ L, lineL m T = L + 1 := ⟨lineL m T - 1, by have := lineL_pos m T; omega⟩
  rw [hL]
  generalize lineX m T = X
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt, Int.natCast_mul]; push_cast
  have h1 := Int.natCast_nonneg (L * m * X)
  have h2 := Int.natCast_nonneg (L * m)
  have h3 := Int.natCast_nonneg (L * X)
  have h4 := Int.natCast_nonneg (m * X)
  push_cast at h1 h2 h3 h4
  iring_nf at h1 h2 h3 h4 ⊢
  omega

/-- From `c ≤ Y · 2(k+1)` and `2(k+1)/(K+1) ≤ c`: `1/(K+1) ≤ Y`. -/
theorem div_out {Y : R} {c : Q} {k K : Nat} (h : R.Le (R.ofQ c) (Y * R.ofQ (mq (2 * (k + 1)))))
    (hc : Q.Le (invSucc K * mq (2 * (k + 1))) c) : R.Le (R.ofQ (invSucc K)) Y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc K))
    (e2 := .mul (.const (invSucc K * mq (2 * (k + 1)))) (.const (invSucc (2 * k + 1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.ofQ_le hc) h)
      (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (RE.eqv [Y]
        (e1 := .mul (.mul (.var 0) (.const (mq (2 * (k + 1))))) (.const (invSucc (2 * k + 1))))
        (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem nK_pos (T : Nat) : 1 ≤ nK T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Near the pole: `‖s − 1‖ ≤ 1/(poleR+1)` when `|t| ≤ 1/(B+1)`. -/
theorem nrect_pole {T : Nat} {s : Cx} (hs : NRect T s)
    (ht : R.Le (R.abs s.im) (R.ofQ (invSucc nB))) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR)) := by
  change R.Le (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0)) _
  refine R.le_trans (R.add_le_add (R.le_trans hs.1 (R.ofQ_le (nδ_le_B T)))
    (R.le_of_eqv_of_le (abs_sub_zero s.im) ht)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc nB)) (.const (invSucc nB))) (e2 := .const (invSucc poleR))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring)))

/-- **The zero-free rectangle**: `‖1 + (s−1)η(s)‖ ≥ 1/(K(T)+1)` on `|σ − 1| ≤ δ(T)`,
  `|t| ≤ T`. -/
theorem nden_apart (T : Nat) (s : Cx) (hs : NRect T s) :
    R.Le (R.ofQ (invSucc (nK T))) (norm (nDen T s hs)) := by
  cases (R.gapLt nB).cotrans (R.abs s.im) with
  | inl h1 =>
    have hm : R.Le (R.ofQ (invSucc nm)) (R.abs s.im) := R.le_of_lt h1
    have hσ : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nearRho nm T)) :=
      R.le_trans hs.1 (R.ofQ_le (nδ_le_rho T))
    have lower := zeta_near_lower hm hs.2 hσ
    have e : Eqv (nDen T s hs * inv (s + -ofR (R.ofQ 1)) ⟨nm, (near_dom hm hs.2 hσ).2⟩)
        (zetaNear hm hs.2 hσ) :=
      eqv_trans (nsplit_alg _ _ _) (add_respects (eqv_refl _) (eqv_trans (mul_respects
        (mul_inv _ _) (eqv_refl _)) (one_mul_eqv _)))
    have up : R.Le (norm (zetaNear hm hs.2 hσ))
        (norm (nDen T s hs) * R.ofQ (mq (2 * (nm + 1)))) :=
      R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_left' (norm_nonneg _) (norm_inv_le _ _)))
    exact div_out (R.le_trans lower up) (rate_q nm T)
  | inr h2 =>
    have hd := nrect_pole hs (R.le_of_lt h2)
    have hb := (apartOneAdd (pole_small hd)).bound
    have e : Eqv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
        eta 1 2 s (edom_pole hd).1 (edom_pole hd).2) (nDen T s hs) :=
      add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (nK_pos T))) (R.le_of_le_of_eqv hb (norm_respects e))

end Cx

end TDLean.Constructive
