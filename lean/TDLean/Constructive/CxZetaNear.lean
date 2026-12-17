/-
  TDLean.Constructive.CxZetaNear -- explicit lower bounds for `|ζ|` near the line `Re s = 1`.

  * `1/z` respects equality (`Cx.inv_respects`), and the strip parameter does not change `ζ`
    (`Cx.zetaC_strip`).
  * **Near the line** (`Cx.zeta_near_lower`): for `1/(m+1) ≤ |t| ≤ T` and `|σ − 1| ≤ ρ(m, T)`,
    `|ζ(σ+it)| ≥ c(m, T)/2`, with `ρ = c/(2L₁+1)`, `L₁` the Lipschitz constant on the strip
    `Re s ≥ 1/2`: one step from `1+it` (`Cx.zetaC_lip`) moves `ζ` by at most `L₁ρ ≤ c/2`. This
    covers both sides of the line, `σ < 1` included.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `1/z` and the strip parameter -/

/-- **`1/z` respects equality**: `z = z'` gives `1/z = 1/z'`, whatever the apartness witnesses. -/
theorem inv_respects {z z' : Cx} (h : Eqv z z') (a : Apart0 z) (a' : Apart0 z') :
    Eqv (inv z a) (inv z' a') :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm (mul_inv z' a'))) (eqv_trans (assoc3 _ _ _) (eqv_trans (mul_respects
      (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h)) (eqv_trans (mul_comm' _ _)
        (mul_inv z a))) (eqv_refl _)) (one_mul_eqv _))))

/-- **The strip and disk parameters do not change `ζ`.** -/
theorem zetaC_strip {j j' S S' : Nat} {s s' : Cx} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs' : ZStrip j' s') (hS' : R.Le (norm s') (R.ofQ (mq S')))
    (a : Apart s (ofR (R.ofQ 1))) (a' : Apart s' (ofR (R.ofQ 1))) (h : Eqv s s') :
    Eqv (zetaC j S s hs hS a) (zetaC j' S' s' hs' hS' a') :=
  add_respects (inv_respects (add_respects h (eqv_refl _)) a a') (eta_eqv hs hS hs' hS' h)

/-! ## Near the line -/

/-- The Lipschitz constant on the strip `Re s ≥ 1/2`. -/
def nearL (m T : Nat) : Nat := zLip 1 (lineS T) m

/-- **The radius** `ρ(m, T) = c/(2L₁+1)`. -/
def nearRho (m T : Nat) : Q := lineC m T * invSucc (2 * nearL m T)

theorem lineC_le_one (m T : Nat) : Q.Le (lineC m T) 1 := by
  have h : lineL m T ≤ lineX m T + 1 := by
    have hp : lineL m T ≤ lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T := by
      have h1 : 1 ≤ (lineB T + 2) ^ 3 * lineD m T :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by unfold lineD; omega)
      have h2 : lineL m T ≤ lineL m T ^ 4 := by
        cases Nat.eq_zero_or_pos (lineL m T) with
        | inl e => rw [e]
        | inr e => exact Nat.le_self_pow (by decide) _
      calc lineL m T ≤ lineL m T ^ 4 := h2
        _ = lineL m T ^ 4 * 1 := (Nat.mul_one _).symm
        _ ≤ lineL m T ^ 4 * ((lineB T + 2) ^ 3 * lineD m T) := Nat.mul_le_mul_left _ h1
        _ = lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T := (Nat.mul_assoc _ _ _).symm
    unfold lineX lX
    have e : 16 * lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T =
      16 * (lineL m T ^ 4 * (lineB T + 2) ^ 3 * lineD m T) := by iring
    omega
  unfold lineC
  exact Q.le_of_le_of_eqv (ofInt_mul_invSucc_le (S := lineL m T) (m := 0) (by omega))
    (by unfold Q.Eqv; simp only [invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl])

theorem lineC_nonneg (m T : Nat) : Q.Le 0 (lineC m T) :=
  Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem nearRho_le (m T : Nat) : Q.Le (nearRho m T) (invSucc 7) := by
  have hL : 4 ≤ nearL m T := by
    unfold nearL zLip
    have : 4 ≤ 2 * (m + 1) * (2 * (m + 1)) := by
      have := Nat.mul_le_mul (show 2 ≤ 2 * (m + 1) by omega) (show 2 ≤ 2 * (m + 1) by omega)
      omega
    omega
  exact Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul (lineC_nonneg m T) (lineC_le_one m T)
    (invSucc_nonneg _) (Q.le_refl _)) (one_mul' _)) (invSucc_anti (by omega))

theorem nearRho_lip (m T : Nat) :
    Q.Le (mq (nearL m T) * nearRho m T) (invSucc 1 * lineC m T) := by
  unfold nearRho
  generalize nearL m T = L
  have hc := lineC_nonneg m T
  generalize lineC m T = c at hc ⊢
  have hn := num_nonneg_of_le hc
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have hd : (0 : Int) < c.den := den_pos_int c
  have : (L : Int) * c.num * (2 * c.den) ≤ c.num * (c.den * (2 * L + 1)) := by
    have h1 : (L : Int) * c.num * (2 * c.den) = 2 * L * (c.num * c.den) := by iring
    have h2 : c.num * (c.den * (2 * L + 1)) = (2 * L + 1) * (c.num * c.den) := by iring
    rw [h1, h2]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hn (Int.le_of_lt hd))
  simp only [Int.mul_one, Int.one_mul]; exact this

theorem near_lower_re {x : R} (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    R.Le (R.ofQ (invSucc 1)) x := by
  have hnx : R.Le (-R.abs (x + -R.ofQ 1)) (x + -R.ofQ 1) :=
    R.le_of_le_of_eqv (R.neg_le_neg (R.le_of_le_of_eqv (R.le_abs_self' (-(x + -R.ofQ 1)))
      (R.abs_neg_eqv _))) (RE.eqv [x + -R.ofQ 1] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        fun v => by qring)
  refine R.le_trans ?_ (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1))
    (R.le_trans (R.neg_le_neg hx) hnx)) (RE.eqv [x] (e1 := .add (.const 1) (.add (.var 0)
      (.neg (.const 1)))) (e2 := .var 0) fun v => by qring))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1))
    (e2 := .add (.const (invSucc 1)) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; decide)
    (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le 0 (invSucc 1 + -invSucc 7) by
      unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; decide)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 1 + -invSucc 7)))
        (e2 := .add (.const 1) (.neg (.const (invSucc 7)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide)))

theorem near_abs_le {x : R} (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    R.Le (R.abs x) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const 1)
    (.add (.var 0) (.neg (.const 1)))) fun v => by qring)) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add abs_one_le (R.le_trans hx (R.ofQ_le (Q.le_of_le_of_eqv
        (invSucc_le_one 7) one_eqv_mq1)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; decide))))

/-- Points `x + it` with `|x − 1| ≤ 1/8`, `1/(m+1) ≤ |t| ≤ T` lie in the domain. -/
theorem near_dom' {m T : Nat} {t x : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    CDom 1 (lineS T) m ⟨x, t⟩ :=
  ⟨⟨near_lower_re hx, R.le_mq_up (norm_mk_le (near_abs_le hx) hT) (by unfold lineS; omega)⟩,
    pdom_of_im hm⟩

theorem near_dom {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : CDom 1 (lineS T) m ⟨σ, t⟩ :=
  near_dom' hm hT (R.le_trans hσ (R.ofQ_le (nearRho_le m T)))

/-- **`ζ(σ+it)`** for `|σ − 1| ≤ ρ(m, T)`, `1/(m+1) ≤ |t| ≤ T`. -/
def zetaNear {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : Cx :=
  zetaC 1 (lineS T) ⟨σ, t⟩ (near_dom hm hT hσ).1.1 (near_dom hm hT hσ).1.2
    ⟨m, (near_dom hm hT hσ).2⟩

theorem abs_one_sub_one : R.Le (R.abs (R.ofQ 1 + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.abs_ofQ_le (by unfold Q.Le; decide) |> fun h => R.le_of_eqv_of_le (R.abs_respects (RE.eqv []
    (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const (1 + -1)) fun _ => Q.eqv_refl _)) h

/-- **Near the line**: `|ζ(σ+it)| ≥ c(m, T)/2` for `|σ − 1| ≤ ρ(m, T)`, `1/(m+1) ≤ |t| ≤ T`
  (both `σ < 1` and `σ > 1`). -/
theorem zeta_near_lower {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) :
    R.Le (R.ofQ (invSucc 1 * lineC m T)) (norm (zetaNear hm hT hσ)) := by
  have W0 : CDom 1 (lineS T) m (⟨R.ofQ 1, t⟩ : Cx) := near_dom' hm hT abs_one_sub_one
  have hσ7 := R.le_trans hσ (R.ofQ_le (nearRho_le m T))
  have Wh : CDom 1 (lineS T) m ((⟨R.ofQ 1, t⟩ : Cx) + ofR (σ + -R.ofQ 1)) :=
    near_dom' (t := t + R.ofQ 0) (R.le_of_le_of_eqv hm (R.abs_respects (t_add_zero t)))
      (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (t_add_zero t))) hT)
      (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [σ] (e1 := .add (.add (.const 1) (.add (.var 0)
        (.neg (.const 1)))) (.neg (.const 1))) (e2 := .add (.var 0) (.neg (.const 1)))
        fun v => by qring)) hσ7)
  have hh : R.Le (norm (ofR (σ + -R.ofQ 1))) (R.ofQ (nearRho m T)) :=
    R.le_of_eqv_of_le (norm_ofR _) hσ
  have lip := R.le_trans (zetaC_lip W0 Wh (R.le_trans hh (R.ofQ_le (nearRho_le m T))))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hh) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (zLip 1 (lineS T) m))) (.const (nearRho m T)))
      (e2 := .const (mq (nearL m T) * nearRho m T)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (nearRho_lip m T))))
  have e0 : Eqv (zetaC 1 (lineS T) (⟨R.ofQ 1, t⟩ : Cx) W0.1.1 W0.1.2 ⟨m, W0.2⟩)
      (zetaLine hm hT) :=
    zetaC_strip W0.1.1 W0.1.2 (line_s hm hT).1.1 (line_s hm hT).1.2 ⟨m, W0.2⟩
      ⟨m, (line_s hm hT).2⟩ (eqv_refl _)
  have hc0 := R.le_of_le_of_eqv (zeta_line_lower hm hT) (norm_respects (eqv_symm e0))
  have e1 : Eqv (zetaC 1 (lineS T) ((⟨R.ofQ 1, t⟩ : Cx) + ofR (σ + -R.ofQ 1)) Wh.1.1 Wh.1.2
      ⟨m, Wh.2⟩) (zetaNear hm hT hσ) :=
    zetaC_strip Wh.1.1 Wh.1.2 (near_dom hm hT hσ).1.1 (near_dom hm hT hσ).1.2 ⟨m, Wh.2⟩
      ⟨m, (near_dom hm hT hσ).2⟩ (show Eqv ((⟨R.ofQ 1, t⟩ : Cx) + ofR (σ + -R.ofQ 1))
        (⟨σ, t⟩ : Cx) from ⟨RE.eqv [σ] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1))))
          (e2 := .var 0) fun v => by qring, R.eqv_symm (t_add_zero t)⟩)
  generalize zetaC 1 (lineS T) (⟨R.ofQ 1, t⟩ : Cx) W0.1.1 W0.1.2 ⟨m, W0.2⟩ = F0 at lip hc0
  generalize zetaC 1 (lineS T) ((⟨R.ofQ 1, t⟩ : Cx) + ofR (σ + -R.ofQ 1)) Wh.1.1 Wh.1.2
    ⟨m, Wh.2⟩ = F1 at lip e1
  refine R.le_of_le_of_eqv ?_ (norm_respects e1)
  have h2 : R.Le (R.ofQ (lineC m T)) (norm F1 + R.ofQ (invSucc 1 * lineC m T)) :=
    R.le_trans hc0 (R.le_of_eqv_of_le (norm_respects (sub_back F1 F0)) (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) lip))))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1 * lineC m T))
    (e2 := .add (.const (lineC m T)) (.neg (.const (invSucc 1 * lineC m T)))) fun v => by
      simp only [RE.ev]; generalize lineC m T = c
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)) (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _))
          (RE.eqv [norm F1] (e1 := .add (.add (.var 0) (.const (invSucc 1 * lineC m T)))
            (.neg (.const (invSucc 1 * lineC m T)))) (e2 := .var 0) fun v => by qring))

end Cx

end TDLean.Constructive
