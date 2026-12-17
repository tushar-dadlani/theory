/-
  TDLean.Constructive.CxHardyFin -- **G7k (Hardy): from the gap to a zero**.

  If the parameters leave a gap `T_side + 2ⁿ⁺¹·err + 1/(k+1) ≤ P(η)`, the grid search on `[T, T₀]` cannot return
  "`σΞ ≥ −η` everywhere" (that contradicts `hardy_core`), so it returns a grid point where `σΞ ≤ 0`; with `σΞ ≥ c > 0`
  on the window this is a sign change of `Ξ`, hence (`zeta_line_zero_uc`) **an exact zero of `ζ(½ + it)` with `t ≥ T`**.
  Also the cosine bound up to any rational below `π/2` (`R.cos_lowP`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyGrid
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **`cos y ≥ a/2` for `|y| ≤ P − a`**, any rational `P ≤ π/2`. -/
theorem R.cos_lowP {P a : Q} (pl : R.Le (R.ofQ P) R.piHalf) (ha0 : Q.Le 0 a) (ha : Q.Le a qhalf) {y : R}
    (h1 : R.Le (R.ofQ (-(P + -a))) y) (h2 : R.Le y (R.ofQ (P + -a))) : R.Le (R.ofQ (a * qhalf)) (R.cos y) := by
  have hs : R.Eqv (R.sin (y + R.piHalf)) (R.cos y) :=
    R.eqv_trans (R.sin_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) R.cos_piHalf)
      (R.mul_respects (R.eqv_refl _) R.sin_piHalf)) (RE.eqv [R.sin y, R.cos y] (e1 := .add (.mul (.var 0) (.const 0))
        (.mul (.var 1) (.const 1))) (e2 := .var 1) fun v => by qr2))
  have t1 : R.Le (R.ofQ a) (y + R.piHalf) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const a) (e2 := .add (.const (-(P + -a))) (.const P)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.add_le_add h1 pl)
  have t2 : R.Le (y + R.piHalf) (R.pi + -R.ofQ a) := by
    refine R.le_trans (R.add_le_add h2 (R.le_refl _)) ?_
    show R.Le (R.ofQ (P + -a) + R.piHalf) (R.piHalf + R.piHalf + -R.ofQ a)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.const (P + -a)) (.var 0))
      (e2 := .add (.add (.const P) (.var 0)) (.neg (.const a))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.add_le_add (R.add_le_add pl (R.le_refl _)) (R.le_refl _))
  exact R.le_trans (R.sin_ge_mid ha0 ha t1 t2) (R.le_of_eqv hs)

namespace Cx

theorem hzc_nonneg (t : R) : R.Le (R.ofQ 0) (hzc t) := R.inv_nonneg _ _

theorem HZ_nn_of {t : R} (h : R.Le (RXi t) (R.ofQ 0)) : R.Le (R.ofQ 0) (HZ t) := by
  show R.Le (R.ofQ 0) (-(RXi t) * hzc t)
  refine R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.neg_le_neg h)) (hzc_nonneg t)

theorem HZ_np_of {t : R} (h : R.Le (R.ofQ 0) (RXi t)) : R.Le (HZ t) (R.ofQ 0) := by
  show R.Le (-(RXi t) * hzc t) (R.ofQ 0)
  have p := R.mul_nonneg h (hzc_nonneg t)
  refine R.le_trans (R.le_of_eqv (RE.eqv [RXi t, hzc t] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)) (R.le_trans (R.neg_le_neg p) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))

theorem qlt_sub_pos {a b : Q} (h : Q.Lt a b) : Q.Lt 0 (b + -a) := by
  unfold Q.Lt at h ⊢; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast
  have e : -a.num * (b.den : Int) = -(a.num * b.den) := by iring
  omega

/-- **A sign change of `Ξ` between rationals gives an exact zero of `ζ` on the line.** -/
theorem zero_between {a b : Q} (hab : Q.Lt a b) {Tb : Nat} (hTa : Q.Le (-(mq Tb)) a) (hTb : Q.Le b (mq Tb))
    (hs : (R.Le (RXi (R.ofQ a)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ b))) ∨
      (R.Le (R.ofQ 0) (RXi (R.ofQ a)) ∧ R.Le (RXi (R.ofQ b)) (R.ofQ 0))) :
    ∃ γ : R, R.Le (R.ofQ a) γ ∧ R.Le γ (R.ofQ b) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  have hab' := qlt_sub_pos hab
  have q2 : Q.Le (mq Tb + mq Tb) (mq (2 * Tb + 1)) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega
  have hL : Q.Le (b + -a) (mq (2 * Tb + 1)) := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_sub b a))
    (R.le_trans (R.add_le_add (R.ofQ_le hTb) (neg_ofQ_le (R.ofQ_le hTa))) (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _)))
      (R.ofQ_le q2))))
  rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · obtain ⟨_, z, lo, hi⟩ := zeta_line_zero_uc hab' hTa hTb hL (HZ_nn_of s1) (HZ_np_of s2)
    exact ⟨_, lo, hi, z⟩
  · obtain ⟨_, z, lo, hi⟩ := zeta_line_zero_uc' hab' hTa hTb hL (HZ_np_of s1) (HZ_nn_of s2)
    exact ⟨_, lo, hi, z⟩

section Gap
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

theorem one_mul_le0 {x : R} (h : R.Le (R.ofQ 1 * x) (R.ofQ 0)) : R.Le x (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by simp only [RE.ev]; qeq)) h

theorem negone_mul_le0 {x : R} (h : R.Le (R.ofQ (-1) * x) (R.ofQ 0)) : R.Le (R.ofQ 0) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.mul (.const (-1)) (.var 0))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; qeq)))

include hy0 hcos hy in
/-- **From the gap to a zero**: with `T_side + 1/(k+1) ≤ P(η)`, `ζ(½ + iγ) = 0` for some `γ ≥ T`. -/
theorem hardy_of_gap {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    (hy10 : Q.Le 0 y1) {E N U L M : Nat} (hEN : E ≤ N) (hTM : (N + 1) + (U + 1) ≤ M) (hUA : U + 1 ≤ A')
    (hUL : U + 1 = 1 + 4 * (L + 1))
    (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {α h : Q} (h0 : Q.Le 0 h) (hβ0 : Q.Le 0 (bJ α h 0)) (n : Nat) {Bβ Yb : Nat}
    {K Nn : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ Nn) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc Nn))) {ξ : Q} (hξ0 : Q.Lt 0 ξ) (hξ1 : Q.Lt ξ (mq 1))
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K)))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j)) (mq Bβ) ∧ Q.Lt 0 (bJ α h j + bJ α h j) ∧ Q.Le (bJ α h j + bJ α h j) y1 ∧
        Q.Le (bJ α h j + bJ α h j) (mq Yb) ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
          Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K))
    {σ : Q} (hσ' : σ = 1 ∨ σ = -1)
    {T : Nat} {a1 b1 : Q} (h2 : Q.Le (Q.abs (-(mq T))) (mq M)) (h3 : Q.Le (Q.abs (mq T)) (mq M))
    (ha1 : Q.Le (Q.abs a1) (mq M)) (hb1 : Q.Le (Q.abs b1) (mq M)) (ha10 : Q.Le 0 a1)
    (l12 : Q.Lt (-(mq (N + 1))) (-(mq T))) (l23 : Q.Lt (-(mq T)) (mq T)) (l34 : Q.Lt (mq T) a1) (l45 : Q.Lt a1 b1)
    (l56 : Q.Lt b1 (mq (N + 1))) (hT1 : Q.Le (h * mq T) (mq 1)) (hh2 : Q.Le (invSucc 1 * h) (mq 1))
    {c : Q} (hc0 : Q.Lt 0 c) {qX : Nat}
    (hXQ : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ (invSucc 3) + τ * τ) (R.ofQ (mq (qX + 1))))
    (hwin : ∀ τ, R.Le (R.ofQ a1) τ → R.Le τ (R.ofQ b1) → R.Le (R.ofQ c) (R.ofQ σ * RXi τ))
    (hL1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U))
    {kη Tb Gm : Nat}
    (hlo : Q.Le (-(mq Tb)) (mq T + -(invSucc (2 * xiω Tb kη + 1) + invSucc (2 * xiω Tb kη + 1))))
    (hhi : Q.Le (gHp (mq T) (2 * xiω Tb kη + 1) Gm) (mq Tb)) (hcov : Q.Le (mq (N + 1)) (gHp (mq T) (2 * xiω Tb kη + 1) Gm))
    {kg : Nat} (hgap : R.Le (Tbd A C0 E N U K Bβ ξ y1 n + R.ofQ (invSucc kg))
      (Pbd E N U T qX h α a1 b1 c n (R.ofQ (mq 4 * invSucc kη)))) :
    ∃ γ : R, R.Le (R.ofQ (mq T)) γ ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  have hσ : Q.Le (Q.abs σ) 1 := by rcases hσ' with rfl | rfl <;> decide
  rcases grid_xi hσ (lo := mq T) (Gm := Gm) (k := kη) (Tb := Tb) hlo hhi with ⟨i, hi, hs⟩ | hall
  · -- a sign change between the grid point and the window
    have hsT : Q.Le (mq T) (gHp (mq T) (2 * xiω Tb kη + 1) i) := Q.le_trans (gp_zero _ _).2 (gp_mono _ _ (Nat.zero_le i))
    have hsTb : Q.Le (gHp (mq T) (2 * xiω Tb kη + 1) i) (mq Tb) := Q.le_trans (gp_mono _ _ hi) hhi
    have haTb : Q.Le a1 (mq Tb) := Q.le_trans (Q.le_of_lt (Q.lt_trans l45 l56)) (Q.le_trans hcov hhi)
    have nT : ∀ x : Q, Q.Le (mq T) x → Q.Le (-(mq Tb)) x := fun x hx =>
      Q.le_trans (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) hx
    have hwa := hwin _ (R.le_refl _) (R.ofQ_le (Q.le_of_lt l45))
    have hc0' : R.Le (R.ofQ 0) (R.ofQ c) := R.ofQ_le (Q.le_of_lt hc0)
    -- the signs of `Ξ` at the two points
    have sg : (R.Le (RXi (R.ofQ (gHp (mq T) (2 * xiω Tb kη + 1) i))) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ a1))) ∨
        (R.Le (R.ofQ 0) (RXi (R.ofQ (gHp (mq T) (2 * xiω Tb kη + 1) i))) ∧ R.Le (RXi (R.ofQ a1)) (R.ofQ 0)) := by
      rcases hσ' with rfl | rfl
      · exact Or.inl ⟨one_mul_le0 hs, R.le_trans hc0' (R.le_of_le_of_eqv hwa (RE.eqv [RXi (R.ofQ a1)]
          (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))⟩
      · refine Or.inr ⟨negone_mul_le0 hs, ?_⟩
        have := R.le_trans hc0' hwa
        exact R.le_trans (R.le_of_eqv (RE.eqv [RXi (R.ofQ a1)] (e1 := .var 0) (e2 := .neg (.mul (.const (-1)) (.var 0)))
          fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.neg_le_neg this) (R.le_of_eqv (RE.eqv []
            (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
    by_cases o1 : Q.Lt (gHp (mq T) (2 * xiω Tb kη + 1) i) a1
    · obtain ⟨γ, lo, _, z⟩ := zero_between o1 (nT _ hsT) haTb sg
      exact ⟨γ, R.le_trans (R.ofQ_le hsT) lo, z⟩
    · by_cases o2 : Q.Lt a1 (gHp (mq T) (2 * xiω Tb kη + 1) i)
      · have sg' : (R.Le (RXi (R.ofQ a1)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ (gHp (mq T) (2 * xiω Tb kη + 1) i)))) ∨
            (R.Le (R.ofQ 0) (RXi (R.ofQ a1)) ∧ R.Le (RXi (R.ofQ (gHp (mq T) (2 * xiω Tb kη + 1) i))) (R.ofQ 0)) := by
          rcases sg with ⟨x1, x2⟩ | ⟨x1, x2⟩
          · exact Or.inr ⟨x2, x1⟩
          · exact Or.inl ⟨x2, x1⟩
        obtain ⟨γ, lo, _, z⟩ := zero_between o2 (nT _ (Q.le_of_lt l34)) hsTb sg'
        exact ⟨γ, R.le_trans (R.ofQ_le (Q.le_of_lt l34)) lo, z⟩
      · -- equal points: `σΞ ≤ 0 < c ≤ σΞ`
        exfalso
        have e : Q.Eqv (gHp (mq T) (2 * xiω Tb kη + 1) i) a1 := Q.le_antisymm' (Q.le_of_not_lt o2) (Q.le_of_not_lt o1)
        have ee := RXi_respects (R.ofQ_eqv e)
        have h1 : R.Le (R.ofQ c) (R.ofQ 0) := R.le_trans hwa (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_symm ee)) hs)
        have q := R.ofQ_le_reflect h1
        unfold Q.Lt at hc0; unfold Q.Le at q
        simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hc0 q
        exact absurd q (by omega)
  · exfalso
    have core := hardy_core A hy0 hcos hy hm hA hy1 hy10 hEN hTM hUA hUL ha hb hc hd h0 hβ0 n hK hN hp hξ0 hξ1 hξ hfam hσ
      h2 h3 ha1 hb1 ha10 l12 l23 l34 l45 l56 hT1 hh2 (Q.le_of_lt hc0) hXQ hwin
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (fun τ a b => hall τ a (R.le_trans b (R.ofQ_le hcov))) hL1
    exact le_gap_false core hgap

end Gap

end Cx

end TDLean.Constructive
