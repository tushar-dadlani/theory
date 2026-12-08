import TDLean.Millennium.BSDCubeFE2
import TDLean.Millennium.BSDQFE4
import TDLean.Constructive.ComplexLog
import TDLean.Constructive.ExpInj
import TDLean.Constructive.CxBSDpFour2

/-!
# Cube sums `x³ + y³ = p`, functional equation III: the dual side of the theta transformation,
choice-free

For a prime `p ≡ 5 (mod 9)`, `N = 24p`, `M = 3p`, the two-table theta transformation `PhiS_feq` of the
cube-sum table `TC p` has dual side `Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}`, `κ = kapS M (N − 1) (TC p)`,
`c'_{kl} = cUK 2 0 N 1_{(k,l)}`. Here it collapses to a single theta series of `c_θ = thetaG (chiI p)`:

* `Zc`: `i(1 + 2ω) = −√3` (`ω = e(1/3)`, `ω² = −1 − ω`, `sin(2π/3) ≥ 1/3`, uniqueness of the
  positive square root of `3`), hence `−i = (1 + 2ω) · i(1 + 2ω)/3` (`negI_split`);
* `cUK_ind_lin`: `Σ_{k,l<N} w(k, l) cUK K L N 1_{(k,l)} n = cUK K L N w n`;
* **`kap_sumC`**: `Σ_{k,l} κ_{kl} c'_{kl}(n) = 128 · [64 ∣ n] c_θ(n/64)` — from `(1 + 2ω) Û = V`
  (`Uh_TC`), `cUK 2 0 N V (64m) = −1152p c_θ(m)` (`cUK_VC`, `cUK_VC_off`) and
  `e^{−3 log 2 − 2 log 3p − (1/2) log 3} · √3 · 24p · 1152p / 3 = 128` (`constC`);
* `tI_bd`: `|c_θ(n)| ≤ 8n`; `Phi_three`: `Φ_{3c} = 3Φ_c`; `Phi_sparse64`: `Φ_{c₆₄}(t) = Φ_c(t + log 64)`;
* **`PhiKC`**: `Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}(t) = 128 Φ_{c₆₄}(t)` (termwise via `QG.dLin`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

macro "qrCube" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;> push_cast <;> ring))

/-- `sin(2π/3) ≥ 1/3`. -/
theorem sin3_ge : R.Le (R.ofQ qthird) (R.sin (thP 2)) := by
  have hc : Q.Le 0 (mq 1 * invSucc 2) := by unfold Q.Le mq ofInt invSucc; decide
  have e : R.Eqv (R.ofQ (mq 1 * invSucc 2) * R.pi) (R.pi + -thP 2) :=
    RE.eqv [R.pi] (e1 := .mul (.const (mq 1 * invSucc 2)) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc 2))))) fun v => by qringP
  have h1 : R.Le (R.ofQ 1) (R.pi + -thP 2) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_of_le_of_eqv (cpi_geP hc) e)
  have h2 : R.Le (R.pi + -thP 2) (R.ofQ 2) :=
    R.le_of_eqv_of_le (R.eqv_symm e) (R.le_trans (cpi_leP hc)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  exact R.le_of_le_of_eqv (R.sin_ge_third_real h1 h2) (R.sin_pi_sub _)


theorem Wc_trig : Eqv Wc ⟨R.cos (thP 2), R.sin (thP 2)⟩ := ee_trig _

/-- `√3 = e^{(1/2) log 3}`. -/
abbrev sq3 : R := R.exp (R.ofQ (invSucc 1) * R.lnat 2)

theorem sq3_sq : R.Eqv (sq3 * sq3) (R.ofQ (mq 3)) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_lnat 2))
  exact RE.eqv [R.lnat 2] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .var 0) fun v => by qringP

/-- **`i (1 + 2ω) = −√3`**. -/
theorem Zc : Eqv (I * (ofR (R.ofQ 1) + ofZ 2 * Wc)) (-ofR sq3) := by
  have hs := sin3_ge
  have hW := Wc_trig
  have hsq : Eqv ((⟨R.cos (thP 2), R.sin (thP 2)⟩ : Cx) * ⟨R.cos (thP 2), R.sin (thP 2)⟩)
      (-ofR (R.ofQ 1) + -(⟨R.cos (thP 2), R.sin (thP 2)⟩ : Cx)) :=
    eqv_trans (mul_respects (eqv_symm hW) (eqv_symm hW)) (eqv_trans Wc_sq
      (add_respects (eqv_refl _) (neg_respects hW)))
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) hW))) ?_
  have hE := sq3_sq
  have hE0 : R.Le (R.ofQ 0) sq3 := R.exp_nonneg _
  generalize R.cos (thP 2) = c at *
  generalize R.sin (thP 2) = s at *
  generalize sq3 = E at *
  have hs3 : R.Le (R.ofQ (invSucc 2)) s := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc qthird; decide)) hs
  -- `(2c + 1) s = 0`
  have hd : R.Eqv ((R.ofQ 2 * c + R.ofQ 1) * s) (R.ofQ 0) := by
    refine R.eqv_trans (RE.eqv [c, s] (e1 := .mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1))
      (e2 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
        (.neg (.add (.neg (.const 0)) (.neg (.var 1))))) fun v => by qringP) ?_
    refine R.eqv_trans (R.add_respects hsq.2 (R.eqv_refl _)) ?_
    exact RE.eqv [s] (e1 := .add (.add (.neg (.const 0)) (.neg (.var 0))) (.neg (.add (.neg (.const 0)) (.neg (.var 0)))))
      (e2 := .const 0) fun v => by qringP
  have hd0 := R.eqv_zero_of_mul_pos hs3 hd
  -- `(2s)² = 3`
  have hD1 : R.Eqv ((c * c + -(s * s)) + -(-R.ofQ 1 + -c)) (R.ofQ 0) := by
    refine R.eqv_trans (R.add_respects hsq.1 (R.eqv_refl _)) ?_
    exact RE.eqv [c] (e1 := .add (.add (.neg (.const 1)) (.neg (.var 0))) (.neg (.add (.neg (.const 1)) (.neg (.var 0)))))
      (e2 := .const 0) fun v => by qringP
  have h2s : R.Eqv ((R.ofQ 2 * s) * (R.ofQ 2 * s)) (E * E) := by
    refine R.eqv_trans (RE.eqv [c, s] (e1 := .mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1)))
      (e2 := .add (.add (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1)))
        (.const (mq 3))) (.neg (.mul (.const (mq 4)) (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
          (.neg (.add (.neg (.const 1)) (.neg (.var 0)))))))) fun v => by qringP) ?_
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects hd0 hd0) (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) hD1))) ?_
    refine R.eqv_trans ?_ (R.eqv_symm hE)
    exact RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.const (mq 3))) (.neg (.mul (.const (mq 4)) (.const 0))))
      (e2 := .const (mq 3)) fun v => by qrCube
  have hs0 : R.Le (R.ofQ 0) s := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hs3
  have hs2 : R.Le (R.ofQ (invSucc 2)) (R.ofQ 2 * s) :=
    R.le_trans hs3 (R.le_of_le_of_eqv (le_add_nnE hs0)
      (RE.eqv [s] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0)) fun v => by qringP))
  have hsE := R.eqv_of_sq_eqv hs2 hE0 h2s
  refine ⟨?_, ?_⟩
  · refine R.eqv_trans (RE.eqv [c, s] (e1 := .add (.mul (.const 0) (.add (.const 1) (.add (.mul (.const (ofInt 2)) (.var 0))
      (.neg (.mul (.const 0) (.var 1)))))) (.neg (.mul (.const 1) (.add (.const 0) (.add (.mul (.const (ofInt 2)) (.var 1))
        (.mul (.const 0) (.var 0)))))))
      (e2 := .neg (.mul (.const 2) (.var 1))) fun v => by qringP) ?_
    exact R.neg_respects hsE
  · refine R.eqv_trans (RE.eqv [c, s] (e1 := .add (.mul (.const 0) (.add (.const 0) (.add (.mul (.const (ofInt 2)) (.var 1))
        (.mul (.const 0) (.var 0))))) (.mul (.const 1) (.add (.const 1) (.add (.mul (.const (ofInt 2)) (.var 0))
      (.neg (.mul (.const 0) (.var 1)))))))
      (e2 := .add (.mul (.const 2) (.var 0)) (.const 1)) fun v => by qringP) ?_
    refine R.eqv_trans hd0 ?_
    exact RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrCube


/-! ## Linearity of the lattice coefficient in the table -/

theorem ind_pickC {N : ℕ} (w : ℕ → ℕ → ℤ) {s t : ℕ} (hs : s < N) (ht : t < N) (A : ℤ) :
    chIsum (fun k => chIsum (fun l => w k l * (QTh.indT k l s t * A)) N) N = w s t * A :=
  QG.ind_pick w hs ht A

/-- **`Σ_{k,l<N} w(k, l) cUK K L N 1_{(k,l)} n = cUK K L N w n`.** -/
theorem cUK_ind_lin {N : ℕ} (hN : 0 < N) (K L : ℕ) (w : ℕ → ℕ → ℤ) (n : ℕ) :
    chIsum (fun k => chIsum (fun l => w k l * SXT.cUK K L N (QTh.indT k l) n) N) N = SXT.cUK K L N w n := by
  unfold SXT.cUK
  have e1 : ∀ k l, w k l * zbx41 (fun x => zbx41 (fun y => if ((K + 1 : ℕ) : ℤ) * (x * x) + ((L + 1 : ℕ) : ℤ) * (y * y)
      = (n : ℤ) then QTh.indT k l (mdP N x) (mdP N y) * x else 0) n) n = zbx41 (fun x => zbx41 (fun y =>
      w k l * (if ((K + 1 : ℕ) : ℤ) * (x * x) + ((L + 1 : ℕ) : ℤ) * (y * y) = (n : ℤ) then
        QTh.indT k l (mdP N x) (mdP N y) * x else 0)) n) n := by
    intro k l
    rw [← zbx41_mul]
    exact zbx41_congr fun x _ _ => (zbx41_mul _ _ _).symm
  simp only [e1]
  rw [cs41_congr (g := fun k => zbx41 (fun x => chIsum (fun l => zbx41 (fun y =>
      w k l * (if ((K + 1 : ℕ) : ℤ) * (x * x) + ((L + 1 : ℕ) : ℤ) * (y * y) = (n : ℤ) then
        QTh.indT k l (mdP N x) (mdP N y) * x else 0)) n) N) n)
    fun k _ => zbx41_cs _ _ _]
  rw [zbx41_cs]
  refine zbx41_congr fun x _ _ => ?_
  rw [cs41_congr (g := fun k => zbx41 (fun y => chIsum (fun l =>
      w k l * (if ((K + 1 : ℕ) : ℤ) * (x * x) + ((L + 1 : ℕ) : ℤ) * (y * y) = (n : ℤ) then
        QTh.indT k l (mdP N x) (mdP N y) * x else 0)) N) n)
    fun k _ => zbx41_cs _ _ _]
  rw [zbx41_cs]
  refine zbx41_congr fun y _ _ => ?_
  by_cases h : ((K + 1 : ℕ) : ℤ) * (x * x) + ((L + 1 : ℕ) : ℤ) * (y * y) = (n : ℤ)
  · simp only [if_pos h]
    exact ind_pickC w (mdP_lt hN x) (mdP_lt hN y) x
  · simp only [if_neg h, Int.mul_zero]
    exact cs41_zero fun k _ => cs41_zero fun l _ => rfl


/-! ## The finite identity -/

/-- `−i = (1 + 2ω) · (i(1 + 2ω)/3)`. -/
theorem negI_split : Eqv (-I) ((ofR (R.ofQ 1) + ofZ 2 * Wc) *
    (I * (ofR (R.ofQ 1) + ofZ 2 * Wc) * ofR (R.ofQ (invSucc 2)))) := by
  refine eqv_symm (eqv_trans (CE.eqv [Wc] (e1 := .mul (.add (.const 1) (.mul (.const (ofInt 2)) (.var 0)))
      (.mul (.mul .ci (.add (.const 1) (.mul (.const (ofInt 2)) (.var 0)))) (.const (invSucc 2))))
    (e2 := .mul (.mul .ci (.const (invSucc 2))) (.add (.add (.const 1) (.mul (.const (mq 4)) (.var 0)))
      (.mul (.const (mq 4)) (.mul (.var 0) (.var 0))))) (fun v => by cering2) (fun v => by cering2)) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) Wc_sq))) ?_
  exact CE.eqv [Wc] (e1 := .mul (.mul .ci (.const (invSucc 2))) (.add (.add (.const 1) (.mul (.const (mq 4)) (.var 0)))
      (.mul (.const (mq 4)) (.add (.neg (.const 1)) (.neg (.var 0))))))
    (e2 := .neg .ci) (fun v => by cering2) (fun v => by cering2)

/-- `e^{−3 log 2 − 2 log 3p − (1/2) log 3} · √3 · 24p · (1/3) · 1152p = 128`. -/
theorem constC {p : ℕ} (hp1 : 1 ≤ p) :
    R.Eqv (R.exp (SXT.KKs (p * 3)) * sq3 * (R.ofQ (mq (p * 3 * 2 * 4)) * R.ofQ (invSucc 2) * R.ofQ (mq (1152 * p))))
      (R.ofQ (mq 128)) := by
  have h1 := R.exp_lnat 1
  have hm := R.exp_lnat (p * 3 - 1)
  rw [show p * 3 - 1 + 1 = p * 3 by omega] at hm
  have eA : R.Eqv (R.exp (SXT.KKs (p * 3)) * sq3) (R.exp (-(R.ofQ (mq 3) * R.lnat 1) + -(R.ofQ (mq 2) * R.lnat (p * 3 - 1)))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat 1, R.lnat (p * 3 - 1), R.lnat 2]
      (e1 := .add (.add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
        (.neg (.mul (.const (invSucc 1)) (.var 2)))) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1)))) fun v => by qringP))
  have eQ' : R.Eqv (R.ofQ (mq (p * 3 * 2 * 4)) * R.ofQ (invSucc 2) * R.ofQ (mq (1152 * p)))
      (R.ofQ (mq 128) * (R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) * R.ofQ (mq (1 + 1)) *
        R.ofQ (mq (p * 3)) * R.ofQ (mq (p * 3)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (mq (p * 3 * 2 * 4))) (.const (invSucc 2))) (.const (mq (1152 * p))))
      (e2 := .mul (.const (mq 128)) (.mul (.mul (.mul (.mul (.const (mq (1 + 1))) (.const (mq (1 + 1))))
        (.const (mq (1 + 1)))) (.const (mq (p * 3)))) (.const (mq (p * 3))))) fun v => by qrCube
  refine R.eqv_trans (R.mul_respects eA eQ') ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm h1) (R.eqv_symm h1)) (R.eqv_symm h1))
      (R.eqv_symm hm)) (R.eqv_symm hm)))) ?_
  generalize R.lnat 1 = a
  generalize R.lnat (p * 3 - 1) = b
  have e5 : R.Eqv (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) * (R.exp a * R.exp a * R.exp a * R.exp b * R.exp b))
      (R.ofQ 1) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))) (R.eqv_refl _))))) ?_
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [a, b] (e1 := .add (.add (.neg (.mul (.const (mq 3)) (.var 0))) (.neg (.mul (.const (mq 2)) (.var 1))))
      (.add (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 1)) (.var 1))) (e2 := .const 0) fun v => by qringP
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects e5 (R.eqv_refl (R.ofQ (mq 128)))) ?_)
  · generalize R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * b)) = X
    generalize R.exp a = A
    generalize R.exp b = B
    exact RE.eqv [X, A, B] (e1 := .mul (.var 0) (.mul (.const (mq 128)) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2)))) (e2 := .mul (.mul (.var 0) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.var 2)) (.var 2))) (.const (mq 128))) fun v => by qringP
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq 128))) (e2 := .const (mq 128)) fun v => by qrCube

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

/-- `cUK 2 0 (24p) V n = −1152p · [64 ∣ n] c_θ(n/64)`. -/
theorem cUK_VC_sp (n : ℕ) :
    SXT.cUK 2 0 (p * 3 * 2 * 4) (VC p) n = -(((1152 * p : ℕ) : ℤ) * SXT.spK 64 (thetaG (chiI p)) n) := by
  unfold SXT.spK
  by_cases h : n % 64 = 0
  · rw [if_pos h]
    have e := cUK_VC hp hp9 (n / 64)
    rw [show 64 * (n / 64) = n by omega] at e
    rw [e]; push_cast; ring
  · rw [if_neg h, cUK_VC_off hp hp9 n h]; ring

/-- The weight constant `e^{KKs} · 24p · i(1 + 2ω)/3`. -/
abbrev C1c (P : ℕ) (p : ℕ) : Cx := ofR (R.exp (SXT.KKs (p * 3))) * ofR (R.ofQ (mq (P + 1))) *
  (I * (ofR (R.ofQ 1) + ofZ 2 * Wc) * ofR (R.ofQ (invSucc 2)))

omit hp hp9 in
theorem C1c_val {P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (X : ℤ) :
    Eqv (C1c P p * ofZ (-(((1152 * p : ℕ) : ℤ) * X))) (ofZ (128 * X)) := by
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hP
    · exact h
  unfold C1c
  rw [hP]
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects Zc (eqv_refl _)))
    (eqv_trans (ofZ_negE _) (neg_respects (ofZ_mul _ _)))) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (p * 3))), ofR (R.ofQ (mq (p * 3 * 2 * 4))), ofR sq3,
      ofR (R.ofQ (invSucc 2)), ofZ ((1152 * p : ℕ) : ℤ), ofZ X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.neg (.var 2)) (.var 3))) (.neg (.mul (.var 4) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 1) (.var 3)) (.var 4))) (.var 5))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _))
    (eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)) (eqv_symm (ofR_mul' _ _))))
    (eqv_symm (ofR_mul' _ _))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (ofR_respects' (constC hp1)) (eqv_refl _)) ?_
  exact eqv_symm (ofZ_mul _ _)

/-- **The finite identity**: `Σ_{k,l<N} κ_{kl} c'_{kl}(n) = 128 · [64 ∣ n] c_θ(n/64)`, `N = 24p`. -/
theorem kap_sumC {P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (n : ℕ) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l n)) (P + 1)) (P + 1))
      (ofZ (128 * SXT.spK 64 (thetaG (chiI p)) n)) := by
  have hPm : p * 3 * 2 * 4 - 1 = P := by omega
  have t1 : ∀ k l, Eqv (SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l n))
      (C1c P p * ofZ (VC p k l * SXT.csS (P + 1) k l n)) := fun k l => by
    have hU := Uh_TC hp hp9 k l
    rw [hPm] at hU
    unfold SXT.kapS SXT.KcS
    refine eqv_trans (mul_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) negI_split))
      (eqv_refl _)) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.exp (SXT.KKs (p * 3))), ofR (R.ofQ (mq (P + 1))), ofR (R.ofQ 1) + ofZ 2 * Wc,
        I * (ofR (R.ofQ 1) + ofZ 2 * Wc) * ofR (R.ofQ (invSucc 2)), QTh.Uh P (TC p) k l, ofZ (SXT.csS (P + 1) k l n)]
      (e1 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 4)) (.var 5))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 2) (.var 4)) (.var 5)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    exact mul_respects (eqv_refl _) (eqv_trans (mul_respects hU (eqv_refl _)) (eqv_symm (ofZ_mul _ _)))
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_respects' fun l _ => t1 k l)
    (eqv_symm (mul_esum' _ _ _))) ?_
  refine eqv_trans (eqv_symm (mul_esum' _ _ _)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun k _ => esum_ofZ _ _) (esum_ofZ _ _))) ?_
  have e : chIsum (fun k => chIsum (fun l => VC p k l * SXT.csS (P + 1) k l n) (P + 1)) (P + 1) =
      -(((1152 * p : ℕ) : ℤ) * SXT.spK 64 (thetaG (chiI p)) n) := by
    rw [cUK_ind_lin (Nat.succ_pos P) 2 0 (VC p) n, show P.succ = p * 3 * 2 * 4 from hP]
    exact cUK_VC_sp hp hp9 n
  rw [e]
  exact C1c_val hP _

/-! ## Coefficient bounds -/

/-- `|c_θ(n)| ≤ 8n` (from `3 c_θ(m) = cUK 0 2 (24p) TC (4m)`, `|cUK n| ≤ 6n`). -/
theorem tI_bd : CBd (thetaG (chiI p)) 8 := fun m => by
  have h := SXT.cUK_lin (N := p * 3 * 2 * 4) (by have := hp.1; omega) 0 2 (fun r _ s _ => TC_bd p r s) (4 * (m + 1))
  rw [cUK_TC24 hp hp9, Int.natAbs_mul] at h
  generalize (thetaG (chiI p) (m + 1)).natAbs = X at h ⊢
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this] at h
  omega

theorem t3_bd : CBd (fun m => 3 * thetaG (chiI p) m) 24 := fun m => by
  have h := tI_bd hp hp9 m
  show (3 * thetaG (chiI p) (m + 1)).natAbs ≤ 24 * (m + 1)
  rw [Int.natAbs_mul]
  have : (3 : ℤ).natAbs = 3 := rfl
  rw [this]; omega

theorem tsp_bd : CBd (SXT.spK 64 (thetaG (chiI p))) 8 := fun m => by
  show (if (m + 1) % 64 = 0 then thetaG (chiI p) ((m + 1) / 64) else 0).natAbs ≤ 8 * (m + 1)
  by_cases h : (m + 1) % 64 = 0
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 64 = j + 1 := ⟨(m + 1) / 64 - 1, by omega⟩
    have hb := tI_bd hp hp9 j
    rw [hj]
    generalize (thetaG (chiI p) (j + 1)).natAbs = X at hb ⊢
    omega
  · rw [if_neg h]; exact Nat.zero_le _

end P5

/-! ## Theta series -/

/-- `Φ_{3c} = 3 Φ_c`. -/
theorem Phi_three {c : ℕ → ℤ} {B B' : ℕ} (hc : CBd c B) (hc3 : CBd (fun m => 3 * c m) B') (u : R) :
    Eqv (MCx.Phi (fun m => 3 * c m) hc3 u) (ofZ 3 * MCx.Phi c hc u) := by
  unfold MCx.Phi
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofZ 3) (qB_dbound hc u)) fun m => ?_) (dLim_cmul _ _ _)
  show Cx.Eqv (ofZ (3 * c (m + 1)) * _) (ofZ 3 * (ofZ (c (m + 1)) * _))
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

theorem lnat_64 (m : ℕ) : R.Eqv (R.lnat m + R.lnat 63) (R.lnat (64 * m + 63)) := by
  have h := lnat_add m 63
  rw [show (m + 1) * (63 + 1) - 1 = 64 * m + 63 by omega] at h
  exact h

/-- **`Φ_{c₆₄}(t) = Φ_c(t + log 64)`** for `c₆₄(n) = [64 ∣ n] c(n/64)`. -/
theorem Phi_sparse64 {c : ℕ → ℤ} {B B' : ℕ} (hc : CBd c B) (hc2 : CBd (SXT.spK 64 c) B') (t : R) :
    Eqv (MCx.Phi (SXT.spK 64 c) hc2 t) (MCx.Phi c hc (t + R.lnat 63)) := by
  unfold MCx.Phi
  refine eqv_symm (dLim_sparse (σ := fun m => 64 * m + 63) (fun m => show 64 * m + 63 < 64 * (m + 1) + 63 by omega) _ _ (fun m => ?_) (fun n hn => ?_))
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp (t + R.lnat 63))))
      (ofZ (SXT.spK 64 c (64 * m + 63 + 1)) * exp (-ofR (R.exp (Lb (64 * m + 63)) * R.exp t)))
    unfold SXT.spK
    rw [if_pos (show (64 * m + 63 + 1) % 64 = 0 by omega), show (64 * m + 63 + 1) / 64 = m + 1 by omega]
    refine mul_respects (eqv_refl _) (exp_respects (neg_respects (ofR_respects' ?_)))
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_refl _) (lnat_64 m)) (R.eqv_refl _))
    exact RE.eqv [lB, R.lnat m, t, R.lnat 63]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 3))) (.var 2)) fun v => by qringP
  · show Eqv (ofZ (SXT.spK 64 c (n + 1)) * _) _
    unfold SXT.spK
    rw [if_neg (show ¬ ((n + 1) % 64 = 0) from fun h => hn (n / 64) (show 64 * (n / 64) + 63 = n by omega))]
    exact Cx.ofZ_zero_mul _

section P5b

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

/-- **The dual side collapses**: `Σ_{k,l<24p} κ_{kl} Φ_{c'_{kl}}(t) = 128 Φ_{c₆₄}(t)`. -/
theorem PhiKC {P : ℕ} (hP : P + 1 = p * 3 * 2 * 4) (u : R) :
    Eqv (esum (fun k => esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
        MCx.Phi (SXT.csS (P + 1) k l) (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1))
      (ofZ 128 * MCx.Phi (SXT.spK 64 (thetaG (chiI p))) (tsp_bd hp hp9) u) := by
  unfold MCx.Phi
  have i0 : ∀ k, Eqv (esum (fun l => SXT.kapS (p * 3) P (TC p) k l * dLim (qB (SXT.csS (P + 1) k l) u)
        (qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u)) (P + 1))
      (dLim (fun m => esum (fun l => SXT.kapS (p * 3) P (TC p) k l * qB (SXT.csS (P + 1) k l) u m) (P + 1))
        (QG.dbLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
          (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
          (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1))) := fun k =>
    QG.dLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)
  refine eqv_trans (esum_respects' fun k _ => i0 k) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_symm (QG.one_mulC _)) ?_
  refine eqv_trans (QG.dLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => QG.dbLin (SXT.kapS (p * 3) P (TC p) k) (fun l => qB (SXT.csS (P + 1) k l) u)
      (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (SXT.csS_bd (Nat.succ_pos P) k l) u) (P + 1)) (P + 1)) ?_
  refine eqv_trans ?_ (dLim_cmul _ _ (DBound_cmul _ (qB_dbound (tsp_bd hp hp9) u)))
  refine dLim_congr _ _ fun m => ?_
  show Eqv (esum (fun k => ofR (R.ofQ 1) * esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))) (P + 1)) (P + 1))
    (ofZ 128 * (ofZ (SXT.spK 64 (thetaG (chiI p)) (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))))
  generalize exp (-ofR (R.exp (Lb m) * R.exp u)) = E
  have i1 : ∀ k, Eqv (ofR (R.ofQ 1) * esum (fun l => SXT.kapS (p * 3) P (TC p) k l *
      (ofZ (SXT.csS (P + 1) k l (m + 1)) * E)) (P + 1))
      (esum (fun l => SXT.kapS (p * 3) P (TC p) k l * ofZ (SXT.csS (P + 1) k l (m + 1))) (P + 1) * E) := fun k =>
    eqv_trans (QG.one_mulC _) (eqv_trans (esum_respects' fun l _ => eqv_symm (Cx.mul_assoc _ _ _))
      (QG.esum_mulR _ _ _))
  refine eqv_trans (eqv_trans (esum_respects' fun k _ => i1 k) (QG.esum_mulR _ _ _)) ?_
  refine eqv_trans (mul_respects (kap_sumC hp hp9 hP (m + 1)) (eqv_refl _)) ?_
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

end P5b


end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.Zc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Zc

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_ind_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_ind_lin

/-- info: 'TDLean.Millennium.BSD.SX.CS.constC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.constC

/-- info: 'TDLean.Millennium.BSD.SX.CS.kap_sumC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.kap_sumC

/-- info: 'TDLean.Millennium.BSD.SX.CS.tI_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.tI_bd

/-- info: 'TDLean.Millennium.BSD.SX.CS.Phi_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Phi_three

/-- info: 'TDLean.Millennium.BSD.SX.CS.Phi_sparse64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Phi_sparse64

/-- info: 'TDLean.Millennium.BSD.SX.CS.PhiKC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.PhiKC
