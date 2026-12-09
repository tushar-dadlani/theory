import TDLean.Millennium.BSDRVZR2

/-!
# Route T, M1, piece (b5), part 3a: the integrable majorant of the real row, choice-free

For a real class the row `y = 0` has the Mellin integrand `g(t) = rpE(0, t) Ocl41 P c t = eᵗ Σ_{n ≡ c (N)} n e^{−πn²eᵗ}`
(`N = P + 1`), whose dual series `(1/N) Σ_m φ_m β_m f_{0, β_m}(t)` (`BSDRVZP1.rp_row`) is not dominated termwise by
an integrable function. To pass to the limit `α → 0` of the rows `rpE(α, t) Ocl41`, the difference
`(1 − e^{−πα²eᵗ}) g(t)` is bounded by `πα² eᵗ |g(t)|`, and here

    **`eᵗ ‖Σ_m φ_m β_m f_{0, β_m}(t)‖ ≤ K_M F(t)`** for every `t` (`rz_maj`),  `F = f_{1/2, 1/(2N)}` (`rzF`),

which is integrable with `∫ F ≤ 2N` (`BSDRVZK4.rkK_le`). The bound is proved separately (`rz_split`, stability
of `≤`) for

* `t ≤ 0` from the dual terms (`rz_dual`: `β f_{0,β}(t) ≤ K₁ e^{−t} F(t) (m+1)^{−2}`, from
  `e^{−π(β² − b²)e^{−t}} (m+1)⁴ ≤ 4N⁴`), and
* `t ≥ 0` from the direct class sums (`rz_dir`: `(m+1) e^{−π(m+1)²eᵗ} ≤ K₂ e^{−2t} F(t) (m+1)^{−2}`, from
  `Y³ e^{−3Y/2} ≤ 8`, `Y = (m+1)²eᵗ`), with `N rpE(0,t) Ocl41 = Σ_m φ_m β_m f_{0,β_m}` (`rp_row`).

Numerics (`scripts/explore/rvz/rvz_b3.py`, `N = 6`, `c = 1`): `∫_ℝ g = cot(πc/N)/N` and `max eᵗ|g|/F ≈ 0.097`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Elementary real facts -/

/-- `b = 1/(2N)`, `N = P + 1`. -/
abbrev rzb (P : Nat) : R := R.ofQ (invSucc (2 * P + 1))

/-- **The majorant** `F(s) = f_{1/2, 1/(2N)}(s) = e^{−s/2 − π(eˢ/4 + e^{−s}/(4N²))}`. -/
abbrev rzF (P : Nat) (s : R) : R := rkf rkh (rzb P) s

/-- A closed bound may be proved separately for `t ≤ 0` and for `t ≥ 0` (`≤` is stable). -/
theorem rz_split {X Y t : R} (h1 : R.Le t (R.ofQ 0) → R.Le X Y) (h2 : R.Le (R.ofQ 0) t → R.Le X Y) : R.Le X Y :=
  R.le_of_not_lt fun hl => R.not_lt_of_le (h2 (R.le_of_not_lt fun ht => R.not_lt_of_le (h1 (R.le_of_lt ht)) hl)) hl

theorem rz_exp_le1 {x : R} (h : R.Le x (R.ofQ 0)) : R.Le (R.exp x) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.exp_mono h) R.exp_zero

theorem rz_neg_nn {s : R} (h : R.Le s (R.ofQ 0)) : R.Le (R.ofQ 0) (-s) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by rkq) (R.neg_le_neg h)

/-- `|1 − e^{−y}| ≤ y` for `y ≥ 0`. -/
theorem rz_one_sub {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.abs (R.ofQ 1 + -R.exp (-y))) y := by
  have h1 : R.Le (R.exp (-y)) (R.ofQ 1) := rz_exp_le1 (rk_neg_nonpos hy)
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + -R.exp (-y)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun v => by rkq))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
  refine R.le_of_eqv_of_le (R.abs_of_nonneg h0) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.one_sub_le_exp_neg hy)))
    (R.le_of_eqv (RE.eqv [y] (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) (e2 := .var 0) fun v => by rkq)))

/-- `e^{−π·0²·x} = 1`. -/
theorem rz_e0 (x : R) : R.Eqv (R.exp (-(R.pi * (R.ofQ 0 * R.ofQ 0) * x))) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.pi, x] (e1 := .neg (.mul (.mul (.var 0) (.mul (.const 0) (.const 0))) (.var 1)))
    (e2 := .const 0) fun v => by rkq)) R.exp_zero

/-- `f_{0, β}(t) = e^{−t/2} e^{−πβ²e^{−t}}`. -/
theorem rz_f0 (β t : R) : R.Eqv (rkf (R.ofQ 0) β t) (R.exp (-(rkh * t)) * R.exp (-(R.pi * (β * β * R.exp (-t))))) := by
  refine R.eqv_trans (rp_e4 (R.ofQ 0) t β) (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (rz_e0 _)) (R.eqv_refl _)) ?_)
  exact RE.eqv [R.exp (-(rkh * t)), R.exp (-(R.pi * (β * β * R.exp (-t))))] (e1 := .mul (.mul (.var 0) (.const 1)) (.var 1))
    (e2 := .mul (.var 0) (.var 1)) fun v => by rkq

/-- **`f_{α, β}(t) = e^{−πα²eᵗ} f_{0, β}(t)`**. -/
theorem rz_fα (α β t : R) : R.Eqv (rkf α β t) (R.exp (-(R.pi * (α * α) * R.exp t)) * rkf (R.ofQ 0) β t) := by
  refine R.eqv_trans (rp_e4 α t β) (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rz_f0 β t))))
  exact RE.eqv [R.exp (-(rkh * t)), R.exp (-(R.pi * (α * α) * R.exp t)), R.exp (-(R.pi * (β * β * R.exp (-t))))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by rkq

theorem rz_q_nn (a b : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq a * (invSucc b * invSucc b))) :=
  R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))

theorem rz_pi_ge {X : R} (hX : R.Le (R.ofQ 0) X) : R.Le (R.ofQ (mq 2) * X) (R.pi * X) :=
  R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .const 2) fun v => by rkq)) R.two_le_pi) hX

/-- `π (1/2)² x ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem rz_A_le {x : R} (h1 : R.Le x (R.ofQ 1)) : R.Le (R.pi * (rkh * rkh) * x) (R.ofQ (mq 1)) := by
  have hh : R.Le (R.ofQ 0) (rkh * rkh) := R.mul_nonneg rkh_nonneg rkh_nonneg
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg rv_pi_nn hh) h1) (R.le_trans (R.mul_le_mul_nonneg
    (R.mul_le_mul_nonneg R.pi_le_four hh) (R.ofQ_le (by unfold Q.Le; decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const 4) (.mul (.const (invSucc 1)) (.const (invSucc 1)))) (.const 1)) (e2 := .const (mq 1)) fun v => by rkq

/-! ## 2. The dual terms for `t ≤ 0` -/

/-- The constant of the dual side. -/
abbrev rzK1 (P : Nat) : Nat := 4 * ((P + 1) * (P + 1) * ((P + 1) * (P + 1))) * eB 1

theorem rz_gq (P : Nat) : Q.Eqv (invSucc P * invSucc P * (invSucc P * invSucc P) * mq ((P + 1) * (P + 1) * ((P + 1) * (P + 1)))) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- `y = π(β² − b²)e^{−s} ≥ (m+1)²/N²` for `s ≤ 0`. -/
theorem rz_dual_y (P m : Nat) {s : R} (hs : R.Le s (R.ofQ 0)) :
    R.Le (R.ofQ (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P)))
      (R.pi * ((rpB P m * rpB P m + -(rzb P * rzb P)) * R.exp (-s))) := by
  have e1 : R.Eqv (R.ofQ (mq 2) * (rpB P m * rpB P m + -(rzb P * rzb P)))
      (R.ofQ (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P)) + R.ofQ (mq (4 * m * m + 8 * m + 2) * (invSucc (2 * P + 1) * invSucc (2 * P + 1)))) := by
    unfold rpB
    exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.add (.mul (.const (mq (m + 1) * invSucc P)) (.const (mq (m + 1) * invSucc P)))
        (.neg (.mul (.const (invSucc (2 * P + 1))) (.const (invSucc (2 * P + 1)))))))
      (e2 := .add (.const (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P)))
        (.const (mq (4 * m * m + 8 * m + 2) * (invSucc (2 * P + 1) * invSucc (2 * P + 1))))) fun v => by rkq
  have hD := rz_q_nn ((m + 1) * (m + 1)) P
  have hD2 := rz_q_nn (4 * m * m + 8 * m + 2) (2 * P + 1)
  have hX : R.Le (R.ofQ 0) (rpB P m * rpB P m + -(rzb P * rzb P)) := by
    have h := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.add_nonneg' hD hD2) (R.le_of_eqv (R.eqv_symm e1)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun v => by rkq))
      (R.le_trans h (R.le_of_eqv (RE.eqv [rpB P m * rpB P m + -(rzb P * rzb P)]
        (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by rkq)))
  have hE : R.Le (R.ofQ 1) (R.exp (-s)) := R.one_le_exp (rz_neg_nn hs)
  have h2 := rz_pi_ge (R.mul_nonneg hX (R.exp_nonneg (-s)))
  refine R.le_trans ?_ h2
  refine R.le_trans ?_ (R.mul_le_mul_left' (rv_mq_nn 2) (R.mul_le_mul_left' hX hE))
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P)))
    (e2 := .add (.const (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P))) (.const 0)) fun v => by rkq)) (R.add_le_add (R.le_refl _) hD2)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm e1)) (R.le_of_eqv ?_)
  exact RE.eqv [rpB P m * rpB P m + -(rzb P * rzb P)] (e1 := .mul (.const (mq 2)) (.var 0)) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.const 1))) fun v => by rkq

/-- `β (m+1)² ≤ ((m+1)²)²`. -/
theorem rz_b3 (P m : Nat) : R.Le (rpB P m * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))
    (R.ofQ (mq ((m + 1) * (m + 1))) * R.ofQ (mq ((m + 1) * (m + 1)))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (rpB_le P m) (R.mul_nonneg (rv_mq_nn _) (rv_mq_nn _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
    (e2 := .const (mq ((m + 1) * ((m + 1) * (m + 1))))) fun v => by rkq)) (R.le_trans (rv_mq_mono ?_) (R.le_of_eqv (R.eqv_symm (rv_mqmul _ _))))
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

theorem rz_dual_Z1 (P m : Nat) {y : R}
    (g : R.Le (R.exp (-y) * (R.ofQ (mq ((m + 1) * (m + 1))) * R.ofQ (mq ((m + 1) * (m + 1)))))
      (R.ofQ (mq (4 * ((P + 1) * (P + 1) * ((P + 1) * (P + 1))))))) :
    R.Le (rpB P m * R.exp (-y)) (R.ofQ (mq (4 * ((P + 1) * (P + 1) * ((P + 1) * (P + 1))))) * rvrp m) := by
  refine rv_div_rp (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (rz_b3 P m)) g))
  exact RE.eqv [rpB P m, R.exp (-y), R.ofQ (mq (m + 1))] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2)))) fun v => by rkq

theorem rz_alg1 {β Eh EBb Ey Es Ems EA EA' : R} (p1 : R.Eqv (Es * Ems) (R.ofQ 1)) (p2 : R.Eqv (EA' * EA) (R.ofQ 1)) :
    R.Eqv (β * (Eh * (EBb * Ey))) (Ems * (Eh * EA * EBb) * (β * Ey * Es * EA')) := by
  refine R.eqv_trans (RE.eqv [β, Eh, EBb, Ey] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.mul (.const 1) (.const 1))) fun v => by rkq) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm p1) (R.eqv_symm p2))) ?_
  exact RE.eqv [β, Eh, EBb, Ey, Es, Ems, EA, EA'] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (.mul (.mul (.var 4) (.var 5)) (.mul (.var 7) (.var 6))))
    (e2 := .mul (.mul (.var 5) (.mul (.mul (.var 1) (.var 6)) (.var 2))) (.mul (.mul (.mul (.var 0) (.var 3)) (.var 4)) (.var 7))) fun v => by rkq

theorem rz_fin1 {W Z X : R} {A B : Nat} (hW : R.Le (R.ofQ 0) W) (hZ : R.Le Z (R.ofQ (mq A) * X * R.ofQ 1 * R.ofQ (mq B))) :
    R.Le (W * Z) (R.ofQ (mq (A * B)) * W * X) :=
  R.le_trans (R.mul_le_mul_left' hW hZ) (R.le_of_eqv (RE.eqv [W, X] (e1 := .mul (.var 0) (.mul (.mul (.mul (.const (mq A)) (.var 1)) (.const 1)) (.const (mq B))))
    (e2 := .mul (.mul (.const (mq (A * B))) (.var 0)) (.var 1)) fun v => by rkq))

/-- **The dual term for `s ≤ 0`**: `β_m f_{0, β_m}(s) ≤ K₁ e^{−s} F(s) (m+1)^{−2}`. -/
theorem rz_dual (P m : Nat) {s : R} (hs : R.Le s (R.ofQ 0)) :
    R.Le (rpB P m * rkf (R.ofQ 0) (rpB P m) s) (R.ofQ (mq (rzK1 P)) * (R.exp (-s) * rzF P s) * rvrp m) := by
  have g := rk_gdec (q := invSucc P * invSucc P) (Kq := (P + 1) * (P + 1) * ((P + 1) * (P + 1))) (a := (m + 1) * (m + 1))
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (rz_gq P) (rz_dual_y P m hs)
  have hZ1 := rz_dual_Z1 P m g
  have hEs : R.Le (R.exp s) (R.ofQ 1) := rz_exp_le1 hs
  have hEA' := rexp_le_eB' (rz_A_le hEs)
  have hZ := rmul_le2 (rmul_le2 hZ1 hEs (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (R.exp_nonneg _)) hEA'
    (R.mul_nonneg (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (R.ofQ_le (by unfold Q.Le; decide))) (R.exp_nonneg _)
  have eβ : R.Eqv (R.exp (-(R.pi * (rpB P m * rpB P m * R.exp (-s)))))
      (R.exp (-(R.pi * (rzb P * rzb P * R.exp (-s)))) * R.exp (-(R.pi * ((rpB P m * rpB P m + -(rzb P * rzb P)) * R.exp (-s))))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.pi, rpB P m, rzb P, R.exp (-s)]
      (e1 := .neg (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 3))))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 3))))
        (.neg (.mul (.var 0) (.mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))) (.var 3))))) fun v => by rkq))
      (R.exp_add _ _)
  have eL := R.mul_respects (R.eqv_refl (rpB P m)) (R.eqv_trans (rz_f0 (rpB P m) s) (R.mul_respects (R.eqv_refl _) eβ))
  have key := rz_alg1 (β := rpB P m) (Eh := R.exp (-(rkh * s))) (EBb := R.exp (-(R.pi * (rzb P * rzb P * R.exp (-s)))))
    (Ey := R.exp (-(R.pi * ((rpB P m * rpB P m + -(rzb P * rzb P)) * R.exp (-s))))) (R.exp_mul_exp_neg s) (R.exp_mul_exp_neg (R.pi * (rkh * rkh) * R.exp s))
  have hW : R.Le (R.ofQ 0) (R.exp (-s) * (R.exp (-(rkh * s)) * R.exp (-(R.pi * (rkh * rkh) * R.exp s)) * R.exp (-(R.pi * (rzb P * rzb P * R.exp (-s)))))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) (R.exp_nonneg _))
  refine R.le_of_eqv_of_le (R.eqv_trans eL key) (R.le_trans (rz_fin1 hW hZ) (R.le_of_eqv ?_))
  exact R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rp_e4 rkh s (rzb P))))) (R.eqv_refl _)

/-! ## 3. The direct terms for `t ≥ 0` -/

/-- The constant of the direct side. -/
abbrev rzK2 : Nat := 8 * eB 1

/-- `Y³ e^{−3Y/2} ≤ 8`, in the form `m₁³ e^{−y} E³ ≤ 8` for `y ≥ Y + Y/2`, `Y = m₁² E`, `m₁ ≥ 1`. -/
theorem rz_cube (m : Nat) {E y : R} (hE : R.Le (R.ofQ 0) E)
    (hy : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E + rkh * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E)) y) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-y) * E * E * E * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) (R.ofQ (mq 8)) := by
  have hY : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E) := R.mul_nonneg (R.mul_nonneg (rv_mq_nn _) (rv_mq_nn _)) hE
  generalize hYd : R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E = Y at hY hy
  have hhY : R.Le (R.ofQ 0) (rkh * Y) := R.mul_nonneg rkh_nonneg hY
  have e1 : R.Le (R.exp (-y)) (R.exp (-Y) * R.exp (-(rkh * Y))) :=
    R.le_of_le_of_eqv (R.exp_mono (R.neg_le_neg hy)) (R.eqv_trans (R.exp_respects (RE.eqv [Y, rkh * Y]
      (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by rkq)) (R.exp_add _ _))
  have hm3 : R.Le (R.ofQ 1) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun v => by rkq)) (R.le_trans (rv_mq_mono
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)) (Nat.succ_pos m))) (R.le_of_eqv (RE.eqv []
        (e1 := .const (mq ((m + 1) * (m + 1) * (m + 1)))) (e2 := .mul (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.const (mq (m + 1))))
        fun v => by rkq)))
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * (E * E * E)) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (rv_mq_nn _) (rv_mq_nn _)) (rv_mq_nn _)) (R.mul_nonneg (R.mul_nonneg hE hE) hE)
  -- `m₁³ E³ ≤ Y³`
  have c3 : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * (E * E * E)) (Y * Y * Y) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * (E * E * E)]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by rkq)) (R.le_trans (R.mul_le_mul_nonneg hm3 hc) (R.le_of_eqv ?_))
    rw [← hYd]
    exact RE.eqv [R.ofQ (mq (m + 1)), E] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
      (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) (.mul (.mul (.var 0) (.var 0)) (.var 1))) fun v => by rkq
  have hee : R.Le (R.ofQ 0) (R.exp (-Y) * R.exp (-(rkh * Y))) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  have s1 : R.Le (R.ofQ (mq (m + 1)) * R.exp (-y) * E * E * E * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))
      (R.exp (-y) * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * (E * E * E))) :=
    R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)), R.exp (-y), E]
      (e1 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 2)) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.var 1) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 2) (.var 2)) (.var 2)))) fun v => by rkq)
  have s2 := R.le_trans (R.mul_le_mul_nonneg e1 hc) (R.mul_le_mul_left' hee c3)
  have s3 : R.Eqv (R.exp (-Y) * R.exp (-(rkh * Y)) * (Y * Y * Y))
      (R.ofQ (mq 2) * ((R.exp (-Y) * (Y * Y)) * (R.exp (-(rkh * Y)) * (rkh * Y)))) :=
    RE.eqv [R.exp (-Y), R.exp (-(rkh * Y)), Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (e2 := .mul (.const (mq 2)) (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.const (invSucc 1)) (.var 2))))) fun v => by rkq
  have s4 := R.mul_le_mul_left' (rv_mq_nn 2) (rmul_le2 (rv_expneg_sq hY) (rv_expneg_mul hhY) (rv_mq_nn 4)
    (R.mul_nonneg (R.exp_nonneg _) hhY))
  refine R.le_trans s1 (R.le_trans s2 (R.le_of_eqv_of_le s3 (R.le_trans s4 (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 4)) (.const 1))) (e2 := .const (mq 8)) fun v => by rkq

/-- `y' = π(m₁² − 1/4)eˢ ≥ Y + Y/2`, `Y = m₁²eˢ`. -/
theorem rz_dir_y (m : Nat) (E : R) (hE : R.Le (R.ofQ 0) E) :
    R.Le (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E + rkh * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E))
      (R.pi * ((R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) + -(rkh * rkh)) * E)) := by
  have hX : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) + -(rkh * rkh)) :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (ofInt_nonneg (m * m + 2 * m : Nat)) (Q.mul_nonneg (ofInt_nonneg (3 : Nat)) (invSucc_nonneg 3))))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m * m + 2 * m) + mq 3 * invSucc 3))
        (e2 := .add (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.neg (.mul (.const (invSucc 1)) (.const (invSucc 1))))) fun v => by rkq))
  have h2 := rz_pi_ge (R.mul_nonneg hX hE)
  refine R.le_trans ?_ h2
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E + rkh * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * E)]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by rkq)) (R.add_le_add (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 1) (ofInt_nonneg (m * m + 2 * m : Nat)))) hE))) (R.le_of_eqv ?_)
  exact RE.eqv [E] (e1 := .add (.add (.mul (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.var 0))
      (.mul (.const (invSucc 1)) (.mul (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.var 0))))
      (.mul (.const (invSucc 1 * mq (m * m + 2 * m))) (.var 0)))
    (e2 := .mul (.const (mq 2)) (.mul (.add (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.neg (.mul (.const (invSucc 1)) (.const (invSucc 1))))) (.var 0)))
    fun v => by rkq

theorem rz_alg2 {m1 EA Ey Es Ems Eh Ehs EBb EBb' : R} (p1 : R.Eqv (Es * Ems) (R.ofQ 1)) (p2 : R.Eqv (Ehs * Eh) (R.ofQ 1))
    (p3 : R.Eqv (EBb' * EBb) (R.ofQ 1)) :
    R.Eqv (m1 * (EA * Ey)) (Ems * (Ems * (Eh * EA * EBb)) * (m1 * Ey * Es * Es * Ehs * EBb')) := by
  refine R.eqv_trans (RE.eqv [m1, EA, Ey] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.const 1))) fun v => by rkq) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm p1) (R.eqv_symm p1))
    (R.eqv_symm p2)) (R.eqv_symm p3))) ?_
  exact RE.eqv [m1, EA, Ey, Es, Ems, Eh, Ehs, EBb, EBb']
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.mul (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 4))) (.mul (.var 6) (.var 5))) (.mul (.var 8) (.var 7))))
    (e2 := .mul (.mul (.var 4) (.mul (.var 4) (.mul (.mul (.var 5) (.var 1)) (.var 7))))
      (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 3)) (.var 6)) (.var 8))) fun v => by rkq

theorem rz_fin2 {W Z X : R} {A B : Nat} (hW : R.Le (R.ofQ 0) W) (hZ : R.Le Z (R.ofQ (mq A) * X * R.ofQ (mq B))) :
    R.Le (W * Z) (R.ofQ (mq (A * B)) * W * X) :=
  R.le_trans (R.mul_le_mul_left' hW hZ) (R.le_of_eqv (RE.eqv [W, X] (e1 := .mul (.var 0) (.mul (.mul (.const (mq A)) (.var 1)) (.const (mq B))))
    (e2 := .mul (.mul (.const (mq (A * B))) (.var 0)) (.var 1)) fun v => by rkq))

/-- **The direct term for `s ≥ 0`**: `(m+1) e^{−π(m+1)²eˢ} ≤ K₂ e^{−2s} F(s) (m+1)^{−2}`. -/
theorem rz_dir (P m : Nat) {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.exp (R.Lm m) * R.exp s)))
      (R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * rvrp m) := by
  have hE0 := R.exp_nonneg s
  have core := rz_cube m hE0 (rz_dir_y m (R.exp s) hE0)
  have core' := rv_div_rp core
  -- `e^{s/2} ≤ eˢ`
  have hh : R.Le (rkh * s) s := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [rkh * s] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by rkq))
    (R.add_le_add (R.le_refl _) (R.mul_nonneg rkh_nonneg hs))) (R.le_of_eqv (half_add s))
  have hEh := R.exp_mono hh
  -- `e^{πb²e^{−s}} ≤ eB 1`
  have hEms : R.Le (R.exp (-s)) (R.ofQ 1) := rz_exp_le1 (rk_neg_nonpos hs)
  have hb0 : R.Le (R.ofQ 0) (rzb P) := R.ofQ_le (invSucc_nonneg _)
  have hb1 : R.Le (rzb P) rkh := R.ofQ_le (invSucc_anti (by omega))
  have hbb : R.Le (R.pi * (rzb P * rzb P * R.exp (-s))) (R.ofQ (mq 1)) := by
    refine R.le_trans (R.mul_le_mul_left' rv_pi_nn (R.mul_le_mul_nonneg (rmul_le2 hb1 hb1 rkh_nonneg hb0) (R.exp_nonneg _))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.pi, R.exp (-s)] (e1 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.const (invSucc 1))) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.const (invSucc 1)))) (.var 1)) fun v => by rkq)) (rz_A_le hEms)
  have hEB := rexp_le_eB' hbb
  -- `Z' ≤ 8 (m+1)^{−2} · eB 1`
  have hZa : R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.pi * ((R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) + -(rkh * rkh)) * R.exp s))) * R.exp s * R.exp s
      * R.exp (rkh * s)) (R.ofQ (mq 8) * rvrp m) :=
    R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (rv_mq_nn _) (R.exp_nonneg _)) hE0) hE0) hEh) core'
  have hZ := rmul_le2 hZa hEB (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (R.exp_nonneg _)
  -- algebra
  have eT : R.Eqv (R.exp (-(R.exp (R.Lm m) * R.exp s)))
      (R.exp (-(R.pi * (rkh * rkh) * R.exp s)) * R.exp (-(R.pi * ((R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) + -(rkh * rkh)) * R.exp s)))) :=
    R.eqv_trans (R.exp_respects (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)))) (R.eqv_trans (R.exp_respects
      (RE.eqv [R.pi, R.exp s] (e1 := .neg (.mul (.mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1))))) (.var 1)))
        (e2 := .add (.neg (.mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.const (invSucc 1)))) (.var 1)))
          (.neg (.mul (.var 0) (.mul (.add (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))) (.neg (.mul (.const (invSucc 1)) (.const (invSucc 1))))) (.var 1)))))
        fun v => by rkq)) (R.exp_add _ _))
  have key := rz_alg2 (m1 := R.ofQ (mq (m + 1))) (EA := R.exp (-(R.pi * (rkh * rkh) * R.exp s)))
    (Ey := R.exp (-(R.pi * ((R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) + -(rkh * rkh)) * R.exp s))))
    (Eh := R.exp (-(rkh * s))) (EBb := R.exp (-(R.pi * (rzb P * rzb P * R.exp (-s)))))
    (R.exp_mul_exp_neg s) (R.exp_mul_exp_neg (rkh * s)) (R.exp_mul_exp_neg (R.pi * (rzb P * rzb P * R.exp (-s))))
  have hW : R.Le (R.ofQ 0) (R.exp (-s) * (R.exp (-s) * (R.exp (-(rkh * s)) * R.exp (-(R.pi * (rkh * rkh) * R.exp s)) *
      R.exp (-(R.pi * (rzb P * rzb P * R.exp (-s))))))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) (R.exp_nonneg _)))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.eqv_refl _) eT) key) (R.le_trans (rz_fin2 hW hZ) (R.le_of_eqv ?_))
  exact R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (rp_e4 rkh s (rzb P)))))) (R.eqv_refl _)

/-! ## 4. The majorant of the real row -/

/-- `‖ofR x‖ = x` for `x ≥ 0`, as a bound. -/
theorem rz_norm_ofR {x y : R} (h0 : R.Le (R.ofQ 0) x) (h : R.Le x y) : R.Le (norm (ofR x)) y :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR x) (R.abs_of_nonneg h0)) h

/-- **The dual series for `s ≤ 0`**: `eˢ ‖Σ_m φ_m β_m f_{0, β_m}(s)‖ ≤ 8K₁ F(s)`. -/
theorem rz_maj_neg (P c : Nat) {s : R} (hs : R.Le s (R.ofQ 0)) {K j : Nat} (h : DBound (rpT P c (R.ofQ 0) s) K j) :
    R.Le (R.exp s * norm (dLim (rpT P c (R.ofQ 0) s) h)) (R.ofQ (mq (8 * rzK1 P)) * rzF P s) := by
  have hW : R.Le (R.ofQ 0) (R.exp (-s) * rzF P s) := R.mul_nonneg (R.exp_nonneg _) (rkf_nonneg _ _ _)
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq 4) * (R.ofQ (mq (rzK1 P)) * (R.exp (-s) * rzF P s))) :=
    R.mul_nonneg (rv_mq_nn 4) (R.mul_nonneg (rv_mq_nn _) hW)
  have tb : ∀ m, R.Le (norm (rpT P c (R.ofQ 0) s m))
      (R.ofQ (mq 4) * (R.ofQ (mq (rzK1 P)) * (R.exp (-s) * rzF P s)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := fun m => by
    unfold rpT
    refine R.le_trans (norm_mul_le_of (rpPh_bd P c m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4)
      (rz_norm_ofR (R.mul_nonneg (rpB_nn P m) (rkf_nonneg _ _ _)) (rz_dual P m hs))) (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (mq (rzK1 P)), R.exp (-s) * rzF P s, rvrp m] (e1 := .mul (.const (mq 4)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (e2 := .mul (.mul (.const (mq 4)) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by rkq
  have hd := dLim_le_part h fun M => dsum_le_real' (j := 0) hc0 tb M
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg s) hd) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [R.exp s, R.exp (-s), rzF P s]
    (e1 := .mul (.var 0) (.mul (.mul (.const (mq 4)) (.mul (.const (mq (rzK1 P))) (.mul (.var 1) (.var 2)))) (.const (mq (0 + 2)))))
    (e2 := .mul (.mul (.const (mq (8 * rzK1 P))) (.var 2)) (.mul (.var 0) (.var 1))) fun v => by rkq) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg s)) ?_
  exact RE.eqv [rzF P s] (e1 := .mul (.mul (.const (mq (8 * rzK1 P))) (.var 0)) (.const 1)) (e2 := .mul (.const (mq (8 * rzK1 P))) (.var 0))
    fun v => by rkq

/-- **A direct class sum for `s ≥ 0`**: `‖Σ_{m≥1} w(m) m e^{−πm²eˢ}‖ ≤ 2K₂ e^{−2s} F(s)`. -/
theorem rz_pso (P : Nat) (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (norm (Pso41 w hw s)) (R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * R.ofQ (mq (0 + 2))) := by
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s))) :=
    R.mul_nonneg (rv_mq_nn _) (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (rkf_nonneg _ _ _)))
  unfold Pso41
  refine dLim_le_part _ fun M => dsum_le_real' (j := 0) hc0 (fun m => ?_) M
  refine R.le_trans (norm_mul_le_of (ofZ_le1 (hw (m + 1)).1 (hw (m + 1)).2)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 1) ?_)
    (R.le_of_eqv (RE.eqv [R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * rvrp m] (e1 := .mul (.const (mq 1)) (.var 0))
      (e2 := .var 0) fun v => by rkq)))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (ofR_mul' _ _))) (rz_norm_ofR (R.mul_nonneg (rv_mq_nn _) (R.exp_nonneg _)) (rz_dir P m hs))

/-- **The direct series for `s ≥ 0`**: `eˢ ‖Σ_m φ_m β_m f_{0, β_m}(s)‖ = N e^{2s} ‖Ocl(s)‖ ≤ 4N K₂ F(s)`. -/
theorem rz_maj_pos (P c : Nat) (hc : c < P + 1) {s : R} (hs : R.Le (R.ofQ 0) s) {K j : Nat} (h : DBound (rpT P c (R.ofQ 0) s) K j) :
    R.Le (R.exp s * norm (dLim (rpT P c (R.ofQ 0) s) h)) (R.ofQ (mq (4 * (P + 1) * rzK2)) * rzF P s) := by
  have hr := rp_row P c hc (R.ofQ 0) s h
  have e1 : Eqv (dLim (rpT P c (R.ofQ 0) s) h) (ofR (R.ofQ (mq (P + 1))) * (ofR (rpE (R.ofQ 0) s) * Ocl41 P c s)) := by
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm hr))
    exact CE.eqv [dLim (rpT P c (R.ofQ 0) s) h] (e1 := .var 0) (e2 := .mul (.const (mq (P + 1))) (.mul (.const (invSucc P)) (.var 0)))
      (fun _ => by hkce) (fun _ => by hkce)
  have hE : R.Le (rpE (R.ofQ 0) s) (R.exp s) := by
    unfold rpE
    exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rz_e0 _)) (RE.eqv [R.exp s] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by rkq))
  have hE0 : R.Le (R.ofQ 0) (rpE (R.ofQ 0) s) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  have hO : R.Le (norm (Ocl41 P c s)) (R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * R.ofQ (mq (0 + 2)) +
      R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * R.ofQ (mq (0 + 2))) := by
    unfold Ocl41
    exact R.le_trans (norm_add_le _ _) (R.add_le_add (rz_pso P _ _ hs) (R.le_of_eqv_of_le (norm_neg _) (rz_pso P _ _ hs)))
  generalize hX : R.ofQ (mq rzK2) * (R.exp (-s) * (R.exp (-s) * rzF P s)) * R.ofQ (mq (0 + 2)) = X at hO
  have hn := R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le_of (rz_norm_ofR (rv_mq_nn (P + 1)) (R.le_refl _)))
    (R.mul_le_mul_left' (rv_mq_nn _) (R.le_trans (norm_mul_le _ _) (rmul_le2 (rz_norm_ofR hE0 hE) hO (R.exp_nonneg _) (norm_nonneg _)))))
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg s) hn) (R.le_of_eqv ?_)
  rw [← hX]
  refine R.eqv_trans (RE.eqv [R.exp s, R.exp (-s), rzF P s]
    (e1 := .mul (.var 0) (.mul (.const (mq (P + 1))) (.mul (.var 0) (.add (.mul (.mul (.const (mq rzK2)) (.mul (.var 1) (.mul (.var 1) (.var 2)))) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq rzK2)) (.mul (.var 1) (.mul (.var 1) (.var 2)))) (.const (mq (0 + 2))))))))
    (e2 := .mul (.mul (.const (mq (4 * (P + 1) * rzK2))) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) fun v => by rkq) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.exp_mul_exp_neg s) (R.exp_mul_exp_neg s))) ?_
  exact RE.eqv [rzF P s] (e1 := .mul (.mul (.const (mq (4 * (P + 1) * rzK2))) (.var 0)) (.mul (.const 1) (.const 1)))
    (e2 := .mul (.const (mq (4 * (P + 1) * rzK2))) (.var 0)) fun v => by rkq

/-- The constant of the majorant. -/
abbrev rzKM (P : Nat) : Nat := 8 * rzK1 P + 4 * (P + 1) * rzK2

/-- **The majorant of the real row**: for every `s`, `eˢ ‖Σ_m φ_m β_m f_{0, β_m}(s)‖ ≤ K_M F(s)`,
`F = f_{1/2, 1/(2N)}` (dual series for `s ≤ 0`, direct class sums for `s ≥ 0`). -/
theorem rz_maj (P c : Nat) (hc : c < P + 1) (s : R) {K j : Nat} (h : DBound (rpT P c (R.ofQ 0) s) K j) :
    R.Le (R.exp s * norm (dLim (rpT P c (R.ofQ 0) s) h)) (R.ofQ (mq (rzKM P)) * rzF P s) :=
  rz_split (t := s) (fun hs => R.le_trans (rz_maj_neg P c hs h) (R.mul_le_mul_nonneg (rv_mq_mono (Nat.le_add_right _ _)) (rkf_nonneg _ _ _)))
    (fun hs => R.le_trans (rz_maj_pos P c hc hs h) (R.mul_le_mul_nonneg (rv_mq_mono (Nat.le_add_left _ _)) (rkf_nonneg _ _ _)))

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_exp_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_exp_le1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_neg_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_neg_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_one_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_e0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_e0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_f0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_f0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_fα' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_fα

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_q_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_q_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_pi_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_pi_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_A_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_A_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_gq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_gq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_dual_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_dual_y

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_b3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_b3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_dual_Z1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_dual_Z1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_alg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_alg1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_fin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_fin1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_dual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_dual

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_cube

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_dir_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_dir_y

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_alg2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_fin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_fin2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_dir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_dir

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_norm_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_norm_ofR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_maj_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_maj_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_pso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_pso

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_maj_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_maj_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_maj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_maj
