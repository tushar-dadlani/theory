/-
  TDLean.Constructive.CxOddP4 -- **W1354: twisted Poisson summation for `u e^{−πxu²}`**
  (Dirichlet L-function layer, odd characters, rung L3d).

  UNCONDITIONAL. For rational `x > 0` (data `p', q`) and rational `0 < a < 1`, with `g(u) = e^{−πxu²}`:
  **`Cx.poissonOdd`**: `−2πx Σ_{n∈ℤ} (n+a) g(n+a) = A Σ_{m≥1} 2πi m (e(ma) − e(−ma)) e^{−πm²/x}`,
  i.e. `Σ_n (n+a) e^{−πx(n+a)²} = −(i A/x) Σ_{m∈ℤ} m e(ma) e^{−πm²/x}`.
  Both sides of twisted Poisson summation (`Cx.poissonT_sum`, rational shifts) are differentiable in the shift with
  second-order remainders (`Cx.sideA_rem`, `Cx.sideB_rem`, `Cx.twW_rem`); along the rational steps
  `h = 1/(den a + k + 1)` (`Cx.step_pos`, `Cx.step_lt1`) the two derivatives differ by at most `C h`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddP3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational steps inside `(0, 1)` -/

theorem step_lt1 (a : Q) (ha1 : Q.Lt a 1) (k : Nat) : Q.Lt (a + invSucc (a.den + k)) 1 := by
  unfold Q.Lt at *
  simp only [add_num, add_den, show (invSucc (a.den + k)).num = 1 from rfl,
    show (invSucc (a.den + k)).den = a.den + k + 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at *
  push_cast at *
  have h1 : a.num * ((a.den : Int) + k + 1) ≤ ((a.den : Int) - 1) * ((a.den : Int) + k + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hr : ((a.den : Int) - 1) * ((a.den : Int) + k + 1) =
      (a.den : Int) * ((a.den : Int) + k + 1) - ((a.den : Int) + k + 1) := by iring
  rw [hr] at h1
  generalize a.num * ((a.den : Int) + k + 1) = X at *
  generalize (a.den : Int) * ((a.den : Int) + k + 1) = Y at *
  omega

theorem step_pos (a : Q) (ha0 : Q.Lt 0 a) (k : Nat) : Q.Lt 0 (a + invSucc (a.den + k)) := by
  unfold Q.Lt at *
  simp only [add_num, add_den, show (invSucc (a.den + k)).num = 1 from rfl,
    show (invSucc (a.den + k)).den = a.den + k + 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have h1 : 0 < a.num * ((a.den : Int) + k + 1) := Int.mul_pos (by omega) (by omega)
  generalize a.num * ((a.den : Int) + k + 1) = X at *
  generalize (a.den : Int) * ((a.den : Int) + k + 1) = Y at *
  omega

theorem step_abs (M : Nat) : R.Le (R.abs (R.ofQ (invSucc M))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (invSucc_le_one _))

/-! ## Derivatives agree -/

theorem oddUniq_alg (Y1 Y0 H F G : Cx) :
    Eqv (H * (F + -G)) ((Y1 + -Y0 + -(H * G)) + -(Y1 + -Y0 + -(H * F))) :=
  CE.eqv [Y1, Y0, H, F, G] (e1 := .mul (.var 2) (.add (.var 3) (.neg (.var 4))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))
      (.neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))))
    (fun v => by cering) (fun v => by cering)

theorem rem_cmul_alg (A W1 W0 H T : Cx) :
    Eqv (A * W1 + -(A * W0) + -(H * (A * T))) (A * (W1 + -W0 + -(H * T))) :=
  CE.eqv [A, W1, W0, H, T]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (.neg (.mul (.var 3) (.mul (.var 0) (.var 4)))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

theorem rem_add_alg (A1 A0 B1 B0 H DA DB : Cx) :
    Eqv ((A1 + B1) + -(A0 + B0) + -(H * (DA + DB)))
      ((A1 + -A0 + -(H * DA)) + (B1 + -B0 + -(H * DB))) :=
  CE.eqv [A1, A0, B1, B0, H, DA, DB]
    (e1 := .add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
      (.neg (.mul (.var 4) (.add (.var 5) (.var 6)))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 5))))
      (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 4) (.var 6)))))
    (fun v => by cering) (fun v => by cering)

section
variable (p' q : Nat)

/-- The total constant. -/
abbrev oddC : Nat := 4 * (grK (4 * (p' + 1)) q * 6) + cxM (gA p' q) * (512 * kCo p' q * 2)

/-- **Odd twisted Poisson summation**:
  `−2πx (Σ_{n≥0} (n+a) g(n+a) + Σ_{n≥0} (a−n−1) g(a−n−1)) = A Σ_{m≥1} 2πi m (e(ma) − e(−ma)) e^{−πm²/x}`. -/
theorem poissonOdd (a : Q) (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1) :
    Eqv (dLim _ (oDA_dbound p' q (Q.le_of_lt ha0)) + dLim _ (oDB_dbound p' q (Q.le_of_lt ha1)))
      (gA p' q * twD1 p' q (R.ofQ a)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := oddC p' q) fun k => ?_)
  have hb0 := step_pos a ha0 k
  have hb1 := step_lt1 a ha1 k
  have hh := step_abs (a.den + k)
  generalize hH : invSucc (a.den + k) = hq at hb0 hb1 hh
  have rA := sideA_rem p' q a hq ha0 ha1 hb0 hb1 hh
  have rB := sideB_rem p' q a hq ha0 ha1 hb0 hb1 hh
  have rW := twW_rem p' q (α := R.ofQ a) (α' := R.ofQ (a + hq)) (ofQ_add' a hq) hh
  have P1 := poissonT_sum p' q (a + hq) hb0 hb1
  have P0 := poissonT_sum p' q a ha0 ha1
  generalize dLim _ (oDA_dbound p' q (Q.le_of_lt ha0)) = DA at rA ⊢
  generalize dLim _ (oDB_dbound p' q (Q.le_of_lt ha1)) = DB at rB ⊢
  generalize dLim _ (pdbA (gGs_tdecay p' q (a + hq) hb0 hb1)) = A1 at rA P1
  generalize dLim _ (pdbA (gGs_tdecay p' q a ha0 ha1)) = A0 at rA P0
  generalize dLim _ (pdbB1 (gGs_tdecay p' q (a + hq) hb0 hb1)) = B1 at rB P1
  generalize dLim _ (pdbB1 (gGs_tdecay p' q a ha0 ha1)) = B0 at rB P0
  generalize twD1 p' q (R.ofQ a) = T at rW ⊢
  -- the `F`-side, with `F(a') = A W(a')`, `F(a) = A W(a)`
  have hF : R.Le (norm (gA p' q * twW p' q (R.ofQ (a + hq)) + -(gA p' q * twW p' q (R.ofQ a)) + -(ofR (R.ofQ hq) * (DA + DB))))
      ((R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2)) +
        (R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm P1) (neg_respects (eqv_symm P0)))
      (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (rem_add_alg _ _ _ _ _ _ _))
        (R.le_trans (norm_add_le _ _) (R.add_le_add rA rB)))
  have hG : R.Le (norm (gA p' q * twW p' q (R.ofQ (a + hq)) + -(gA p' q * twW p' q (R.ofQ a)) +
      -(ofR (R.ofQ hq) * (gA p' q * T))))
      (R.ofQ (mq (cxM (gA p' q))) * ((R.ofQ hq * R.ofQ hq) * R.ofQ (mq (512 * kCo p' q)) * R.ofQ (mq (0 + 2)))) :=
    R.le_of_eqv_of_le (norm_respects (rem_cmul_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of (norm_le_cxM _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) rW))
  have hD := R.le_trans (R.le_of_eqv_of_le (norm_respects (oddUniq_alg _ _ _ _ _)) (norm_add_le _ _))
    (R.add_le_add hG (R.le_of_eqv_of_le (norm_neg _) hF))
  -- `h ‖D‖ ≤ h² C`
  have hq0 : Q.Le 0 hq := by rw [← hH]; exact invSucc_nonneg _
  have hN : R.Eqv (norm (ofR (R.ofQ hq) * ((DA + DB) + -(gA p' q * T))))
      (R.ofQ hq * norm ((DA + DB) + -(gA p' q * T))) :=
    R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq0)) (R.eqv_refl _))
  have hB : R.Eqv (R.ofQ (mq (cxM (gA p' q))) * ((R.ofQ hq * R.ofQ hq) * R.ofQ (mq (512 * kCo p' q)) *
        R.ofQ (mq (0 + 2))) +
      ((R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2)) +
        (R.ofQ hq * R.ofQ hq * R.ofQ (mq (grK (4 * (p' + 1)) q * 6))) * R.ofQ (mq (0 + 2))))
      (R.ofQ hq * (R.ofQ hq * R.ofQ (mq (oddC p' q)))) :=
    RE.eqv [R.ofQ hq]
      (e1 := .add (.mul (.const (mq (cxM (gA p' q)))) (.mul (.mul (.mul (.var 0) (.var 0))
          (.const (mq (512 * kCo p' q)))) (.const (mq (0 + 2)))))
        (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (grK (4 * (p' + 1)) q * 6)))) (.const (mq (0 + 2))))
          (.mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (grK (4 * (p' + 1)) q * 6)))) (.const (mq (0 + 2))))))
      (e2 := .mul (.var 0) (.mul (.var 0) (.const (mq (oddC p' q))))) fun v => by
        simp only [RE.ev]; unfold oddC; generalize cxM (gA p' q) = c1
        generalize grK (4 * (p' + 1)) q = g1; generalize kCo p' q = k1
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul,
          Int.natCast_add]; push_cast; iring
  have key : R.Le (R.ofQ hq * norm ((DA + DB) + -(gA p' q * T))) (R.ofQ hq * (R.ofQ hq * R.ofQ (mq (oddC p' q)))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm hN)) (R.le_trans hD (R.le_of_eqv hB))
  have key2 := R.mul_le_mul_ofQ (q := mq (a.den + k + 1)) (ofInt_nonneg _) key
  rw [← hH] at key2
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [norm ((DA + DB) + -(gA p' q * T))] (e1 := .var 0)
    (e2 := .mul (.const (mq (a.den + k + 1))) (.mul (.const (invSucc (a.den + k))) (.var 0))) fun v => by qrv))
    key2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (a.den + k + 1)))
      (.mul (.const (invSucc (a.den + k))) (.mul (.const (invSucc (a.den + k))) (.const (mq (oddC p' q))))))
      (e2 := .mul (.const (invSucc (a.den + k))) (.const (mq (oddC p' q)))) fun v => by
        (simp only [RE.ev]; generalize oddC p' q = C; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, Int.natCast_add]; push_cast; iring))) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_anti (Nat.le_add_left k a.den)))
    (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const (mq (oddC p' q))))
    (e2 := .add (.const 0) (.const (ofInt ((oddC p' q : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize oddC p' q = C; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end

end Cx

end TDLean.Constructive
