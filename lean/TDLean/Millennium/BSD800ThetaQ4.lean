import TDLean.Millennium.BSD800ThetaQ3
import TDLean.Constructive.CxBSD800Ft

/-!
# BSD-800: the twisted theta function is the `q`-series of `χ₅(n) aₙ`, choice-free

`F₈₀₀ = P800/2` (`Cx.F800`, the theta function of `y² = x³ − 25x`, Cremona 800, built from one-dimensional series in
`CxBSD800Th`) has `q`-expansion `Σ_n χ₅(n) aₙ(32a2) qⁿ`:

* `P800_q`: at `x = u − (5/2) log 2`, each of the five products of `P800` is a power series in `q = e^{−λ}`
  (`q8_fac` with the factor lemmas `fA1`, `fAd`, `fAc`, `fB1`, `fBd`, `fBc`), and their combination has coefficients
  `2χ₅(n) c_n` (`CF.q8tot`);
* **`Phi800_eq_PhiN`**: `Φ₈₀₀(u) = Σ_{n≥1} χ₅(n) aₙ e^{−βn e^{u − log 5}}` (`β = 2π/√32`, so `βe^{−log 5} = 2π/√800`),
  i.e. `Phi800 u = Phi c800 (u − log 5)` with `c800 n = χ₅(n) aₙ(y² = x³ − x)` (`|c800 n| ≤ 256 n`, `c800_bd`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- **The coefficients of `y² = x³ − 25x`**: `χ₅(n) aₙ(y² = x³ − x)`. -/
def c800 (n : Nat) : Int := chi5v (n % 5) * CF.aN CF.W32 n

theorem c800_bd : CBd c800 256 := by
  intro m
  unfold c800
  rw [Int.natAbs_mul]
  calc (chi5v ((m + 1) % 5)).natAbs * (CF.aN CF.W32 (m + 1)).natAbs
      ≤ 1 * (CF.aN CF.W32 (m + 1)).natAbs := Nat.mul_le_mul_right _ (CF.chi5v_natAbs _)
    _ ≤ 256 * (m + 1) := by rw [Nat.one_mul]; exact aN_W32_bd m

theorem c800_c8 (m : Nat) : c800 (m + 1) = CF.c8 (m + 1) := by
  unfold c800 CF.c8 CF.w8c; rw [CF.aN_W32_eq (m + 1) (Nat.succ_pos m)]

theorem qB_c8 (u : R) (m : Nat) : Eqv (qB c800 u m) (g8S CF.c8 (lamU u) (m + 1)) := by
  show Eqv (ofZ (c800 (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))
    (ofZ (CF.c8 (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU u))))
  rw [c800_c8]
  refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
    (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
  refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp lB, R.exp u] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
    (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring

theorem Phi800_qs (u : R) {K j : Nat} (hN : DBound (g8S CF.c8 (lamU u)) K j) :
    Eqv (Phi c800 c800_bd u) (dLim _ hN) := by
  have hN' : DBound (fun m => g8S CF.c8 (lamU u) (m + 1)) _ _ :=
    CF.dbound_of_eqv (qB_dbound c800_bd u) fun m => eqv_symm (qB_c8 u m)
  have e1 : Eqv (Phi c800 c800_bd u) (dLim _ hN') := dLim_congr _ _ (qB_c8 u)
  refine eqv_trans e1 (eqv_symm (eqv_trans (dLim_succ hN hN') ?_))
  refine eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)
  show Eqv (ofZ (CF.c8 0) * _) _
  rw [CF.c8_zero]; exact CF.ofZ_zero_mul _

/-- **`P800` as a power series**: `P800(u − (5/2)log 2) = Σ_n 2χ₅(n) c_n qⁿ`, `q = e^{−λ}`. -/
theorem P800_q (u : R) {K j : Nat} (h : DBound (g8S (fun n => 2 * CF.c8 n) (lamU u)) K j) :
    Eqv (P800 (xU u)) (dLim _ h) := by
  have hl := lamU_ge u
  have hA1 : DBound (g8S (CF.q8A CF.w8one) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8A_bd _ CF.w8one_bd) (CF.q8A_zero _)
  have hAd : DBound (g8S (CF.q8A CF.w8d) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8A_bd _ CF.w8d_bd) (CF.q8A_zero _)
  have hAc : DBound (g8S (CF.q8A CF.w8c) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8A_bd _ CF.w8c_bd) (CF.q8A_zero _)
  have hB1 : DBound (g8S (CF.q8B CF.w8one) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8B_bd _ CF.w8one_bd) (CF.q8B_zero _)
  have hBd : DBound (g8S (CF.q8B CF.w8d) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8B_bd _ CF.w8d_bd) (CF.q8B_zero _)
  have hBc : DBound (g8S (CF.q8B CF.w8c) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8B_bd _ CF.w8c_bd) (CF.q8B_zero _)
  have hT11 : DBound (g8S (CF.q8T CF.w8one CF.w8one) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8T_bd _ _ CF.w8one_bd CF.w8one_bd) (CF.q8T_zero _ _)
  have hT1d : DBound (g8S (CF.q8T CF.w8one CF.w8d) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8T_bd _ _ CF.w8one_bd CF.w8d_bd) (CF.q8T_zero _ _)
  have hTd1 : DBound (g8S (CF.q8T CF.w8d CF.w8one) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8T_bd _ _ CF.w8d_bd CF.w8one_bd) (CF.q8T_zero _ _)
  have hTdd : DBound (g8S (CF.q8T CF.w8d CF.w8d) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8T_bd _ _ CF.w8d_bd CF.w8d_bd) (CF.q8T_zero _ _)
  have hTcc : DBound (g8S (CF.q8T CF.w8c CF.w8c) (lamU u)) _ 0 :=
    CF.qe_dbound _ hl (CF.q8T_bd _ _ CF.w8c_bd CF.w8c_bd) (CF.q8T_zero _ _)
  have e11 := q8_fac _ hl _ _ CF.w8one_bd CF.w8one_bd hA1 hB1 hT11
  have e1d := q8_fac _ hl _ _ CF.w8one_bd CF.w8d_bd hA1 hBd hT1d
  have ed1 := q8_fac _ hl _ _ CF.w8d_bd CF.w8one_bd hAd hB1 hTd1
  have edd := q8_fac _ hl _ _ CF.w8d_bd CF.w8d_bd hAd hBd hTdd
  have ecc := q8_fac _ hl _ _ CF.w8c_bd CF.w8c_bd hAc hBc hTcc
  have hz : BZD (latAw w5c (R.exp (xU u))) _ _ := zd_Aw (mel_hy _) w5c w5c_bd
  have eX : Eqv (thAX (xU u + R.lnat 7)) (ofZ (CF.w8c 0) + ofZ 2 * dLim _ hAc) :=
    eqv_trans (eqv_symm (acX (xU u) hz)) (fAc u hz hAc)
  have hF : DBound (g8S (fun n => -1 * CF.q8T CF.w8one CF.w8one n + 3 * CF.q8T CF.w8one CF.w8d n +
      3 * CF.q8T CF.w8d CF.w8one n + (-5) * CF.q8T CF.w8d CF.w8d n + 1 * CF.q8T CF.w8c CF.w8c n) (lamU u)) K j :=
    CF.dbound_of_eqv h fun n => by
      show Eqv (ofZ (-1 * CF.q8T CF.w8one CF.w8one n + 3 * CF.q8T CF.w8one CF.w8d n +
        3 * CF.q8T CF.w8d CF.w8one n + (-5) * CF.q8T CF.w8d CF.w8d n + 1 * CF.q8T CF.w8c CF.w8c n) * _)
        (ofZ (2 * CF.c8 n) * _)
      rw [CF.q8tot]; exact eqv_refl _
  unfold P800
  refine eqv_trans (add5_respects
    (mul_respects (eqv_refl _) (eqv_trans (mul_respects (fA1 u hA1) (fB1 u hB1)) e11))
    (mul_respects (eqv_refl _) (eqv_trans (mul_respects (fA1 u hA1) (fBd u hBd)) e1d))
    (mul_respects (eqv_refl _) (eqv_trans (mul_respects (fAd u hAd) (fB1 u hB1)) ed1))
    (mul_respects (eqv_refl _) (eqv_trans (mul_respects (fAd u hAd) (fBd u hBd)) edd))
    (mul_respects (eqv_refl _) (eqv_trans (mul_respects eX (fBc u hBc)) ecc))) ?_
  refine eqv_trans (g8S_lin5 (lamU u) (-1) 3 3 (-5) 1 hT11 hT1d hTd1 hTdd hTcc hF) ?_
  exact dLim_congr _ _ fun n => by
    show Eqv (ofZ (-1 * CF.q8T CF.w8one CF.w8one n + 3 * CF.q8T CF.w8one CF.w8d n +
      3 * CF.q8T CF.w8d CF.w8one n + (-5) * CF.q8T CF.w8d CF.w8d n + 1 * CF.q8T CF.w8c CF.w8c n) * _)
      (ofZ (2 * CF.c8 n) * _)
    rw [CF.q8tot]; exact eqv_refl _

theorem t800_eq (u : R) :
    R.Eqv (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1 + R.lnat 4)) (xU (u + -R.lnat 4)) :=
  RE.eqv [u, R.lnat 1, R.lnat 4]
    (e1 := .add (.var 0) (.neg (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.var 2))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1))))
    fun v => by qrc

/-- **The twisted theta function as a `q`-series**: `Φ₈₀₀(u) = Σ_{n≥1} χ₅(n) aₙ e^{−2πn eᵘ/√800}`, i.e.
  `Phi800 u = Phi c800 (u − log 5)` with `c800 n = χ₅(n) aₙ(y² = x³ − x)`. -/
theorem Phi800_eq_PhiN (u : R) : Eqv (Phi800 u) (Phi c800 c800_bd (u + -R.lnat 4)) := by
  have hl := lamU_ge (u + -R.lnat 4)
  have h8 : DBound (g8S CF.c8 (lamU (u + -R.lnat 4))) _ 0 := CF.qe_dbound _ hl CF.c8_bd CF.c8_zero
  have h2c := DBound_cmul (ofZ 2) h8
  have h2 : DBound (g8S (fun n => 2 * CF.c8 n) (lamU (u + -R.lnat 4))) _ _ :=
    CF.dbound_of_eqv h2c fun n => oz_mul8 _ _ _
  have e2 : Eqv (dLim _ h2) (ofZ 2 * dLim _ h8) :=
    eqv_trans (dLim_congr _ h2c fun n => oz_mul8 _ _ _) (dLim_cmul (ofZ 2) h8 h2c)
  unfold Phi800
  refine eqv_trans (F800_respects (t800_eq u)) ?_
  unfold F800
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (P800_q _ h2) e2)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects ofZ_two (eqv_refl _))) ?_
  refine eqv_trans (CE.eqv [dLim _ h8] (e1 := .mul (.const (invSucc 1)) (.mul (.const 2) (.var 0)))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_symm (Phi800_qs _ h8)

end TDLean.Millennium.BSD.MCx
