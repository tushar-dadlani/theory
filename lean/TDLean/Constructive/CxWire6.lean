/-
  TDLean.Constructive.CxWire6 -- **F12 (Selberg): the second moments of `F_K` from the small-box mean squares**.

  `F_K` lives on the Hardy box `A` (large, for the shift), but its kernel on `[−S′, S′]` equals the one on any small box
  `A_D` containing the shifted line (`Cx.Kmol_box`). So the Plancherel bounds `Cx.Q2_bound` and `Cx.P_bound` for
  `k = K∘clamp` and `k = K·m_h∘clamp` on box `A` take as input **mean squares computed on box `A_D`**:
  `Re∫|F_K|² ≤ 2e·C(Q₂ᴷ + ε) + 2ε²·2A_p` (`Cx.Q2_FK`), and for the windows `J_k = ∫_{t_k}^{t_k+h}F_K`,
  `Σ|J_k|²δ ≤ 2e·C(Pᴷ + ε) + 2ε²·2A_p + (K′+1)δ/(k+1)` (`Cx.P_FK`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLowFK
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section W6
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
  {S' M : Nat} (hSM : S' ≤ M) (hM : M + Rb ≤ A')

include hy hm hA hy1 hyq hθ in
/-- The clamped kernels on two boxes agree. -/
theorem kK_box {AD AD' : Nat} (hAD : AD' + 1 ≤ AD) (hS'A : S' + Rb ≤ A') (hS'D : S' + Rb ≤ AD') (u : R) :
    Eqv (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u) (kK AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u) :=
  Kmol_box A AD hy0 hcos hy hm hA hAD hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (clM_abs S' u) hS'A hS'D

include hy hH hm hA hy1 hyq in
/-- **`Re∫|F_K|²` from the small-box mean square of `K`.** -/
theorem Q2_FK {AD AD' : Nat} (hAD : AD' + 1 ≤ AD) (hS'D : S' + Rb ≤ AD') {MD : Nat} (hSMD : S' ≤ MD) {ωD : Nat → Nat}
    (hkkD : UCI (fun u => kK AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u *
      conj (kK AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u)) MD ωD) {Q2K : R}
    (hM2 : R.Le (intI _ hkkD (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re Q2K)
    {Ap q P Nn : Nat} (hA1 : 1 ≤ Ap) (hS1 : 1 ≤ S') (hP : 1 ≤ P) (hq1 : 1 ≤ q) (hAq : Ap ≤ q + 1)
    (hq : 512 * E1 * S' ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S' * Ap * P) (hNM : q * Ap + Ap ≤ M) (Kq : Nat)
    (hmesh : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc (ωFkP M ((N + 1) * ((N + 1) * (Cb * bHT A C0)))
      (ωK A C0 ωH (cMol β) N) (2 * Kq + 1))))
    (hmesh2 : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc ((fun m => ωK A C0 ωH (cMol β) N
      ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * m + 1 + 1)) + ωK A C0 ωH (cMol β) N
        ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * m + 1 + 1))) (2 * Kq + 1))))
    {ω2 : Nat → Nat} (h2 : UCI (fun t => FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t *
      conj (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM t)) M ω2)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) (hlo : Q.Lt (-mq Ap) a)
    (hhi : Q.Lt b (mq Ap)) (hab' : Q.Lt a b) :
    R.Le (intI _ h2 ha hb).re
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) * (Q2K + epsRS S' Kq)) +
        (R.ofQ (mq 2) * (epsRS S' Kq * epsRS S' Kq)) * R.ofQ (mq Ap + -(-mq Ap))) := by
  have hS'A : S' + Rb ≤ A' := by omega
  have hk := uci_of_clamp (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (M := S') hS'A) M
  have hBk : ∀ u, R.Le (norm (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u))
      (R.ofQ (mq ((N + 1) * ((N + 1) * (Cb * bHT A C0))))) := fun u =>
    Kmol_bd A hy0 hcos hy hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB (M := S') hS'A _ (clM_abs S' u)
  have hQ := Q2_bound (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S') hk hBk hA1 hS1 hP hSM hq1 hAq hq hNn hNM Kq
    hmesh hmesh2 (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM) h2 ha hb hab hlo hhi hab'
    fun x h1 h3 => FKt_IkP A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM hk hBk
      (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le (Q.abs_le_between ha hb h1 h3)))
  have hab0 : Q.Le (-mq S') (mq S') := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have ec := intI_congr_on (kk_uci _ hk hBk) hkkD (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSMD) (mq_abs_le' hSMD) hab0
    fun x _ _ => mulconj_resp (kK_box A hy0 hcos hy hm hA hy1 yq hyq β N hθ hAD hS'A hS'D (R.ofQ x))
  refine R.le_trans hQ (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.mul_le_mul_left' (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (by unfold Q.Le; decide)))
      (R.add_le_add (R.le_trans (R.le_of_eqv ec.1) hM2) (R.le_refl _)))) (R.le_refl _))

/-- The modulus of the clamped `k = K·m_h`. -/
abbrev ωkm (A C0 : Nat) (ωH : Nat → Nat) (c : Nat → Nat → R) (N Cb S : Nat) : Nat → Nat :=
  fun k => ωK A C0 ωH c N (4 * (2 * k + 1 + 1)) + ωph S (4 * (S + 1) * ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * k + 1 + 1) + 1))

/-- The bound of the clamped `k = K·m_h`. -/
abbrev Bkm (A C0 N Cb : Nat) : Nat := (N + 1) * ((N + 1) * (Cb * bHT A C0)) * 4

include hy hm hA hy1 hyq hθ in
/-- The clamped multiplied kernels on two boxes agree. -/
theorem kmol_box {AD AD' : Nat} (hAD : AD' + 1 ≤ AD) (hS'A : S' + Rb ≤ A') (hS'D : S' + Rb ≤ AD') (hq : Q)
    (hbS : Q.Le (Q.abs hq) (mq S')) (u : R) :
    Eqv (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u)
      (kmol AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u) :=
  mul_respects (Kmol_box A AD hy0 hcos hy hm hA hAD hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ (clM_abs S' u) hS'A hS'D)
    (eqv_refl _)

theorem tgc_shift (T0 δ hq : Q) {Jm m' i : Nat} (hJ : i + m' + 1 ≤ Jm) (ehq : Q.Eqv hq (mq (m' + 1) * δ)) :
    Q.Eqv (tgc T0 δ Jm (i + m' + 1)) (hq + tgc T0 δ Jm i) := by
  rw [tgc_eq T0 δ hJ, tgc_eq T0 δ (show i ≤ Jm by omega)]
  refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_symm ehq) (Q.eqv_refl _))
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

include hy hH hm hA hy1 hyq in
/-- **The window sums of `F_K` from the small-box mean square of `K·m_h`.** -/
theorem P_FK {AD AD' : Nat} (hAD : AD' + 1 ≤ AD) (hS'D : S' + Rb ≤ AD') {MD : Nat} (hSMD : S' ≤ MD) (hq : Q)
    (hbS : Q.Le (Q.abs hq) (mq S')) (hbM : Q.Le (Q.abs hq) (mq M)) (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) {ωD : Nat → Nat}
    (hkkD : UCI (fun u => kmol AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u *
      conj (kmol AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u)) MD ωD) {PK : R}
    (hD : R.Le (intI _ hkkD (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re PK)
    {Ap q P Nn : Nat} (hA1 : 1 ≤ Ap) (hS1 : 1 ≤ S') (hP : 1 ≤ P) (hq1 : 1 ≤ q) (hAq : Ap ≤ q + 1)
    (hqP : 512 * E1 * S' ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S' * Ap * P) (hNM : q * Ap + Ap ≤ M) (Kq : Nat)
    (hmesh : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc (ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S')
      (2 * Kq + 1))))
    (hmesh2 : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc ((fun m => ωkm A C0 ωH (cMol β) N Cb S'
      (Bkm A C0 N Cb * (2 * m + 1 + 1)) + ωkm A C0 ωH (cMol β) N Cb S' (Bkm A C0 N Cb * (2 * m + 1 + 1))) (2 * Kq + 1))))
    {T0 δ : Q} (hδ : Q.Lt 0 δ) {m' L Jm : Nat} (hJ : m' + L + m' + 1 ≤ Jm) (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M))
    (ehq : Q.Eqv hq (mq (m' + 1) * δ)) (hT0 : Q.Lt (-mq Ap) T0) (hT1 : Q.Lt (T0 + mq (m' + L + 1) * δ) (mq Ap)) (kk : Nat)
    (hmt : Q.Le δ (invSucc ((fun m => (fun m' => ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S') (4 * (M + 1) * (m' + 1)))
        (8 * Bkm A C0 N Cb * S' * (2 * m + 1 + 1)) + (fun m' => ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S')
        (4 * (M + 1) * (m' + 1))) (8 * Bkm A C0 N Cb * S' * (2 * m + 1 + 1))) (2 * kk + 1)))) :
    R.Le (R.sumR (fun k => (intI (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM)
        (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM) (hb k) (hb (k + m' + 1)) *
        conj (intI (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM)
        (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM) (hb k) (hb (k + m' + 1)))).re)
        (m' + L) * R.ofQ δ)
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) * (PK + epsRS S' Kq)) +
        (R.ofQ (mq 2) * (epsRS S' Kq * epsRS S' Kq)) * R.ofQ (mq Ap + -(-mq Ap)) + R.ofQ (invSucc kk * (mq (m' + L + 1) * δ))) := by
  have hS'A : S' + Rb ≤ A' := by omega
  have hk := uci_of_clamp (kfun_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hS'A hq hbS h0 h1) M
  have hBk := kmol_bd A hy0 hcos hy hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hS'A hq hbS h0 h1
  have hPb := P_bound (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS) hk hBk hA1 hS1 hP hSM hq1 hAq hqP hNn hNM Kq
    hmesh hmesh2 hδ (K' := m' + L) (Jm := Jm) (by omega) hT0 hT1 kk hmt
    (fun k => intI (FKt A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM)
      (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM) (hb k) (hb (k + m' + 1)))
    fun i hi => FKt_win A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM hS'A hq hbS hbM h0 h1
      (tgc T0 δ Jm i) (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le (hb i))) (Q.eqv_refl _) (tgc_shift T0 δ hq (by omega) ehq)
      (hb i) (hb (i + m' + 1))
  have hab0 : Q.Le (-mq S') (mq S') := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have ec := intI_congr_on (kk_uci _ hk hBk) hkkD (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSMD) (mq_abs_le' hSMD) hab0
    fun x _ _ => mulconj_resp (kmol_box A hy0 hcos hy hm hA hy1 yq hyq β N hθ hAD hS'A hS'D hq hbS (R.ofQ x))
  refine R.le_trans hPb (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.mul_le_mul_left' (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (by unfold Q.Le; decide)))
      (R.add_le_add (R.le_trans (R.le_of_eqv ec.1) hD) (R.le_refl _)))) (R.le_refl _)) (R.le_refl _))

end W6

end Cx

end TDLean.Constructive
