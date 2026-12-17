/-
  TDLean.Constructive.CxSelCond -- **F13 (Selberg): the count of zeros, conditional only on the numerics**.

  Everything for `g = F_K` assembled (`Cx.selberg_cond`): the windows of `F_K` on the grid, the sign link
  (`Cx.link_FK_pos/neg`), the lower bound (`Cx.low_FK`), the second moments (`Cx.Q2_FK`, `Cx.P_FK`, whose inputs are the
  small-box mean squares `Q₂ᴷ`, `Pᴷ`), and the count (`Cx.count_zeros`) give **a `δ`-separated list of zeros of `ζ(½+it)` in
  `[T₀, T₀+(2m′+L+1)δ]` of length `ℓ` with
  `2νλ(m′+1)·Low − ν(λ²(m′+L+1) + P) − 2νλ(m′+L+1)τ − λ(m′+1)Q₂ ≤ λν²(m′+1)δ·(m′+2)ℓ`**, where `Low`, `Q₂`, `P` are the
  explicit expressions `Cx.lowE`, `Cx.q2E`, `Cx.pEw·ι` (`δι = 1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire6
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The lower bound of `Cx.low_FK`. -/
abbrev lowE (A C0 U D Rb c0 Dt T Tl N0 Mz : Nat) (yq : Q) (β : Nat → R) (N : Nat) (Bφ Em : R) (p q : Q) : R :=
  R.ofQ (invSucc 3) * kap0 T * (xH 0 * (yH β 0 * yH β 0) * (R.ofQ q + -R.ofQ p) + -(R.ofQ (mq 8) *
    (R.sumR (fun n => R.abs (xH n)) N0 * (R.sumR (fun a => R.abs (yH β a)) N * R.sumR (fun a => R.abs (yH β a)) N)))) +
    -((ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq + R.ofQ (invSucc 1) * kap0 T * (Bφ * zhE Tl T N0 Mz)) *
      (R.ofQ q + -R.ofQ p))

/-- The Plancherel bound of `Cx.Q2_FK`. -/
abbrev q2E (S' Kq Ap : Nat) (X : R) : R :=
  (R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) * (X + epsRS S' Kq)) +
    (R.ofQ (mq 2) * (epsRS S' Kq * epsRS S' Kq)) * R.ofQ (mq Ap + -(-mq Ap))

/-- The bound of `Cx.P_FK` (times `δ`). -/
abbrev pEw (S' Kq Ap kk K' : Nat) (δ : Q) (X : R) : R := q2E S' Kq Ap X + R.ofQ (invSucc kk * (mq (K' + 1) * δ))

theorem div_by {X Y : R} {δ ι : Q} (hι : Q.Le 0 ι) (hδι : Q.Eqv (δ * ι) 1) (h : R.Le (X * R.ofQ δ) Y) :
    R.Le X (Y * R.ofQ ι) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg h (R.ofQ_le hι))
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by qfm) (R.eqv_trans
    (R.mul_respects (R.eqv_refl X) (R.ofQ_eqv (Q.eqv_symm hδι))) ?_)
  exact RE.eqv [X] (e1 := .mul (.var 0) (.const (δ * ι))) (e2 := .mul (.mul (.var 0) (.const δ)) (.const ι)) fun _ => by qfm

section SC
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
  {S' M : Nat} (hSM : S' ≤ M) (hM : M + Rb ≤ A')

include hy hH hm hA hy1 hyq hθ hcB hSM hM in
/-- **Selberg's count, conditional on the numerics.** -/
theorem selberg_cond
    -- the chain
    (hy10 : Q.Le 0 y1) (hyp : Q.Lt 0 yq) (hyy : Q.Le yq y1) {Yb : Nat} (hyB : Q.Le yq (mq Yb))
    {T U D Dt c0 : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D) (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M)
    {Bφ Em : R} (hPb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (normSq (molL β N t)) Bφ)
    (hEm : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq T)) → R.Le (R.exp (R.ofQ (invSucc 1) * t * R.ofQ yq)) Em)
    {θ δl : Q} (hδl : Q.Lt 0 δl) (hθ0 : Q.Lt 0 θ)
    (hη : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol β) N + Bφ * Em * ptE2 A C0 T U yq + R.ofQ δl) (R.ofQ θ))
    -- Stirling and the ζ-head
    (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) {Tl N0 Mz : Nat} (hN0 : N0 + 1 = Mz * Mz + 2 * Mz) (hTN : T + 1 ≤ N0)
    (hZT : R.Le (R.ofQ (mq Z0)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * R.ofQ (mq (Tl + 1))))
    -- the grid
    (hM1 : 1 ≤ M) {T0 δ ι : Q} (hδ : Q.Lt 0 δ) (hι : Q.Le 0 ι) (hδι : Q.Eqv (δ * ι) 1) {m' L Jm : Nat}
    (hJ : m' + L + m' + 1 ≤ Jm) (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M))
    (hT0l : Q.Le (mq (Tl + 1)) (tgc T0 δ Jm m')) (hT0u : Q.Le (tgc T0 δ Jm Jm) (mq T)) (hTneg : Q.Le (-(mq T)) T0)
    -- the decisions
    {ν lam : Q} {kk Nm n : Nat} (hν : Q.Le 0 ν) (hlam : Q.Le 0 lam)
    (hmesh : ∀ k, k ≤ m' + L → Q.Le (Q.abs (R.step (tgc T0 δ Jm k) (tgc T0 δ Jm (k + m' + 1)) Nm))
      (invSucc ((fun k => ωG A C0 ωH (cMol β) N Cb M 0 (4 * (M + 1) * (k + 1))) (2 * kk + 1))))
    -- the small box
    {AD AD' : Nat} (hAD : AD' + 1 ≤ AD) (hS'D : S' + Rb ≤ AD') {MD : Nat} (hSMD : S' ≤ MD)
    {ωD : Nat → Nat} (hkkD : UCI (fun u => kK AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u *
      conj (kK AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' u)) MD ωD) {Q2K : R}
    (hM2 : R.Le (intI _ hkkD (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re Q2K)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S')) (hbM : Q.Le (Q.abs hq) (mq M)) (hq0 : Q.Le 0 hq) (hq1' : Q.Le hq 1)
    (ehq : Q.Eqv hq (mq (m' + 1) * δ)) {ωP : Nat → Nat}
    (hkkP : UCI (fun u => kmol AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u *
      conj (kmol AD hy0 hcos yq (cMol β) (fun a b => θab a b) N S' hq hbS u)) MD ωP) {PK : R}
    (hDK : R.Le (intI _ hkkP (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re PK)
    -- Plancherel
    {Ap q P Nn : Nat} (hA1 : 1 ≤ Ap) (hP : 1 ≤ P) (hq1 : 1 ≤ q) (hAq : Ap ≤ q + 1)
    (hqP : 512 * E1 * S' ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S' * Ap * P) (hNM : q * Ap + Ap ≤ M) (Kq : Nat)
    (hmeshQ : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc (ωFkP M ((N + 1) * ((N + 1) * (Cb * bHT A C0)))
      (ωK A C0 ωH (cMol β) N) (2 * Kq + 1))))
    (hmeshQ2 : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc ((fun m => ωK A C0 ωH (cMol β) N
      ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * m + 1 + 1)) + ωK A C0 ωH (cMol β) N
        ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * m + 1 + 1))) (2 * Kq + 1))))
    (hmeshP : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc (ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S')
      (2 * Kq + 1))))
    (hmeshP2 : Q.Le (Q.abs (R.step (-mq S') (mq S') Nn)) (invSucc ((fun m => ωkm A C0 ωH (cMol β) N Cb S'
      (Bkm A C0 N Cb * (2 * m + 1 + 1)) + ωkm A C0 ωH (cMol β) N Cb S' (Bkm A C0 N Cb * (2 * m + 1 + 1))) (2 * Kq + 1))))
    (hTA0 : Q.Lt (-mq Ap) T0) (hTA1 : Q.Lt (tgc T0 δ Jm Jm) (mq Ap)) (kq : Nat)
    (hmt : Q.Le δ (invSucc ((fun m => (fun m' => ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S') (4 * (M + 1) * (m' + 1)))
        (8 * Bkm A C0 N Cb * S' * (2 * m + 1 + 1)) + (fun m' => ωFkP M (Bkm A C0 N Cb) (ωkm A C0 ωH (cMol β) N Cb S')
        (4 * (M + 1) * (m' + 1))) (8 * Bkm A C0 N Cb * S' * (2 * m + 1 + 1))) (2 * kq + 1)))) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ (T0 + mq 0 * δ)) γ ∧
        R.Le γ (R.ofQ (T0 + mq (m' + L + m' + 1) * δ))) ∧ gapsDesc (R.ofQ δ) l ∧
      R.Le (R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + 1)) *
            lowE A C0 U D Rb c0 Dt T Tl N0 Mz yq β N Bφ Em (tgc T0 δ Jm m') (tgc T0 δ Jm (m' + L + 1))) +
          -(R.ofQ ν * (R.ofQ (mq (m' + L + 1)) * (R.ofQ lam * R.ofQ lam) + pEw S' Kq Ap kq (m' + L) δ PK * R.ofQ ι)) +
          -(R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + L + 1)) * R.ofQ (tauG θ δl δ kk m' + invSucc n + invSucc n))) +
          -(R.ofQ lam * (R.ofQ (mq (m' + 1)) * q2E S' Kq Ap Q2K)))
        (R.ofQ lam * (R.ofQ ν * R.ofQ ν * R.ofQ (mq (m' + 1) * δ)) * R.ofQ (mq ((m' + 2) * l.length))) := by
  have hg := FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM
  have h2 := uci_sqB hg
  have hge := FKt_resp A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hcB hSM hM
  have hδ0 := Q.le_of_lt hδ
  have e0 : tgc T0 δ Jm 0 = T0 + mq 0 * δ := tgc_eq T0 δ (Nat.zero_le _)
  have hT0e : Q.Eqv (tgc T0 δ Jm 0) T0 := by
    rw [e0]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  -- the lower bound
  have hLow := low_FK A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1 hSDt hcS hTU
    hTM hPb hEm hpi hN0 hTN hZT hM1 (hb m') (hb (m' + L + 1)) (tgc_le T0 hδ0 Jm (by omega)) hT0l
    (Q.le_trans (tgc_le T0 hδ0 Jm (by omega)) hT0u)
  -- the second moment
  have hlo : Q.Lt (-mq Ap) (tgc T0 δ Jm 0) := Q.lt_of_lt_of_le hTA0 (Q.le_of_eqv (Q.eqv_symm hT0e))
  have hhi : Q.Lt (tgc T0 δ Jm (m' + L + m' + 1)) (mq Ap) := Q.lt_of_le_of_lt (tgc_le T0 hδ0 Jm (by omega)) hTA1
  have hab' : Q.Lt (tgc T0 δ Jm 0) (tgc T0 δ Jm (m' + L + m' + 1)) := by
    rw [tgc_eq T0 δ (Nat.zero_le _), tgc_eq T0 δ hJ]; exact grid_lt T0 hδ (by omega)
  have hQ2 := Q2_FK A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hAD hS'D hSMD hkkD hM2 hA1 hS'1 hP hq1 hAq hqP hNn hNM
    Kq hmeshQ hmeshQ2 h2 (hb 0) (hb (m' + L + m' + 1)) (Q.le_of_lt hab') hlo hhi hab'
  -- the window sums
  have hT1 : Q.Lt (T0 + mq (m' + L + 1) * δ) (mq Ap) := by
    refine Q.lt_of_le_of_lt ?_ hTA1
    rw [tgc_eq T0 δ (Nat.le_refl Jm)]
    exact Q.add_le_add (Q.le_refl T0) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (by omega))) hδ0 (Q.le_refl _))
  have hPF := P_FK A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hAD hS'D hSMD hq hbS hbM hq0 hq1' hkkP hDK hA1 hS'1 hP hq1
    hAq hqP hNn hNM Kq hmeshP hmeshP2 hδ hJ hb ehq hTA0 hT1 kq hmt
  have hPd := div_by hι hδι hPF
  -- the sign link on `[−T, T]`
  have habsT : ∀ t : R, R.Le (R.ofQ (-(mq T))) t → R.Le t (R.ofQ (mq T)) → R.Le (R.abs t) (R.ofQ (mq T)) := fun t h1 h2 =>
    R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq T))))
      (e2 := .const (mq T)) fun _ => by qfm)))
  have hTu : Q.Le (-(mq T)) (tgc T0 δ Jm 0) := Q.le_trans hTneg (Q.le_of_eqv (Q.eqv_symm hT0e))
  exact count_zeros hb hg h2 hge hM1 hδ m' L hJ (θ := θ) (δ0 := δl) (kk := kk) (Nm := Nm) (n := n) (Tb := T) hν hlam hθ0 hδl
    hLow hQ2 hPd hmesh hTu hT0u
    (fun t h1 h2 h3 => link_FK_pos A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1
      hSDt hcS hTU hTM hPb hEm hδl hη t (habsT t h1 h2) h3)
    (fun t h1 h2 h3 => link_FK_neg A hy0 hcos hy hH hm hA hy1 yq hyq β N hθ hcB hSM hM hy10 hyp hyy hyB hD1 hSR hSA hS'1 hDt1
      hSDt hcS hTU hTM hPb hEm hδl hη t (habsT t h1 h2) h3)

end SC

end Cx

end TDLean.Constructive
