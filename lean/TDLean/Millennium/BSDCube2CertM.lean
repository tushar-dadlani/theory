/-
  TDLean.Millennium.BSDCube2CertM -- **the cheap certificate `Λ_p(1) # 0` for `x³ + y³ = p`, `p ≡ 2 (mod 9)`
  prime, `p ≠ 2`** (choice-free).

  The machinery of `BSDCubeCertM1–4` (one rounded head pass `sumGoM` / `sumGoF`, Braun-tree tables, the
  multiplicative table check with theta rows `TbOKR`) ported to the `κ = 1 + 2ω` scale `scK` of
  `BSDCube2FE4` (conductor `9p²`), on top of `BSDCube2Cert`:

  * `CCertM.Valid2`: the decidable conditions at `scK` (`9p²` in place of `27p²`); `Valid2.toV2`: the
    conditions `CCert.Valid2` of the old certificate `C.toC`, with the head bounds computed;
  * `tb_aNR2`: the head coefficients `aₙ` from the row table (`th_kK2` in place of `th_kC`);
  * **`cube2_certR_apart`**: `Λ_p(1) = LamPE (scK p) 1 aₙ(y² + y = x³ + k) (1)` is apart from `0` -- the
    conclusion of `cube2_cert_apart`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertM4
import TDLean.Millennium.BSDCube2Cert

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- The decidable conditions of a cheap certificate at the scale `scK` (conductor `9p²`). -/
structure CCertM.Valid2 {p : ℕ} (h5 : 5 ≤ p) (C : CCertM p) : Prop where
  hEh0 : 0 < C.qEh.num
  hEhnn : Q.Le 0 C.qEh
  hEh : Q.Le (invSucc 31 * mq (9 * (p * p))) (C.qEh * C.qEh)
  hFl : Q.Le (C.qFl * C.qEh) 1
  hFl0 : Q.Le 0 C.qFl
  hFh0 : 0 < C.qFh.num
  hFhnn : Q.Le 0 C.qFh
  hFh : Q.Le (qNiK2 p h5 * mq 32) (C.qFh * C.qFh)
  hEl : Q.Le (C.qEl * C.qFh) 1
  hEl0 : Q.Le 0 C.qEl
  hlamL : Q.Le C.lamL (blo17 * C.qFl)
  hlamH : Q.Le (qbU * C.qFh) C.lamH
  hKL : 2 * R.bound (R.ofQ C.lamL) ≤ C.KL
  hrH : Q.Le 1 (C.rH * (tay C.lamL C.KL + -(tm (mq (R.bound (R.ofQ C.lamL))) C.KL)))
  hrH0 : Q.Le 0 C.rH
  hKH : 2 * R.bound (R.ofQ C.lamH) ≤ C.KH
  hrL : Q.Le (C.rL * (tay C.lamH C.KH + tm (mq (R.bound (R.ofQ C.lamH))) C.KH)) 1
  hrL0 : Q.Le 0 C.rL
  hD0 : Q.Le 0 C.D
  hDr : Q.Eqv (C.D * C.rH) (C.D + -4 * (C.qEh * iq17) * C.rH)
  hheadM : Q.Le (C.T + C.D * ⟨C.fin.1, C.ld + 1, Nat.succ_pos _⟩) ⟨C.fin.2, C.ld + 1, Nat.succ_pos _⟩
  hinv : Q.Le (invSucc C.Ki) C.qFl
  hT : Q.Le (invSucc C.dd) (C.T + C.T)

namespace CCertM.Valid2

variable {p : ℕ} {h5 : 5 ≤ p} {C : CCertM p} (V : C.Valid2 h5)
include V

theorem fin_eqK2 : C.fin = (PHM C.rH (C.ld + 1 : ℕ) (C.N0 + 1), sumUpTo C.lwL (C.N0 + 1)) := by
  unfold CCertM.fin CCertM.lwL
  have h := sumGo_eq C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) (C.ld + 1 : ℕ) C.tbl 0 0
  rw [Nat.zero_add, Int.zero_add, C.tbl_len] at h
  exact h

theorem hXLK2 : 0 ≤ (C.qEl * ilo17).num :=
  Int.mul_nonneg (Q.num_nonneg_of_le V.hEl0) (by unfold ilo17; decide)

theorem hXHK2 : 0 ≤ (C.qEh * iq17).num :=
  Int.mul_nonneg (Q.num_nonneg_of_le V.hEhnn) (by unfold iq17; decide)

theorem hlwMK2 : ∀ m, m < C.N0 + 1 → Q.Le (lwQ C.toC m) (lowG C.toC (C.toC.tbl.getD m 0) m) := fun m hm => by
  have hr := Q.num_nonneg_of_le V.hrL0
  have hr' := Q.num_nonneg_of_le V.hrH0
  have e := lwGo_get C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) (C.ld + 1 : ℕ) C.tbl 0 m (by rw [C.tbl_len]; exact hm)
  rw [Nat.zero_add] at e
  unfold lwQ
  show Q.Le ⟨C.lwL.getD m 0, C.ld + 1, Nat.succ_pos _⟩ _
  unfold CCertM.lwL
  rw [e]
  exact loF_le C.toC (Nat.succ_pos _) _ m V.hXLK2 V.hXHK2 (PL_le hr (m + 1))
    (PH_ge hr' (m + 1))

theorem hheadCK2 : Q.Le (C.toC.T + C.toC.D * powC C.toC.rH (C.toC.N0 + 1))
    ⟨sumUpTo C.toC.lw (C.toC.N0 + 1), C.toC.ld + 1, Nat.succ_pos _⟩ := by
  have h := V.hheadM
  rw [V.fin_eqK2] at h
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul V.hD0 (Q.le_refl _) (powC_nonneg V.hrH0 _) ?_)) h
  have := PH_ge (Q.num_nonneg_of_le V.hrH0) (DEN := C.ld + 1) (C.N0 + 1)
  unfold Q.Le
  show (powC C.rH (C.N0 + 1)).num * ((C.ld + 1 : ℕ) : ℤ) ≤ PHM C.rH (C.ld + 1 : ℕ) (C.N0 + 1) * _
  exact this

/-- The conditions `CCert.Valid2` of the old certificate, with `hlw`, `hhead` proved. -/
theorem toV2 : C.toC.Valid2 h5 where
  hEh0 := V.hEh0
  hEhnn := V.hEhnn
  hEh := V.hEh
  hFl := V.hFl
  hFl0 := V.hFl0
  hFh0 := V.hFh0
  hFhnn := V.hFhnn
  hFh := V.hFh
  hEl := V.hEl
  hEl0 := V.hEl0
  hlamL := V.hlamL
  hlamH := V.hlamH
  hKL := V.hKL
  hrH := V.hrH
  hrH0 := V.hrH0
  hKH := V.hKH
  hrL := V.hrL
  hrL0 := V.hrL0
  hD0 := V.hD0
  hDr := V.hDr
  hlw := V.hlwMK2
  hhead := V.hheadCK2
  hinv := V.hinv
  hT := V.hT

end CCertM.Valid2

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hp2 hk

/-- **The head coefficients from the row table**, `p ≡ 2 (mod 9)`. -/
theorem tb_aNR2 {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKR p tr st m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hth := th_kK2 hp hp9 hp2 hk m
    obtain ⟨h1, h2⟩ := h m hm
    by_cases h3 : (m + 1) % 3 = 1
    · rcases h2 h3 with ⟨-, hb⟩ | ⟨hu, hv, huv, hg, ht⟩
      · have := hb.theta
        omega
      · generalize st.get 0 m = u at hu hv huv hg ht
        generalize (m + 1) / u = v at hv huv hg ht
        obtain ⟨lu, lv⟩ := lt_of_mul_gt1M hu hv huv
        have iu := ih (u - 1) (by omega) (by omega)
        have iv := ih (v - 1) (by omega) (by omega)
        rw [show u - 1 + 1 = u by omega] at iu
        rw [show v - 1 + 1 = v by omega] at iv
        rw [ht, ← huv, aN_copM _ (by omega) (by omega) hg, iu, iv]
    · have h0 := thetaG_mod3M (chiI p) h3
      rcases h1 with h1 | h1
      · exact absurd h1 h3
      · omega

/-- **The cheap certificate**, `p ≡ 2 (mod 9)`: from a valid `CCertM p` (at the scale `scK`, conductor `9p²`)
and its row table, `Λ_p(1)` is apart from `0`. -/
def cube2_certR_apart (C : CCertM p) (V : C.Valid2 (p_ge5K hp hp9 hp2))
    (htb : ∀ m, m < C.N0 + 1 → TbOKR p C.tr C.st m) :
    Apart0 (LamPE (scK p (p_ge5K hp hp9 hp2)) 1 (CF.aN (SX.WXc k)) (a_kK2_bd hp hp9 hp2 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT)
    (Lam_one_reK2 V.toV2 (sbnd_scK V.toV2) (a_kK2_bd hp hp9 hp2 hk) fun m hm => by
      rw [tb_aNR2 hp hp9 hp2 hk htb m hm]
      exact (BTM.toL_get C.tr hm).symm))

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.CCertM.Valid2.toV2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.CCertM.Valid2.toV2

/-- info: 'TDLean.Millennium.BSD.SX.CS.tb_aNR2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tb_aNR2

/-- info: 'TDLean.Millennium.BSD.SX.CS.cube2_certR_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.cube2_certR_apart
