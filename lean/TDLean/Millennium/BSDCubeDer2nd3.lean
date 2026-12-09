/-
  TDLean.Millennium.BSDCubeDer2nd3 -- **the generic certificate `Λ_p''(1) ≠ 0` for `x³ + y³ = p`,
  `p ≡ 1 (mod 9)`** (choice-free).

  * **`ThRowX.theta`**: the theta coefficients of `χ̃_E` row by row (the rows of `BSDCubeCertM3`, with the
    Hecke character `chiX E` of `BSDSXChar` in place of the inert symbol, so it holds for every `E`, in
    particular for `E = −27p²` with `p ≡ 1 (mod 3)` split);
  * **`tb_aNRX`**: the tree tables `TbOKRX` (rows or coprime splits `aᵤᵥ = aᵤ a_v`) give `aₙ(y² + y = x³ + k)`;
  * **`thetaFE_der2C`**: the theta transformation at `scC p` with root number `+1` (`p ≡ 1 (mod 9)`);
  * **`cube_der2_apart`**: from the tables of `BSDCubeDer2nd2` (`Tabs2.Ok`), the coefficient trees and the rational
    check `T ≤ d2Cc …` (with `u² ≤ 0.5414 eᵘ`), `Λ_p''(1) = LamPEDD (scC p) 1 aₙ (1)` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer2nd2
import TDLean.Millennium.BSDCubeDer3
import TDLean.Millennium.BSDCubeCertM3
import TDLean.Millennium.BSD17LTwoCx5

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.longLine false

/-! ## 1. Theta coefficients of `χ̃_E` by rows -/

/-- The theta weight of `χ̃_E`. -/
abbrev WfX (E : ℤ) : ℤ → ℤ → ℤ := fun x y => trW (psiG (chiX E) ⟨x, y⟩)

/-- **The row statement for one table entry** with value `v`. -/
abbrev ThRowX (E : ℤ) (v : ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    (∀ i, i < 2 * mbSc (m + 1) + 1 → rowOKM (m + 1) ((i : ℤ) - mbSc (m + 1))) ∧
    tcS (fun i => rowVM (m + 1) (WfX E) ((i : ℤ) - mbSc (m + 1))) (2 * mbSc (m + 1) + 1) = 2 * v

instance (E : ℤ) (v : ℤ) (m : ℕ) : Decidable (ThRowX E v m) := by unfold ThRowX; infer_instance

theorem ThRowX.theta {E : ℤ} {v : ℤ} {m : ℕ} (h : ThRowX E v m) : thetaG (chiX E) (m + 1) = 2 * v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [thetaG_smallG (chiX E) h1 h2, ← h4]
  unfold tcBox
  exact tcS_congr _ fun i hi => row_eqM (WfX E) h1 (h3 i hi)

/-- One table entry: `0` off `n ≡ 1 (mod 3)`; else a coprime split `n = u·v` (`u = st[m]`) or (`st[m] = 0`)
  the rows. -/
abbrev TbOKRX (E : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tr.get 0 m = 0) ∧
  ((m + 1) % 3 = 1 →
    (st.get 0 m = 0 ∧ ThRowX E (tr.get 0 m) m) ∨
    (1 < st.get 0 m ∧ 1 < (m + 1) / st.get 0 m ∧ st.get 0 m * ((m + 1) / st.get 0 m) = m + 1 ∧
      Nat.gcd (st.get 0 m) ((m + 1) / st.get 0 m) = 1 ∧
      tr.get 0 m = tr.get 0 (st.get 0 m - 1) * tr.get 0 ((m + 1) / st.get 0 m - 1)))

instance (E : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Decidable (TbOKRX E tr st m) := by
  unfold TbOKRX; infer_instance

/-- **The head coefficients from the trees**: `aₙ(y² + y = x³ + k) = tr[n − 1]` for `n ≤ N + 1`. -/
theorem tb_aNRX {k : ℤ} {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKRX (4 * k + 1) tr st m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hth := (SXT.L_WX_cont k).1 m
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
    · have h0 := thetaG_mod3M (chiX (4 * k + 1)) h3
      rcases h1 with h1 | h1
      · exact absurd h1 h3
      · omega

/-! ## 2. The theta transformation with root number `+1` -/

section FE

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp h5 hk

/-- **The theta transformation with root number `+1`** at `scC p`, `p ≡ 1 (mod 9)`. -/
theorem thetaFE_der2C (h9 : p % 9 = 1) :
    ThetaFEPE (scC p h5) 1 (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := thetaFE_X k (sf6_kD hp h5 hk)
  have hε : ε = 1 := by
    rw [eps_kD hp h5 hk hεu, (rootCS_prime hp h5).1, if_pos (by omega)]
  subst hε
  have hk3 : k3X (4 * k + 1) = false := by
    cases h : k3X (4 * k + 1)
    · rfl
    · exact absurd ((k3X_kD hp h5 hk).1 h) (by omega)
  refine F (scC p h5) (fun _ => ?_) (fun h => absurd (hk3.symm.trans h) (by decide))
  rw [QX_kD hp h5 hk]
  exact ellC_eq (by omega)

end FE

/-! ## 3. The certificate -/

/-- The decidable form of one row of the tables (`Row2`). -/
abbrev Row2P (g : GQ) (r e0 : Q) (k2 : ℕ) (t : Tabs2) (m : ℕ) : Prop :=
  Q.Le (t.PU m * r) (t.PU (m + 1)) ∧ Q.Le (t.PL (m + 1)) (t.PL m * e0) ∧
  Q.Le (t.U1 (m + 1) + invSucc m * (t.PU m + eps1 k2 * (UmE g m * t.PU m))) (t.U1 m) ∧
  Q.Le (t.L1 m) (t.L1 (m + 1) + invSucc (m + 1) * (t.PL (m + 1) + -(eps1 k2 * (UmE g (m + 1) * t.PU (m + 1))))) ∧
  Q.Le (t.U2 (m + 1) + invSucc m * (t.PU m + invSucc k2 * (UmE g m * t.PU m))) (t.U2 m) ∧
  Q.Le (t.L2 m) (t.L2 (m + 1) + invSucc (m + 1) * (t.PL (m + 1) + -(invSucc k2 * (UmE g (m + 1) * t.PU (m + 1))))) ∧
  Q.Le (t.DU (m + 1) + invSucc m * (invSucc k2 * t.U2 m + -(eps1 k2 * t.L1 m))) (t.DU m) ∧
  Q.Le (t.DL m) (t.DL (m + 1) + invSucc (m + 1) * (invSucc k2 * t.L2 (m + 1) + -(eps1 k2 * t.U1 (m + 1))))

theorem Row2.ofP {g : GQ} {r e0 : Q} {k2 : ℕ} {t : Tabs2} {m : ℕ} (h : Row2P g r e0 k2 t m) : Row2 g r e0 k2 t m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- The end conditions of the tables at `M`, decidable. -/
abbrev Ends2P (g : GQ) (r e0 : Q) (M : ℕ) (t : Tabs2) : Prop :=
  Q.Le r (t.PU 0) ∧ Q.Le (t.PL 0) e0 ∧ Q.Le (UmE g M * t.PU M) (t.U1 M) ∧ Q.Le (t.L1 M) 0 ∧
  Q.Le (UmE g M * t.PU M) (t.U2 M) ∧ Q.Le (t.L2 M) 0 ∧ Q.Le (UmE g M * t.PU M) (t.DU M) ∧ Q.Le (t.DL M) 0

theorem Tabs2.Ok.ofP {g : GQ} {r e0 : Q} {k2 M : ℕ} {t : Tabs2} (hr : ∀ m, m < M → Row2P g r e0 k2 t m)
    (he : Ends2P g r e0 M t) : t.Ok g r e0 k2 M :=
  ⟨fun m hm => Row2.ofP (hr m hm), he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2⟩

/-- `C = 0.5414 ≥ 4e^{−2}`: `u² ≤ C eᵘ`. -/
def CQ2 : Q := ⟨5414, 10000, by decide⟩

theorem hCQ2 : Q.Le (mq 4 * (E117 * E117)) (mq ((0 + 1) * (0 + 1)) * CQ2) := by
  unfold E117 CQ2; decide

theorem hCQ20 : Q.Le 0 CQ2 := by unfold CQ2; decide

section Cert

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ}

/-- **The certificate at `scC p`** (`p ≡ 1 (mod 9)`): `Λ_p''(1)` is apart from `0`. -/
def cube_der2_apart {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {k2 N0 : ℕ} {t : Tabs2} (ht : t.Ok g (rr a b) e0 k2 (N0 + 1)) (Dn : ℕ) (tr : BTM ℤ)
    (st : BTM ℕ) (htb : ∀ m, m < N0 + 1 → TbOKRX (4 * k + 1) tr st m) {T : Q}
    (hC : Q.Le T (d2Cc g t k2 Dn a b 12 CQ2 (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPEDD (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPEDD_one_ge2 (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0
    he00 ht Dn (tr.toL (N0 + 1)) (BTM.toL_len _ _)
    (fun m hm => by rw [BTM.toL_get tr hm]; exact Int.le_of_eq (tb_aNRX htb m hm).symm) (a_kX_bd k)
    einv_le17 hCQ2 hCQ20 hC))

end Cert

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tb_aNRX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tb_aNRX

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_der2C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_der2C

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der2_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der2_apart
