/-
  TDLean.PureReal.CXiData308 -- **H182: `ξ` as a holomorphic package on every rectangle and its zero count, with no
  axioms at all** (the rest of `TDLean.Constructive.CxXiData`, as the height-308 chain uses it).

  * `ξ'` is **uniformly continuous** on every disk `n1 w ≤ S` with the explicit modulus `C.XdW` (`C.Xid_ucs`): on
    the disk of radius `1/8` around each point `ξ'` has a derivative (`C.holo_deriv`) bounded independently of the
    point (`C.SddG_bd`, from `C.psumRho_norm_le`);
  * so **`ξ` on any rectangle is `HoloR`** (`C.xiHolo`), and **the zero count** `(1/2πi) ∮_{∂r} ξ'/ξ` (`C.xiCount`)
    is an integer once `|ξ| ≥ 1/(c+1)` on `∂r` (`C.xi_count_int`).

  Guards: `TDLean/Audit/PureRealWave222.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloDeriv308
import TDLean.PureReal.CXiData
import TDLean.PureReal.CRouchePoly308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem D8_respects (z0 : C) (m : Nat) {a b : C} (h : Eqv a b) (ha : D8 z0 m a) : D8 z0 m b :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

/-- The radius-`1` disk around a point of `n1 w ≤ S` lies in `n1 w ≤ S + 1`. -/
theorem db_ball {S : Nat} {z0 w : C} (h0 : Ball S z0) (hw : DB z0 3 w) : Ball (S + 1) w :=
  R.le_trans (R.le_of_eqv (n1_respects (bk3 w z0))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hw h0)
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn 4 * invSucc 3 + qn S) (qn (S + 1)) by pring))))))

/-- The generic bound of the second derivative from the Taylor series. -/
abbrev BSddG (BS m : Nat) : Nat :=
  2 * (BS * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) * (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

theorem SddG_bd {F : C → C} {z0 : C} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (z : C) (hz : D8 z0 m z) :
    R.Le (n1 (Sdd hFuc hFB z hz)) (R.ofQ (qn (BSddG BS m))) := by
  unfold Sdd psumRhoD
  exact psumRho_norm_le _ _ _

/-- The modulus of `ξ'` on `n1 w ≤ S`. -/
def XdW (S : Nat) (k : Nat) : Nat :=
  dC (2 * (XB (S + 1) * 2) * (3 + 1) * (2 * 1 + 2)) (2 * 3 + 1) (2 * 1) * (0 + 1) + 31 + (BSddG (XB (S + 1)) 3 + 1) * (k + 1)

theorem XdW_31 (S k : Nat) : 31 ≤ XdW S k := by unfold XdW; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
theorem XdW_0 (S k : Nat) : dC (2 * (XB (S + 1) * 2) * (3 + 1) * (2 * 1 + 2)) (2 * 3 + 1) (2 * 1) * (0 + 1) ≤ XdW S k := by
  unfold XdW; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
theorem XdW_k (S k : Nat) : (BSddG (XB (S + 1)) 3 + 1) * (k + 1) ≤ XdW S k := by unfold XdW; exact Nat.le_add_left _ _

/-- **`ξ'` is uniformly continuous** on `n1 w ≤ S`. -/
theorem Xid_ucs (S : Nat) : UCS (Ball S) Xid (XdW S) := by
  intro k z w hz hw h
  have hFuc : ∀ n a b, DS z 3 a → DS z 3 b →
      R.Le (n1 (a + -b)) (R.ofQ (invSucc ((Xi_hasDeriv (S + 1)).1 0 + (XB' (S + 1) + 1) * (n + 1)))) →
      R.Le (n1 (Xi a + -Xi b)) (R.ofQ (invSucc n)) := fun n a b ha hb hab =>
    Xi_ucs (S + 1) n a b (db_ball hz (DS_sub z 3 ha)) (db_ball hz (DS_sub z 3 hb)) hab
  have hFB : ∀ a, DS z 3 a → R.Le (n1 (Xi a)) (R.ofQ (qn (XB (S + 1)))) := fun _ ha => Xi_bd (db_ball hz (DS_sub z 3 ha))
  have hD := holo_deriv (F := Xi) (F' := Xid) (z0 := z) (m := 3)
    (fun n a h ha hah hh => (Xi_hasDeriv (S + 1)).2 n a h (db_ball hz ha) (db_ball hz hah) hh) (fun e => Xi_respects e)
    (fun e => Xid_respects e) (fun _ ha => Xi_bd (db_ball hz ha)) (fun _ ha => Xid_bd (db_ball hz ha)) hFuc hFB
  have hB : ∀ s hs, R.Le (n1 (Sdd hFuc hFB s hs)) (R.ofQ (qn (BSddG (XB (S + 1)) 3))) := fun s hs => SddG_bd hFuc hFB s hs
  have h31 : R.Le (n1 (z + -w)) (R.ofQ (invSucc 31)) := R.le_trans h (R.ofQ_le (Q.invSucc_anti (XdW_31 S k)))
  have hwz : D8 z 3 w := R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) h31
  have hzz : D8 z 3 z := R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.invSucc_nonneg _))
  have hl := deriv_lip_dep (D8_respects z 3) hD hB (fun e => Xid_respects e) hzz hwz
    (R.le_trans h (R.ofQ_le (Q.invSucc_anti (XdW_0 S k))))
  exact R.le_trans hl (small_mul (R.le_trans h (R.ofQ_le (Q.invSucc_anti (XdW_k S k)))))

/-! ### `ξ` on a rectangle and the zero count -/

/-- **`ξ` on a rectangle** in `[−M, M]²` as `HoloR`. -/
def xiHolo {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r Xi Xid where
  ωd := (Xi_hasDeriv (2 * M)).1
  ωF := fun k => (Xi_hasDeriv (2 * M)).1 0 + (XB' (2 * M) + 1) * (k + 1)
  ωF' := XdW (2 * M)
  B := XB (2 * M)
  B' := XB' (2 * M)
  der := fun n z h hz hzh hh => (Xi_hasDeriv (2 * M)).2 n z h (in_ballR hM hz) (in_ballR hM hzh) hh
  uF := fun n z w hz hw h => Xi_ucs (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  uF' := fun n z w hz hw h => Xid_ucs (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  bF := fun z hz => Xi_bd (in_ballR hM hz)
  bF' := fun z hz => Xid_bd (in_ballR hM hz)
  eF := fun e => Xi_respects e
  eF' := fun e => Xid_respects e

/-- **The zero count of `ξ`** in a rectangle: `∮_{∂r} ξ'/ξ / 2πi`. -/
abbrev xiCount {r : Rct} {M : Nat} (hM : r.Bd M) (c : Nat) : C := windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM

theorem xi_count_int {r : Rct} {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r Xi c) :
    ∃ n : Z, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (Q.ofZ n))) :=
  windI_int (xiHolo hM) (Nat.le_refl _) hM hM1 hlow

end C

end TDLean.PureReal
