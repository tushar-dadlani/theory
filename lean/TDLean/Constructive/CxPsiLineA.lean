/-
  TDLean.Constructive.CxPsiLineA -- **W896: line data for `ψ_{m,k}(z) = e^{imz}K⁴K_a`** (Move 10, digamma identity,
  stage C, part 2).

  The pole of the `k`-th digamma term: `a_k = −2i(k+¼) = i p_k`, `p_k = −(2k + ½)` (`Cx.pyk`), and
  `K_a = kern 0 p_k 2` (`Cx.KAk`, `= 1/(z − a_k)` at distance `≥ ½` from `a_k`). The integrand is
  `Cx.PsA k m z = e^{imz}·K(z)⁴·K_a(z)` (`K = 1/z`, `E₀ = 1` as in CxShiftK4), the line function `Cx.lineA`.
  * `Cx.KA_bd`: `‖K_a‖ ≤ 4` at distance `≥ ½` from `a_k`;
  * `Cx.psA_ucs`: uniform continuity on the boxes `lkD B` (modulus as data);
  * **`Cx.lineA_loc`**, **`Cx.lineA_tdecay`**: `LocUC` and `TDecay` of `u ↦ ψ(u + iy)` for lines with `|y| ≥ ½` and
    `|y − p_k| ≥ ½`; `Cx.farA_up`, `Cx.farA_dn`, `Cx.far0_up`, `Cx.far0_dn` give these for `y ≥ 1` and
    `y ≤ −(2k+2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiResA
import TDLean.Constructive.CxShiftK4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The pole height** `p_k = −(2k + ½)`. -/
abbrev pyk (k : Nat) : Q := -(mq (2 * k) + invSucc 1)

/-- The bound `|p_k| ≤ 2k + 1`. -/
abbrev pkB (k : Nat) : Nat := 2 * k + 1

theorem pyk_abs (k : Nat) : Q.Le (Q.abs (pyk k)) (mq (pkB k)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans
    (Q.add_le_add (mq_abs_le (2 * k)) (show Q.Le (Q.abs (invSucc 1)) (mq 1) by unfold Q.Le; decide)) ?_))
  exact Q.le_of_eqv (mq_addQ (2 * k) 1)

/-- **`K_a = 1/(z − a_k)`** (off a box of side `1` around `a_k`). -/
abbrev KAk (k : Nat) (z : Cx) : Cx := kern 0 (pyk k) (1 + 1) z

/-- **The integrand** `ψ_{m,k}(z) = e^{imz} K(z)⁴ K_a(z)`. -/
abbrev PsA (k : Nat) (m : R) (z : Cx) : Cx := eIm m z * (rxKK 1 z * rxKK 1 z * rxKK 1 z * rxKK 1 z * KAk k z)

/-- `ψ` on the line `Im z = y`. -/
abbrev lineA (k : Nat) (m : R) (y : Q) (u : R) : Cx := PsA k m ⟨u, R.ofQ y⟩

theorem psA_split (k : Nat) (m : R) (z : Cx) : Eqv (PsA k m z) (KAk k z * PhiK4 1 m z) :=
  CE.eqv [eIm m z, rxKK 1 z, KAk k z]
    (e1 := .mul (.var 0) (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 2)))
    (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem pq_half : Q.Le (invSucc 1) (mq (0 + 1) * invSucc 1) := by unfold Q.Le; decide

theorem pq_four : Q.Le (mq (2 * (1 + 1)) * invSucc 0) (mq 4) := by unfold Q.Le; decide

/-- **`‖K_a‖ ≤ 4`** at `ℓ^∞`-distance `≥ ½` from `a_k`. -/
theorem KA_bd {k : Nat} {z : Cx} (h : Far 0 (pyk k) 1 z) : R.Le (norm (KAk k z)) (R.ofQ (mq 4)) :=
  R.le_trans (kern_inv_bd (n := 0) (E0 := 1) (kern_mul (far_dsq (Nat.le_refl 1) h))
    (R.le_trans (R.ofQ_le pq_half) (far_norm h))) (R.ofQ_le pq_four)

theorem pbox_sh {py : Q} {B P : Nat} (hpy : Q.Le (Q.abs py) (mq P)) {z : Cx} (hz : PBox 0 0 B z) :
    PBox 0 py (B + P) z := by
  refine ⟨R.le_trans hz.1 (R.ofQ_le (mq_le_of (Nat.le_add_right _ _))), ?_⟩
  have e : R.Eqv (z.im + -R.ofQ py) ((z.im + -R.ofQ 0) + -R.ofQ py) :=
    RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const py)))
      (e2 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.const py))) fun v => by qrc
  exact R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.2
    (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_ofQ_le hpy))) (R.le_of_eqv (mq_add _ _))))

/-- **`ψ` is uniformly continuous on `lkD B`.** -/
def psA_ucs (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (B : Nat) :
    (ω : Nat → Nat) ×' UCS (lkD B) (PsA k m) ω :=
  have uP := (phi_ucs 1 hm B).2
  have uK : UCS (lkD B) (KAk k) _ := (kern_ucs 0 (pyk k) (1 + 1) (B + pkB k)).mono fun _ hz => pbox_sh (pyk_abs k) hz.2
  ⟨_, rxucs_congr (ucs_mul uK uP (fun _ hz => kern_bd_box (pbox_sh (pyk_abs k) hz.2)) (fun _ hz => phi_bd 1 hm hz))
    (fun z => eqv_symm (psA_split k m z))⟩

/-- **Local uniform continuity of `u ↦ ψ(u + iy)`.** -/
def lineA_loc (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {y : Q} {Y : Nat}
    (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) :
    (ω : Nat → Nat → Nat) ×' LocUC (lineA k m y) ω :=
  ⟨fun A => (psA_ucs k hm (A + Y)).1, fun A j u v hu hv h =>
    (psA_ucs k hm (A + Y)).2 j _ _ (line_in_phiD hyY hu) (line_in_phiD hyY hv)
      (R.le_trans (rxnorm_h_sub u v y) h)⟩

theorem td_mul4 (K : Nat) (x : R) : R.Eqv (R.ofQ (mq 4) * (R.ofQ (mq K) * x)) (R.ofQ (mq (4 * K)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (mq 4)) (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq (4 * K))) (.var 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The decay on the line**: `‖ψ(x+iy)‖ ≤ 4C(|x|+1)^{−2}`. -/
theorem lineA_tdecay (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {y : Q} {Y : Nat}
    (hyF : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y)))
    (hyA : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y + -R.ofQ (pyk k))))
    (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) :
    TDecay (lineA k m y) (4 * KdK4 1 Bm Y) := fun n u hu => by
  have h1 := lineK4_tdecay hm hyF hyY n u hu
  have h2 : R.Le (norm (KAk k ⟨u, R.ofQ y⟩)) (R.ofQ (mq 4)) := KA_bd (Or.inr hyA)
  exact R.le_of_eqv_of_le (norm_respects (psA_split k m _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 h2 h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (td_mul4 _ _))))

/-! ## The admissible lines `y ≥ 1` and `y ≤ −(2k+2)` -/

theorem pk_up (k : Nat) : Q.Lt (pyk k + invSucc 1) (mq 1) := by
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; push_cast; omega

theorem pk_dn (k : Nat) : Q.Lt (-mq (2 * k + 2)) (pyk k + -invSucc 1) := by
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; push_cast; omega

theorem pk_dn0 (k : Nat) : Q.Le (-mq (2 * k + 2)) (-mq 1) :=
  Q.neg_le_neg' (mq_le_of (Nat.succ_le_succ (Nat.zero_le _)))

theorem farA_up {k : Nat} {y : Q} (h : Q.Le (mq 1) y) :
    R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y + -R.ofQ (pyk k))) :=
  far_re_ge (R.ofQ_le (Q.le_trans (Q.le_of_lt (pk_up k)) h))

theorem farA_dn {k : Nat} {y : Q} (h : Q.Le y (-mq (2 * k + 2))) :
    R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y + -R.ofQ (pyk k))) :=
  far_re_le (R.ofQ_le (Q.le_trans h (Q.le_of_lt (pk_dn k))))

theorem far0_up {y : Q} (h : Q.Le (mq 1) y) : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y)) :=
  R.le_trans (R.le_trans (far_re_ge (R.ofQ_le (Q.le_trans (Q.le_of_lt (qlt_half_pos (Q.le_refl _))) h)))
    (R.le_of_eqv (abs_y0 y))) (R.le_refl _)

theorem far0_dn {k : Nat} {y : Q} (h : Q.Le y (-mq (2 * k + 2))) : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y)) :=
  R.le_trans (far_re_le (R.ofQ_le (Q.le_of_lt (qlt_half_neg (Q.le_trans h (pk_dn0 k)))))) (R.le_of_eqv (abs_y0 y))

end Cx

end TDLean.Constructive
