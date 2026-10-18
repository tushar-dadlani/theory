/-
  TDLean.Constructive.CxHoloCalc -- **a calculus of bounded holomorphic functions on a set**.

  `Cx.HoloOn D F`: `F` is bounded on `D` and has a bounded derivative on `D` with an explicit
  modulus (all hidden behind one `∃`). It is closed under restriction, pointwise equality,
  constants, the identity, `+`, `−`, `·` and `1/F` (for `F` apart from `0` with a uniform rate),
  so composite functions need no derivative written out.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Holomorphic on `D`**: bounded, with a bounded derivative and an explicit modulus. -/
def HoloOn (D : Cx → Prop) (F : (z : Cx) → D z → Cx) : Prop :=
  ∃ (G : (z : Cx) → D z → Cx) (ω : Nat → Nat) (B B' : Nat), HasDerivOnD D F G ω ∧
    (∀ z hz, R.Le (norm (F z hz)) (R.ofQ (mq B))) ∧
    (∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')))

section
variable {D : Cx → Prop}

theorem HoloOn.of {F G : (z : Cx) → D z → Cx} {ω : Nat → Nat} {B B' : Nat}
    (h : HasDerivOnD D F G ω) (hB : ∀ z hz, R.Le (norm (F z hz)) (R.ofQ (mq B)))
    (hB' : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B'))) : HoloOn D F :=
  ⟨G, ω, B, B', h, hB, hB'⟩

theorem holo_mono {D' : Cx → Prop} (hsub : ∀ z, D' z → D z) {F : (z : Cx) → D z → Cx}
    (h : HoloOn D F) : HoloOn D' (fun z hz => F z (hsub z hz)) := by
  obtain ⟨_, _, _, _, hd, hb, hb'⟩ := h
  exact ⟨_, _, _, _, hasDerivOnD_mono hsub hd, fun z hz => hb _ _, fun z hz => hb' _ _⟩

/-- Pointwise equal functions are holomorphic together. -/
theorem holo_congr {F F' : (z : Cx) → D z → Cx} (h : HoloOn D F)
    (e : ∀ z hz, Eqv (F z hz) (F' z hz)) : HoloOn D F' := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := h
  exact ⟨G, ω, B, B', fun k z h hz hzh hh => R.le_of_eqv_of_le (norm_respects (add_respects
    (add_respects (eqv_symm (e _ _)) (neg_respects (eqv_symm (e _ _)))) (eqv_refl _)))
    (hd k z h hz hzh hh), fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_symm (e z hz)))
    (hb z hz), hb'⟩

theorem holo_const (c : Cx) {B : Nat} (hc : R.Le (norm c) (R.ofQ (mq B))) :
    HoloOn D (fun _ _ => c) :=
  ⟨_, _, B, 0, const_hasDerivOnD D c, fun _ _ => hc, fun _ _ => zero_le_mq0⟩

theorem holo_id {B : Nat} (hD : ∀ z, D z → R.Le (norm z) (R.ofQ (mq B))) :
    HoloOn D (fun z _ => z) :=
  ⟨_, _, B, 1, id_hasDerivOnD D, fun z hz => hD z hz, fun _ _ => one_le_mq1⟩

theorem holo_add {F G : (z : Cx) → D z → Cx} (hF : HoloOn D F) (hG : HoloOn D G) :
    HoloOn D (fun z hz => F z hz + G z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, _, addD d1 d2, fun z hz => bd_add (b1 z hz) (b2 z hz),
    fun z hz => bd_add (b1' z hz) (b2' z hz)⟩

theorem holo_neg {F : (z : Cx) → D z → Cx} (hF : HoloOn D F) :
    HoloOn D (fun z hz => -F z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  exact ⟨_, _, _, _, negD d1, fun z hz => bd_neg (b1 z hz), fun z hz => bd_neg (b1' z hz)⟩

theorem holo_mul {F G : (z : Cx) → D z → Cx} (hF : HoloOn D F) (hG : HoloOn D G) :
    HoloOn D (fun z hz => F z hz * G z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, _, mulD d1 d2 b1 b1' b2 b2', fun z hz => bd_mul (b1 z hz) (b2 z hz),
    fun z hz => bd_add (bd_mul (b1' z hz) (b2 z hz)) (bd_mul (b1 z hz) (b2' z hz))⟩

theorem inv_bdK {z : Cx} {K : Nat} (a : Apart0 z) (ha : a.k = K) :
    R.Le (norm (inv z a)) (R.ofQ (mq (2 * (K + 1)))) := by
  have hi := norm_inv_le z a
  rw [ha] at hi
  exact hi

/-- **`1/F` is holomorphic** where `F` is, if `F` is apart from `0` with a uniform rate. -/
theorem holo_inv {F : (z : Cx) → D z → Cx} (hF : HoloOn D F) {K : Nat}
    (ha : ∀ z hz, R.Le (R.ofQ (invSucc K)) (norm (F z hz))) :
    HoloOn D (fun z hz => inv (F z hz) ⟨K, ha z hz⟩) := by
  obtain ⟨_, _, _, _, d1, _, b1'⟩ := hF
  exact ⟨_, _, _, _, invD d1 b1' ha, fun z hz => inv_bdK ⟨K, ha z hz⟩ rfl,
    fun z hz => bd_neg (bd_mul (b1' z hz) (bd_mul (inv_bdK ⟨K, ha z hz⟩ rfl)
      (inv_bdK ⟨K, ha z hz⟩ rfl)))⟩

end

end Cx

end TDLean.Constructive
