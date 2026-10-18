/-
  TDLean.Constructive.CxHoloFam -- **holomorphy with one modulus for a whole family of sets**.

  `Cx.HoloFam D F`: for every index `i`, `F i` is bounded on `D i` with a bounded derivative,
  with the same modulus and bounds for all `i` (all behind one `∃`). Closed under restriction,
  pointwise equality, constants, the identity, `+`, `−`, `·` and `1/F` (uniform rate), exactly as
  `Cx.HoloOn`; used to get a single derivative modulus for Newman's function on a rectangle.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaApart

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Uniformly holomorphic on a family**: one modulus and one pair of bounds for all `i`. -/
def HoloFam {ι : Type} (D : ι → Cx → Prop) (F : (i : ι) → (z : Cx) → D i z → Cx) : Prop :=
  ∃ (G : (i : ι) → (z : Cx) → D i z → Cx) (ω : Nat → Nat) (B B' : Nat), ∀ i,
    HasDerivOnD (D i) (F i) (G i) ω ∧ (∀ z hz, R.Le (norm (F i z hz)) (R.ofQ (mq B))) ∧
      (∀ z hz, R.Le (norm (G i z hz)) (R.ofQ (mq B')))

section
variable {ι : Type} {D : ι → Cx → Prop}

theorem HoloFam.of {F G : (i : ι) → (z : Cx) → D i z → Cx} {ω : Nat → Nat} {B B' : Nat}
    (h : ∀ i, HasDerivOnD (D i) (F i) (G i) ω)
    (hB : ∀ i z hz, R.Le (norm (F i z hz)) (R.ofQ (mq B)))
    (hB' : ∀ i z hz, R.Le (norm (G i z hz)) (R.ofQ (mq B'))) : HoloFam D F :=
  ⟨G, ω, B, B', fun i => ⟨h i, hB i, hB' i⟩⟩

theorem fam_congr {F F' : (i : ι) → (z : Cx) → D i z → Cx} (h : HoloFam D F)
    (e : ∀ i z hz, Eqv (F i z hz) (F' i z hz)) : HoloFam D F' := by
  obtain ⟨G, ω, B, B', hh⟩ := h
  exact ⟨G, ω, B, B', fun i => ⟨hasDerivOnD_congr (hh i).1 (e i), fun z hz =>
    R.le_of_eqv_of_le (norm_respects (eqv_symm (e i z hz))) ((hh i).2.1 z hz), (hh i).2.2⟩⟩

theorem fam_const (c : Cx) {B : Nat} (hc : R.Le (norm c) (R.ofQ (mq B))) :
    HoloFam D (fun _ _ _ => c) :=
  ⟨fun _ _ _ => ofR (R.ofQ 0), _, B, 0, fun i => ⟨const_hasDerivOnD (D i) c, fun _ _ => hc,
    fun _ _ => zero_le_mq0⟩⟩

theorem fam_id {B : Nat} (hD : ∀ i z, D i z → R.Le (norm z) (R.ofQ (mq B))) :
    HoloFam D (fun _ z _ => z) :=
  ⟨fun _ _ _ => ofR (R.ofQ 1), _, B, 1, fun i => ⟨id_hasDerivOnD (D i), fun z hz => hD i z hz,
    fun _ _ => one_le_mq1⟩⟩

theorem fam_add {F G : (i : ι) → (z : Cx) → D i z → Cx} (hF : HoloFam D F) (hG : HoloFam D G) :
    HoloFam D (fun i z hz => F i z hz + G i z hz) := by
  obtain ⟨_, _, _, _, h1⟩ := hF
  obtain ⟨_, _, _, _, h2⟩ := hG
  exact ⟨_, _, _, _, fun i => ⟨addD (h1 i).1 (h2 i).1, fun z hz => bd_add ((h1 i).2.1 z hz)
    ((h2 i).2.1 z hz), fun z hz => bd_add ((h1 i).2.2 z hz) ((h2 i).2.2 z hz)⟩⟩

theorem fam_neg {F : (i : ι) → (z : Cx) → D i z → Cx} (hF : HoloFam D F) :
    HoloFam D (fun i z hz => -F i z hz) := by
  obtain ⟨_, _, _, _, h1⟩ := hF
  exact ⟨_, _, _, _, fun i => ⟨negD (h1 i).1, fun z hz => bd_neg ((h1 i).2.1 z hz),
    fun z hz => bd_neg ((h1 i).2.2 z hz)⟩⟩

theorem fam_mul {F G : (i : ι) → (z : Cx) → D i z → Cx} (hF : HoloFam D F) (hG : HoloFam D G) :
    HoloFam D (fun i z hz => F i z hz * G i z hz) := by
  obtain ⟨_, _, _, _, h1⟩ := hF
  obtain ⟨_, _, _, _, h2⟩ := hG
  exact ⟨_, _, _, _, fun i => ⟨mulD (h1 i).1 (h2 i).1 (h1 i).2.1 (h1 i).2.2 (h2 i).2.1 (h2 i).2.2,
    fun z hz => bd_mul ((h1 i).2.1 z hz) ((h2 i).2.1 z hz),
    fun z hz => bd_add (bd_mul ((h1 i).2.2 z hz) ((h2 i).2.1 z hz))
      (bd_mul ((h1 i).2.1 z hz) ((h2 i).2.2 z hz))⟩⟩

theorem fam_inv {F : (i : ι) → (z : Cx) → D i z → Cx} (hF : HoloFam D F) {K : Nat}
    (ha : ∀ i z hz, R.Le (R.ofQ (invSucc K)) (norm (F i z hz))) :
    HoloFam D (fun i z hz => inv (F i z hz) ⟨K, ha i z hz⟩) := by
  obtain ⟨_, _, _, _, h1⟩ := hF
  exact ⟨_, _, _, _, fun i => ⟨invD (h1 i).1 (h1 i).2.2 (ha i), fun z hz =>
    inv_bdK ⟨K, ha i z hz⟩ rfl, fun z hz => bd_neg (bd_mul ((h1 i).2.2 z hz)
      (bd_mul (inv_bdK ⟨K, ha i z hz⟩ rfl) (inv_bdK ⟨K, ha i z hz⟩ rfl)))⟩⟩

end

end Cx

end TDLean.Constructive
