/-
  TDLean.Constructive.CxMertensId -- **`F = ζ_C · V − 1` is holomorphic and vanishes for
  `Re s > 1`**, where `V(s) = Σ M(n+1)Δₙ(s)` is the Mertens series (defined under a Mertens bound
  `|M(n)| ≤ C n^{σ₀}`). The domain `MEDom` is `Re s ≥ σ₀ + 1/(j+1) + 1/(2j+1)`, `‖s‖ ≤ S`,
  `‖s − 1‖ ≥ 1/2`; with `σ₀ ≥ 0` it sits inside the domain of `ζ_C`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensHolo
import TDLean.Constructive.CxStripId

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The domain: `MDom` and away from the pole by `1/2`. -/
abbrev MEDom (σ0 : R) (j S : Nat) (s : Cx) : Prop := MDom σ0 j j S s ∧ PDom 1 s

theorem mE_respects {σ0 : R} {j S : Nat} {a b : Cx} (h : Eqv a b) (ha : MEDom σ0 j S a) :
    MEDom σ0 j S b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.1.2⟩,
    R.le_trans ha.2 (R.le_of_eqv (norm_respects (add_respects h (eqv_refl _))))⟩

/-- With `σ₀ ≥ 0`, `MEDom` lies in the domain `CDom` of `ζ_C`. -/
theorem mE_cdom {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) {j S : Nat} {s : Cx} (hs : MEDom σ0 j S s) :
    CDom j S 1 s := by
  refine ⟨⟨R.le_trans ?_ hs.1.1, hs.1.2⟩, hs.2⟩
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 0) (.const (invSucc j))) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.add_le_add h0 (R.le_refl _)) (R.ofQ_le (invSucc_nonneg _)))

/-- `V` respects equality. -/
theorem mSer_resp {σ0 : R} {C S S' j j' : Nat} (hM : MertensBound σ0 C) {a b : Cx}
    (ha : R.Le (norm a) (R.ofQ (mq S))) (hσa : R.Le (σ0 + R.ofQ (invSucc j)) a.re)
    (hb : R.Le (norm b) (R.ofQ (mq S'))) (hσb : R.Le (σ0 + R.ofQ (invSucc j')) b.re) (h : Eqv a b) :
    Eqv (mSer hM ha hσa) (mSer hM hb hσb) :=
  dLim_congr _ _ fun n => mul_respects (eqv_refl _)
    (add_respects (npow_respects h n) (neg_respects (npow_respects h (n + 1))))

/-- **`F(s) = ζ_C(s) V(s) − 1`** on `MEDom`. -/
def mF {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) (s : Cx)
    (hs : MEDom σ0 j S s) : Cx :=
  zetaC j S s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2 ⟨1, (mE_cdom h0 hs).2⟩ *
    mSer hM hs.1.2 (mdom_re hs.1) + -ofR (R.ofQ 1)

theorem mF_resp {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat)
    (a b : Cx) (ha : MEDom σ0 j S a) (hb : MEDom σ0 j S b) (h : Eqv a b) :
    Eqv (mF hM h0 j S a ha) (mF hM h0 j S b hb) :=
  add_respects (mul_respects (zetaC_resp (mE_cdom h0 ha) (mE_cdom h0 hb) h)
    (mSer_resp hM _ _ _ _ h)) (eqv_refl _)

/-- `ζ_C` is holomorphic on `MEDom`. -/
theorem zetaC_holoE {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MEDom σ0 j S) (fun s hs => zetaC j S s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2
      ⟨1, (mE_cdom h0 hs).2⟩) :=
  by
  have H : HoloOn (CDom j S 1) (fun s hs => zetaC j S s hs.1.1 hs.1.2 ⟨1, hs.2⟩) :=
    HoloOn.of (zetaC_hasDeriv j S 1) (fun _ hz => zetaC_norm_le (k := 1) hz)
      (fun _ hz => zetaCD_norm_le (k := 1) hz)
  exact holo_mono (D := CDom j S 1) (D' := MEDom σ0 j S)
    (F := fun s hs => zetaC j S s hs.1.1 hs.1.2 ⟨1, hs.2⟩) (fun _ hz => mE_cdom h0 hz) H

/-- **`V` is holomorphic on `MDom`.** -/
theorem mSer_holo {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (fun _ hs => mSer hM hs.2 (mdom_re (j := j) hs)) :=
  HoloOn.of (mSer_hasDeriv hM j j S) (fun _ _ => dLim_bd _) (fun _ _ => dLim_bd _)

/-- **`F` is holomorphic on `MEDom`.** -/
theorem mF_holo {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MEDom σ0 j S) (mF hM h0 j S) :=
  holo_add (holo_mul (zetaC_holoE h0 j S) (holo_mono (D := MDom σ0 j j S) (D' := MEDom σ0 j S)
    (F := fun _ hs => mSer hM hs.2 (mdom_re (j := j) hs)) (fun _ hz => hz.1) (mSer_holo hM j S)))
    (holo_const (D := MEDom σ0 j S) _ (bd_neg one_le_mq1))

/-- **`F = 0` on `Re s ≥ 1 + 1/(k+1)`**: there `ζ_C = ζ` and `ζ · V = 1`. -/
theorem mF_zero_right {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {j S k : Nat} {s : Cx} (hs : MEDom σ0 j S s) (hk : ZHalf k s) :
    Eqv (mF hM h0 j S s hs) (ofR (R.ofQ 0)) := by
  refine sub_zero_of (eqv_trans (mul_respects (eqv_symm (zeta_eqv_zetaC hk _ _ _)) (eqv_refl _)) ?_)
  exact zeta_mSer hM hs.1.2 (mdom_re hs.1) hk

/-- `F = 0` means `ζ_C V = 1`. -/
theorem mF_one {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) {j S : Nat}
    {s : Cx} (hs : MEDom σ0 j S s) (h : Eqv (mF hM h0 j S s hs) (ofR (R.ofQ 0))) :
    Eqv (zetaC j S s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2 ⟨1, (mE_cdom h0 hs).2⟩ *
      mSer hM hs.1.2 (mdom_re hs.1)) (ofR (R.ofQ 1)) :=
  eqv_of_sub_zero h

end Cx

end TDLean.Constructive
