import TDLean.Millennium.BSDRVZI6

/-!
# Route T, M1 (piece J4), part 7: **`IsEcal` for every class `λ(a + bω) ≠ 0`**, choice-free

* **`qLim z hz`**: for `z` in the strip, the limit of `4π qPart z M` (a Cauchy sequence by `hk_lambert_lim`:
  both ends are close to `−2πi Σ_{n<N} Row_n`), with **`qLim_spec`**.
* **`isEcal_of_cot`**: a cotangent witness `C` for `z_{ab}` gives `IsEcal Q a b (2πi b̄/Q + C + qLim)`.
* **`ie_hE`**: for `λ(0) = 0` there is a table `E a b` with `IsEcal Q a b (E a b)` for every `a, b < Q` with
  `λ(a + bω) ≠ 0` (real classes and non-real classes alike; the finite choice over `a, b < Q` is by induction,
  `ie_fin2`). Together with `BSDRVZI6.ie_value` and `BSDRVZB3.jl_hJ_of` this is the pair `hE`, `hJ` of
  `t1aAgg_of_linesT` for the non-real classes.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- The modulus of the `q`-series. -/
abbrev qμ (k : Nat) : Nat := 4 * (2304 * (2 * k + 1 + 1) + 1)

theorem qPart_close {z : Cx} (hz : hkStrip z) (k i j : Nat) (hi : qμ k ≤ i) (hj : qμ k ≤ j) :
    R.Le (norm (ofR (R.ofQ (mq 4) * R.pi) * qPart z i + -(ofR (R.ofQ (mq 4) * R.pi) * qPart z j))) (R.ofQ (invSucc k)) := by
  have hi' := hi
  have hj' := hj
  simp only [qμ] at hi' hj'
  obtain ⟨L, rfl⟩ : ∃ L, i = L + 1 := ⟨i - 1, by omega⟩
  obtain ⟨L', rfl⟩ : ∃ L', j = L' + 1 := ⟨j - 1, by omega⟩
  have h1 := hk_lambert_lim hz (2 * k + 1) (qμ k) L (Nat.le_refl _) hi
  have h2 := hk_lambert_lim hz (2 * k + 1) (qμ k) L' (Nat.le_refl _) hj
  generalize -c2pi * esum (hkRow z hz) (qμ k) = X at h1 h2
  generalize ofR (R.ofQ (mq 4) * R.pi) * qPart z (L + 1) = Y1 at h1 ⊢
  generalize ofR (R.ofQ (mq 4) * R.pi) * qPart z (L' + 1) = Y2 at h2 ⊢
  have e : Eqv (Y1 + -Y2) ((X + -Y2) + -(X + -Y1)) :=
    CE.eqv [X, Y1, Y2] (e1 := .add (.var 1) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 1))))) (fun _ => by hkce) (fun _ => by hkce)
  have hs : R.Le (norm ((X + -Y2) + -(X + -Y1))) (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add h2 (R.le_of_eqv_of_le (norm_neg _) h1))
  have hq2 : R.Le (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1))))
      (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le (ie_half k))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans hs hq2)

/-- The Cauchy sequence `4π qPart z M`. -/
def qSeq {z : Cx} (hz : hkStrip z) : Cx.CauchySeq where
  zs M := ofR (R.ofQ (mq 4) * R.pi) * qPart z M
  μ := qμ
  cauchy k i j hi hj := qPart_close hz k i j hi hj

/-- **`4π Σ_{m ≥ 1} q^m Σ_{d | m} sin 2πdz`** for `z` in the strip. -/
def qLim {z : Cx} (hz : hkStrip z) : Cx := (qSeq hz).lim

theorem qLim_spec {z : Cx} (hz : hkStrip z) (k M : Nat) (hM : qμ (2 * k + 1) ≤ M) :
    R.Le (norm (ofR (R.ofQ (mq 4) * R.pi) * qPart z M + -qLim hz)) (R.ofQ (invSucc k)) :=
  R.le_trans (Cx.CauchySeq.lim_spec (qSeq hz) (2 * k + 1) M hM) (R.ofQ_le (ie_half k))

/-- **`IsEcal` from a cotangent witness**: `E = 2πi b̄/Q + C + qLim`. -/
theorem isEcal_of_cot {Q a b : Nat} {C : Cx} (hC : Eqv (C * sin (piC * zAB Q a b)) (piC * cos (piC * zAB Q a b)))
    (hz : hkStrip (zAB Q a b)) :
    IsEcal Q a b (c2pi * ofR (R.ofQ (qOver Q (repZ Q b))) + C + qLim hz) := by
  refine ⟨C, hC, fun k => ⟨qμ (2 * k + 1), fun M hM => ?_⟩⟩
  have h := qLim_spec hz k M hM
  generalize ofR (R.ofQ (mq 4) * R.pi) * qPart (zAB Q a b) M = Y at h ⊢
  generalize qLim hz = L at h ⊢
  have e : Eqv (c2pi * ofR (R.ofQ (qOver Q (repZ Q b))) + C + L + -(c2pi * ofR (R.ofQ (qOver Q (repZ Q b))) + C + Y))
      (-(Y + -L)) :=
    CE.eqv [c2pi * ofR (R.ofQ (qOver Q (repZ Q b))), C, L, Y]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.add (.add (.var 0) (.var 1)) (.var 3))))
      (e2 := .neg (.add (.var 3) (.neg (.var 2)))) (fun _ => by hkce) (fun _ => by hkce)
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_neg _)) h

/-! ## Finite choice over the classes -/

theorem ie_fin1 {α : Type} (x0 : α) {P : Nat → α → Prop} : ∀ n, (∀ i, i < n → ∃ x, P i x) →
    ∃ f : Nat → α, ∀ i, i < n → P i (f i)
  | 0, _ => ⟨fun _ => x0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨f, hf⟩ := ie_fin1 x0 n fun i hi => h i (by omega)
    obtain ⟨x, hx⟩ := h n (by omega)
    refine ⟨fun i => if i = n then x else f i, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin; simp only [if_true]; exact hx
    · simp only [if_neg hin]; exact hf i (by omega)

theorem ie_fin2 {P : Nat → Nat → Cx → Prop} (Q : Nat) (h : ∀ a b, a < Q → b < Q → ∃ E, P a b E) :
    ∃ F : Nat → Nat → Cx, ∀ a b, a < Q → b < Q → P a b (F a b) := by
  obtain ⟨F, hF⟩ := ie_fin1 (fun _ => ofR (R.ofQ 0)) Q fun a ha => ie_fin1 (ofR (R.ofQ 0)) Q fun b hb => h a b ha hb
  exact ⟨F, fun a b ha hb => hF a ha b hb⟩

/-- **`hE` for every class with `λ(a + bω) ≠ 0`** (`λ(0) = 0`): one table `E` with `IsEcal Q a b (E a b)`. -/
theorem ie_hE {Q : Nat} (lam : ZW → ZW) (h0 : lam 0 = 0) :
    ∃ E : Nat → Nat → Cx, ∀ a b, a < Q → b < Q → lam ⟨(a : Int), (b : Int)⟩ ≠ 0 → IsEcal Q a b (E a b) := by
  refine ie_fin2 (P := fun a b E => lam ⟨(a : Int), (b : Int)⟩ ≠ 0 → IsEcal Q a b E) Q fun a b ha hb => ?_
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨ofR (R.ofQ 0), fun hl => absurd ?_ hl⟩
    obtain ⟨rfl, rfl⟩ := hab
    exact h0
  · obtain ⟨P, rfl⟩ : ∃ P, Q = P + 1 := ⟨Q - 1, by omega⟩
    have hne : repZ (P + 1) a ≠ 0 ∨ repZ (P + 1) b ≠ 0 := by
      by_cases ha0 : a = 0
      · exact Or.inr (rc_repZ_ne0 hb (fun h => hab ⟨ha0, h⟩))
      · exact Or.inl (rc_repZ_ne0 ha ha0)
    obtain ⟨C, hC⟩ := isEcal_cot_ne0 ha hne
    exact ⟨_, fun _ => isEcal_of_cot hC (ie_strip hb)⟩

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.qPart_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qPart_close

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.qSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qSeq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.qLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qLim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.qLim_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qLim_spec

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.isEcal_of_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isEcal_of_cot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_fin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_fin1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_fin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_fin2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_hE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_hE
