import TDLean.Millennium.BSDRVZJ2
import TDLean.Millennium.BSDRVZR1

/-!
# Route T, M1 (piece J4), part 1: convergence bookkeeping, conjugates of geometric series, and one row of `jV` as
a pair of geometric series, choice-free

* **`CvTo s X`**: `s M → X` (every precision `1/(k+1)` is reached eventually). `cv_unique` (limits of pointwise
  equal sequences agree), `cv_congr`, `cv_add`, `cv_mul` (by a bounded constant), `cv_comp` (along `g N ≥ N`),
  `cv_conj`, `cv_re`, and the two limits in use: `cv_dLim` (`esum f → dLim f`) and `cv_hkS` (`Σ uⁿ → hkS u`).
* **`hkS_conj`**: `conj (Σ uⁿ) = Σ (conj u)ⁿ`; `hkGeoH_conj`, `hkGeoH_congr` transport term bounds.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Convergence -/

/-- **`s M → X`**: for every `k`, eventually `‖s M − X‖ ≤ 1/(k+1)`. -/
def CvTo (s : Nat → Cx) (X : Cx) : Prop :=
  ∀ k, ∃ M0, ∀ M, M0 ≤ M → R.Le (norm (s M + -X)) (R.ofQ (invSucc k))

theorem ie_half (k : Nat) : Q.Le (invSucc (2 * k + 1) + invSucc (2 * k + 1)) (invSucc k) := by
  refine Q.le_of_eqv_of_le ?_ (Q.le_refl _)
  unfold Q.Eqv
  simp only [add_num, add_den, invSucc]
  push_cast; ring

theorem ie_eqv {X Y : Cx} (h : ∀ k, R.Le (norm (X + -Y)) (R.ofQ (invSucc k + invSucc k))) : Eqv X Y :=
  conv_eqv (R.ofQ (mq 2)) fun k => R.le_trans (h k) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k + invSucc k)) (e2 := .mul (.const (mq 2)) (.const (invSucc k))) fun _ => by hkq))

theorem ie_tri (X Y s t : Cx) (h : Eqv s t) : R.Le (norm (X + -Y)) (norm (s + -X) + norm (t + -Y)) := by
  have e : Eqv (X + -Y) ((t + -Y) + -(s + -X)) :=
    eqv_trans (CE.eqv [X, Y, s] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 2) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 0))))) (fun _ => by hkce) (fun _ => by hkce))
      (add_respects (add_respects h (eqv_refl _)) (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (norm_neg _)) ?_
  exact RE.eqv [norm (t + -Y), norm (s + -X)] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun _ => by hkq

/-- **Limits of pointwise equal sequences agree.** -/
theorem cv_unique {s t : Nat → Cx} {X Y : Cx} (hs : CvTo s X) (ht : CvTo t Y) (h : ∀ M, Eqv (s M) (t M)) :
    Eqv X Y :=
  ie_eqv fun k => by
    obtain ⟨M0, h0⟩ := hs k
    obtain ⟨M1, h1⟩ := ht k
    exact R.le_trans (ie_tri X Y _ _ (h (M0 + M1))) (R.le_trans (R.add_le_add (h0 _ (Nat.le_add_right _ _))
      (h1 _ (Nat.le_add_left _ _))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k)))
        (e2 := .const (invSucc k + invSucc k)) fun _ => Q.eqv_refl _)))

theorem cv_congr {s t : Nat → Cx} {X Y : Cx} (hs : CvTo s X) (h : ∀ M, Eqv (s M) (t M)) (hX : Eqv X Y) :
    CvTo t Y := fun k =>
  (hs k).imp fun _ h0 M hM => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (h M))
    (neg_respects (eqv_symm hX)))) (h0 M hM)

theorem cv_const (X : Cx) : CvTo (fun _ => X) X := fun k =>
  ⟨0, fun _ _ => R.le_of_eqv_of_le (norm_zero_eqv (CE.eqv [X] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    (fun _ => by hkce) (fun _ => by hkce))) (R.ofQ_le (invSucc_nonneg k))⟩

theorem cv_add {s t : Nat → Cx} {X Y : Cx} (hs : CvTo s X) (ht : CvTo t Y) :
    CvTo (fun M => s M + t M) (X + Y) := fun k => by
  obtain ⟨M0, h0⟩ := hs (2 * k + 1)
  obtain ⟨M1, h1⟩ := ht (2 * k + 1)
  refine ⟨M0 + M1, fun M hM => ?_⟩
  have e : Eqv (s M + t M + -(X + Y)) ((s M + -X) + (t M + -Y)) :=
    CE.eqv [s M, t M, X, Y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (fun _ => by hkce) (fun _ => by hkce)
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (h0 M (by omega)) (h1 M (by omega))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1))))
      (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le (ie_half k)))))

theorem cv_mul {s : Nat → Cx} {X : Cx} (c : Cx) {B : Nat} (hc : R.Le (norm c) (R.ofQ (mq B))) (hs : CvTo s X) :
    CvTo (fun M => c * s M) (c * X) := fun k => by
  obtain ⟨M0, h0⟩ := hs (B * (k + 1))
  refine ⟨M0, fun M hM => ?_⟩
  have e : Eqv (c * s M + -(c * X)) (c * (s M + -X)) :=
    CE.eqv [c, s M, X] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun _ => by hkce) (fun _ => by hkce)
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of hc) (R.le_trans
    (R.mul_le_mul_ofQ (ofInt_nonneg _) (h0 M hM)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq B)) (.const (invSucc (B * (k + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

theorem cv_neg {s : Nat → Cx} {X : Cx} (hs : CvTo s X) : CvTo (fun M => -s M) (-X) := fun k =>
  (hs k).imp fun _ h0 M hM => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (CE.eqv [s M, X]
    (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1)))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
    (fun _ => by hkce) (fun _ => by hkce))) (norm_neg _)) (h0 M hM)

theorem cv_comp {s : Nat → Cx} {X : Cx} (hs : CvTo s X) (g : Nat → Nat) (hg : ∀ N, N ≤ g N) :
    CvTo (fun N => s (g N)) X := fun k =>
  (hs k).imp fun _ h0 M hM => h0 _ (Nat.le_trans hM (hg M))

theorem cv_conj {s : Nat → Cx} {X : Cx} (hs : CvTo s X) : CvTo (fun M => conj (s M)) (conj X) := fun k =>
  (hs k).imp fun _ h0 M hM => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_symm (eqv_trans (conj_add' (s M) (-X))
    (add_respects (eqv_refl _) (conj_neg' X))))) (norm_conj _)) (h0 M hM)

theorem ie_norm_re (z w : Cx) : R.Le (norm (ofR z.re + -ofR w.re)) (norm (z + -w)) := by
  have e : Eqv (ofR z.re + -ofR w.re) (ofR (z + -w).re) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by hkq⟩
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofR _)) (abs_re_le _)

theorem cv_re {s : Nat → Cx} {X : Cx} (hs : CvTo s X) : CvTo (fun M => ofR (s M).re) (ofR X.re) := fun k =>
  (hs k).imp fun _ h0 M hM => R.le_trans (ie_norm_re _ _) (h0 M hM)

/-- **`esum f → dLim f`.** -/
theorem cv_dLim {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) : CvTo (esum f) (dLim f hf) := fun k =>
  ⟨dμ K j (2 * k + 1) + 1, fun M hM => by
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (dsum_esum f N)) (eqv_refl _)))
      (R.le_trans (dLim_spec hf (2 * k + 1) N (by omega)) (R.ofQ_le (ie_half k)))⟩

/-- **`Σ_{n ≤ N} uⁿ → hkS u`.** -/
theorem cv_hkS {u : Cx} {B m : Nat} (h : hkGeoH u B m) : CvTo (psumN (fun _ => ofR (R.ofQ 1)) u) (hkS u h) :=
  fun k => ⟨radμ B m (2 * k + 1), fun N hN => R.le_trans (hkS_spec h _ N hN) (R.ofQ_le (ie_half k))⟩

/-! ## 2. Conjugates of geometric series -/

theorem ie_conj_psum (u : Cx) : ∀ N,
    Eqv (conj (psumN (fun _ => ofR (R.ofQ 1)) u N)) (psumN (fun _ => ofR (R.ofQ 1)) (conj u) N)
  | 0 => eqv_trans (conj_mul' _ _) (mul_respects (conj_ofR' _) (Cx.conj_pow _ 0))
  | N + 1 => eqv_trans (conj_add' _ _) (add_respects (ie_conj_psum u N)
      (eqv_trans (conj_mul' _ _) (mul_respects (conj_ofR' _) (Cx.conj_pow _ _))))

/-- **`conj (Σ uⁿ) = Σ (conj u)ⁿ`.** -/
theorem hkS_conj {u : Cx} {B m B' m' : Nat} (h : hkGeoH u B m) (h' : hkGeoH (conj u) B' m') :
    Eqv (conj (hkS u h)) (hkS (conj u) h') :=
  cv_unique (cv_conj (cv_hkS h)) (cv_hkS h') (ie_conj_psum u)

theorem hkGeoH_conj {u : Cx} {B m : Nat} (h : hkGeoH u B m) : hkGeoH (conj u) B m := fun n =>
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (mul_respects (eqv_symm (conj_ofR' _))
    (eqv_symm (Cx.conj_pow u n))) (eqv_symm (conj_mul' _ _)))) (norm_conj _)) (h n)

theorem hkGeoH_congr {u v : Cx} {B m : Nat} (h : hkGeoH u B m) (e : Eqv u v) : hkGeoH v B m := fun n =>
  R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (pow_respects (eqv_symm e) n))) (h n)

theorem hkS_congr {u v : Cx} {B m B' m' : Nat} (h : hkGeoH u B m) (h' : hkGeoH v B' m') (e : Eqv u v) :
    Eqv (hkS u h) (hkS v h') := psumT_eqv _ _ e

/-- `‖u‖ ≤ B` from the term bound at `n = 1`. -/
theorem hkGeoH_norm {u : Cx} {B m : Nat} (h : hkGeoH u B m) : R.Le (norm u) (R.ofQ (mq B)) := by
  have h1 := h 1
  have e : Eqv (ofR (R.ofQ 1) * pow u 1) u :=
    CE.eqv [u] (e1 := .mul (.const 1) (.mul (.const 1) (.var 0))) (e2 := .var 0) (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (R.le_trans h1 (R.ofQ_le ?_))
  have hr : Q.Le (Constructive.qpw (rad m) 1) 1 := by
    change Q.Le (1 * rad m) 1
    unfold Q.Le rad
    simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) hr) (Q.le_of_eqv_of_le ?_ (Q.le_refl _))
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.CvTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CvTo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_half

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_eqv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_tri

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_unique

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_const

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_add

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_comp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_conj

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_norm_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_norm_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_dLim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cv_hkS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cv_hkS

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_conj_psum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_conj_psum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkS_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkS_conj

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_conj

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkS_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkS_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_norm
